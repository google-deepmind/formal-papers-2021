module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Charles Johnson, "The
   Complexity of Checking Partial Total Positivity", arXiv:2103.08742 (v2),
   https://arxiv.org/abs/2103.08742. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 1: Background on Total Positivity, Initial Minors, and Partial Matrices

Formalizes Section 1 (Background) of Daniel Carter and Charles Johnson,
*The Complexity of Checking Partial Total Positivity* (`arXiv:2103.08742v2`):

1. **Minors, total positivity (TP), and total nonnegativity (TN)**:
   - `minor A r c`: the determinant of the $k \times k$ submatrix of
     $A : \mathrm{Matrix}\;(\mathrm{Fin}\;m)\;(\mathrm{Fin}\;n)\;R$ indexed by strictly increasing
     row and column embeddings $r : \mathrm{Fin}\;k \hookrightarrow_o \mathrm{Fin}\;m$ and
     $c : \mathrm{Fin}\;k \hookrightarrow_o \mathrm{Fin}\;n$.
   - `IsTotallyPositive A` and `IsTotallyNonnegative A`: all $k \times k$ minors ($k \ge 1$, and
     equivalently all $k \ge 0$) are positive ($> 0$) or nonnegative ($\ge 0$), respectively.
2. **Contiguous minors, initial minors, and the exact $mn$ initial-minor count**:
   - `contiguousEmb`, `contiguousSubmatrix`, `contiguousMinor`: contiguous $k \times k$ submatrices
     and minors with consecutive row and column index intervals.
   - `IsContiguouslyPositive A`, `IsContiguouslyNonnegative A`, `IsInitiallyPositive A`.
   - `InitialMinorIndex m n`: the carrier of initial contiguous minor index triples $(k, i_0, j_0)$
     with $1 \le k$, $i_0 + k \le m$, $j_0 + k \le n$, and $i_0 = 0 \lor j_0 = 0$.
   - `initialMinorIndexEquivProd : InitialMinorIndex m n ≃ Fin m × Fin n` and
     `card_initialMinorIndex : Fintype.card (InitialMinorIndex m n) = m * n`, together with the
     telescoping sum formula confirming that an $m \times n$ matrix has precisely $mn$ initial
     minors.
3. **Partial matrices, completions, the TP completion problem, and partial TP**:
   - `PartialMatrix m n R := Matrix (Fin m) (Fin n) (Option R)`.
   - `IsCompletion M A`, `HasTPCompletion M`, `IsSpecifiedSubmatrix M r c`,
     `extractSpecifiedSubmatrix M r c`, `specifiedMinor M r c`, `IsPartialTP M`, `IsPartialTN M`.
   - **Necessity of partial TP for TP completion**: `HasTPCompletion.isPartialTP`.
   - **Insufficiency of partial TP for TP completion**: explicit $3 \times 3$ partial matrix
     `uncompletablePartialTPMatrix` that is partial TP (`isPartialTP_uncompletablePartialTPMatrix`)
     yet admits no TP completion (`not_hasTPCompletion_uncompletablePartialTPMatrix`).
-/

public section

namespace Papers.arxiv_2103_08742

open Matrix Finset

/-! ### 1. Matrix minors, total positivity, and total nonnegativity -/

section Minors

variable {m n k : ℕ} {R : Type*} [CommRing R]

/-- The $k \times k$ minor of an $m \times n$ matrix `A` determined by strictly increasing row
indices `r : Fin k ↪o Fin m` and column indices `c : Fin k ↪o Fin n`. -/
@[expose]
def minor (A : Matrix (Fin m) (Fin n) R) (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) : R :=
  (A.submatrix r c).det

theorem minor_def (A : Matrix (Fin m) (Fin n) R) (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    minor A r c = (A.submatrix r c).det := by rfl

@[simp]
theorem minor_zero (A : Matrix (Fin m) (Fin n) R) (r : Fin 0 ↪o Fin m) (c : Fin 0 ↪o Fin n) :
    minor A r c = 1 := by
  simp [minor_def]

@[simp]
theorem minor_one (A : Matrix (Fin m) (Fin n) R) (r : Fin 1 ↪o Fin m) (c : Fin 1 ↪o Fin n) :
    minor A r c = A (r 0) (c 0) := by
  simp [minor_def]

@[simp]
theorem minor_transpose (A : Matrix (Fin m) (Fin n) R) (r : Fin k ↪o Fin m)
    (c : Fin k ↪o Fin n) :
    minor Aᵀ c r = minor A r c := by
  rw [minor_def, minor_def, ← det_transpose]
  rfl

/-- Composing a minor of a submatrix `A.submatrix r₀ c₀` with `r` and `c` yields the minor of `A`
indexed by `r.trans r₀` and `c.trans c₀`. -/
@[simp]
theorem minor_submatrix {m' n' : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r₀ : Fin m' ↪o Fin m) (c₀ : Fin n' ↪o Fin n)
    (r : Fin k ↪o Fin m') (c : Fin k ↪o Fin n') :
    minor (A.submatrix r₀ c₀) r c = minor A (r.trans r₀) (c.trans c₀) := by
  simp [minor_def, submatrix_submatrix]

/-- The canonical order embedding `Fin 1 ↪o Fin m` selecting a single index `i : Fin m`. -/
def singleOrderEmb (i : Fin m) : Fin 1 ↪o Fin m where
  toFun := fun _ ↦ i
  inj' := fun a b _ ↦ Subsingleton.elim a b
  map_rel_iff' := by
    intro a b
    rw [Subsingleton.elim a b]
    simp

@[simp]
theorem singleOrderEmb_apply (i : Fin m) (a : Fin 1) : singleOrderEmb i a = i := by rfl

theorem minor_singleOrderEmb (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    minor A (singleOrderEmb i) (singleOrderEmb j) = A i j := by
  simp [minor_one]

end Minors

section TotalPositivity

variable {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]

/-- An $m \times n$ matrix `A` is *totally positive* (TP) if all of its $k \times k$ minors
(for $k \ge 1$) are strictly positive. -/
@[expose]
def IsTotallyPositive (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 < minor A r c

theorem isTotallyPositive_def (A : Matrix (Fin m) (Fin n) R) :
    IsTotallyPositive A ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 < minor A r c :=
  Iff.rfl

/-- An $m \times n$ matrix `A` is *totally nonnegative* (TN) if all of its $k \times k$ minors
(for $k \ge 1$) are nonnegative. -/
@[expose]
def IsTotallyNonnegative (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ minor A r c

theorem isTotallyNonnegative_def (A : Matrix (Fin m) (Fin n) R) :
    IsTotallyNonnegative A ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ minor A r c :=
  Iff.rfl

/-- Every totally positive matrix is totally nonnegative. -/
theorem IsTotallyPositive.isTotallyNonnegative {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyPositive A) : IsTotallyNonnegative A :=
  fun _ hk r c ↦ le_of_lt (hA hk r c)

/-- Every entry of a totally positive matrix is strictly positive. -/
theorem IsTotallyPositive.entry_pos {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyPositive A) (i : Fin m) (j : Fin n) : 0 < A i j := by
  simpa using hA le_rfl (singleOrderEmb i) (singleOrderEmb j)

/-- Every entry of a totally nonnegative matrix is nonnegative. -/
theorem IsTotallyNonnegative.entry_nonneg {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyNonnegative A) (i : Fin m) (j : Fin n) : 0 ≤ A i j := by
  simpa using hA le_rfl (singleOrderEmb i) (singleOrderEmb j)

/-- Transposition preserves total positivity. -/
@[simp]
theorem isTotallyPositive_transpose_iff {A : Matrix (Fin m) (Fin n) R} :
    IsTotallyPositive Aᵀ ↔ IsTotallyPositive A :=
  ⟨fun h _ hk r c ↦ by simpa using h hk c r,
   fun h _ hk r c ↦ by simpa using h hk c r⟩

theorem IsTotallyPositive.transpose {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyPositive A) : IsTotallyPositive Aᵀ :=
  isTotallyPositive_transpose_iff.mpr hA

/-- Transposition preserves total nonnegativity. -/
@[simp]
theorem isTotallyNonnegative_transpose_iff {A : Matrix (Fin m) (Fin n) R} :
    IsTotallyNonnegative Aᵀ ↔ IsTotallyNonnegative A :=
  ⟨fun h _ hk r c ↦ by simpa using h hk c r,
   fun h _ hk r c ↦ by simpa using h hk c r⟩

theorem IsTotallyNonnegative.transpose {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyNonnegative A) : IsTotallyNonnegative Aᵀ :=
  isTotallyNonnegative_transpose_iff.mpr hA

/-- Total positivity is inherited by all order-embedded submatrices. -/
theorem IsTotallyPositive.submatrix {m' n' : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyPositive A) (r₀ : Fin m' ↪o Fin m) (c₀ : Fin n' ↪o Fin n) :
    IsTotallyPositive (A.submatrix r₀ c₀) := by
  intro k hk r c
  rw [minor_submatrix]
  exact hA hk (r.trans r₀) (c.trans c₀)

/-- Total nonnegativity is inherited by all order-embedded submatrices. -/
theorem IsTotallyNonnegative.submatrix {m' n' : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyNonnegative A) (r₀ : Fin m' ↪o Fin m) (c₀ : Fin n' ↪o Fin n) :
    IsTotallyNonnegative (A.submatrix r₀ c₀) := by
  intro k hk r c
  rw [minor_submatrix]
  exact hA hk (r.trans r₀) (c.trans c₀)

/-- Over a nontrivial ordered ring with `0 < 1`, checking minors for $k \ge 1$ is equivalent to
checking minors for all $k \ge 0$. -/
theorem isTotallyPositive_iff_forall [ZeroLEOneClass R] [NeZero (1 : R)]
    {A : Matrix (Fin m) (Fin n) R} :
    IsTotallyPositive A ↔
      ∀ (k : ℕ) (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 < minor A r c := by
  refine ⟨fun h k r c ↦ ?_, fun h k _ r c ↦ h k r c⟩
  rcases k with _ | k
  · simp [zero_lt_one]
  · exact h (Nat.succ_pos k) r c

/-- Over an ordered ring with `0 ≤ 1`, checking nonnegativity of minors for $k \ge 1$ is equivalent
to checking for all $k \ge 0$. -/
theorem isTotallyNonnegative_iff_forall [ZeroLEOneClass R]
    {A : Matrix (Fin m) (Fin n) R} :
    IsTotallyNonnegative A ↔
      ∀ (k : ℕ) (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ minor A r c := by
  refine ⟨fun h k r c ↦ ?_, fun h k _ r c ↦ h k r c⟩
  rcases k with _ | k
  · simp [zero_le_one]
  · exact h (Nat.succ_pos k) r c

end TotalPositivity

/-! ### 2. Contiguous minors, initial minors, and the $mn$ initial-minor count -/

section ContiguousAndInitialMinors

variable {m n : ℕ} {R : Type*}

/-- The strictly increasing order embedding `Fin k ↪o Fin m` selecting the $k$ consecutive indices
`i₀, i₀ + 1, ..., i₀ + k - 1` when `i₀ + k ≤ m`. -/
@[expose]
def contiguousEmb (k i₀ : ℕ) (h : i₀ + k ≤ m) : Fin k ↪o Fin m where
  toFun := fun t ↦ ⟨i₀ + t.1, by omega⟩
  inj' := by
    intro a b hab
    ext
    have hval := congrArg Fin.val hab
    dsimp at hval
    omega
  map_rel_iff' := by
    intro a b
    change i₀ + a.1 ≤ i₀ + b.1 ↔ a ≤ b
    rw [add_le_add_iff_left]
    rfl

@[simp]
theorem contiguousEmb_apply (k i₀ : ℕ) (h : i₀ + k ≤ m) (t : Fin k) :
    contiguousEmb k i₀ h t = ⟨i₀ + t.1, by omega⟩ := rfl

@[simp]
theorem contiguousEmb_apply_val (k i₀ : ℕ) (h : i₀ + k ≤ m) (t : Fin k) :
    (contiguousEmb k i₀ h t).1 = i₀ + t.1 := rfl

/-- The $k \times k$ contiguous submatrix of `A` starting at top-left index `(i₀, j₀)`. -/
@[expose]
def contiguousSubmatrix (A : Matrix (Fin m) (Fin n) R) (k i₀ j₀ : ℕ)
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) : Matrix (Fin k) (Fin k) R :=
  A.submatrix (contiguousEmb k i₀ hi) (contiguousEmb k j₀ hj)

@[simp]
theorem contiguousSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (k i₀ j₀ : ℕ)
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) (a b : Fin k) :
    contiguousSubmatrix A k i₀ j₀ hi hj a b =
      A ⟨i₀ + a.1, by omega⟩ ⟨j₀ + b.1, by omega⟩ := rfl

/-- The $k \times k$ contiguous minor of `A` starting at top-left index `(i₀, j₀)`. -/
@[expose]
def contiguousMinor [CommRing R] (A : Matrix (Fin m) (Fin n) R) (k i₀ j₀ : ℕ)
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) : R :=
  minor A (contiguousEmb k i₀ hi) (contiguousEmb k j₀ hj)

theorem contiguousMinor_def [CommRing R] (A : Matrix (Fin m) (Fin n) R) (k i₀ j₀ : ℕ)
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) :
    contiguousMinor A k i₀ j₀ hi hj = (contiguousSubmatrix A k i₀ j₀ hi hj).det := by rfl

@[simp]
theorem contiguousMinor_one [CommRing R] (A : Matrix (Fin m) (Fin n) R) (i₀ j₀ : ℕ)
    (hi : i₀ + 1 ≤ m) (hj : j₀ + 1 ≤ n) :
    contiguousMinor A 1 i₀ j₀ hi hj = A ⟨i₀, by omega⟩ ⟨j₀, by omega⟩ := by
  rw [contiguousMinor, minor_one]
  simp

/-- A matrix `A` is *contiguously positive* if all of its contiguous $k \times k$ minors
(for $k \ge 1$) are strictly positive. -/
@[expose]
def IsContiguouslyPositive [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k i₀ j₀ : ℕ⦄, 1 ≤ k → ∀ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    0 < contiguousMinor A k i₀ j₀ hi hj

/-- A matrix `A` is *contiguously nonnegative* if all of its contiguous $k \times k$ minors
(for $k \ge 1$) are nonnegative. -/
@[expose]
def IsContiguouslyNonnegative [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k i₀ j₀ : ℕ⦄, 1 ≤ k → ∀ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    0 ≤ contiguousMinor A k i₀ j₀ hi hj

/-- A matrix `A` is *initially positive* if all of its initial contiguous $k \times k$ minors
(contiguous minors with $k \ge 1$ and $i_0 = 0 \lor j_0 = 0$) are strictly positive. -/
@[expose]
def IsInitiallyPositive [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k i₀ j₀ : ℕ⦄, 1 ≤ k → (i₀ = 0 ∨ j₀ = 0) → ∀ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    0 < contiguousMinor A k i₀ j₀ hi hj

/-- Every totally positive matrix is contiguously positive. -/
theorem IsTotallyPositive.isContiguouslyPositive [CommRing R] [PartialOrder R]
    {A : Matrix (Fin m) (Fin n) R} (hA : IsTotallyPositive A) : IsContiguouslyPositive A :=
  fun _ _ _ hk hi hj ↦ hA hk (contiguousEmb _ _ hi) (contiguousEmb _ _ hj)

/-- Every totally nonnegative matrix is contiguously nonnegative. -/
theorem IsTotallyNonnegative.isContiguouslyNonnegative [CommRing R] [PartialOrder R]
    {A : Matrix (Fin m) (Fin n) R} (hA : IsTotallyNonnegative A) :
    IsContiguouslyNonnegative A :=
  fun _ _ _ hk hi hj ↦ hA hk (contiguousEmb _ _ hi) (contiguousEmb _ _ hj)

/-- Every contiguously positive matrix is initially positive. -/
theorem IsContiguouslyPositive.isInitiallyPositive [CommRing R] [PartialOrder R]
    {A : Matrix (Fin m) (Fin n) R} (hA : IsContiguouslyPositive A) : IsInitiallyPositive A :=
  fun _ _ _ hk _ hi hj ↦ hA hk hi hj

/-- An *initial minor index* of an $m \times n$ matrix specifies a minor order $k \ge 1$ and a
top-left corner $(i_0, j_0)$ such that $i_0 + k \le m$, $j_0 + k \le n$, and either the row set or
the column set includes the first index ($i_0 = 0 \lor j_0 = 0$, corresponding to index $1$ in
1-based indexing). -/
@[ext]
structure InitialMinorIndex (m n : ℕ) where
  /-- Order $k$ of the square initial minor. -/
  order : ℕ
  /-- Starting row index $i_0$ (0-indexed). -/
  rowStart : ℕ
  /-- Starting column index $j_0$ (0-indexed). -/
  colStart : ℕ
  /-- Positivity of minor order ($k \ge 1$). -/
  one_le_order : 1 ≤ order
  /-- Contiguous rows fit inside `Fin m`. -/
  row_bound : rowStart + order ≤ m
  /-- Contiguous columns fit inside `Fin n`. -/
  col_bound : colStart + order ≤ n
  /-- Initiality: the contiguous row or column set starts at index $0$. -/
  is_initial : rowStart = 0 ∨ colStart = 0
  deriving DecidableEq

/-- Canonical bijection between initial contiguous minor index triples `InitialMinorIndex m n` and
entries `(i, j) : Fin m × Fin n` via the bottom-right corner `(i₀ + k - 1, j₀ + k - 1)` of each
initial contiguous square submatrix. -/
def initialMinorIndexEquivProd (m n : ℕ) : InitialMinorIndex m n ≃ Fin m × Fin n where
  toFun idx :=
    (⟨idx.rowStart + idx.order - 1, by
        have := idx.one_le_order; have := idx.row_bound; omega⟩,
     ⟨idx.colStart + idx.order - 1, by
        have := idx.one_le_order; have := idx.col_bound; omega⟩)
  invFun p :=
    { order := min p.1.1 p.2.1 + 1
      rowStart := p.1.1 - min p.1.1 p.2.1
      colStart := p.2.1 - min p.1.1 p.2.1
      one_le_order := by omega
      row_bound := by have := p.1.2; omega
      col_bound := by have := p.2.2; omega
      is_initial := by
        by_cases h : p.1.1 ≤ p.2.1
        · left; omega
        · right; omega }
  left_inv idx := by
    rcases idx with ⟨k, i₀, j₀, hk, hrow, hcol, hinit⟩
    ext <;> dsimp <;> rcases hinit with rfl | rfl <;> omega
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    ext <;> dsimp <;> omega

/-- `Fintype` instance on `InitialMinorIndex m n` induced by `initialMinorIndexEquivProd`. -/
scoped instance instFintypeInitialMinorIndex (m n : ℕ) : Fintype (InitialMinorIndex m n) :=
  Fintype.ofEquiv (Fin m × Fin n) (initialMinorIndexEquivProd m n).symm

/-- **Section 1 Initial Minor Count**: The number of initial minors in an $m \times n$ matrix is
precisely $mn$. -/
theorem card_initialMinorIndex (m n : ℕ) :
    Fintype.card (InitialMinorIndex m n) = m * n := by
  rw [Fintype.card_congr (initialMinorIndexEquivProd m n), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- For each order $k = s + 1 \in \{1, \dots, \min(m, n)\}$, the number of initial $(s + 1) \times
(s + 1)$ minors is $(m - s)(n - s) - (m - (s + 1))(n - (s + 1))$, and summing over
$0 \le s < \min(m, n)$ telescopes to $mn$. -/
theorem sum_initialMinors_by_order (m n : ℕ) :
    ∑ s ∈ Finset.range (min m n),
      ((m - s) * (n - s) - (m - (s + 1)) * (n - (s + 1))) = m * n := by
  have haux : ∀ r : ℕ, r ≤ min m n →
      ∑ s ∈ Finset.range r, ((m - s) * (n - s) - (m - (s + 1)) * (n - (s + 1))) =
        m * n - (m - r) * (n - r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r ≤ min m n := by omega
      rw [Finset.sum_range_succ, ih hr']
      have hle1 : (m - (r + 1)) * (n - (r + 1)) ≤ (m - r) * (n - r) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hle2 : (m - r) * (n - r) ≤ m * n :=
        Nat.mul_le_mul (Nat.sub_le m r) (Nat.sub_le n r)
      omega
  rw [haux (min m n) le_rfl]
  have hzero : (m - min m n) * (n - min m n) = 0 := by
    by_cases h : m ≤ n
    · simp [Nat.min_eq_left h]
    · simp [Nat.min_eq_right (le_of_not_ge h)]
  omega

end ContiguousAndInitialMinors

/-! ### 3. Partial matrices, completions, the TP completion problem, and partial TP -/

section PartialMatrices

variable {m n : ℕ} {R : Type*}

/-- An $m \times n$ *partial matrix* over `R` is an $m \times n$ matrix with entries in `Option R`,
where `some x` represents a specified entry equal to `x` and `none` represents an unspecified entry
free to be chosen. -/
abbrev PartialMatrix (m n : ℕ) (R : Type*) : Type _ :=
  Matrix (Fin m) (Fin n) (Option R)

/-- Coercion embedding a conventional $m \times n$ matrix `A` into a completely specified partial
matrix `A.map some`. -/
@[expose]
def toPartialMatrix (A : Matrix (Fin m) (Fin n) R) : PartialMatrix m n R :=
  A.map some

@[simp]
theorem toPartialMatrix_apply (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    toPartialMatrix A i j = some (A i j) := rfl

/-- A conventional matrix `A : Matrix (Fin m) (Fin n) R` is a *completion* of a partial matrix
`M : PartialMatrix m n R` if `A i j = x` whenever `M i j = some x`. -/
@[expose]
def IsCompletion (M : PartialMatrix m n R) (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i : Fin m) (j : Fin n) (x : R), M i j = some x → A i j = x

theorem isCompletion_def (M : PartialMatrix m n R) (A : Matrix (Fin m) (Fin n) R) :
    IsCompletion M A ↔ ∀ (i : Fin m) (j : Fin n) (x : R), M i j = some x → A i j = x :=
  Iff.rfl

@[simp]
theorem isCompletion_toPartialMatrix_iff (A B : Matrix (Fin m) (Fin n) R) :
    IsCompletion (toPartialMatrix A) B ↔ B = A := by
  refine ⟨fun h ↦ ?_, fun h i j x hx ↦ ?_⟩
  · ext i j
    exact h i j (A i j) rfl
  · subst h
    exact Option.some.inj hx

/-- Every partial matrix over a nonempty type `R` has at least one completion (obtained by filling
unspecified entries with an arbitrary default value). -/
theorem exists_isCompletion [Nonempty R] (M : PartialMatrix m n R) :
    ∃ A : Matrix (Fin m) (Fin n) R, IsCompletion M A := by
  inhabit R
  refine ⟨Matrix.of fun i j ↦ (M i j).getD default, fun i j x hx ↦ ?_⟩
  simp [hx]

/-- A submatrix of a partial matrix `M` indexed by `r : Fin k → Fin m` and `c : Fin k' → Fin n` is
*fully specified* if every entry `M (r a) (c b)` is `some _`. -/
@[expose]
def IsSpecifiedSubmatrix {k k' : ℕ} (M : PartialMatrix m n R)
    (r : Fin k → Fin m) (c : Fin k' → Fin n) : Prop :=
  ∀ (a : Fin k) (b : Fin k'), (M (r a) (c b)).isSome = true

theorem isSpecifiedSubmatrix_def {k k' : ℕ} (M : PartialMatrix m n R)
    (r : Fin k → Fin m) (c : Fin k' → Fin n) :
    IsSpecifiedSubmatrix M r c ↔ ∀ (a : Fin k) (b : Fin k'), (M (r a) (c b)).isSome = true :=
  Iff.rfl

/-- Decidability of `IsSpecifiedSubmatrix M r c`. -/
scoped instance instDecidableIsSpecifiedSubmatrix {k k' : ℕ} (M : PartialMatrix m n R)
    (r : Fin k → Fin m) (c : Fin k' → Fin n) :
    Decidable (IsSpecifiedSubmatrix M r c) :=
  inferInstanceAs (Decidable (∀ (a : Fin k) (b : Fin k'), (M (r a) (c b)).isSome = true))

@[simp]
theorem isSpecifiedSubmatrix_toPartialMatrix {k k' : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r : Fin k → Fin m) (c : Fin k' → Fin n) :
    IsSpecifiedSubmatrix (toPartialMatrix A) r c :=
  fun _ _ ↦ rfl

/-- Extracts the conventional $k \times k'$ matrix over `R` from a fully specified submatrix of a
partial matrix `M` (using a proof `h : IsSpecifiedSubmatrix M r c`, or defaulting to `0` when
totalized). -/
@[expose]
def extractSpecifiedSubmatrix [Zero R] {k k' : ℕ} (M : PartialMatrix m n R)
    (r : Fin k → Fin m) (c : Fin k' → Fin n) : Matrix (Fin k) (Fin k') R :=
  Matrix.of fun a b ↦ (M (r a) (c b)).getD 0

@[simp]
theorem extractSpecifiedSubmatrix_apply [Zero R] {k k' : ℕ} (M : PartialMatrix m n R)
    (r : Fin k → Fin m) (c : Fin k' → Fin n) (a : Fin k) (b : Fin k') :
    extractSpecifiedSubmatrix M r c a b = (M (r a) (c b)).getD 0 := by rfl

@[simp]
theorem extractSpecifiedSubmatrix_toPartialMatrix [Zero R] {k k' : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (r : Fin k → Fin m) (c : Fin k' → Fin n) :
    extractSpecifiedSubmatrix (toPartialMatrix A) r c = A.submatrix r c := by
  ext a b
  rfl

/-- If `A` is a completion of `M` and the submatrix on `(r, c)` is fully specified in `M`, then
`extractSpecifiedSubmatrix M r c` equals `A.submatrix r c`. -/
theorem IsCompletion.extractSpecifiedSubmatrix_eq [Zero R] {k k' : ℕ}
    {M : PartialMatrix m n R} {A : Matrix (Fin m) (Fin n) R}
    (hcomp : IsCompletion M A) {r : Fin k → Fin m} {c : Fin k' → Fin n}
    (hspec : IsSpecifiedSubmatrix M r c) :
    extractSpecifiedSubmatrix M r c = A.submatrix r c := by
  ext a b
  have hs := hspec a b
  rcases hM : M (r a) (c b) with _ | x
  · simp [hM] at hs
  · simp [hM, hcomp (r a) (c b) x hM]

/-- The determinant of a $k \times k$ submatrix of a partial matrix `M` on strictly increasing row
and column embeddings `r : Fin k ↪o Fin m` and `c : Fin k ↪o Fin n`. -/
@[expose]
def specifiedMinor [CommRing R] {k : ℕ} (M : PartialMatrix m n R)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) : R :=
  (extractSpecifiedSubmatrix M r c).det

theorem specifiedMinor_def [CommRing R] {k : ℕ} (M : PartialMatrix m n R)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    specifiedMinor M r c = (extractSpecifiedSubmatrix M r c).det := by rfl

@[simp]
theorem specifiedMinor_toPartialMatrix [CommRing R] {k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    specifiedMinor (toPartialMatrix A) r c = minor A r c := by
  simp [specifiedMinor_def, minor_def]

/-- For any completion `A` of `M`, every fully specified $k \times k$ minor of `M` equals the
corresponding minor of `A`. -/
theorem IsCompletion.specifiedMinor_eq [CommRing R] {k : ℕ}
    {M : PartialMatrix m n R} {A : Matrix (Fin m) (Fin n) R}
    (hcomp : IsCompletion M A) {r : Fin k ↪o Fin m} {c : Fin k ↪o Fin n}
    (hspec : IsSpecifiedSubmatrix M r c) :
    specifiedMinor M r c = minor A r c := by
  rw [specifiedMinor_def, minor_def, hcomp.extractSpecifiedSubmatrix_eq hspec]

/-- A partial matrix `M` has a *totally positive completion* (the *TP completion problem*) if there
exists a conventional matrix `A` that is both a completion of `M` and totally positive. -/
def HasTPCompletion [CommRing R] [PartialOrder R] (M : PartialMatrix m n R) : Prop :=
  ∃ A : Matrix (Fin m) (Fin n) R, IsCompletion M A ∧ IsTotallyPositive A

/-- A partial matrix `M` is *partial totally positive* (*partial TP*) if all of its minors that
consist only of specified entries are strictly positive. -/
@[expose]
def IsPartialTP [CommRing R] [PartialOrder R] (M : PartialMatrix m n R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
    IsSpecifiedSubmatrix M r c → 0 < specifiedMinor M r c

theorem isPartialTP_def [CommRing R] [PartialOrder R] (M : PartialMatrix m n R) :
    IsPartialTP M ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsSpecifiedSubmatrix M r c → 0 < specifiedMinor M r c :=
  Iff.rfl

/-- A partial matrix `M` is *partial totally nonnegative* (*partial TN*) if all of its minors that
consist only of specified entries are nonnegative. -/
@[expose]
def IsPartialTN [CommRing R] [PartialOrder R] (M : PartialMatrix m n R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
    IsSpecifiedSubmatrix M r c → 0 ≤ specifiedMinor M r c

theorem isPartialTN_def [CommRing R] [PartialOrder R] (M : PartialMatrix m n R) :
    IsPartialTN M ↔ ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
      IsSpecifiedSubmatrix M r c → 0 ≤ specifiedMinor M r c := Iff.rfl

/-- Every partial TP matrix is partial TN. -/
theorem IsPartialTP.isPartialTN [CommRing R] [PartialOrder R] {M : PartialMatrix m n R}
    (hM : IsPartialTP M) : IsPartialTN M :=
  fun _ hk r c hspec ↦ le_of_lt (hM hk r c hspec)

/-- A completely specified partial matrix `toPartialMatrix A` is partial TP iff `A` is TP. -/
@[simp] theorem isPartialTP_toPartialMatrix_iff [CommRing R] [PartialOrder R]
    {A : Matrix (Fin m) (Fin n) R} :
    IsPartialTP (toPartialMatrix A) ↔ IsTotallyPositive A := by
  simp [IsPartialTP, IsTotallyPositive]

/-- A completely specified partial matrix `toPartialMatrix A` is partial TN iff `A` is TN. -/
@[simp] theorem isPartialTN_toPartialMatrix_iff [CommRing R] [PartialOrder R]
    {A : Matrix (Fin m) (Fin n) R} :
    IsPartialTN (toPartialMatrix A) ↔ IsTotallyNonnegative A := by
  simp [IsPartialTN, IsTotallyNonnegative]

/-- **Section 1 Necessity Theorem**: A necessary condition for there to be a TP completion of a
partial matrix `M` is that `M` is partial TP. -/
theorem HasTPCompletion.isPartialTP [CommRing R] [PartialOrder R] {M : PartialMatrix m n R}
    (hM : HasTPCompletion M) : IsPartialTP M := by
  rcases hM with ⟨A, hcomp, hTP⟩
  intro k hk r c hspec
  rw [hcomp.specifiedMinor_eq hspec]
  exact hTP hk r c

end PartialMatrices

/-! ### 4. Insufficiency of Partial TP for TP Completion (Section 1 Counterexample) -/

section PartialTPNotSufficient

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Concrete $3 \times 3$ partial matrix
`[[some 2, none, some 1], [none, some 2, some 1], [some 1, some 1, some 1]]`
with unspecified entries at $(0, 1)$ and $(1, 0)$. Every specified $1 \times 1$ minor is in
`{1, 2}` and the only fully specified $2 \times 2$ submatrices are on rows/columns `{0, 2}` and
`{1, 2}` (both with determinant $2 \cdot 1 - 1 \cdot 1 = 1 > 0$), so this partial matrix is
partial TP, yet any TP completion `A` would have to satisfy both $A_{0,1} > 2$ (from rows `{0, 1}`,
columns `{1, 2}`) and $A_{0,1} < 2$ (from rows `{0, 2}`, columns `{0, 1}`). -/
def uncompletablePartialTPMatrix : PartialMatrix 3 3 R :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => some 2
    | 0, 1 => none
    | 0, 2 => some 1
    | 1, 0 => none
    | 1, 1 => some 2
    | 1, 2 => some 1
    | 2, 0 => some 1
    | 2, 1 => some 1
    | 2, 2 => some 1
    | _, _ => none

private lemma fin_two_strictMono_cases (f : Fin 2 ↪o Fin 3) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have hlt : (f 0).1 < (f 1).1 := f.strictMono (by decide : (0 : Fin 2) < 1)
  have _h0 := (f 0).2; have _h1 := (f 1).2
  rcases h0_eq : (f 0).1 with _ | _ | _
  · rcases h1_eq : (f 1).1 with _ | _ | _
    · omega
    · left; exact ⟨Fin.ext h0_eq, Fin.ext h1_eq⟩
    · right; left; exact ⟨Fin.ext h0_eq, Fin.ext (by omega)⟩
  · right; right; exact ⟨Fin.ext h0_eq, Fin.ext (by omega)⟩
  · omega

private lemma fin_three_strictMono_eq (f : Fin 3 ↪o Fin 3) :
    f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 := by
  have h01 : (f 0).1 < (f 1).1 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (f 1).1 < (f 2).1 := f.strictMono (by decide : (1 : Fin 3) < 2)
  have _h2 := (f 2).2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- `uncompletablePartialTPMatrix` is partial TP over any linearly ordered commutative ring. -/
theorem isPartialTP_uncompletablePartialTPMatrix :
    IsPartialTP (uncompletablePartialTPMatrix (R := R)) := by
  intro k hk r c hspec
  have hkle : k ≤ 3 := by simpa using Fintype.card_le_of_injective r r.injective
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · rw [specifiedMinor_def]
    have hs := hspec 0 0
    generalize hr : r 0 = i at hs ⊢; generalize hc : c 0 = j at hs ⊢
    fin_cases i <;> fin_cases j <;> simp [uncompletablePartialTPMatrix, hr, hc] at hs ⊢
  · rw [specifiedMinor_def, det_fin_two]
    rcases fin_two_strictMono_cases r with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ <;>
      rcases fin_two_strictMono_cases c with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · have hs := hspec 0 1; simp [uncompletablePartialTPMatrix, hr0, hc1] at hs
    · have hs := hspec 1 0; simp [uncompletablePartialTPMatrix, hr1, hc0] at hs
    · have hs := hspec 0 0; simp [uncompletablePartialTPMatrix, hr0, hc0] at hs
    · have hs := hspec 0 1; simp [uncompletablePartialTPMatrix, hr0, hc1] at hs
    · simp [uncompletablePartialTPMatrix, hr0, hr1, hc0, hc1]
    · have hs := hspec 0 0; simp [uncompletablePartialTPMatrix, hr0, hc0] at hs
    · have hs := hspec 0 0; simp [uncompletablePartialTPMatrix, hr0, hc0] at hs
    · have hs := hspec 0 0; simp [uncompletablePartialTPMatrix, hr0, hc0] at hs
    · simp [uncompletablePartialTPMatrix, hr0, hr1, hc0, hc1]
  · rcases fin_three_strictMono_eq r with ⟨hr0, _, _⟩
    rcases fin_three_strictMono_eq c with ⟨_, hc1, _⟩
    have hs := hspec 0 1; simp [uncompletablePartialTPMatrix, hr0, hc1] at hs

private def emb01 : Fin 2 ↪o Fin 3 := ⟨⟨![0, 1], by decide⟩, by decide⟩
private def emb02 : Fin 2 ↪o Fin 3 := ⟨⟨![0, 2], by decide⟩, by decide⟩
private def emb12 : Fin 2 ↪o Fin 3 := ⟨⟨![1, 2], by decide⟩, by decide⟩

/-- `uncompletablePartialTPMatrix` has no totally positive completion. -/
theorem not_hasTPCompletion_uncompletablePartialTPMatrix :
    ¬ HasTPCompletion (uncompletablePartialTPMatrix (R := R)) := by
  rintro ⟨A, hcomp, hTP⟩
  have h00 : A 0 0 = 2 := hcomp 0 0 2 rfl
  have h02 : A 0 2 = 1 := hcomp 0 2 1 rfl
  have h11 : A 1 1 = 2 := hcomp 1 1 2 rfl
  have h12 : A 1 2 = 1 := hcomp 1 2 1 rfl
  have h20 : A 2 0 = 1 := hcomp 2 0 1 rfl
  have h21 : A 2 1 = 1 := hcomp 2 1 1 rfl
  have hminor1 : 0 < minor A emb01 emb12 := hTP (by decide) emb01 emb12
  have hminor2 : 0 < minor A emb02 emb01 := hTP (by decide) emb02 emb01
  rw [minor_def, det_fin_two] at hminor1 hminor2
  dsimp [emb01, emb02, emb12] at hminor1 hminor2
  rw [h02, h11, h12] at hminor1; rw [h00, h20, h21] at hminor2
  linarith

/-- **Section 1 Non-Sufficiency Theorem**: Being partial TP is not sufficient in general for a
partial matrix to admit a totally positive completion. -/
theorem exists_isPartialTP_and_not_hasTPCompletion :
    ∃ M : PartialMatrix 3 3 R, IsPartialTP M ∧ ¬ HasTPCompletion M :=
  ⟨uncompletablePartialTPMatrix,
   isPartialTP_uncompletablePartialTPMatrix,
   not_hasTPCompletion_uncompletablePartialTPMatrix⟩

end PartialTPNotSufficient

/-! ### 5. Sign regularity and bipartite pattern graphs (shared carriers for Sections 3–4) -/

section SharedSignRegularAndBipartite

variable {m n : ℕ} {R : Type*}

/-- A sequence `e : ℕ → ℤ` is a *sign signature* if $e_k \in \{-1, 1\}$ for every $k \ge 1$. -/
@[expose]
def IsSignSignature (e : ℕ → ℤ) : Prop := ∀ ⦃k : ℕ⦄, 1 ≤ k → e k = 1 ∨ e k = -1

/-- The constant all-ones sign signature $e_k = 1$ corresponding to TP and TN. -/
@[expose]
def allOnesSignature : ℕ → ℤ := fun _ ↦ 1

@[simp] theorem allOnesSignature_apply (k : ℕ) : allOnesSignature k = 1 := rfl

theorem isSignSignature_allOnesSignature : IsSignSignature allOnesSignature :=
  fun _ _ ↦ Or.inl rfl

/-- An $m \times n$ matrix `A` is *weakly sign regular* (WSR) with signature `e : ℕ → ℤ` if every
$k \times k$ minor ($k \ge 1$) satisfies $e_k \cdot \det A_{r,c} \ge 0$. -/
@[expose]
def IsWeaklySignRegular [CommRing R] [PartialOrder R] (e : ℕ → ℤ)
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ (e k : R) * minor A r c

theorem isWeaklySignRegular_def [CommRing R] [PartialOrder R] (e : ℕ → ℤ)
    (A : Matrix (Fin m) (Fin n) R) :
    IsWeaklySignRegular e A ↔ ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
      0 ≤ (e k : R) * minor A r c := Iff.rfl

/-- An $m \times n$ matrix `A` is *strictly sign regular* (SSR) with signature `e : ℕ → ℤ` if every
$k \times k$ minor ($k \ge 1$) satisfies $e_k \cdot \det A_{r,c} > 0$. -/
@[expose]
def IsStrictlySignRegular [CommRing R] [PartialOrder R] (e : ℕ → ℤ)
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 < (e k : R) * minor A r c

theorem isStrictlySignRegular_def [CommRing R] [PartialOrder R] (e : ℕ → ℤ)
    (A : Matrix (Fin m) (Fin n) R) :
    IsStrictlySignRegular e A ↔ ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
      0 < (e k : R) * minor A r c := Iff.rfl

/-- A partial matrix `M` is *partial WSR* with signature `e : ℕ → ℤ` if every fully specified
$k \times k$ minor ($k \ge 1$) satisfies $e_k \cdot \det M_{r,c} \ge 0$. -/
@[expose]
def IsPartialWSR [CommRing R] [PartialOrder R] (e : ℕ → ℤ) (M : PartialMatrix m n R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
    IsSpecifiedSubmatrix M r c → 0 ≤ (e k : R) * specifiedMinor M r c

theorem isPartialWSR_def [CommRing R] [PartialOrder R] (e : ℕ → ℤ) (M : PartialMatrix m n R) :
    IsPartialWSR e M ↔ ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
      IsSpecifiedSubmatrix M r c → 0 ≤ (e k : R) * specifiedMinor M r c := Iff.rfl

/-- A partial matrix `M` is *partial SSR* with signature `e : ℕ → ℤ` if every fully specified
$k \times k$ minor ($k \ge 1$) satisfies $e_k \cdot \det M_{r,c} > 0$. -/
@[expose]
def IsPartialSSR [CommRing R] [PartialOrder R] (e : ℕ → ℤ) (M : PartialMatrix m n R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
    IsSpecifiedSubmatrix M r c → 0 < (e k : R) * specifiedMinor M r c

theorem isPartialSSR_def [CommRing R] [PartialOrder R] (e : ℕ → ℤ) (M : PartialMatrix m n R) :
    IsPartialSSR e M ↔ ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
      IsSpecifiedSubmatrix M r c → 0 < (e k : R) * specifiedMinor M r c := Iff.rfl

/-- A polynomial-time verifiable **minor witness** (certificate) of order $k \in \{1, \dots,
\min(m, n)\}$ specifying $k$ row indices and $k$ column indices of an $m \times n$ partial matrix
(Theorem 1, "Co-NP", Section 3, lines 91–93). -/
structure MinorWitness (m n : ℕ) where
  /-- Order $k$ of the square minor witness. -/
  order : ℕ
  /-- Positivity of minor order ($1 \le k$). -/
  one_le_order : 1 ≤ order
  /-- Dimension bound ($k \le \min(m, n)$). -/
  order_le_min : order ≤ min m n
  /-- Strictly increasing row indices `Fin order ↪o Fin m`. -/
  rows : Fin order ↪o Fin m
  /-- Strictly increasing column indices `Fin order ↪o Fin n`. -/
  cols : Fin order ↪o Fin n

/-- A bipartite graph on fixed parts $U = \mathrm{Fin}\;m$ and $V = \mathrm{Fin}\;n$, represented by
its Boolean biadjacency relation `G : Matrix (Fin m) (Fin n) Bool`. -/
abbrev BipartiteGraph (m n : ℕ) : Type := Matrix (Fin m) (Fin n) Bool

/-- A pair of vertex subsets `(I, J)` with `I : Finset (Fin m)` and `J : Finset (Fin n)` is a
*biclique* of `G : BipartiteGraph m n` if every $i \in I$ and $j \in J$ are adjacent in `G`. -/
@[expose]
def IsBiclique (G : BipartiteGraph m n) (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, G i j = true

/-- A biclique `(I, J)` of `G : BipartiteGraph m n` is *balanced* if $|I| = |J|$. -/
@[expose]
def IsBalancedBiclique (G : BipartiteGraph m n) (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  IsBiclique G I J ∧ #I = #J

/-- The **balanced biclique** decision predicate: `HasBalancedBiclique G k` holds if `G` contains a
balanced biclique `(I, J)` with at least $2k$ vertices total (equivalently, $|I| = |J| \ge k$). -/
@[expose]
def HasBalancedBiclique (G : BipartiteGraph m n) (k : ℕ) : Prop :=
  ∃ (I : Finset (Fin m)) (J : Finset (Fin n)), IsBalancedBiclique G I J ∧ k ≤ #I

/-- The bipartite pattern graph corresponding to a partial matrix `M : PartialMatrix m n R`, having
an edge between $i \in \mathrm{Fin}\;m$ and $j \in \mathrm{Fin}\;n$ iff entry `M i j` is
specified. -/
@[expose]
def patternGraph (M : PartialMatrix m n R) : BipartiteGraph m n :=
  Matrix.of fun i j ↦ (M i j).isSome

@[simp] theorem patternGraph_apply (M : PartialMatrix m n R) (i : Fin m) (j : Fin n) :
    patternGraph M i j = (M i j).isSome := by rfl

end SharedSignRegularAndBipartite

end Papers.arxiv_2103_08742
