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

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Papers.arxiv_2103_08742.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: Checking Total Positivity in Cubic Time via Dodgson Condensation

Formalizes Section 2 ("TP in Cubic Time") of Daniel Carter and Charles Johnson,
*The Complexity of Checking Partial Total Positivity* (`arXiv:2103.08742v2`), together with the
contiguous-minor and initial-minor criteria from Section 1 used to justify the algorithm:

1. **Desnanot–Jacobi–Sylvester Division Identity**: `det_eq_sub_div_det_interiorCore`,
   `contiguousMinor_mul_contiguousMinor_add_two`, and `contiguousMinor_add_two_eq_div`.
2. **Fekete's 3-Term Determinantal Identity, Fekete's Theorem, and the Initial-Minor Criterion**:
   `fekete_three_term_identity`, `isTotallyPositive_iff_isContiguouslyPositive`,
   `isContiguouslyPositive_iff_isInitiallyPositive`, `isTotallyPositive_iff_isInitiallyPositive`.
3. **Dodgson Condensation Algorithm and Total Positivity Decision Correctness**:
   `contiguousMinorMatrix`, `dodgsonCondenseStep`, `dodgsonIter`, `dodgsonAllPositive`,
   `dodgsonIter_eq_contiguousMinorMatrix`, `dodgsonIter_self_eq_det`,
   `dodgsonAllPositive_iff_isContiguouslyPositive`, `dodgsonAllPositive_iff_isTotallyPositive`.
4. **Cubic-Time Operation Count Formula**: `dodgsonMinorCount`,
   `six_mul_sum_dodgsonMinorCount_int`, `six_mul_sum_dodgsonMinorCount`,
   `six_mul_sum_dodgsonMinorCount_eq`, `sum_dodgsonOperationCost`,
   `six_mul_sum_dodgsonMinorCount_square`.
5. **Failure of Fekete's Theorem for Total Nonnegativity**: `nonTNContiguousMatrix`,
   `isContiguouslyNonnegative_nonTNContiguousMatrix`,
   `not_isTotallyNonnegative_nonTNContiguousMatrix`,
   `exists_isContiguouslyNonnegative_and_not_isTotallyNonnegative`.
-/

public section

namespace Papers.arxiv_2103_08742

open Matrix Finset

/-! ### 1. Desnanot–Jacobi–Sylvester division identity and contiguous minor recurrence -/

section DesnanotJacobiDivision

variable {m n : ℕ}

/-- **Desnanot–Jacobi–Sylvester Identity (Section 2, division form)**.
For any $(n + 2) \times (n + 2)$ matrix `M` over a field `K` with
`(Matrix.interiorCore M).det ≠ 0`,
$\det(M) = (\det(M_1^1)\det(M_n^n) - \det(M_1^n)\det(M_n^1)) / \det(M_{1,n}^{1,n})$. -/
theorem det_eq_sub_div_det_interiorCore {K : Type*} [Field K]
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (hcore : (Matrix.interiorCore M).det ≠ 0) :
    M.det =
      ((M.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det *
          (M.submatrix (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove).det -
        (M.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det *
          (M.submatrix (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove).det) /
        (Matrix.interiorCore M).det := by
  rw [eq_div_iff hcore, mul_comm, Matrix.det_interiorCore_mul_det M]

/-- **Contiguous Desnanot–Jacobi Identity (cleared form)**.
For any $m \times n$ matrix `A` over a commutative ring `R`, the $(k + 2) \times (k + 2)$
contiguous minor at `(i₀, j₀)` and its $k \times k$ interior contiguous minor at `(i₀ + 1, j₀ + 1)`
satisfy the four-corner relation with the four $(k + 1) \times (k + 1)$ contiguous minors. -/
theorem contiguousMinor_mul_contiguousMinor_add_two {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (k i₀ j₀ : ℕ)
    (hi : i₀ + (k + 2) ≤ m) (hj : j₀ + (k + 2) ≤ n) :
    contiguousMinor A k (i₀ + 1) (j₀ + 1) (by omega) (by omega) *
        contiguousMinor A (k + 2) i₀ j₀ hi hj =
      contiguousMinor A (k + 1) i₀ j₀ (by omega) (by omega) *
          contiguousMinor A (k + 1) (i₀ + 1) (j₀ + 1) (by omega) (by omega) -
        contiguousMinor A (k + 1) i₀ (j₀ + 1) (by omega) (by omega) *
          contiguousMinor A (k + 1) (i₀ + 1) j₀ (by omega) (by omega) := by
  set M := contiguousSubmatrix A (k + 2) i₀ j₀ hi hj
  have h := Matrix.det_interiorCore_mul_det M
  have hcore : Matrix.interiorCore M =
      contiguousSubmatrix A k (i₀ + 1) (j₀ + 1) (by omega) (by omega) := by
    ext a b; simp only [M, Matrix.interiorCore_apply, contiguousSubmatrix_apply, Fin.val_succ,
      Fin.val_castSucc]
    exact congrArg₂ A (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have h11 : M.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
      contiguousSubmatrix A (k + 1) i₀ j₀ (by omega) (by omega) := by
    ext a b; simp [M, contiguousSubmatrix_apply, Fin.succAbove_last]
  have h00 : M.submatrix (0 : Fin (k + 2)).succAbove (0 : Fin (k + 2)).succAbove =
      contiguousSubmatrix A (k + 1) (i₀ + 1) (j₀ + 1) (by omega) (by omega) := by
    ext a b; simp only [M, submatrix_apply, contiguousSubmatrix_apply, Fin.zero_succAbove,
      Fin.val_succ]
    exact congrArg₂ A (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have h10 : M.submatrix (Fin.last (k + 1)).succAbove (0 : Fin (k + 2)).succAbove =
      contiguousSubmatrix A (k + 1) i₀ (j₀ + 1) (by omega) (by omega) := by
    ext a b; simp only [M, submatrix_apply, contiguousSubmatrix_apply, Fin.succAbove_last,
      Fin.zero_succAbove, Fin.val_castSucc, Fin.val_succ]
    exact congrArg₂ A (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  have h01 : M.submatrix (0 : Fin (k + 2)).succAbove (Fin.last (k + 1)).succAbove =
      contiguousSubmatrix A (k + 1) (i₀ + 1) j₀ (by omega) (by omega) := by
    ext a b; simp only [M, submatrix_apply, contiguousSubmatrix_apply, Fin.zero_succAbove,
      Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
    exact congrArg₂ A (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
  rw [hcore, h11, h00, h10, h01] at h; exact h

/-- **Contiguous Desnanot–Jacobi Identity (division form)**.
Over a field `K`, whenever the interior $k \times k$ contiguous minor at `(i₀ + 1, j₀ + 1)` is
nonzero, the $(k + 2) \times (k + 2)$ contiguous minor at `(i₀, j₀)` is given by the Dodgson
quotient of the four $(k + 1) \times (k + 1)$ contiguous minors. -/
theorem contiguousMinor_add_two_eq_div {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (k i₀ j₀ : ℕ)
    (hi : i₀ + (k + 2) ≤ m) (hj : j₀ + (k + 2) ≤ n)
    (hcore : contiguousMinor A k (i₀ + 1) (j₀ + 1) (by omega) (by omega) ≠ 0) :
    contiguousMinor A (k + 2) i₀ j₀ hi hj =
      (contiguousMinor A (k + 1) i₀ j₀ (by omega) (by omega) *
          contiguousMinor A (k + 1) (i₀ + 1) (j₀ + 1) (by omega) (by omega) -
        contiguousMinor A (k + 1) i₀ (j₀ + 1) (by omega) (by omega) *
          contiguousMinor A (k + 1) (i₀ + 1) j₀ (by omega) (by omega)) /
        contiguousMinor A k (i₀ + 1) (j₀ + 1) (by omega) (by omega) := by
  rw [eq_div_iff hcore, mul_comm, contiguousMinor_mul_contiguousMinor_add_two]

end DesnanotJacobiDivision

/-! ### 2. Fekete's 3-term identity, Fekete's Theorem, and the Initial-Minor Criterion -/

section FeketeAndInitialMinor

variable {m n : ℕ}

private def feketeBorderedMatrix {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (k + 1)) (Fin (k + 2)) R) (b : Fin (k + 2)) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  Matrix.of fun i j ↦ Fin.cases (if j = b then 1 else 0) (fun i' ↦ B i' j) i

@[simp]
private lemma feketeBorderedMatrix_zero {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (k + 1)) (Fin (k + 2)) R) (b j : Fin (k + 2)) :
    feketeBorderedMatrix B b 0 j = if j = b then 1 else 0 := rfl

private lemma feketeBorderedMatrix_succ_castSucc {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (k + 1)) (Fin (k + 2)) R) (b : Fin (k + 2)) (i : Fin k) (j : Fin (k + 2)) :
    feketeBorderedMatrix B b i.succ.castSucc j = B i.castSucc j :=
  congrFun (congrArg (feketeBorderedMatrix B b) (Fin.ext rfl : i.succ.castSucc = i.castSucc.succ)) j

private lemma det_of_row_zero_eq_ite {p : ℕ} {R : Type*} [CommRing R]
    (N : Matrix (Fin (p + 1)) (Fin (p + 1)) R) (c₀ : Fin (p + 1))
    (hrow : ∀ j : Fin (p + 1), N 0 j = if j = c₀ then 1 else 0) :
    N.det = (-1 : R) ^ (c₀ : ℕ) * (N.submatrix Fin.succ c₀.succAbove).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single c₀]
  · simp [hrow c₀]
  · intro j _ hj; simp [hrow j, hj]
  · intro hc; exact (hc (Finset.mem_univ c₀)).elim

/-- **Fekete's 3-Term Determinantal Identity**.
For any $(k + 1) \times (k + 2)$ matrix `B` over a commutative ring `R` and any interior column
index `idx : Fin k` (corresponding to column `idx.castSucc.succ : Fin (k + 2)`), the determinant of
`B` without column `idx.castSucc.succ` times the interior $k \times k$ minor equals a positive sum
of products of $(k + 1) \times (k + 1)$ contiguous-column minors with $k \times k$ minors of the
first $k$ rows. -/
theorem fekete_three_term_identity {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (k + 1)) (Fin (k + 2)) R) (idx : Fin k) :
    (B.submatrix Fin.castSucc (Fin.succ ∘ Fin.castSucc)).det *
        (B.submatrix id idx.castSucc.succ.succAbove).det =
      (B.submatrix Fin.castSucc (Fin.castSucc ∘ idx.succ.succAbove)).det *
          (B.submatrix id (0 : Fin (k + 2)).succAbove).det +
        (B.submatrix Fin.castSucc (Fin.succ ∘ idx.castSucc.succAbove)).det *
          (B.submatrix id (Fin.last (k + 1)).succAbove).det := by
  set b : Fin (k + 2) := idx.castSucc.succ
  set M := feketeBorderedMatrix B b
  have hdj := Matrix.det_interiorCore_mul_det M
  have hcore : Matrix.interiorCore M = B.submatrix Fin.castSucc (Fin.succ ∘ Fin.castSucc) := by
    ext i j; rfl
  have h00 : M.submatrix (0 : Fin (k + 2)).succAbove (0 : Fin (k + 2)).succAbove =
      B.submatrix id (0 : Fin (k + 2)).succAbove := by ext i j; rfl
  have h01 : M.submatrix (0 : Fin (k + 2)).succAbove (Fin.last (k + 1)).succAbove =
      B.submatrix id (Fin.last (k + 1)).succAbove := by ext i j; rfl
  have hM : M.det = (-1 : R) ^ (idx.1 + 1) * (B.submatrix id b.succAbove).det := by
    rw [det_of_row_zero_eq_ite M b (fun _ ↦ rfl)]; congr 1
  have h11 : (M.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove).det =
      (-1 : R) ^ (idx.1 + 1) *
        (B.submatrix Fin.castSucc (Fin.castSucc ∘ idx.succ.succAbove)).det := by
    rw [det_of_row_zero_eq_ite _ idx.succ]
    · congr 2; ext i j
      simp only [submatrix_apply, Fin.succAbove_last, Function.comp_apply, M,
        feketeBorderedMatrix_succ_castSucc]
    · intro j
      simp only [submatrix_apply, Fin.succAbove_last, Fin.castSucc_zero, M,
        feketeBorderedMatrix_zero, b]
      rw [show idx.castSucc.succ = idx.succ.castSucc from Fin.ext rfl]
      simp only [Fin.castSucc_inj]
  have h10 : (M.submatrix (Fin.last (k + 1)).succAbove (0 : Fin (k + 2)).succAbove).det =
      (-1 : R) ^ idx.1 *
        (B.submatrix Fin.castSucc (Fin.succ ∘ idx.castSucc.succAbove)).det := by
    rw [det_of_row_zero_eq_ite _ idx.castSucc]
    · congr 2; ext i j
      simp only [submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove, Function.comp_apply, M,
        feketeBorderedMatrix_succ_castSucc]
    · intro j
      simp only [submatrix_apply, Fin.succAbove_last, Fin.castSucc_zero, Fin.zero_succAbove, M,
        feketeBorderedMatrix_zero, b, Fin.succ_inj]
  rw [hcore, hM, h11, h00, h10, h01, pow_succ] at hdj
  have hs : (-1 : R) ^ idx.1 * (-1 : R) ^ idx.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  generalize (-1 : R) ^ idx.1 = s at hdj hs
  linear_combination -s * hdj -
    ((B.submatrix Fin.castSucc (Fin.succ ∘ Fin.castSucc)).det *
      (B.submatrix id b.succAbove).det -
     (B.submatrix Fin.castSucc (Fin.castSucc ∘ idx.succ.succAbove)).det *
      (B.submatrix id (0 : Fin (k + 2)).succAbove).det -
     (B.submatrix Fin.castSucc (Fin.succ ∘ idx.castSucc.succAbove)).det *
      (B.submatrix id (Fin.last (k + 1)).succAbove).det) * hs

private lemma strictMono_add_le {k : ℕ} (c : Fin (k + 1) ↪o Fin n)
    {a b : Fin (k + 1)} (hab : a ≤ b) : (c a).1 + (b.1 - a.1) ≤ (c b).1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  have hle : ∀ t : ℕ, (h : a.1 + t < k + 1) → (c a).1 + t ≤ (c ⟨a.1 + t, h⟩).1 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro h; have ht := ih (by omega)
      have hclt : (c ⟨a.1 + t, by omega⟩).1 < (c ⟨a.1 + (t + 1), h⟩).1 :=
        c.strictMono (by change a.1 + t < a.1 + (t + 1); omega)
      omega
  have hb : (⟨a.1 + d, by omega⟩ : Fin (k + 1)) = b := Fin.ext hd.symm
  have hres := hle d (by omega); rw [hb] at hres; omega

private lemma eq_contiguousEmb_of_spread_le {k : ℕ} (c : Fin (k + 1) ↪o Fin n)
    (hspread : (c (Fin.last k)).1 - (c 0).1 ≤ k) :
    ∃ hc : (c 0).1 + (k + 1) ≤ n, c = contiguousEmb (k + 1) (c 0).1 hc := by
  have h0last : (c 0).1 + k ≤ (c (Fin.last k)).1 := by
    simpa using strictMono_add_le c (Fin.zero_le (Fin.last k))
  have _hlast_lt := (c (Fin.last k)).2
  refine ⟨by omega, ?_⟩; ext t
  have h1 : (c 0).1 + t.1 ≤ (c t).1 := by simpa using strictMono_add_le c (Fin.zero_le t)
  have h2 : (c t).1 + (k - t.1) ≤ (c (Fin.last k)).1 := by
    simpa using strictMono_add_le c (Fin.le_last t)
  have _ht := t.2; dsimp; omega

private lemma exists_gap_of_gt_spread {k : ℕ} (c : Fin (k + 1) ↪o Fin n)
    (hspread : k < (c (Fin.last k)).1 - (c 0).1) :
    ∃ idx : Fin k, (c idx.castSucc).1 + 1 < (c idx.succ).1 := by
  by_contra! hnogap
  have hle : ∀ t : ℕ, (h : t < k + 1) → (c ⟨t, h⟩).1 ≤ (c 0).1 + t := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro h; have ht := ih (by omega); have hstep := hnogap ⟨t, by omega⟩
      change (c ⟨t + 1, h⟩).1 ≤ (c ⟨t, by omega⟩).1 + 1 at hstep; omega
  have hlast := hle k (by omega)
  change (c (Fin.last k)).1 ≤ (c 0).1 + k at hlast; omega

private def insertColFun {k : ℕ} (c : Fin (k + 1) ↪o Fin n) (idx : Fin k)
    (hgap : (c idx.castSucc).1 + 1 < (c idx.succ).1) (j : Fin (k + 2)) : Fin n :=
  if hj : j.1 ≤ idx.1 then c ⟨j.1, by have := idx.2; omega⟩
  else if j.1 = idx.1 + 1 then ⟨(c idx.castSucc).1 + 1, by have := (c idx.succ).2; omega⟩
  else c ⟨j.1 - 1, by have := j.2; omega⟩

private lemma strictMono_insertColFun {k : ℕ} (c : Fin (k + 1) ↪o Fin n) (idx : Fin k)
    (hgap : (c idx.castSucc).1 + 1 < (c idx.succ).1) : StrictMono (insertColFun c idx hgap) := by
  intro a b hab; have hab' : a.1 < b.1 := hab; dsimp [insertColFun]
  split_ifs with ha hb1 hb2 ha2 hb3 hb4
  · exact c.strictMono (show (⟨a.1, _⟩ : Fin (k + 1)) < ⟨b.1, _⟩ from hab')
  · have hle : (c ⟨a.1, by have := idx.2; omega⟩).1 ≤ (c idx.castSucc).1 :=
      c.monotone (show (⟨a.1, _⟩ : Fin (k + 1)) ≤ idx.castSucc from ha)
    change (c ⟨a.1, _⟩).1 < (c idx.castSucc).1 + 1; omega
  · exact c.strictMono (show (⟨a.1, _⟩ : Fin (k + 1)) < ⟨b.1 - 1, _⟩ by
      change a.1 < b.1 - 1; omega)
  · omega
  · omega
  · have hle : (c idx.succ).1 ≤ (c ⟨b.1 - 1, by have := b.2; omega⟩).1 :=
      c.monotone (show idx.succ ≤ (⟨b.1 - 1, _⟩ : Fin (k + 1)) by change idx.1 + 1 ≤ b.1 - 1; omega)
    change (c idx.castSucc).1 + 1 < (c ⟨b.1 - 1, _⟩).1; omega
  · omega
  · omega
  · exact c.strictMono (show (⟨a.1 - 1, _⟩ : Fin (k + 1)) < ⟨b.1 - 1, _⟩ by
      change a.1 - 1 < b.1 - 1; omega)

private def insertColEmb {k : ℕ} (c : Fin (k + 1) ↪o Fin n) (idx : Fin k)
    (hgap : (c idx.castSucc).1 + 1 < (c idx.succ).1) : Fin (k + 2) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (insertColFun c idx hgap) (strictMono_insertColFun c idx hgap)

private lemma insertColEmb_succAbove {k : ℕ} (c : Fin (k + 1) ↪o Fin n) (idx : Fin k)
    (hgap : (c idx.castSucc).1 + 1 < (c idx.succ).1) (t : Fin (k + 1)) :
    insertColEmb c idx hgap (idx.castSucc.succ.succAbove t) = c t := by
  change insertColFun c idx hgap (idx.castSucc.succ.succAbove t) = c t; dsimp [insertColFun]
  by_cases ht : t.1 ≤ idx.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change t.1 < idx.1 + 1; omega)]; simp [ht]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change idx.1 + 1 ≤ t.1; omega)]
    have h1 : ¬ (t.1 < idx.1) := by omega
    have h2 : ¬ (t.1 = idx.1) := by omega
    simp [h1, h2]

private lemma insertColEmb_zero {k : ℕ} (c : Fin (k + 1) ↪o Fin n) (idx : Fin k)
    (hgap : (c idx.castSucc).1 + 1 < (c idx.succ).1) : insertColEmb c idx hgap 0 = c 0 := by
  change insertColFun c idx hgap 0 = c 0; simp [insertColFun]

private lemma insertColEmb_last {k : ℕ} (c : Fin (k + 1) ↪o Fin n) (idx : Fin k)
    (hgap : (c idx.castSucc).1 + 1 < (c idx.succ).1) :
    insertColEmb c idx hgap (Fin.last (k + 1)) = c (Fin.last k) := by
  change insertColFun c idx hgap (Fin.last (k + 1)) = c (Fin.last k)
  have h1 : ¬ (k + 1 ≤ idx.1) := by have := idx.2; omega
  have h2 : ¬ (k = idx.1) := by have := idx.2; omega
  simp [insertColFun, h1, h2]; rfl

private def ofStrictMonoFin {p q : ℕ} (f : Fin p → Fin q) (hf : StrictMono f) : Fin p ↪o Fin q :=
  OrderEmbedding.ofStrictMono f hf

private lemma minor_pos_of_contiguous_cols_pos {k : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin m) (Fin n) K)
    (hk : ∀ (r' : Fin k ↪o Fin m) (c' : Fin k ↪o Fin n), 0 < minor A r' c')
    (r : Fin (k + 1) ↪o Fin m)
    (hcol : ∀ (j₀ : ℕ) (hj : j₀ + (k + 1) ≤ n), 0 < minor A r (contiguousEmb (k + 1) j₀ hj))
    (c : Fin (k + 1) ↪o Fin n) : 0 < minor A r c := by
  suffices h : ∀ s : ℕ, ∀ c : Fin (k + 1) ↪o Fin n,
      (c (Fin.last k)).1 - (c 0).1 ≤ s → 0 < minor A r c from
    h ((c (Fin.last k)).1 - (c 0).1) c le_rfl
  intro s; induction s with
  | zero =>
    intro c hs; obtain ⟨hc, hceq⟩ := eq_contiguousEmb_of_spread_le c (by omega)
    rw [hceq]; exact hcol (c 0).1 hc
  | succ s ih =>
    intro c hs
    by_cases hle : (c (Fin.last k)).1 - (c 0).1 ≤ s
    · exact ih c hle
    by_cases hcontig : (c (Fin.last k)).1 - (c 0).1 ≤ k
    · obtain ⟨hc, hceq⟩ := eq_contiguousEmb_of_spread_le c hcontig
      rw [hceq]; exact hcol (c 0).1 hc
    · obtain ⟨idx, hgap⟩ := exists_gap_of_gt_spread c (by omega)
      set cExt := insertColEmb c idx hgap
      set B : Matrix (Fin (k + 1)) (Fin (k + 2)) K := A.submatrix r cExt
      have hfek := fekete_three_term_identity B idx
      have hB_mid : (B.submatrix id idx.castSucc.succ.succAbove).det = minor A r c := by
        rw [minor_def]; congr 1; ext i j; simp [B, cExt, insertColEmb_succAbove]
      set cRight : Fin (k + 1) ↪o Fin n :=
        (ofStrictMonoFin (0 : Fin (k + 2)).succAbove (Fin.strictMono_succAbove 0)).trans cExt
      set cLeft : Fin (k + 1) ↪o Fin n :=
        (ofStrictMonoFin (Fin.last (k + 1)).succAbove
          (Fin.strictMono_succAbove (Fin.last (k + 1)))).trans cExt
      have hB_right : (B.submatrix id (0 : Fin (k + 2)).succAbove).det = minor A r cRight := rfl
      have hB_left :
          (B.submatrix id (Fin.last (k + 1)).succAbove).det = minor A r cLeft := rfl
      have hRight_pos : 0 < minor A r cRight := by
        apply ih cRight
        have h0 : (c 0).1 < (cRight 0).1 := by
          rw [← insertColEmb_zero c idx hgap]; exact cExt.strictMono (Fin.succ_pos 0)
        have hlast : (cRight (Fin.last k)).1 = (c (Fin.last k)).1 := by
          change (cExt (Fin.last (k + 1))).1 = (c (Fin.last k)).1; rw [insertColEmb_last]
        omega
      have hLeft_pos : 0 < minor A r cLeft := by
        apply ih cLeft
        have h0 : (cLeft 0).1 = (c 0).1 := by
          change (cExt 0).1 = (c 0).1; rw [insertColEmb_zero]
        have hlast : (cLeft (Fin.last k)).1 < (c (Fin.last k)).1 := by
          change (cExt ((Fin.last (k + 1)).succAbove (Fin.last k))).1 < (c (Fin.last k)).1
          rw [Fin.succAbove_last, ← insertColEmb_last c idx hgap]
          exact cExt.strictMono (Fin.castSucc_lt_last (Fin.last k))
        omega
      have hcast_mono {p : ℕ} : StrictMono (@Fin.castSucc p) := fun _ _ h ↦ h
      set rSub : Fin k ↪o Fin m := (ofStrictMonoFin Fin.castSucc hcast_mono).trans r
      have hk_core : 0 < (B.submatrix Fin.castSucc (Fin.succ ∘ Fin.castSucc)).det :=
        hk rSub ((ofStrictMonoFin (Fin.succ ∘ Fin.castSucc)
          (Fin.strictMono_succ.comp hcast_mono)).trans cExt)
      have hk_1 : 0 < (B.submatrix Fin.castSucc (Fin.castSucc ∘ idx.succ.succAbove)).det :=
        hk rSub ((ofStrictMonoFin (Fin.castSucc ∘ idx.succ.succAbove)
          (hcast_mono.comp (Fin.strictMono_succAbove idx.succ))).trans cExt)
      have hk_2 : 0 < (B.submatrix Fin.castSucc (Fin.succ ∘ idx.castSucc.succAbove)).det :=
        hk rSub ((ofStrictMonoFin (Fin.succ ∘ idx.castSucc.succAbove)
          (Fin.strictMono_succ.comp (Fin.strictMono_succAbove idx.castSucc))).trans cExt)
      rw [hB_mid, hB_right, hB_left] at hfek
      have hsum_pos := add_pos (mul_pos hk_1 hRight_pos) (mul_pos hk_2 hLeft_pos)
      rw [← hfek] at hsum_pos
      exact pos_of_mul_pos_right hsum_pos (le_of_lt hk_core)

/-- **Fekete's Theorem (Section 1 & Section 2)**:
An $m \times n$ matrix `A` over a linearly ordered field `K` is totally positive if and only if all
of its contiguous minors are strictly positive. -/
theorem isTotallyPositive_iff_isContiguouslyPositive {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔ IsContiguouslyPositive A := by
  refine ⟨IsTotallyPositive.isContiguouslyPositive, fun hcontig ↦ ?_⟩
  rw [isTotallyPositive_iff_forall]
  intro k; induction k with
  | zero => intro r c; simp
  | succ k ih =>
    have hrow_contig : ∀ (i₀ : ℕ) (hi : i₀ + (k + 1) ≤ m) (c : Fin (k + 1) ↪o Fin n),
        0 < minor A (contiguousEmb (k + 1) i₀ hi) c :=
      fun i₀ hi c ↦ minor_pos_of_contiguous_cols_pos A ih (contiguousEmb (k + 1) i₀ hi)
        (fun j₀ hj ↦ hcontig (Nat.succ_pos k) hi hj) c
    intro r c; rw [← minor_transpose]
    exact minor_pos_of_contiguous_cols_pos Aᵀ
      (fun r' c' ↦ by rw [minor_transpose]; exact ih c' r') c
      (fun i₀ hi ↦ by rw [minor_transpose]; exact hrow_contig i₀ hi c) r

/-- **Initial-Minor Criterion for Contiguous Positivity**:
An $m \times n$ matrix `A` over a linearly ordered field `K` is contiguously positive if and only
if all of its initial contiguous minors ($i_0 = 0 \lor j_0 = 0$) are strictly positive. -/
theorem isContiguouslyPositive_iff_isInitiallyPositive {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin m) (Fin n) K) :
    IsContiguouslyPositive A ↔ IsInitiallyPositive A := by
  refine ⟨IsContiguouslyPositive.isInitiallyPositive, fun hinit ↦ ?_⟩
  suffices hall : ∀ s : ℕ, ∀ k i₀ j₀ : ℕ, i₀ + j₀ ≤ s →
      ∀ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n), 0 < contiguousMinor A k i₀ j₀ hi hj from
    fun k i₀ j₀ _ hi hj ↦ hall (i₀ + j₀) k i₀ j₀ le_rfl hi hj
  intro s; induction s with
  | zero =>
    intro k i₀ j₀ hs hi hj; rcases k with _ | k
    · simp [contiguousMinor_def]
    · exact hinit (Nat.succ_pos k) (Or.inl (by omega)) hi hj
  | succ s ih_s =>
    intro k; induction k with
    | zero => intro i₀ j₀ _ hi hj; simp [contiguousMinor_def]
    | succ k ih_k =>
      intro i₀ j₀ hs hi hj
      by_cases hlt : i₀ + j₀ ≤ s
      · exact ih_s (k + 1) i₀ j₀ hlt hi hj
      rcases i₀ with _ | i'
      · exact hinit (Nat.succ_pos k) (Or.inl rfl) hi hj
      rcases j₀ with _ | j'
      · exact hinit (Nat.succ_pos k) (Or.inr rfl) hi hj
      have hdj := contiguousMinor_mul_contiguousMinor_add_two A k i' j' (by omega) (by omega)
      have hcore_pos := ih_k (i' + 1) (j' + 1) hs (by omega) (by omega)
      have hbig_pos := ih_s (k + 2) i' j' (by omega) (by omega) (by omega)
      have htl_pos := ih_s (k + 1) i' j' (by omega) (by omega) (by omega)
      have htr_pos := ih_s (k + 1) i' (j' + 1) (by omega) (by omega) (by omega)
      have hbl_pos := ih_s (k + 1) (i' + 1) j' (by omega) (by omega) (by omega)
      have hsum :
          contiguousMinor A (k + 1) i' j' (by omega) (by omega) *
              contiguousMinor A (k + 1) (i' + 1) (j' + 1) hi hj =
            contiguousMinor A k (i' + 1) (j' + 1) (by omega) (by omega) *
                contiguousMinor A (k + 2) i' j' (by omega) (by omega) +
              contiguousMinor A (k + 1) i' (j' + 1) (by omega) (by omega) *
                contiguousMinor A (k + 1) (i' + 1) j' (by omega) (by omega) := by linarith
      have hprod_pos :
          0 < contiguousMinor A (k + 1) i' j' (by omega) (by omega) *
              contiguousMinor A (k + 1) (i' + 1) (j' + 1) hi hj := by
        rw [hsum]; exact add_pos (mul_pos hcore_pos hbig_pos) (mul_pos htr_pos hbl_pos)
      exact pos_of_mul_pos_right hprod_pos (le_of_lt htl_pos)

/-- **Initial-Minor Criterion for Total Positivity (Section 1)**:
An $m \times n$ matrix `A` over a linearly ordered field `K` is totally positive if and only if all
of its $mn$ initial minors are strictly positive. -/
theorem isTotallyPositive_iff_isInitiallyPositive {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔ IsInitiallyPositive A :=
  (isTotallyPositive_iff_isContiguouslyPositive A).trans
    (isContiguouslyPositive_iff_isInitiallyPositive A)

end FeketeAndInitialMinor

/-! ### 3. Dodgson condensation algorithm and total positivity decision correctness -/

section DodgsonAlgorithm

variable {m n : ℕ}

/-- The $(m + 1 - k) \times (n + 1 - k)$ matrix of $k \times k$ contiguous minors of an
$m \times n$ matrix `A`. For $k = 0$ this is the $(m + 1) \times (n + 1)$ all-ones matrix, and for
$k = 1$ its entries coincide with those of `A`. -/
def contiguousMinorMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : Matrix (Fin (m + 1 - k)) (Fin (n + 1 - k)) R :=
  Matrix.of fun i j ↦ contiguousMinor A k i.1 j.1 (by omega) (by omega)

@[simp]
theorem contiguousMinorMatrix_apply {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R) (k : ℕ)
    (i : Fin (m + 1 - k)) (j : Fin (n + 1 - k)) :
    contiguousMinorMatrix A k i j = contiguousMinor A k i.1 j.1 (by omega) (by omega) := by rfl

theorem contiguousMinorMatrix_zero {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : contiguousMinorMatrix A 0 i j = 1 := by
  simp [contiguousMinorMatrix, contiguousMinor_def]

theorem contiguousMinorMatrix_one {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin (m + 1 - 1)) (j : Fin (n + 1 - 1)) :
    contiguousMinorMatrix A 1 i j = A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  simp [contiguousMinorMatrix]

/-- One step of rectangular Dodgson condensation (Steps 3–4 of Section 2), forming the $p \times q$
matrix with entries `(b_{i,j} b_{i+1,j+1} - b_{i,j+1} b_{i+1,j}) / a_{i+1,j+1}`. -/
def dodgsonCondenseStep {p q : ℕ} {K : Type*} [Field K]
    (prev : Matrix (Fin (p + 2)) (Fin (q + 2)) K)
    (curr : Matrix (Fin (p + 1)) (Fin (q + 1)) K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j ↦
    (curr i.castSucc j.castSucc * curr i.succ j.succ -
      curr i.castSucc j.succ * curr i.succ j.castSucc) /
    prev i.castSucc.succ j.castSucc.succ

@[simp]
theorem dodgsonCondenseStep_apply {p q : ℕ} {K : Type*} [Field K]
    (prev : Matrix (Fin (p + 2)) (Fin (q + 2)) K)
    (curr : Matrix (Fin (p + 1)) (Fin (q + 1)) K) (i : Fin p) (j : Fin q) :
    dodgsonCondenseStep prev curr i j =
      (curr i.castSucc j.castSucc * curr i.succ j.succ -
        curr i.castSucc j.succ * curr i.succ j.castSucc) /
      prev i.castSucc.succ j.castSucc.succ := by rfl

/-- The iterative Dodgson condensation matrix sequence of an $m \times n$ matrix `A` (Steps 1–4 of
Section 2): Stage `0` is all-ones, Stage `1` is `A`, and Stage `k + 2` applies the Dodgson quotient
recurrence to Stages `k + 1` and `k`. -/
def dodgsonIter {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K) :
    (k : ℕ) → Matrix (Fin (m + 1 - k)) (Fin (n + 1 - k)) K
  | 0 => Matrix.of fun _ _ ↦ 1
  | 1 => Matrix.of fun i j ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  | k + 2 =>
    Matrix.of fun i j ↦
      (dodgsonIter A (k + 1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
          dodgsonIter A (k + 1) ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
        dodgsonIter A (k + 1) ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ *
          dodgsonIter A (k + 1) ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) /
        dodgsonIter A k ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩

@[simp]
theorem dodgsonIter_zero {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : dodgsonIter A 0 i j = 1 := by rfl

@[simp]
theorem dodgsonIter_one {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K)
    (i : Fin (m + 1 - 1)) (j : Fin (n + 1 - 1)) :
    dodgsonIter A 1 i j = A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl

theorem dodgsonIter_add_two {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K) (k : ℕ)
    (i : Fin (m + 1 - (k + 2))) (j : Fin (n + 1 - (k + 2))) :
    dodgsonIter A (k + 2) i j =
      (dodgsonIter A (k + 1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
          dodgsonIter A (k + 1) ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
        dodgsonIter A (k + 1) ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ *
          dodgsonIter A (k + 1) ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) /
        dodgsonIter A k ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by rfl

/-- **Dodgson Condensation Correctness**:
If all interior entries of `contiguousMinorMatrix A s` at prior stages `1 ≤ s` with `s + 2 ≤ k` are
nonzero, then `dodgsonIter A k` equals `contiguousMinorMatrix A k`. -/
theorem dodgsonIter_eq_contiguousMinorMatrix {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (k : ℕ)
    (hnz : ∀ s : ℕ, 1 ≤ s → s + 2 ≤ k →
      ∀ (i : Fin (m + 1 - (s + 2))) (j : Fin (n + 1 - (s + 2))),
        contiguousMinorMatrix A s ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ≠ 0) :
    dodgsonIter A k = contiguousMinorMatrix A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · ext i j; simp [contiguousMinor_def]
    · ext i j; simp
    · have ih0 := ih k (by omega) (fun s hs1 hs2 ↦ hnz s hs1 (by omega))
      have ih1 := ih (k + 1) (by omega) (fun s hs1 hs2 ↦ hnz s hs1 (by omega))
      ext i j; rw [dodgsonIter_add_two, ih0, ih1, contiguousMinorMatrix_apply]
      have hcore : contiguousMinor A k (i.1 + 1) (j.1 + 1) (by omega) (by omega) ≠ 0 := by
        rcases k with _ | k
        · simp [contiguousMinor_def]
        · exact hnz (k + 1) (Nat.succ_pos k) le_rfl i j
      simpa [contiguousMinorMatrix_apply] using
        (contiguousMinor_add_two_eq_div A k i.1 j.1 (by omega) (by omega) hcore).symm

private lemma dodgsonIter_eq_contiguousMinorMatrix_of_iter_nz {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (k : ℕ)
    (hnz : ∀ s : ℕ, 1 ≤ s → s + 2 ≤ k →
      ∀ (i : Fin (m + 1 - (s + 2))) (j : Fin (n + 1 - (s + 2))),
        dodgsonIter A s ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ≠ 0) :
    dodgsonIter A k = contiguousMinorMatrix A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply dodgsonIter_eq_contiguousMinorMatrix A k
    intro s hs1 hs2 i j
    rw [← ih s (by omega) (fun t ht1 ht2 ↦ hnz t ht1 (by omega))]
    exact hnz s hs1 hs2 i j

/-- **Step 4 Determinant Computation (Section 2)**:
For a square $(n + 1) \times (n + 1)$ matrix `M`, when all interior contiguous minors at stages
$1 \le s \le n - 1$ are nonzero, the final $1 \times 1$ matrix `dodgsonIter M (n + 1)` at stage
$n + 1$ has entry equal to `M.det`. -/
theorem dodgsonIter_self_eq_det {K : Type*} [Field K]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hnz : ∀ s : ℕ, 1 ≤ s → s + 2 ≤ n + 1 →
      ∀ (i j : Fin (n + 1 + 1 - (s + 2))),
        contiguousMinorMatrix M s ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ≠ 0) :
    dodgsonIter M (n + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = M.det := by
  rw [dodgsonIter_eq_contiguousMinorMatrix M (n + 1) hnz, contiguousMinorMatrix_apply,
    contiguousMinor_def]
  congr 1; ext a b; simp only [contiguousSubmatrix_apply, zero_add]

/-- The **Dodgson condensation total positivity check** (Section 2): all entries encountered across
all stages $k \ge 1$ of the iterative Dodgson condensation algorithm are strictly positive. -/
def dodgsonAllPositive {K : Type*} [Field K] [LinearOrder K]
    (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (i : Fin (m + 1 - k)) (j : Fin (n + 1 - k)), 0 < dodgsonIter A k i j

/-- **Dodgson Condensation Total Positivity Criterion (contiguous form, Section 2)**:
`dodgsonAllPositive A` holds if and only if `A` is contiguously positive. -/
theorem dodgsonAllPositive_iff_isContiguouslyPositive {K : Type*}
    [Field K] [LinearOrder K] (A : Matrix (Fin m) (Fin n) K) :
    dodgsonAllPositive A ↔ IsContiguouslyPositive A := by
  refine ⟨fun hdod k i₀ j₀ hk hi hj ↦ ?_, fun hcontig k hk i j ↦ ?_⟩
  · have heq := dodgsonIter_eq_contiguousMinorMatrix_of_iter_nz A k
      (fun s hs1 _ a b ↦ ne_of_gt (hdod hs1 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩))
    have hpos := hdod hk ⟨i₀, by omega⟩ ⟨j₀, by omega⟩
    rwa [heq, contiguousMinorMatrix_apply] at hpos
  · have heq := dodgsonIter_eq_contiguousMinorMatrix A k
      (fun s hs1 _ a b ↦ ne_of_gt (hcontig hs1 (by omega) (by omega)))
    rw [heq, contiguousMinorMatrix_apply]; exact hcontig hk (by omega) (by omega)

/-- **Dodgson Condensation Total Positivity Theorem (Section 2)**:
An $m \times n$ matrix `A` over a linearly ordered field `K` is totally positive if and only if the
Dodgson condensation algorithm terminates with all encountered entries strictly positive. -/
theorem dodgsonAllPositive_iff_isTotallyPositive {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin m) (Fin n) K) :
    dodgsonAllPositive A ↔ IsTotallyPositive A :=
  (dodgsonAllPositive_iff_isContiguouslyPositive A).trans
    (isTotallyPositive_iff_isContiguouslyPositive A).symm

end DodgsonAlgorithm

/-! ### 4. Cubic-time operation count formula (Section 2) -/

section OperationCount

/-- The number $(m - k)(n - k)$ of $(k + 1) \times (k + 1)$ contiguous minors computed from the
$k \times k$ contiguous minors at stage $k$ of Dodgson condensation on an $m \times n$ matrix. -/
def dodgsonMinorCount (m n k : ℕ) : ℕ := (m - k) * (n - k)

private lemma six_mul_sum_range_sub_int (m n r : ℕ) :
    6 * (∑ k ∈ Finset.range r, (((m : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ)))) =
      (r : ℤ) * (6 * (m : ℤ) * (n : ℤ) - 3 * ((m : ℤ) + (n : ℤ)) * ((r : ℤ) - 1) +
        ((r : ℤ) - 1) * (2 * (r : ℤ) - 1)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- **Section 2 Operation Count Identity (integer polynomial form)**:
For $1 \le m$, $6 \sum_{k=1}^{m-1} (m - k)(n - k) = 3m^2n - m^3 - 3mn + m$. -/
theorem six_mul_sum_dodgsonMinorCount_int (m n : ℕ) (hm : 1 ≤ m) :
    6 * (∑ k ∈ Finset.Ico 1 m, (((m : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ)))) =
      3 * (m : ℤ) ^ 2 * (n : ℤ) - (m : ℤ) ^ 3 - 3 * (m : ℤ) * (n : ℤ) + (m : ℤ) := by
  rw [Finset.sum_Ico_eq_sub _ hm, mul_sub, six_mul_sum_range_sub_int,
    six_mul_sum_range_sub_int]
  push_cast; ring

/-- **Section 2 Operation Count Identity (addition-cleared natural number form)**:
For $1 \le m \le n$, $6 \sum_{k=1}^{m-1} (m - k)(n - k) + m^3 + 3mn = 3m^2n + m$. -/
theorem six_mul_sum_dodgsonMinorCount (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    6 * (∑ k ∈ Finset.Ico 1 m, dodgsonMinorCount m n k) + m ^ 3 + 3 * m * n =
      3 * m ^ 2 * n + m := by
  have hcast :
      ∑ k ∈ Finset.Ico 1 m, ((dodgsonMinorCount m n k : ℕ) : ℤ) =
        ∑ k ∈ Finset.Ico 1 m, (((m : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [dodgsonMinorCount, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  zify; rw [hcast]; linarith [six_mul_sum_dodgsonMinorCount_int m n hm]

/-- **Section 2 Operation Count Identity (natural number subtraction form)**:
For $1 \le m \le n$, $6 \sum_{k=1}^{m-1} (m - k)(n - k) = 3m^2n + m - (m^3 + 3mn)$. -/
theorem six_mul_sum_dodgsonMinorCount_eq (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    6 * (∑ k ∈ Finset.Ico 1 m, dodgsonMinorCount m n k) =
      3 * m ^ 2 * n + m - (m ^ 3 + 3 * m * n) := by
  have h := six_mul_sum_dodgsonMinorCount m n hm hmn; omega

/-- **Section 2 Total Runtime Formula**:
For an $m \times n$ matrix with $1 \le m \le n$ and arithmetic operation cost $c$,
$\sum_{k=1}^{m-1} (m - k)(n - k)c = (3m^2n - m^3 - 3mn + m)c / 6$. -/
theorem sum_dodgsonOperationCost {K : Type*} [Field K] [CharZero K]
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (c : K) :
    (∑ k ∈ Finset.Ico 1 m, (dodgsonMinorCount m n k : K) * c) =
      (3 * (m : K) ^ 2 * (n : K) - (m : K) ^ 3 - 3 * (m : K) * (n : K) + (m : K)) * c / 6 := by
  rw [← Finset.sum_mul, eq_div_iff (by norm_num : (6 : K) ≠ 0)]
  have h := congrArg (Int.cast : ℤ → K) (six_mul_sum_dodgsonMinorCount_int m n hm)
  have hcast :
      (∑ k ∈ Finset.Ico 1 m, (dodgsonMinorCount m n k : K)) =
        ∑ k ∈ Finset.Ico 1 m, (((m : K) - (k : K)) * ((n : K) - (k : K))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [dodgsonMinorCount, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast at h; rw [hcast]; linear_combination c * h

/-- **Section 2 Square Matrix Cubic Operation Count**:
For a square $n \times n$ matrix ($1 \le n$),
$6 \sum_{k=1}^{n-1} (n - k)^2 = 2n^3 + n - 3n^2 \le 2n^3$. -/
theorem six_mul_sum_dodgsonMinorCount_square (n : ℕ) (hn : 1 ≤ n) :
    6 * (∑ k ∈ Finset.Ico 1 n, dodgsonMinorCount n n k) =
      2 * n ^ 3 + n - 3 * n ^ 2 := by
  have h := six_mul_sum_dodgsonMinorCount n n hn le_rfl
  have h3 : 3 * n ^ 2 * n = 2 * n ^ 3 + n ^ 3 := by ring
  have h2 : 3 * n * n = 3 * n ^ 2 := by ring
  rw [h3, h2] at h; omega

end OperationCount

/-! ### 5. Non-TN matrix with all contiguous minors nonnegative (Section 2 counterexample) -/

section NonTNContiguousCounterexample

variable {R : Type*} [CommRing R]

/-- The explicit $2 \times 3$ matrix `[[1, 0, 1], [1, 0, 0]]` from Section 2 showing that
Fekete's Theorem has no general analogue for total nonnegativity: all of its contiguous minors are
nonnegative ($\in \{0, 1\}$), yet its non-contiguous $2 \times 2$ minor on columns $\{0, 2\}$ is
$-1 < 0$. -/
def nonTNContiguousMatrix : Matrix (Fin 2) (Fin 3) R :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 1 | _, _ => 0

/-- The order embedding `Fin 2 ↪o Fin 3` selecting the outer columns `0` and `2`. -/
def outerColEmb : Fin 2 ↪o Fin 3 where
  toFun := ![0, 2]
  inj' := by decide
  map_rel_iff' := by decide

/-- The outer $2 \times 2$ minor of `nonTNContiguousMatrix` on columns `{0, 2}` has determinant
`-1`. -/
theorem minor_nonTNContiguousMatrix_outer :
    minor (nonTNContiguousMatrix (R := R)) (contiguousEmb 2 0 le_rfl) outerColEmb = -1 := by
  rw [minor_def, det_fin_two]; simp [nonTNContiguousMatrix, outerColEmb]

/-- All contiguous minors of `nonTNContiguousMatrix` are nonnegative. -/
theorem isContiguouslyNonnegative_nonTNContiguousMatrix [LinearOrder R] [IsStrictOrderedRing R] :
    IsContiguouslyNonnegative (nonTNContiguousMatrix (R := R)) := by
  intro k i₀ j₀ hk hi hj
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · rw [contiguousMinor_one]
    rcases (by omega : i₀ = 0 ∨ i₀ = 1) with rfl | rfl <;>
      rcases (by omega : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2) with rfl | rfl | rfl <;>
      simp [nonTNContiguousMatrix]
  · obtain rfl : i₀ = 0 := by omega
    rw [contiguousMinor_def, det_fin_two]
    rcases (by omega : j₀ = 0 ∨ j₀ = 1) with rfl | rfl <;>
      simp [nonTNContiguousMatrix]

/-- `nonTNContiguousMatrix` is not totally nonnegative over any nontrivial linearly ordered
commutative ring. -/
theorem not_isTotallyNonnegative_nonTNContiguousMatrix [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ IsTotallyNonnegative (nonTNContiguousMatrix (R := R)) := by
  intro hTN
  have h0 : 0 ≤ minor (nonTNContiguousMatrix (R := R)) (contiguousEmb 2 0 le_rfl) outerColEmb :=
    hTN (by decide) (contiguousEmb 2 0 le_rfl) outerColEmb
  rw [minor_nonTNContiguousMatrix_outer] at h0
  linarith [(@zero_lt_one R _ _ _ _)]

/-- **Section 2 Counterexample to Fekete's Theorem for Total Nonnegativity**:
There exists a $2 \times 3$ matrix all of whose contiguous minors are nonnegative that is not
totally nonnegative. -/
theorem exists_isContiguouslyNonnegative_and_not_isTotallyNonnegative
    [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ A : Matrix (Fin 2) (Fin 3) R, IsContiguouslyNonnegative A ∧ ¬ IsTotallyNonnegative A :=
  ⟨nonTNContiguousMatrix,
   isContiguouslyNonnegative_nonTNContiguousMatrix,
   not_isTotallyNonnegative_nonTNContiguousMatrix⟩

end NonTNContiguousCounterexample

end Papers.arxiv_2103_08742
