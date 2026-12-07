module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2103_15154.SystemModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Operational `TimeM ℕ` Linear-Algebra Primitives

Provides explicit loop-based `TimeM ℕ` vector and matrix primitives over `Fin n → ℂ` and
`Matrix (Fin m) (Fin n) ℂ` together with exact functional correctness (`.ret`) and exact
operation-count (`.time`) lemmas for the complexity formalization of Algorithms 1 and 2.

## Main declarations

* `finSumM`, `finTabulateM`, `matTabulateM`
* `vecAddM`, `vecSubM`, `vecSmulM`, `vecDotM`, `vecStarDotM`, `vecNormSqM`
* `matAddM`, `matSmulM`, `matConjTransposeM`, `matVecM`, `matMulM`, `diagMulM`, `mulDiagM`,
  `outerStarM`, `kronIdM`, `matInvM`

## Source correspondence

Supports the Section VI-B complexity proofs in
`Papers/arxiv_2103_15154/Complexity.lean` (`ActiveRIS-double.tex`, `arXiv:2103.15154v8`).

## Formalization Notes

* Each scalar arithmetic operation (`+`, `-`, `*`, `star`, `‖·‖^2`) is charged at unit cost;
  dense `n × n` matrix inversion (`matInvM`) is modeled as an `O(n^3)` primitive (`2 * n^3`
  operations).
-/

public section

noncomputable section

open Cslib.Algorithms.Lean
open scoped Matrix Kronecker

namespace Papers.arxiv_2103_15154

private def listSumAuxM {α β : Type*} [AddCommMonoid β]
    (f : α → TimeM ℕ β) (addCost : ℕ) : β → List α → TimeM ℕ β
  | acc, [] => pure acc
  | acc, x :: xs => do
    let v ← f x
    let acc' ← do ✓[addCost] pure (acc + v)
    listSumAuxM f addCost acc' xs

private lemma listSumAuxM_ret {α β : Type*} [AddCommMonoid β]
    (f : α → TimeM ℕ β) (addCost : ℕ) (acc : β) (xs : List α) :
    (listSumAuxM f addCost acc xs).ret = acc + (xs.map fun x ↦ (f x).ret).sum := by
  induction xs generalizing acc with
  | nil => simp [listSumAuxM]
  | cons x xs ih =>
    simp only [listSumAuxM, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, List.sum_cons]
    rw [ih, add_assoc]

private lemma listSumAuxM_time {α β : Type*} [AddCommMonoid β]
    (f : α → TimeM ℕ β) (addCost : ℕ) (acc : β) (xs : List α) :
    (listSumAuxM f addCost acc xs).time =
      (xs.map fun x ↦ (f x).time).sum + xs.length * addCost := by
  induction xs generalizing acc with
  | nil => simp [listSumAuxM]
  | cons x xs ih =>
    simp only [listSumAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    ring

/-- Sequential `TimeM ℕ` summation loop over `Fin n`, charging `addCost` per addition step. -/
def finSumM {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → TimeM ℕ α) (addCost : ℕ) : TimeM ℕ α :=
  listSumAuxM f addCost 0 (List.finRange n)

lemma finSumM_ret {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → TimeM ℕ α) (addCost : ℕ) :
    (finSumM f addCost).ret = ∑ i : Fin n, (f i).ret := by
  rw [finSumM, listSumAuxM_ret, zero_add, Fin.sum_univ_def]

lemma finSumM_time {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → TimeM ℕ α) (addCost : ℕ) :
    (finSumM f addCost).time = (∑ i : Fin n, (f i).time) + n * addCost := by
  rw [finSumM, listSumAuxM_time, List.length_finRange, Fin.sum_univ_def]

/-- Sequential `TimeM ℕ` tabulation of a vector `Fin n → α`. -/
def finTabulateM {α : Type*} : (n : ℕ) → (Fin n → TimeM ℕ α) → TimeM ℕ (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let x ← f 0
    let rest ← finTabulateM n (fun i ↦ f i.succ)
    pure (Fin.cons x rest)

lemma finTabulateM_ret {α : Type*} (n : ℕ) (f : Fin n → TimeM ℕ α) :
    (finTabulateM n f).ret = fun i ↦ (f i).ret := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    simp only [finTabulateM, TimeM.ret_bind, TimeM.ret_pure, ih]
    refine Fin.cases rfl (fun j ↦ ?_) i
    simp

lemma finTabulateM_time {α : Type*} (n : ℕ) (f : Fin n → TimeM ℕ α) :
    (finTabulateM n f).time = ∑ i : Fin n, (f i).time := by
  induction n with
  | zero => simp [finTabulateM]
  | succ n ih =>
    simp only [finTabulateM, TimeM.time_bind, TimeM.time_pure, add_zero, ih, Fin.sum_univ_succ]

/-- `TimeM ℕ` tabulation of an `m × n` matrix. -/
def matTabulateM {m n : ℕ} {α : Type*}
    (f : Fin m → Fin n → TimeM ℕ α) : TimeM ℕ (Matrix (Fin m) (Fin n) α) := do
  let rows ← finTabulateM m fun i ↦ finTabulateM n fun j ↦ f i j
  pure (Matrix.of rows)

lemma matTabulateM_ret {m n : ℕ} {α : Type*} (f : Fin m → Fin n → TimeM ℕ α) :
    (matTabulateM f).ret = Matrix.of (fun i j ↦ (f i j).ret) := by
  simp [matTabulateM, finTabulateM_ret]

lemma matTabulateM_time {m n : ℕ} {α : Type*} (f : Fin m → Fin n → TimeM ℕ α) :
    (matTabulateM f).time = ∑ i : Fin m, ∑ j : Fin n, (f i j).time := by
  simp [matTabulateM, finTabulateM_time]

/-- `TimeM ℕ` vector addition (`n` operations). -/
def vecAddM {n : ℕ} (u v : Fin n → ℂ) : TimeM ℕ (Fin n → ℂ) :=
  finTabulateM n fun i ↦ do ✓ pure (u i + v i)

lemma vecAddM_ret {n : ℕ} (u v : Fin n → ℂ) : (vecAddM u v).ret = u + v := by
  funext i; simp [vecAddM, finTabulateM_ret]

lemma vecAddM_time {n : ℕ} (u v : Fin n → ℂ) : (vecAddM u v).time = n := by
  simp [vecAddM, finTabulateM_time]

/-- `TimeM ℕ` vector subtraction (`n` operations). -/
def vecSubM {n : ℕ} (u v : Fin n → ℂ) : TimeM ℕ (Fin n → ℂ) :=
  finTabulateM n fun i ↦ do ✓ pure (u i - v i)

lemma vecSubM_ret {n : ℕ} (u v : Fin n → ℂ) : (vecSubM u v).ret = u - v := by
  funext i; simp [vecSubM, finTabulateM_ret]

lemma vecSubM_time {n : ℕ} (u v : Fin n → ℂ) : (vecSubM u v).time = n := by
  simp [vecSubM, finTabulateM_time]

/-- `TimeM ℕ` scalar-vector multiplication (`n` operations). -/
def vecSmulM {n : ℕ} (c : ℂ) (v : Fin n → ℂ) : TimeM ℕ (Fin n → ℂ) :=
  finTabulateM n fun i ↦ do ✓ pure (c * v i)

lemma vecSmulM_ret {n : ℕ} (c : ℂ) (v : Fin n → ℂ) : (vecSmulM c v).ret = c • v := by
  funext i; simp [vecSmulM, finTabulateM_ret]

lemma vecSmulM_time {n : ℕ} (c : ℂ) (v : Fin n → ℂ) : (vecSmulM c v).time = n := by
  simp [vecSmulM, finTabulateM_time]

/-- `TimeM ℕ` dot product `u ⬝ᵥ v` (`2 * n` operations). -/
def vecDotM {n : ℕ} (u v : Fin n → ℂ) : TimeM ℕ ℂ :=
  finSumM (fun i ↦ do ✓ pure (u i * v i)) 1

lemma vecDotM_ret {n : ℕ} (u v : Fin n → ℂ) : (vecDotM u v).ret = u ⬝ᵥ v := by
  simp [vecDotM, finSumM_ret, dotProduct]

lemma vecDotM_time {n : ℕ} (u v : Fin n → ℂ) : (vecDotM u v).time = 2 * n := by
  simp [vecDotM, finSumM_time]; ring

/-- `TimeM ℕ` Hermitian inner product `star u ⬝ᵥ v` (`3 * n` operations). -/
def vecStarDotM {n : ℕ} (u v : Fin n → ℂ) : TimeM ℕ ℂ :=
  finSumM (fun i ↦ do ✓[2] pure (star (u i) * v i)) 1

lemma vecStarDotM_ret {n : ℕ} (u v : Fin n → ℂ) : (vecStarDotM u v).ret = star u ⬝ᵥ v := by
  simp [vecStarDotM, finSumM_ret, dotProduct]

lemma vecStarDotM_time {n : ℕ} (u v : Fin n → ℂ) : (vecStarDotM u v).time = 3 * n := by
  simp [vecStarDotM, finSumM_time]; ring

/-- `TimeM ℕ` squared Euclidean norm `vecNormSq v` (`3 * n` operations). -/
def vecNormSqM {n : ℕ} (v : Fin n → ℂ) : TimeM ℕ ℝ :=
  finSumM (fun i ↦ do ✓[2] pure (‖v i‖ ^ 2)) 1

lemma vecNormSqM_ret {n : ℕ} (v : Fin n → ℂ) : (vecNormSqM v).ret = vecNormSq v := by
  simp [vecNormSqM, finSumM_ret, vecNormSq_apply]

lemma vecNormSqM_time {n : ℕ} (v : Fin n → ℂ) : (vecNormSqM v).time = 3 * n := by
  simp [vecNormSqM, finSumM_time]; ring

/-- `TimeM ℕ` matrix addition (`m * n` operations). -/
def matAddM {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : TimeM ℕ (Matrix (Fin m) (Fin n) ℂ) :=
  matTabulateM fun i j ↦ do ✓ pure (A i j + B i j)

lemma matAddM_ret {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : (matAddM A B).ret = A + B := by
  ext i j; simp [matAddM, matTabulateM_ret]

lemma matAddM_time {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (matAddM A B).time = m * n := by
  simp [matAddM, matTabulateM_time]

/-- `TimeM ℕ` scalar-matrix multiplication (`m * n` operations). -/
def matSmulM {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    TimeM ℕ (Matrix (Fin m) (Fin n) ℂ) :=
  matTabulateM fun i j ↦ do ✓ pure (c * A i j)

lemma matSmulM_ret {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (matSmulM c A).ret = c • A := by
  ext i j; simp [matSmulM, matTabulateM_ret]

lemma matSmulM_time {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (matSmulM c A).time = m * n := by
  simp [matSmulM, matTabulateM_time]

/-- `TimeM ℕ` conjugate transpose `Aᴴ` (`m * n` operations). -/
def matConjTransposeM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    TimeM ℕ (Matrix (Fin n) (Fin m) ℂ) :=
  matTabulateM fun i j ↦ do ✓ pure (star (A j i))

lemma matConjTransposeM_ret {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (matConjTransposeM A).ret = Aᴴ := by
  ext i j; simp [matConjTransposeM, matTabulateM_ret]

lemma matConjTransposeM_time {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (matConjTransposeM A).time = m * n := by
  simp [matConjTransposeM, matTabulateM_time]; ring

/-- `TimeM ℕ` matrix-vector multiplication `A *ᵥ v` (`2 * m * n` operations). -/
def matVecM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) : TimeM ℕ (Fin m → ℂ) :=
  finTabulateM m fun i ↦ vecDotM (A i) v

lemma matVecM_ret {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (matVecM A v).ret = A *ᵥ v := by
  funext i; simp [matVecM, finTabulateM_ret, vecDotM_ret, Matrix.mulVec]

lemma matVecM_time {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (matVecM A v).time = 2 * m * n := by
  simp [matVecM, finTabulateM_time, vecDotM_time]; ring

/-- `TimeM ℕ` matrix-matrix multiplication `A * B` (`2 * m * p * n` operations). -/
def matMulM {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    TimeM ℕ (Matrix (Fin m) (Fin p) ℂ) :=
  matTabulateM fun i j ↦ vecDotM (A i) (fun k ↦ B k j)

lemma matMulM_ret {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    (matMulM A B).ret = A * B := by
  ext i j; simp [matMulM, matTabulateM_ret, vecDotM_ret, Matrix.mul_apply, dotProduct]

lemma matMulM_time {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    (matMulM A B).time = 2 * m * p * n := by
  simp [matMulM, matTabulateM_time, vecDotM_time]; ring

/-- `TimeM ℕ` left diagonal scaling `Matrix.diagonal d * A` (`n * n` operations). -/
def diagMulM {n : ℕ} (d : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    TimeM ℕ (Matrix (Fin n) (Fin n) ℂ) :=
  matTabulateM fun i j ↦ do ✓ pure (d i * A i j)

lemma diagMulM_ret {n : ℕ} (d : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (diagMulM d A).ret = Matrix.diagonal d * A := by
  ext i j; simp [diagMulM, matTabulateM_ret]

lemma diagMulM_time {n : ℕ} (d : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (diagMulM d A).time = n * n := by
  simp [diagMulM, matTabulateM_time]

/-- `TimeM ℕ` right diagonal scaling `A * Matrix.diagonal d` (`n * n` operations). -/
def mulDiagM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    TimeM ℕ (Matrix (Fin n) (Fin n) ℂ) :=
  matTabulateM fun i j ↦ do ✓ pure (A i j * d j)

lemma mulDiagM_ret {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    (mulDiagM A d).ret = A * Matrix.diagonal d := by
  ext i j; simp [mulDiagM, matTabulateM_ret]

lemma mulDiagM_time {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    (mulDiagM A d).time = n * n := by
  simp [mulDiagM, matTabulateM_time]

/-- `TimeM ℕ` rank-one outer product `Matrix.vecMulVec u (star u)` (`n^2 + n` operations). -/
def outerStarM {n : ℕ} (u : Fin n → ℂ) : TimeM ℕ (Matrix (Fin n) (Fin n) ℂ) := do
  let ust ← finTabulateM n fun i ↦ do ✓ pure (star (u i))
  matTabulateM fun i j ↦ do ✓ pure (u i * ust j)

lemma outerStarM_ret {n : ℕ} (u : Fin n → ℂ) :
    (outerStarM u).ret = Matrix.vecMulVec u (star u) := by
  ext i j; simp [outerStarM, finTabulateM_ret, matTabulateM_ret, Matrix.vecMulVec_apply]

lemma outerStarM_time {n : ℕ} (u : Fin n → ℂ) : (outerStarM u).time = n + n * n := by
  simp [outerStarM, finTabulateM_time, matTabulateM_time]

/-- `TimeM ℕ` block-diagonal Kronecker expansion `(1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ B`
(`K^2 * M^2` operations). -/
def kronIdM {K M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ) :
    TimeM ℕ (Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ) := do
  let blocks ← matTabulateM fun k₁ k₂ ↦
    matTabulateM fun m₁ m₂ ↦ do ✓ pure (if k₁ = k₂ then B m₁ m₂ else 0)
  pure (Matrix.of fun p q ↦ blocks p.1 q.1 p.2 q.2)

lemma kronIdM_ret {K M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ) :
    (kronIdM (K := K) B).ret = (1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ B := by
  ext p q
  simp only [kronIdM, TimeM.ret_bind, TimeM.ret_pure, matTabulateM_ret, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma kronIdM_time {K M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ) :
    (kronIdM (K := K) B).time = K * K * (M * M) := by
  simp [kronIdM, matTabulateM_time]; ring

/-- `TimeM ℕ` dense `n × n` matrix inversion subroutine (`2 * n^3` operations). -/
def matInvM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    TimeM ℕ (Matrix (Fin n) (Fin n) ℂ) := do
  ✓[2 * n ^ 3] pure A⁻¹

lemma matInvM_ret {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (matInvM A).ret = A⁻¹ := by
  simp [matInvM]

lemma matInvM_time {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (matInvM A).time = 2 * n ^ 3 := by
  simp [matInvM]

end Papers.arxiv_2103_15154
