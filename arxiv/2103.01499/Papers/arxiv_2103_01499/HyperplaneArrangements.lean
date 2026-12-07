module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v1), https://arxiv.org/abs/2103.01499. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2103_01499.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hyperplane Arrangements, Cone Linearization of ReLU, and Chamber Bounds

Diagonal sign-pattern matrices, polyhedral sign cones linearizing coordinatewise ReLU, strict
chamber and weak hyperplane arrangements, the algebraic perturbation (density cover) theorem for
matrices without zero rows, Cover–Winder / Schläfli chamber bounds, and stacked patch arrangement
bounds for convolutional neural networks under standard Lean axioms.

## Main declarations

- **Sign cones**: `signDiag`, `InSignCone`, `inSignCone_iff`, `inSignCone_iff_signDiag_and_compl`,
  `convex_inSignCone`, `isClosed_inSignCone`, `isClosed_preimage_inSignCone`,
  `reluVec_eq_signDiag_of_inSignCone`, `posSignSet`, `inSignCone_posSet`.
- **Arrangements & density cover**: `strictArrangements`, `weakArrangements`, `HasNonzeroRows`,
  `hasNonzeroRows_augmentedU`, `exists_forall_toEuclideanLin_ne_zero`,
  `strictArrangements_nonempty`, `exists_mem_strictArrangements_inSignCone`.
- **Bounds & CNN patches**: `card_strictArrangements_le_sum_choose`,
  `two_mul_sum_choose_le_exp_bound`, `card_strictArrangements_le_exp_bound`, `stackPatches`,
  `rank_stackPatches_le`, `card_strictArrangements_cnn_le_exp_bound`,
  `cnn_complexity_unrepaired_counterexample`.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`):
- Hyperplane arrangements, `(2 D_i - I_n) X w ≥ 0` cone constraints, and `P ≤ 2 r (e (n-1)/r)^r`
  (`iclr2022_conference.tex:464-468, 1154-1167, 1293-1295`, `\label{sec:hyperplane_arrangements}`).
- Stacked CNN patch matrix `M = [X_1; ...; X_K] ∈ ℝ^{nK × h}` and patch arrangement complexity
  (`iclr2022_conference.tex:566, 570-576`, `\label{rem:cnn_complexity}`).

## Formalization notes

In `iclr2022_conference.tex:571` (`\label{rem:cnn_complexity}`), `P_c ≤ 2 r_c (e (n - 1)/r_c)^{r_c}`
writes `n - 1` in place of `n * K - 1` for `M ∈ ℝ^{nK × h}`:
`cnn_complexity_unrepaired_counterexample` exhibits `n = 2, K = 2, h = 2, r_c = 2` with `P_c = 8`,
and `card_strictArrangements_cnn_le_exp_bound` proves the `n * K - 1` bound. See
`README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace

private lemma toEuclideanLin_ofLp_eq_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (A.toEuclideanLin s).ofLp i = (A.mulVec s.ofLp) i := rfl

/-! ### 1. Diagonal Sign-Pattern Matrices and Cone Linearization of ReLU -/

/-- Diagonal `{0, 1}` sign-pattern matrix `D(S) = diag(1[i ∈ S]) ∈ ℝ^{n×n}` associated to `S`. -/
def signDiag {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0

lemma signDiag_def {n : ℕ} (S : Finset (Fin n)) :
    signDiag S = Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp] lemma signDiag_apply_same {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    signDiag S i i = if i ∈ S then 1 else 0 := by simp [signDiag]

lemma signDiag_apply {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    signDiag S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp [signDiag, Matrix.diagonal_apply]

/-- Every diagonal sign-pattern matrix is symmetric. -/
@[simp] theorem signDiag_transpose {n : ℕ} (S : Finset (Fin n)) : (signDiag S)ᵀ = signDiag S := by
  simp [signDiag]

/-- Every diagonal sign-pattern matrix is idempotent: `D(S) * D(S) = D(S)`. -/
@[simp] theorem signDiag_mul_self {n : ℕ} (S : Finset (Fin n)) :
    signDiag S * signDiag S = signDiag S := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [signDiag, hi]
  · simp [signDiag, hij]

@[simp] lemma toEuclideanLin_signDiag_ofLp {n : ℕ} (S : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((signDiag S).toEuclideanLin z).ofLp i = if i ∈ S then z.ofLp i else 0 := by
  rw [toEuclideanLin_ofLp_eq_mulVec, signDiag, Matrix.mulVec_diagonal]; split_ifs <;> ring

lemma toEuclideanLin_signDiag_mul {n m : ℕ} (S : Finset (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    (signDiag S * A).toEuclideanLin s = (signDiag S).toEuclideanLin (A.toEuclideanLin s) := by
  ext i; change ((signDiag S * A).mulVec s.ofLp) i = ((signDiag S).mulVec (A.mulVec s.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Coordinate masking by `signDiag S` is non-expansive in the Euclidean norm. -/
theorem norm_toEuclideanLin_signDiag_le {n : ℕ} (S : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : ‖(signDiag S).toEuclideanLin z‖ ≤ ‖z‖ := by
  have hsq : ‖(signDiag S).toEuclideanLin z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, toEuclideanLin_signDiag_ofLp]
    split_ifs; exacts [le_rfl, by simp [sq_nonneg (z.ofLp i)]]
  nlinarith [norm_nonneg ((signDiag S).toEuclideanLin z), norm_nonneg z]

/-- Membership of `z ∈ ℝⁿ` in the polyhedral sign cone `(2 D(S) - Iₙ) z ≥ 0` associated to `S`. -/
def InSignCone {n : ℕ} (S : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, 0 ≤ (((2 : ℝ) • signDiag S - 1).toEuclideanLin z).ofLp i

lemma inSignCone_def {n : ℕ} (S : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    InSignCone S z ↔ ∀ i : Fin n, 0 ≤ (((2 : ℝ) • signDiag S - 1).toEuclideanLin z).ofLp i := by
  rfl

private lemma two_smul_signDiag_sub_one_ofLp {n : ℕ} (S : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (((2 : ℝ) • signDiag S - 1).toEuclideanLin z).ofLp i =
      if i ∈ S then z.ofLp i else -z.ofLp i := by
  have hmat : (2 : ℝ) • signDiag S - 1 = Matrix.diagonal fun j ↦ if j ∈ S then (1 : ℝ) else -1 := by
    ext j k; by_cases h : j = k
    · subst h; by_cases hj : j ∈ S
      · simp [signDiag, hj]; norm_num
      · simp [signDiag, hj]
    · simp [signDiag, h]
  rw [toEuclideanLin_ofLp_eq_mulVec, hmat, Matrix.mulVec_diagonal]; split_ifs <;> ring

/-- Coordinatewise sign characterization of `InSignCone S z`: entries in `S` are nonnegative and
entries outside `S` are nonpositive. -/
theorem inSignCone_iff {n : ℕ} (S : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    InSignCone S z ↔ ∀ i : Fin n, (i ∈ S → 0 ≤ z.ofLp i) ∧ (i ∉ S → z.ofLp i ≤ 0) := by
  rw [inSignCone_def]; refine forall_congr' fun i ↦ ?_
  rw [two_smul_signDiag_sub_one_ofLp]; by_cases hi : i ∈ S <;> simp [hi]

/-- Equivalence between `(2 D(S) - Iₙ) z ≥ 0` and `D(S) z ≥ 0 ∧ (Iₙ - D(S)) z ≤ 0`. -/
theorem inSignCone_iff_signDiag_and_compl {n : ℕ} (S : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    InSignCone S z ↔
      (∀ i : Fin n, 0 ≤ ((signDiag S).toEuclideanLin z).ofLp i) ∧
        (∀ i : Fin n, (((1 - signDiag S).toEuclideanLin z).ofLp i) ≤ 0) := by
  rw [inSignCone_iff]
  have hcompl : ∀ i : Fin n, (((1 - signDiag S).toEuclideanLin z).ofLp i) =
      if i ∈ S then 0 else z.ofLp i := fun i ↦ by
    rw [toEuclideanLin_ofLp_eq_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      ← toEuclideanLin_ofLp_eq_mulVec, toEuclideanLin_signDiag_ofLp]; split_ifs <;> ring
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  · rw [toEuclideanLin_signDiag_ofLp]; split_ifs with hi; exacts [(h i).1 hi, le_rfl]
  · rw [hcompl]; split_ifs with hi; exacts [le_rfl, (h i).2 hi]
  · have h1i := h1 i; have h2i := h2 i
    rw [toEuclideanLin_signDiag_ofLp] at h1i; rw [hcompl] at h2i
    by_cases hi : i ∈ S <;> simp_all

@[simp] theorem inSignCone_zero {n : ℕ} (S : Finset (Fin n)) :
    InSignCone S (0 : EuclideanSpace ℝ (Fin n)) := by rw [inSignCone_iff]; intro i; simp

/-- `InSignCone S` is closed under vector addition. -/
theorem InSignCone.add {n : ℕ} {S : Finset (Fin n)} {y z : EuclideanSpace ℝ (Fin n)}
    (hy : InSignCone S y) (hz : InSignCone S z) : InSignCone S (y + z) := by
  rw [inSignCone_iff] at hy hz ⊢
  exact fun i ↦ ⟨fun hi ↦ add_nonneg ((hy i).1 hi) ((hz i).1 hi),
    fun hi ↦ add_nonpos ((hy i).2 hi) ((hz i).2 hi)⟩

/-- `InSignCone S` is closed under nonnegative scalar multiplication. -/
theorem InSignCone.smul {n : ℕ} {S : Finset (Fin n)} {c : ℝ} (hc : 0 ≤ c)
    {z : EuclideanSpace ℝ (Fin n)} (hz : InSignCone S z) : InSignCone S (c • z) := by
  rw [inSignCone_iff] at hz ⊢
  exact fun i ↦ ⟨fun hi ↦ mul_nonneg hc ((hz i).1 hi),
    fun hi ↦ mul_nonpos_of_nonneg_of_nonpos hc ((hz i).2 hi)⟩

/-- For every `S ⊆ Fin n`, `{z | InSignCone S z}` is a convex cone in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_inSignCone {n : ℕ} (S : Finset (Fin n)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin n) | InSignCone S z} :=
  fun _ hy _ hz _ _ ha hb _ ↦ (hy.smul ha).add (hz.smul hb)

/-- For every `S ⊆ Fin n`, `{z | InSignCone S z}` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_inSignCone {n : ℕ} (S : Finset (Fin n)) :
    IsClosed {z : EuclideanSpace ℝ (Fin n) | InSignCone S z} := by
  have heq : {z : EuclideanSpace ℝ (Fin n) | InSignCone S z} = ⋂ i : Fin n,
      {z | 0 ≤ (((2 : ℝ) • signDiag S - 1).toEuclideanLin z).ofLp i} := by
    ext; simp [inSignCone_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const <|
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
      (((2 : ℝ) • signDiag S - 1).toEuclideanLin.continuous_of_finiteDimensional)

/-- Preimage of `{z | InSignCone S z}` under any matrix linear map `A.toEuclideanLin` is closed. -/
theorem isClosed_preimage_inSignCone {n m : ℕ} (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ) :
    IsClosed {s : EuclideanSpace ℝ (Fin m) | InSignCone S (A.toEuclideanLin s)} :=
  (isClosed_inSignCone S).preimage A.toEuclideanLin.continuous_of_finiteDimensional

/-- On `InSignCone S`, `reluVec` coincides with linear multiplication by `signDiag S`. -/
theorem reluVec_eq_signDiag_of_inSignCone {n : ℕ} {S : Finset (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hz : InSignCone S z) :
    reluVec z = (signDiag S).toEuclideanLin z := by
  rw [inSignCone_iff] at hz; ext i
  rw [reluVec_ofLp_apply, toEuclideanLin_signDiag_ofLp]
  split_ifs with hi
  exacts [relu_eq_self_of_nonneg ((hz i).1 hi), relu_eq_zero_of_nonpos ((hz i).2 hi)]

/-- Canonical nonnegative coordinate sign set `{i : Fin n | 0 ≤ zᵢ}` of a vector `z ∈ ℝⁿ`. -/
def posSignSet {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ 0 ≤ z.ofLp i

@[simp] lemma mem_posSignSet_iff {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    i ∈ posSignSet z ↔ 0 ≤ z.ofLp i := by rw [posSignSet]; exact Finset.mem_filter_univ i

/-- Every vector `z ∈ ℝⁿ` belongs to `InSignCone (posSignSet z)` and satisfies
`reluVec z = (signDiag (posSignSet z)).toEuclideanLin z`. -/
theorem inSignCone_posSet {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    InSignCone (posSignSet z) z ∧ reluVec z = (signDiag (posSignSet z)).toEuclideanLin z := by
  have hcone : InSignCone (posSignSet z) z := (inSignCone_iff _ _).mpr fun i ↦ by
    simp only [mem_posSignSet_iff]; exact ⟨id, fun h ↦ le_of_lt (lt_of_not_ge h)⟩
  exact ⟨hcone, reluVec_eq_signDiag_of_inSignCone hcone⟩

/-! ### 2. Strict Chamber & Weak Hyperplane Arrangements and Density Cover Theorem -/

/-- Finite set of strict hyperplane chambers of `A ∈ ℝ^{n×m}`, i.e., sign patterns realized at
points `s ∈ ℝᵐ` avoiding all `n` row hyperplanes `(A s)ᵢ = 0`. -/
def strictArrangements {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S ↦ ∃ s : EuclideanSpace ℝ (Fin m),
    ∀ i : Fin n, (A.toEuclideanLin s).ofLp i ≠ 0 ∧ (i ∈ S ↔ 0 < (A.toEuclideanLin s).ofLp i)

@[simp] theorem mem_strictArrangements_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n)) :
    S ∈ strictArrangements A ↔ ∃ s : EuclideanSpace ℝ (Fin m),
      ∀ i : Fin n, (A.toEuclideanLin s).ofLp i ≠ 0 ∧ (i ∈ S ↔ 0 < (A.toEuclideanLin s).ofLp i) := by
  classical rw [strictArrangements]; exact Finset.mem_filter_univ S

/-- Finite set of weak hyperplane arrangements `{i | 0 ≤ (A s)ᵢ}` of `A ∈ ℝ^{n×m}`. -/
def weakArrangements {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S ↦
    ∃ s : EuclideanSpace ℝ (Fin m), ∀ i : Fin n, i ∈ S ↔ 0 ≤ (A.toEuclideanLin s).ofLp i

@[simp] theorem mem_weakArrangements_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n)) :
    S ∈ weakArrangements A ↔
      ∃ s : EuclideanSpace ℝ (Fin m), ∀ i : Fin n, i ∈ S ↔ 0 ≤ (A.toEuclideanLin s).ofLp i := by
  classical rw [weakArrangements]; exact Finset.mem_filter_univ S

/-- Every strict chamber arrangement is also a weak arrangement. -/
theorem strictArrangements_subset_weakArrangements {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    strictArrangements A ⊆ weakArrangements A := fun S hS ↦ by
  rcases (mem_strictArrangements_iff A S).mp hS with ⟨s, hs⟩
  exact (mem_weakArrangements_iff A S).mpr ⟨s, fun i ↦ by
    rw [(hs i).2]; exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hs i).1.symm⟩⟩

/-- For every `s ∈ ℝᵐ`, `posSignSet (A s)` lies in `weakArrangements A`. -/
theorem posSignSet_mem_weakArrangements {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) : posSignSet (A.toEuclideanLin s) ∈ weakArrangements A :=
  (mem_weakArrangements_iff A _).mpr ⟨s, fun i ↦ mem_posSignSet_iff _ i⟩

/-- `Finset.univ` always belongs to `weakArrangements A` (realized at `s = 0`). -/
theorem univ_mem_weakArrangements {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Finset.univ ∈ weakArrangements A := (mem_weakArrangements_iff A _).mpr ⟨0, fun i ↦ by simp⟩

/-- `weakArrangements A` is unconditionally nonempty for every matrix `A`. -/
theorem weakArrangements_nonempty {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (weakArrangements A).Nonempty := ⟨Finset.univ, univ_mem_weakArrangements A⟩

/-- Predicate asserting that every row of `A ∈ ℝ^{n×m}` has at least one nonzero entry. -/
def HasNonzeroRows {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ i : Fin n, ∃ k : Fin m, A i k ≠ 0

lemma hasNonzeroRows_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    HasNonzeroRows A ↔ ∀ i : Fin n, ∃ k : Fin m, A i k ≠ 0 := by rfl

/-- For `0 < n`, `augmentedU U = [U, 𝟏/√n]` has no zero rows since its last column is `(√n)⁻¹`. -/
theorem hasNonzeroRows_augmentedU {n r : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin r) ℝ) :
    HasNonzeroRows (augmentedU U) := fun i ↦
  ⟨Fin.last r, by rw [augmentedU_last]; exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'⟩

private lemma inv_one_add_mul_abs_lt {a b R : ℝ} (hb : b ≠ 0) (hR : |a| / |b| ≤ R) :
    (1 + R)⁻¹ * |a| < |b| := by
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hR0 : 0 ≤ R := (div_nonneg (abs_nonneg a) hb'.le).trans hR
  rw [inv_mul_lt_iff₀ (by linarith)]
  linarith [(div_le_iff₀ hb').mp hR]

/-- If every row of `A` is nonzero, there exists `w ∈ ℝᵐ` with `(A w)ᵢ ≠ 0` for all `i`. -/
theorem exists_forall_toEuclideanLin_ne_zero {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : HasNonzeroRows A) :
    ∃ w : EuclideanSpace ℝ (Fin m), ∀ i : Fin n, (A.toEuclideanLin w).ofLp i ≠ 0 := by
  suffices hF : ∀ F : Finset (Fin n),
      ∃ w : EuclideanSpace ℝ (Fin m), ∀ i ∈ F, (A.toEuclideanLin w).ofLp i ≠ 0 by
    rcases hF Finset.univ with ⟨w, hw⟩; exact ⟨w, fun i ↦ hw i (Finset.mem_univ i)⟩
  intro F; induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert i₀ F _ ih =>
    rcases ih with ⟨w, hw⟩
    by_cases hw₀ : (A.toEuclideanLin w).ofLp i₀ ≠ 0
    · exact ⟨w, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hw₀) (hw i)⟩
    · push Not at hw₀; rcases hA i₀ with ⟨k, hk⟩
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
      have hu₀ : (A.toEuclideanLin u).ofLp i₀ ≠ 0 := by
        simpa [u, toEuclideanLin_ofLp_eq_mulVec] using hk
      let f : Fin n → ℝ := fun j ↦ |(A.toEuclideanLin u).ofLp j| / |(A.toEuclideanLin w).ofLp j|
      have hf_nn : ∀ j ∈ F, 0 ≤ f j := fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
      let t : ℝ := (1 + ∑ j ∈ F, f j)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by linarith [Finset.sum_nonneg hf_nn])
      refine ⟨w + t • u, fun i hi ↦ ?_⟩
      have hlin : (A.toEuclideanLin (w + t • u)).ofLp i =
          (A.toEuclideanLin w).ofLp i + t * (A.toEuclideanLin u).ofLp i := by
        simp [map_add, map_smul]
      rw [hlin]
      rcases Finset.mem_insert.mp hi with rfl | hiF
      · rw [hw₀, zero_add]; exact mul_ne_zero ht_pos.ne' hu₀
      · have hlt := inv_one_add_mul_abs_lt (hw i hiF) (Finset.single_le_sum hf_nn hiF)
        intro hzero
        have habs : |(A.toEuclideanLin w).ofLp i| = t * |(A.toEuclideanLin u).ofLp i| := by
          rw [show (A.toEuclideanLin w).ofLp i = -(t * (A.toEuclideanLin u).ofLp i) by linarith,
            abs_neg, abs_mul, abs_of_pos ht_pos]
        linarith

/-- If every row of `A` is nonzero, `strictArrangements A` is nonempty. -/
theorem strictArrangements_nonempty {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : HasNonzeroRows A) : (strictArrangements A).Nonempty := by
  rcases exists_forall_toEuclideanLin_ne_zero hA with ⟨w, hw⟩; classical
  exact ⟨Finset.univ.filter fun i ↦ 0 < (A.toEuclideanLin w).ofLp i,
    (mem_strictArrangements_iff A _).mpr ⟨w, fun i ↦ ⟨hw i, Finset.mem_filter_univ i⟩⟩⟩

/-- Density cover theorem for strict hyperplane chambers: if every row of `A` is nonzero, then for
every `s ∈ ℝᵐ`, there exists `S ∈ strictArrangements A` with `InSignCone S (A s)` and
`reluVec (A s) = D(S) A s`. -/
theorem exists_mem_strictArrangements_inSignCone {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : HasNonzeroRows A) (s : EuclideanSpace ℝ (Fin m)) :
    ∃ S ∈ strictArrangements A, InSignCone S (A.toEuclideanLin s) ∧
      reluVec (A.toEuclideanLin s) = (signDiag S).toEuclideanLin (A.toEuclideanLin s) := by
  rcases exists_forall_toEuclideanLin_ne_zero hA with ⟨w, hw⟩; classical
  let f : Fin n → ℝ := fun j ↦ if (A.toEuclideanLin s).ofLp j = 0 then 0
    else |(A.toEuclideanLin w).ofLp j| / |(A.toEuclideanLin s).ofLp j|
  have hf_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ f j := fun j _ ↦ by
    dsimp only [f]; split_ifs; exacts [le_rfl, div_nonneg (abs_nonneg _) (abs_nonneg _)]
  let t : ℝ := (1 + ∑ j : Fin n, f j)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith [Finset.sum_nonneg hf_nn])
  let s' : EuclideanSpace ℝ (Fin m) := s + t • w
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < (A.toEuclideanLin s').ofLp i
  have hs'_apply : ∀ i : Fin n, (A.toEuclideanLin s').ofLp i =
      (A.toEuclideanLin s).ofLp i + t * (A.toEuclideanLin w).ofLp i := fun i ↦ by
    simp [s', map_add, map_smul]
  have hsmall : ∀ i : Fin n, (A.toEuclideanLin s).ofLp i ≠ 0 →
      |t * (A.toEuclideanLin w).ofLp i| < |(A.toEuclideanLin s).ofLp i| := fun i hsi ↦ by
    have h1 : f i ≤ ∑ j : Fin n, f j := Finset.single_le_sum hf_nn (Finset.mem_univ i)
    dsimp only [f] at h1; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi] at h1
    rw [abs_mul, abs_of_pos ht_pos]; exact inv_one_add_mul_abs_lt hsi h1
  have hS_mem : S ∈ strictArrangements A := (mem_strictArrangements_iff A S).mpr
    ⟨s', fun i ↦ ⟨by
      rw [hs'_apply i]
      by_cases hsi : (A.toEuclideanLin s).ofLp i = 0
      · rw [hsi, zero_add]; exact mul_ne_zero ht_pos.ne' (hw i)
      · have habs := abs_lt.mp (hsmall i hsi)
        rcases lt_or_gt_of_ne hsi with hneg | hpos
        · rw [abs_of_neg hneg] at habs; linarith
        · rw [abs_of_pos hpos] at habs; linarith, Finset.mem_filter_univ i⟩⟩
  have hcone : InSignCone S (A.toEuclideanLin s) := (inSignCone_iff S _).mpr fun i ↦ by
    by_cases hsi : (A.toEuclideanLin s).ofLp i = 0
    · simp [hsi]
    · have habs := abs_lt.mp (hsmall i hsi)
      have hmemS : i ∈ S ↔ 0 < (A.toEuclideanLin s').ofLp i := Finset.mem_filter_univ i
      refine ⟨fun hiS ↦ ?_, fun hiS ↦ ?_⟩
      · have hs'pos := hs'_apply i ▸ hmemS.mp hiS
        by_contra hnot; rw [abs_of_neg (lt_of_not_ge hnot)] at habs; linarith
      · have hs'le := hs'_apply i ▸ le_of_not_gt (hmemS.not.mp hiS)
        by_contra hnot; rw [abs_of_pos (lt_of_not_ge hnot)] at habs; linarith
  exact ⟨S, hS_mem, hcone, reluVec_eq_signDiag_of_inSignCone hcone⟩

/-! ### 3. Schläfli / Cover–Winder Chamber Bounds -/

private def formChambers {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (W : Submodule ℝ V) (f : Fin k → (V →ₗ[ℝ] ℝ)) : Finset (Finset (Fin k)) := by
  classical exact Finset.univ.filter fun S ↦ ∃ x ∈ W, ∀ i : Fin k, f i x ≠ 0 ∧ (i ∈ S ↔ 0 < f i x)

private lemma mem_formChambers_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (W : Submodule ℝ V) (f : Fin k → (V →ₗ[ℝ] ℝ)) (S : Finset (Fin k)) :
    S ∈ formChambers W f ↔ ∃ x ∈ W, ∀ i : Fin k, f i x ≠ 0 ∧ (i ∈ S ↔ 0 < f i x) := by
  classical rw [formChambers]; exact Finset.mem_filter_univ S

private lemma sum_range_choose_add_pred (m r' : ℕ) :
    (∑ j ∈ Finset.range (r' + 1), m.choose j) + (∑ j ∈ Finset.range r', m.choose j) =
      ∑ j ∈ Finset.range (r' + 1), (m + 1).choose j := by
  rw [Finset.sum_range_succ' _ r', Finset.sum_range_succ' _ r']
  simp only [Nat.choose_zero_right]
  have hsum : (∑ k ∈ Finset.range r', m.choose (k + 1)) + ∑ j ∈ Finset.range r', m.choose j =
      ∑ k ∈ Finset.range r', (m + 1).choose (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ' m k, add_comm]
  omega

private theorem card_formChambers_succ_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    ∀ (m : ℕ) {r : ℕ} (_ : 1 ≤ r) (W : Submodule ℝ V) (_ : Module.finrank ℝ W ≤ r)
      (f : Fin (m + 1) → (V →ₗ[ℝ] ℝ)),
      (formChambers W f).card ≤ 2 * ∑ j ∈ Finset.range r, m.choose j
  | 0, r, hr, W, _, f => by
    have hcard : (formChambers W f).card ≤ 2 := by
      simpa using (Finset.card_le_univ (formChambers W f))
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ' _ r']; simp only [Nat.choose_zero_right]; omega
  | m + 1, r, hr, W, hW, f => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    let f₀ : Fin (m + 1) → (V →ₗ[ℝ] ℝ) := fun i ↦ f i.castSucc
    let g : V →ₗ[ℝ] ℝ := f (Fin.last (m + 1))
    let π : Finset (Fin (m + 2)) → Finset (Fin (m + 1)) :=
      fun S ↦ Finset.univ.filter fun i ↦ i.castSucc ∈ S
    let C := formChambers W f
    let C_pos := C.filter fun S ↦ Fin.last (m + 1) ∈ S
    let C_neg := C.filter fun S ↦ Fin.last (m + 1) ∉ S
    have hsplit : C.card = C_pos.card + C_neg.card :=
      (Finset.card_filter_add_card_filter_not (s := C) (p := fun S ↦ Fin.last (m + 1) ∈ S)).symm
    have hπ_inj : ∀ {S₁ S₂ : Finset (Fin (m + 2))},
        (Fin.last (m + 1) ∈ S₁ ↔ Fin.last (m + 1) ∈ S₂) → π S₁ = π S₂ → S₁ = S₂ := by
      intro S₁ S₂ hlast hπ; ext j; refine Fin.lastCases hlast (fun i ↦ ?_) j
      have hi := Finset.ext_iff.mp hπ i; rwa [Finset.mem_filter_univ, Finset.mem_filter_univ] at hi
    let I_pos := C_pos.image π; let I_neg := C_neg.image π
    have hcard_pos : C_pos.card = I_pos.card :=
      (Finset.card_image_of_injOn fun _ h₁ _ h₂ hπ ↦ hπ_inj
        (iff_of_true (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2) hπ).symm
    have hcard_neg : C_neg.card = I_neg.card :=
      (Finset.card_image_of_injOn fun _ h₁ _ h₂ hπ ↦ hπ_inj
        (iff_of_false (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2) hπ).symm
    have hunion_sub : I_pos ∪ I_neg ⊆ formChambers W f₀ := fun S₀ hS₀ ↦ by
      have hexS : ∃ S ∈ C, π S = S₀ := by
        rcases Finset.mem_union.mp hS₀ with h | h <;>
        · rcases Finset.mem_image.mp h with ⟨S, hS, rfl⟩
          exact ⟨S, (Finset.mem_filter.mp hS).1, rfl⟩
      rcases hexS with ⟨S, hSC, rfl⟩
      rcases (mem_formChambers_iff W f S).mp hSC with ⟨x, hxW, hx⟩
      exact (mem_formChambers_iff W f₀ _).mpr ⟨x, hxW, fun i ↦ by
        rw [Finset.mem_filter_univ]; exact hx i.castSucc⟩
    have hunion_le : (I_pos ∪ I_neg).card ≤ 2 * ∑ j ∈ Finset.range (r' + 1), m.choose j :=
      (Finset.card_le_card hunion_sub).trans (card_formChambers_succ_le m (by omega) W hW f₀)
    have hinter_prop : ∀ S₀ ∈ I_pos ∩ I_neg,
        (∃ xp ∈ W, 0 < g xp) ∧ S₀ ∈ formChambers (W ⊓ LinearMap.ker g) f₀ ∧
          ∃ x₀ ∈ W ⊓ LinearMap.ker g, x₀ ≠ 0 := fun S₀ hS₀ ↦ by
      rcases Finset.mem_inter.mp hS₀ with ⟨hSp, hSn⟩
      rcases Finset.mem_image.mp hSp with ⟨S₁, hS₁, hπ₁⟩
      rcases Finset.mem_image.mp hSn with ⟨S₂, hS₂, hπ₂⟩
      rcases Finset.mem_filter.mp hS₁ with ⟨hS₁C, hlast₁⟩
      rcases Finset.mem_filter.mp hS₂ with ⟨hS₂C, hlast₂⟩
      rcases (mem_formChambers_iff W f S₁).mp hS₁C with ⟨xp, hxpW, hxp⟩
      rcases (mem_formChambers_iff W f S₂).mp hS₂C with ⟨xn, hxnW, hxn⟩
      have hgp : 0 < g xp := (hxp (Fin.last (m + 1))).2.mp hlast₁
      have hgn : g xn < 0 := lt_of_le_of_ne
        (le_of_not_gt fun hp ↦ hlast₂ ((hxn (Fin.last (m + 1))).2.mpr hp))
        (hxn (Fin.last (m + 1))).1
      let x₀ : V := (-g xn) • xp + (g xp) • xn
      have hx₀mem : x₀ ∈ W ⊓ LinearMap.ker g := Submodule.mem_inf.mpr
        ⟨W.add_mem (W.smul_mem (-g xn) hxpW) (W.smul_mem (g xp) hxnW),
          LinearMap.mem_ker.mpr (by simp only [x₀, map_add, map_smul, smul_eq_mul]; ring)⟩
      have hx₀_forms : ∀ i : Fin (m + 1), f₀ i x₀ ≠ 0 ∧ (i ∈ S₀ ↔ 0 < f₀ i x₀) := fun i ↦ by
        have hi₁ : i ∈ S₀ ↔ 0 < f₀ i xp := by
          rw [← hπ₁, Finset.mem_filter_univ]; exact (hxp i.castSucc).2
        have hi₂ : i ∈ S₀ ↔ 0 < f₀ i xn := by
          rw [← hπ₂, Finset.mem_filter_univ]; exact (hxn i.castSucc).2
        have hval : f₀ i x₀ = (-g xn) * f₀ i xp + (g xp) * f₀ i xn := by
          simp [x₀, map_add, map_smul]
        by_cases hiS : i ∈ S₀
        · have hp₀ : 0 < f₀ i x₀ := by rw [hval]; have := hi₁.mp hiS; have := hi₂.mp hiS; nlinarith
          exact ⟨hp₀.ne', iff_of_true hiS hp₀⟩
        · have hn₁ := lt_of_le_of_ne (le_of_not_gt (hi₁.not.mp hiS)) (hxp i.castSucc).1
          have hn₂ := lt_of_le_of_ne (le_of_not_gt (hi₂.not.mp hiS)) (hxn i.castSucc).1
          have hn₀ : f₀ i x₀ < 0 := by rw [hval]; nlinarith
          exact ⟨hn₀.ne, iff_of_false hiS (not_lt_of_ge hn₀.le)⟩
      exact ⟨⟨xp, hxpW, hgp⟩, (mem_formChambers_iff _ _ _).mpr ⟨x₀, hx₀mem, hx₀_forms⟩,
        ⟨x₀, hx₀mem, fun hz ↦ (hx₀_forms 0).1 (by simp [hz])⟩⟩
    have hinter_le : (I_pos ∩ I_neg).card ≤ 2 * ∑ j ∈ Finset.range r', m.choose j := by
      rcases (I_pos ∩ I_neg).eq_empty_or_nonempty with hemp | ⟨S_star, hS_star⟩
      · simp [hemp]
      · obtain ⟨⟨xp, hxpW, hgp⟩, _, ⟨x₀, hx₀mem, hx₀_ne⟩⟩ := hinter_prop S_star hS_star
        have hlt_sub : W ⊓ LinearMap.ker g < W := lt_of_le_of_ne inf_le_left fun heq ↦ by
          have := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (heq ▸ hxpW)).2; linarith
        have := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have hne_bot : W ⊓ LinearMap.ker g ≠ ⊥ := fun hbot ↦
          hx₀_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hx₀mem))
        have := Submodule.finrank_eq_zero.not.mpr hne_bot
        exact (Finset.card_le_card fun S₀ hS₀ ↦ (hinter_prop S₀ hS₀).2.1).trans
          (card_formChambers_succ_le m (by omega) (W ⊓ LinearMap.ker g) (by omega) f₀)
    have hcard_ui := (Finset.card_union_add_card_inter I_pos I_neg).symm
    have hpascal := sum_range_choose_add_pred m r'
    change C.card ≤ _; omega

private def coordLin {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun z := z.ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cover–Winder / Schläfli chamber bound: for `1 ≤ n`, `1 ≤ r`, and any `A ∈ ℝ^{n×m}` with
`A.rank ≤ r`, `(strictArrangements A).card ≤ 2 * ∑ k ∈ Finset.range r, (n - 1).choose k`. -/
theorem card_strictArrangements_le_sum_choose {n m r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin m) ℝ) (hrank : A.rank ≤ r) :
    (strictArrangements A).card ≤ 2 * ∑ k ∈ Finset.range r, (n - 1).choose k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have heq : strictArrangements A = formChambers (LinearMap.range A.toEuclideanLin) coordLin := by
    ext S; simp only [mem_strictArrangements_iff, mem_formChambers_iff, LinearMap.mem_range]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨A.toEuclideanLin s, ⟨s, rfl⟩, hs⟩, fun ⟨_, ⟨s, rfl⟩, hs⟩ ↦ ⟨s, hs⟩⟩
  rw [heq, Nat.add_sub_cancel]
  exact card_formChambers_succ_le n' hr _
    ((Matrix.rank_eq_finrank_range_toEuclideanLin A).symm.trans_le hrank) coordLin

/-- Exponential upper bound on the Cover–Winder binomial sum: for `2 ≤ n` and `1 ≤ r ≤ n`,
`2 * ∑ k ∈ Finset.range r, (n - 1).choose k ≤ 2 * r * (e * (n - 1) / r) ^ r`. -/
theorem two_mul_sum_choose_le_exp_bound {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ((2 * ∑ k ∈ Finset.range r, (n - 1).choose k : ℕ) : ℝ) ≤
      2 * (r : ℝ) * (Real.exp 1 * ((n - 1 : ℝ) / (r : ℝ))) ^ r := by
  by_cases hlt : r ≤ n - 1
  · set m : ℕ := n - 1
    have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    let t : ℝ := (r : ℝ) / (m : ℝ)
    have ht_pos : 0 < t := div_pos hr_pos hm_pos
    have ht_le_one : t ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hlt)
    let S : ℝ := ∑ k ∈ Finset.range r, (m.choose k : ℝ)
    have htS : t ^ r * S ≤ (t + 1) ^ m := by
      have h1 : t ^ r * S ≤ ∑ k ∈ Finset.range r, (m.choose k : ℝ) * t ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkr : k ≤ r := Nat.le_of_lt (Finset.mem_range.mp hk)
        have hpow : t ^ r ≤ t ^ k := by
          rw [show r = k + (r - k) by omega, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg ht_pos.le k) (pow_le_one₀ ht_pos.le ht_le_one)
        linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (m.choose k))]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : r ≤ m + 1))
        fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg (m.choose k)) (pow_nonneg ht_pos.le k)
      have h3 : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * t ^ k) = (t + 1) ^ m := by
        rw [add_pow t 1 m]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact (h1.trans h2).trans_eq h3
    have hexp_bound : (t + 1) ^ m ≤ (Real.exp 1) ^ r :=
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) m).trans_eq <| by
        rw [← Real.exp_nat_mul t m, ← Real.exp_nat_mul 1 r]; congr 1
        dsimp only [t]; field_simp [hm_pos.ne']
    have hS_bound : S ≤ (Real.exp 1 * ((m : ℝ) / (r : ℝ))) ^ r := by
      have hmul := mul_le_mul_of_nonneg_left (htS.trans hexp_bound)
        (pow_nonneg (div_nonneg hm_pos.le hr_pos.le) r)
      have hlhs : ((m : ℝ) / (r : ℝ)) ^ r * (t ^ r * S) = S := by
        have hprod : ((m : ℝ) / (r : ℝ)) * t = 1 := by
          dsimp only [t]; field_simp [hm_pos.ne', hr_pos.ne']
        rw [← mul_assoc, ← mul_pow, hprod, one_pow, one_mul]
      have hrhs : ((m : ℝ) / (r : ℝ)) ^ r * (Real.exp 1) ^ r =
          (Real.exp 1 * ((m : ℝ) / (r : ℝ))) ^ r := by rw [← mul_pow, mul_comm]
      linarith
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have hrhs_nn : 0 ≤ (Real.exp 1 * ((m : ℝ) / (r : ℝ))) ^ r :=
      pow_nonneg (mul_nonneg (Real.exp_pos 1).le (div_nonneg hm_pos.le hr_pos.le)) r
    rw [show ((2 * ∑ k ∈ Finset.range r, m.choose k : ℕ) : ℝ) = 2 * S by simp [S], ← hm_cast]
    nlinarith [mul_le_mul_of_nonneg_right hr1 hrhs_nn]
  · have hr_eq : r = n := by omega
    subst r
    have hsum_eq : (2 * ∑ k ∈ Finset.range n, (n - 1).choose k : ℕ) = 2 ^ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.sum_range_choose m, ← pow_succ']
    rw [hsum_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hexp_d9 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    by_cases hn2 : n = 2
    · subst n
      have hsq : (1 : ℝ) ^ 2 ≤ (Real.exp 1 * (((2 : ℕ) - 1 : ℝ) / (2 : ℕ))) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2
      norm_num at hsq ⊢; linarith
    · by_cases hn3 : n = 3
      · subst n
        have hcube : (1.8 : ℝ) ^ 3 ≤ (Real.exp 1 * (((3 : ℕ) - 1 : ℝ) / (3 : ℕ))) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 3
        norm_num at hcube ⊢; linarith
      · have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr (by omega)
        have hfrac : (3 / 4 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hbase : (2 : ℝ) ≤ Real.exp 1 * (((n : ℝ) - 1) / (n : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le]
        have hpow : (2 : ℝ) ^ n ≤ (Real.exp 1 * (((n : ℝ) - 1) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by norm_num) hbase n
        have hpow_nn := (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n).trans hpow
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (n : ℝ) by linarith) hpow_nn]

/-- Exponential upper bound on strict chamber counts: for `2 ≤ n`, `1 ≤ r ≤ n`, and any
`A ∈ ℝ^{n×m}` with `A.rank ≤ r`,
`(strictArrangements A).card ≤ 2 * r * (e * (n - 1) / r) ^ r`. -/
theorem card_strictArrangements_le_exp_bound {n m r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hrn : r ≤ n) (A : Matrix (Fin n) (Fin m) ℝ) (hrank : A.rank ≤ r) :
    ((strictArrangements A).card : ℝ) ≤
      2 * (r : ℝ) * (Real.exp 1 * ((n - 1 : ℝ) / (r : ℝ))) ^ r :=
  (Nat.cast_le.mpr (card_strictArrangements_le_sum_choose (by omega) hr A hrank)).trans
    (two_mul_sum_choose_le_exp_bound hn hr hrn)

/-! ### 4. Stacked CNN Patch Matrices, Arrangement Bounds, and Source Counterexample -/

/-- Stacked convolutional patch matrix `M ∈ ℝ^{(n*K)×h}` assembling `K` patch matrices
`X k ∈ ℝ^{n×h}` along rows via `finProdFinEquiv : Fin n × Fin K ≃ Fin (n * K)`. -/
def stackPatches {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ) :
    Matrix (Fin (n * K)) (Fin h) ℝ :=
  Matrix.of fun idx j ↦ X (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 j

lemma stackPatches_def {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ) :
    stackPatches X =
      Matrix.of fun idx j ↦ X (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 j := by
  rfl

@[simp] lemma stackPatches_apply {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (idx : Fin (n * K)) (j : Fin h) :
    stackPatches X idx j = X (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 j := by rfl

lemma stackPatches_finProdFinEquiv {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (i : Fin n) (k : Fin K) (j : Fin h) :
    stackPatches X (finProdFinEquiv (i, k)) j = X k i j := by
  simp only [stackPatches_apply, Equiv.symm_apply_apply]

@[simp] lemma toEuclideanLin_stackPatches_finProdFinEquiv {n K h : ℕ}
    (X : Fin K → Matrix (Fin n) (Fin h) ℝ) (z : EuclideanSpace ℝ (Fin h))
    (i : Fin n) (k : Fin K) :
    ((stackPatches X).toEuclideanLin z).ofLp (finProdFinEquiv (i, k)) =
      ((X k).toEuclideanLin z).ofLp i := by
  simp only [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec, dotProduct,
    stackPatches_finProdFinEquiv]

/-- The rank of any stacked patch matrix `stackPatches X ∈ ℝ^{(n*K)×h}` is bounded by `h`. -/
theorem rank_stackPatches_le {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ) :
    (stackPatches X).rank ≤ h := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  simpa using LinearMap.finrank_range_le (stackPatches X).toEuclideanLin

/-- Patch arrangement upper bound for any stacked patch matrix `M ∈ ℝ^{(n*K)×h}` of rank at most
`r_c`: for `2 ≤ n * K` and `1 ≤ r_c ≤ n * K`,
`(strictArrangements M).card ≤ 2 * r_c * (e * (n * K - 1) / r_c) ^ r_c`. -/
theorem card_strictArrangements_cnn_le_exp_bound {n K h r_c : ℕ} (hnK : 2 ≤ n * K)
    (hr : 1 ≤ r_c) (hrnK : r_c ≤ n * K) (M : Matrix (Fin (n * K)) (Fin h) ℝ)
    (hrank : M.rank ≤ r_c) :
    ((strictArrangements M).card : ℝ) ≤
      2 * (r_c : ℝ) * (Real.exp 1 * ((n * K - 1 : ℝ) / (r_c : ℝ))) ^ r_c := by
  simpa [Nat.cast_mul] using card_strictArrangements_le_exp_bound hnK hr hrnK M hrank

/-- Concrete `n = 2, K = 2, h = 2` patch family in general position (`(1, 0), (1, 1), (0, 1),
`(-1, 1)`) demonstrating that stacked patch arrangement counts depend on `n * K - 1` rather than
`n - 1` even when `2 ≤ n`. -/
def cnnComplexityCounterexamplePatches : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ if k = 0 then Matrix.of ![![1, 0], ![1, 1]] else Matrix.of ![![0, 1], ![-1, 1]]

lemma cnnComplexityCounterexamplePatches_def :
    cnnComplexityCounterexamplePatches =
      fun k ↦ if k = 0 then Matrix.of ![![1, 0], ![1, 1]] else Matrix.of ![![0, 1], ![-1, 1]] := by
  rfl

/-- At `n = 2, K = 2, h = 2` (`2 ≤ n`), the stacked patch matrix `M = stackPatches X` has
`M.rank = 2` and `(strictArrangements M).card = 8`, strictly exceeding the literal `n - 1`
expression `2 * 2 * (e * (2 - 1) / 2) ^ 2 = e ^ 2 < 8`. -/
theorem cnn_complexity_unrepaired_counterexample :
    let M := stackPatches cnnComplexityCounterexamplePatches
    2 ≤ (2 : ℕ) ∧ M.rank = 2 ∧ (strictArrangements M).card = 8 ∧
      2 * (M.rank : ℝ) * (Real.exp 1 * (((2 : ℕ) - 1 : ℝ) / (M.rank : ℝ))) ^ M.rank =
        Real.exp 1 ^ 2 ∧
      2 * (M.rank : ℝ) * (Real.exp 1 * (((2 : ℕ) - 1 : ℝ) / (M.rank : ℝ))) ^ M.rank <
        ((strictArrangements M).card : ℝ) := by
  intro M
  let idx₀ : Fin (2 * 2) := finProdFinEquiv (0, 0)
  let idx₁ : Fin (2 * 2) := finProdFinEquiv (1, 0)
  let idx₂ : Fin (2 * 2) := finProdFinEquiv (0, 1)
  let idx₃ : Fin (2 * 2) := finProdFinEquiv (1, 1)
  have hM00 : M idx₀ 0 = 1 ∧ M idx₀ 1 = 0 := by
    simp [M, idx₀, cnnComplexityCounterexamplePatches]
  have hM10 : M idx₁ 0 = 1 ∧ M idx₁ 1 = 1 := by
    simp [M, idx₁, cnnComplexityCounterexamplePatches]
  have hM01 : M idx₂ 0 = 0 ∧ M idx₂ 1 = 1 := by
    simp [M, idx₂, cnnComplexityCounterexamplePatches]
  have hM11 : M idx₃ 0 = -1 ∧ M idx₃ 1 = 1 := by
    simp [M, idx₃, cnnComplexityCounterexamplePatches]
  have hrank_le : M.rank ≤ 2 := rank_stackPatches_le cnnComplexityCounterexamplePatches
  have hrank_ge : 2 ≤ M.rank := by
    let P : Matrix (Fin 2) (Fin (2 * 2)) ℝ :=
      Matrix.of fun r c ↦ if (r = 0 ∧ c = idx₀) ∨ (r = 1 ∧ c = idx₂) then 1 else 0
    have hPM : P * M = 1 := by
      ext r j
      fin_cases r <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, hM00.1, hM00.2, hM01.1, hM01.2]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      rw [Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
        Module.finrank_fin_fun]
    simpa [h1, hPM] using Matrix.rank_mul_le_right P M
  have hrank : M.rank = 2 := le_antisymm hrank_le hrank_ge
  have hval : ∀ (a b : ℝ),
      let z := M.toEuclideanLin (WithLp.toLp 2 ![a, b])
      z.ofLp idx₀ = a ∧ z.ofLp idx₁ = a + b ∧ z.ofLp idx₂ = b ∧ z.ofLp idx₃ = -a + b := by
    intro a b z
    have hf : ∀ idx, z.ofLp idx = M idx 0 * a + M idx 1 * b := fun idx ↦ by
      change (M.mulVec ![a, b]) idx = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hf]
    · rw [hM00.1, hM00.2]; ring
    · rw [hM10.1, hM10.2]; ring
    · rw [hM01.1, hM01.2]; ring
    · rw [hM11.1, hM11.2]; ring
  have hall_idx : ∀ idx : Fin (2 * 2), idx = idx₀ ∨ idx = idx₁ ∨ idx = idx₂ ∨ idx = idx₃ :=
    fun idx ↦ by
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
      fin_cases i <;> fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hidx01 : idx₀ ≠ idx₁ := fun h ↦ by have := finProdFinEquiv.injective h; simp at this
  have hidx02 : idx₀ ≠ idx₂ := fun h ↦ by have := finProdFinEquiv.injective h; simp at this
  have hidx03 : idx₀ ≠ idx₃ := fun h ↦ by have := finProdFinEquiv.injective h; simp at this
  have hidx12 : idx₁ ≠ idx₂ := fun h ↦ by have := finProdFinEquiv.injective h; simp at this
  have hidx13 : idx₁ ≠ idx₃ := fun h ↦ by have := finProdFinEquiv.injective h; simp at this
  have hidx23 : idx₂ ≠ idx₃ := fun h ↦ by have := finProdFinEquiv.injective h; simp at this
  have hmem_of : ∀ (S : Finset (Fin (2 * 2))) (a b : ℝ),
      (0 < a ∧ idx₀ ∈ S ∨ a < 0 ∧ idx₀ ∉ S) →
      (0 < a + b ∧ idx₁ ∈ S ∨ a + b < 0 ∧ idx₁ ∉ S) →
      (0 < b ∧ idx₂ ∈ S ∨ b < 0 ∧ idx₂ ∉ S) →
      (0 < -a + b ∧ idx₃ ∈ S ∨ -a + b < 0 ∧ idx₃ ∉ S) →
      S ∈ strictArrangements M := by
    have to_cond : ∀ {x : ℝ} {i : Fin (2 * 2)} {S : Finset (Fin (2 * 2))},
        (0 < x ∧ i ∈ S ∨ x < 0 ∧ i ∉ S) → x ≠ 0 ∧ (i ∈ S ↔ 0 < x) := fun h ↦ by
      rcases h with ⟨hp, hi⟩ | ⟨hn, hi⟩
      · exact ⟨hp.ne', iff_of_true hi hp⟩
      · exact ⟨hn.ne, iff_of_false hi hn.not_gt⟩
    intro S a b h0 h1 h2 h3
    refine (mem_strictArrangements_iff M S).mpr ⟨WithLp.toLp 2 ![a, b], fun idx ↦ ?_⟩
    obtain ⟨z0, z1, z2, z3⟩ := hval a b
    rcases hall_idx idx with rfl | rfl | rfl | rfl
    · rw [z0]; exact to_cond h0
    · rw [z1]; exact to_cond h1
    · rw [z2]; exact to_cond h2
    · rw [z3]; exact to_cond h3
  let S_of : Fin 8 → Finset (Fin (2 * 2)) := fun k ↦ match k with
    | 0 => {idx₀, idx₁, idx₂}
    | 1 => {idx₀, idx₁, idx₂, idx₃}
    | 2 => {idx₁, idx₂, idx₃}
    | 3 => {idx₂, idx₃}
    | 4 => {idx₃}
    | 5 => ∅
    | 6 => {idx₀}
    | 7 => {idx₀, idx₁}
  have hpos : ∀ {x : ℝ} {i : Fin (2 * 2)} {S : Finset (Fin (2 * 2))},
      0 < x → i ∈ S → (0 < x ∧ i ∈ S ∨ x < 0 ∧ i ∉ S) := fun hx hi ↦ Or.inl ⟨hx, hi⟩
  have hneg : ∀ {x : ℝ} {i : Fin (2 * 2)} {S : Finset (Fin (2 * 2))},
      x < 0 → i ∉ S → (0 < x ∧ i ∈ S ∨ x < 0 ∧ i ∉ S) := fun hx hi ↦ Or.inr ⟨hx, hi⟩
  have hS_mem : ∀ k : Fin 8, S_of k ∈ strictArrangements M := by
    have hnot : ∀ {i j : Fin (2 * 2)} {S : Finset (Fin (2 * 2))},
        i ≠ j → i ∉ S → i ∉ insert j S := fun hij hi ↦ by simp [hij, hi]
    intro k; fin_cases k
    · exact hmem_of {idx₀, idx₁, idx₂} 2 1
        (hpos (by norm_num) (by simp)) (hpos (by norm_num) (by simp))
        (hpos (by norm_num) (by simp))
        (hneg (by norm_num) (hnot hidx03.symm (hnot hidx13.symm (by simp [hidx23.symm]))))
    · exact hmem_of {idx₀, idx₁, idx₂, idx₃} 1 2
        (hpos (by norm_num) (by simp)) (hpos (by norm_num) (by simp))
        (hpos (by norm_num) (by simp)) (hpos (by norm_num) (by simp))
    · exact hmem_of {idx₁, idx₂, idx₃} (-1) 2
        (hneg (by norm_num) (hnot hidx01 (hnot hidx02 (by simp [hidx03]))))
        (hpos (by norm_num) (by simp))
        (hpos (by norm_num) (by simp)) (hpos (by norm_num) (by simp))
    · exact hmem_of {idx₂, idx₃} (-2) 1
        (hneg (by norm_num) (hnot hidx02 (by simp [hidx03])))
        (hneg (by norm_num) (hnot hidx12 (by simp [hidx13])))
        (hpos (by norm_num) (by simp)) (hpos (by norm_num) (by simp))
    · exact hmem_of {idx₃} (-2) (-1)
        (hneg (by norm_num) (by simp [hidx03]))
        (hneg (by norm_num) (by simp [hidx13]))
        (hneg (by norm_num) (by simp [hidx23]))
        (hpos (by norm_num) (by simp))
    · exact hmem_of ∅ (-1) (-2)
        (hneg (by norm_num) (by simp)) (hneg (by norm_num) (by simp))
        (hneg (by norm_num) (by simp)) (hneg (by norm_num) (by simp))
    · exact hmem_of {idx₀} 1 (-2)
        (hpos (by norm_num) (by simp))
        (hneg (by norm_num) (by simp [hidx01.symm]))
        (hneg (by norm_num) (by simp [hidx02.symm]))
        (hneg (by norm_num) (by simp [hidx03.symm]))
    · exact hmem_of {idx₀, idx₁} 2 (-1)
        (hpos (by norm_num) (by simp)) (hpos (by norm_num) (by simp))
        (hneg (by norm_num) (hnot hidx02.symm (by simp [hidx12.symm])))
        (hneg (by norm_num) (hnot hidx03.symm (by simp [hidx13.symm])))
  have hS_inj : Function.Injective S_of := fun a b hab ↦ by
    have hc := congrArg (fun S ↦ (idx₀ ∈ S, idx₁ ∈ S, idx₂ ∈ S, idx₃ ∈ S)) hab
    simp only [S_of] at hc
    fin_cases a <;> fin_cases b <;> first | rfl |
      (exfalso; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        hidx01, hidx02, hidx03, hidx12, hidx13, hidx23, hidx01.symm, hidx02.symm, hidx03.symm,
        hidx12.symm, hidx13.symm, hidx23.symm, or_self, or_false, or_true,
        Prod.mk.injEq, eq_iff_iff, iff_true, iff_false, not_true_eq_false,
        and_self, and_true, and_false] at hc)
  have hcard_ge : 8 ≤ (strictArrangements M).card := by
    let f : Fin 8 → strictArrangements M := fun k ↦ ⟨S_of k, hS_mem k⟩
    have hf : Function.Injective f := fun a b hab ↦ hS_inj (congrArg Subtype.val hab)
    simpa using Fintype.card_le_of_injective f hf
  have hcard_le : (strictArrangements M).card ≤ 8 := by
    simpa [Finset.sum_range_succ] using
      card_strictArrangements_le_sum_choose (by decide) (by decide) M hrank_le
  have hcard : (strictArrangements M).card = 8 := le_antisymm hcard_le hcard_ge
  have hexp :
      2 * (M.rank : ℝ) * (Real.exp 1 * (((2 : ℕ) - 1 : ℝ) / (M.rank : ℝ))) ^ M.rank =
        Real.exp 1 ^ 2 := by
    rw [hrank]; push_cast; ring
  have hexp_lt : Real.exp 1 ^ 2 < 8 := by
    have he1 := Real.exp_one_lt_d9
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  refine ⟨le_rfl, hrank, hcard, hexp, ?_⟩
  rw [hexp, hcard]; exact_mod_cast hexp_lt

end Papers.arxiv_2103_01499
