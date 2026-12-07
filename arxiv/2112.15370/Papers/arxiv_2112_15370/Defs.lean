module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.VandermondeQuotient

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Degree Parameters and Generic Subresultant Vandermonde Quotients

This module formalizes the degree parameters, row-block equivalences, numerator evaluation matrix,
and universal multivariate Vandermonde quotient underlying the root-based definition of
multi-polynomial subresultants from Hoon Hong and Jing Yang, *Subresultant of several univariate
polynomials* (`arXiv:2112.15370v4`), under standard Lean axioms:

- **Degree parameters**: `deltaZero` ($\delta_0$) and `subresultantEpsilon` ($\varepsilon$),
  governing the leading-coefficient power and degree bound of the $\delta$-th subresultant
  polynomial $S_\delta(F)$ for $F = (F_0, F_1, \dots, F_t)$.
- **Row-block equivalences**: `finSigmaEquiv`, `subresRowEquiv`, and `subresNumRowEquiv`, together
  with block-injection and underlying-index characterizations.
- **Generic Vandermonde quotient**: `subresRowPolys`, the $(d_0 + 1) \times (d_0 + 1)$ numerator
  matrix `subresNumMatrix`, and the universal symmetric Vandermonde quotient
  `subresVandermondeQuot` in `MvPolynomial (Fin d₀) R[X]`, together with its determinant identity
  against the Vandermonde determinant, symmetry, base-change functoriality, vanishing for
  $\delta_0 < 0$, degree bound $\deg_X < \varepsilon$, and specialization at $\delta = 0$.

## Main declarations

- `Papers.arxiv_2112_15370.deltaZero`, `Papers.arxiv_2112_15370.subresultantEpsilon`:
  degree parameters $\delta_0$ and $\varepsilon$ and their order/arithmetic characterizations.
- `Papers.arxiv_2112_15370.finSigmaEquiv`, `Papers.arxiv_2112_15370.subresRowEquiv`,
  `Papers.arxiv_2112_15370.subresNumRowEquiv`: row-block indexing equivalences.
- `Papers.arxiv_2112_15370.subresRowPolys`, `Papers.arxiv_2112_15370.subresNumMatrix`,
  `Papers.arxiv_2112_15370.subresVandermondeQuot`: universal Vandermonde quotient and numerator
  matrix in root indeterminates.
- `Papers.arxiv_2112_15370.subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix`,
  `Papers.arxiv_2112_15370.isSymmetric_subresVandermondeQuot`,
  `Papers.arxiv_2112_15370.map_subresVandermondeQuot`,
  `Papers.arxiv_2112_15370.subresVandermondeQuot_eq_zero_of_deltaZero_neg`,
  `Papers.arxiv_2112_15370.natDegree_eval_subresVandermondeQuot_lt`,
  `Papers.arxiv_2112_15370.eval_subresVandermondeQuot_zero`: structural properties of the
  generic subresultant Vandermonde quotient.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : multi-polynomial subresultants in terms of roots.
- : standing tuple notation $F = (F_0, F_1, \dots, F_t)$, $d_i = \deg F_i$,
  roots $\alpha_1, \dots, \alpha_{d_0}$ of $F_0$, and $|\delta| \le d_0$.
- : `deltaZero`, `subresultantEpsilon`, `subresNumMatrix`, and
  `subresVandermondeQuot` (polynomial exact-division remark).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Degree parameters -/

/-- The leading-coefficient exponent $\delta_0 = \max(\delta_1 + d_1 - d_0, \dots,
\delta_t + d_t - d_0, 1 - |\delta|)$ in the root-based definition of the $\delta$-th
subresultant polynomial of $F = (F_0, \dots, F_t)$. -/
def deltaZero {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) : ℤ :=
  Finset.fold max (1 - ∑ i : Fin t, (δ i : ℤ))
    (fun i : Fin t ↦ (δ i : ℤ) + ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ))
    Finset.univ

/-- The row-count parameter $\varepsilon = 1 + d_0 - |\delta|$ in the root-based definition of
the $\delta$-th subresultant polynomial of $F = (F_0, \dots, F_t)$. -/
def subresultantEpsilon {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) : ℕ :=
  1 + (F 0).natDegree - ∑ i : Fin t, δ i

private lemma le_fold_max_init {ι : Type*} (s : Finset ι) (b : ℤ) (f : ι → ℤ) :
    b ≤ Finset.fold max b f s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private lemma le_fold_max_of_mem {ι : Type*} {s : Finset ι} (b : ℤ) (f : ι → ℤ)
    {i : ι} (hi : i ∈ s) : f i ≤ Finset.fold max b f s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact le_max_left _ _
    · exact le_trans (ih hi') (le_max_right _ _)

private lemma fold_max_le_iff {ι : Type*} (s : Finset ι) (b c : ℤ) (f : ι → ℤ) :
    Finset.fold max b f s ≤ c ↔ b ≤ c ∧ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    refine ⟨?_, ?_⟩
    · rintro ⟨hac, hbc, hsc⟩
      refine ⟨hbc, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hac
      · exact hsc i hi'
    · rintro ⟨hbc, hsc⟩
      exact ⟨hsc a (Finset.mem_insert_self a s), hbc,
        fun i hi ↦ hsc i (Finset.mem_insert_of_mem hi)⟩

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) :
    deltaZero F δ =
      Finset.fold max (1 - ∑ i : Fin t, (δ i : ℤ))
        (fun i : Fin t ↦ (δ i : ℤ) + ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ))
        Finset.univ :=
  rfl

/-- Lower bound $1 - |\delta| \le \delta_0$ on `deltaZero`. -/
theorem le_deltaZero_one_sub_sum {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) :
    1 - ∑ i : Fin t, (δ i : ℤ) ≤ deltaZero F δ :=
  le_fold_max_init Finset.univ _ _

/-- Lower bound $\delta_i + \deg F_{i+1} - \deg F_0 \le \delta_0$ for each $i$. -/
theorem le_deltaZero_succ {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (i : Fin t) :
    (δ i : ℤ) + ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ) ≤ deltaZero F δ :=
  le_fold_max_of_mem _ _ (Finset.mem_univ i)

/-- Upper-bound characterization of `deltaZero`. -/
theorem deltaZero_le_iff {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (m : ℤ) :
    deltaZero F δ ≤ m ↔
      (1 - ∑ i : Fin t, (δ i : ℤ) ≤ m) ∧
        ∀ i : Fin t, (δ i : ℤ) + ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ) ≤ m := by
  rw [deltaZero_def, fold_max_le_iff]
  simp

/-- Simplification of `deltaZero` at $\delta = 0$. -/
theorem deltaZero_zero {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X]) :
    deltaZero F 0 =
      Finset.fold max 1
        (fun i : Fin t ↦ ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ))
        Finset.univ := by
  apply le_antisymm
  · rw [deltaZero_le_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa using le_fold_max_init Finset.univ (1 : ℤ)
        (fun i : Fin t ↦ ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ))
    · simpa using le_fold_max_of_mem (1 : ℤ)
        (fun i : Fin t ↦ ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ))
        (Finset.mem_univ i)
  · rw [fold_max_le_iff]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · simpa using le_deltaZero_one_sub_sum F 0
    · simpa using le_deltaZero_succ F 0 i

/-- At $\delta = 0$, the exponent $\delta_0$ satisfies $1 \le \delta_0$. -/
theorem one_le_deltaZero_zero {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X]) :
    1 ≤ deltaZero F 0 := by
  simpa using le_deltaZero_one_sub_sum F 0

/-- Definitional unfolding of `subresultantEpsilon`. -/
theorem subresultantEpsilon_def {R : Type*} [Semiring R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) :
    subresultantEpsilon F δ = 1 + (F 0).natDegree - ∑ i : Fin t, δ i :=
  rfl

/-- Partition identity $|\delta| + \varepsilon = 1 + d_0$ when $|\delta| \le d_0$. -/
theorem sum_add_subresultantEpsilon {R : Type*} [Semiring R] {t : ℕ}
    {F : Fin (t + 1) → R[X]} {δ : Fin t → ℕ} (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (∑ i : Fin t, δ i) + subresultantEpsilon F δ = 1 + (F 0).natDegree := by
  dsimp [subresultantEpsilon]
  omega

/-- Positivity $1 \le \varepsilon$ when $|\delta| \le d_0$. -/
theorem one_le_subresultantEpsilon {R : Type*} [Semiring R] {t : ℕ}
    {F : Fin (t + 1) → R[X]} {δ : Fin t → ℕ} (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    1 ≤ subresultantEpsilon F δ := by
  dsimp [subresultantEpsilon]
  omega

/-! ### Row-block equivalences -/

/-- Canonical equivalence flattening a dependent family of finite types `Fin (δ i)` indexed by
`i : Fin t` into `Fin (∑ i : Fin t, δ i)`. -/
def finSigmaEquiv : {t : ℕ} → (δ : Fin t → ℕ) → (Σ i : Fin t, Fin (δ i)) ≃ Fin (∑ i : Fin t, δ i)
  | 0, _ =>
    { toFun := fun p ↦ Fin.elim0 p.1
      invFun := fun k ↦ Fin.elim0 k
      left_inv := fun p ↦ Fin.elim0 p.1
      right_inv := fun k ↦ Fin.elim0 k }
  | t + 1, δ =>
    let eHead : (Σ i : Fin (t + 1), Fin (δ i)) ≃ Fin (δ 0) ⊕ (Σ j : Fin t, Fin (δ j.succ)) :=
      { toFun := fun p ↦
          Fin.cases (motive := fun i ↦ Fin (δ i) → Fin (δ 0) ⊕ (Σ j : Fin t, Fin (δ j.succ)))
            Sum.inl (fun j r' ↦ Sum.inr ⟨j, r'⟩) p.1 p.2
        invFun := fun s ↦ match s with
          | Sum.inl r => ⟨0, r⟩
          | Sum.inr ⟨j, r⟩ => ⟨j.succ, r⟩
        left_inv := fun ⟨i, r⟩ ↦ by
          dsimp only
          revert r
          refine Fin.cases ?_ ?_ i
          · intro r; simp only [Fin.cases_zero]
          · intro j r; simp only [Fin.cases_succ]
        right_inv := fun s ↦ by rcases s with _ | ⟨_, _⟩ <;> rfl }
    (eHead.trans (Equiv.sumCongr (Equiv.refl (Fin (δ 0))) (finSigmaEquiv (fun j ↦ δ j.succ)))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ δ).symm))

/-- Evaluation of `finSigmaEquiv` at head block index `0`. -/
theorem finSigmaEquiv_zero_index {t : ℕ} (δ : Fin (t + 1) → ℕ) (r : Fin (δ 0)) :
    finSigmaEquiv δ ⟨0, r⟩ =
      finCongr (Fin.sum_univ_succ δ).symm (Fin.castAdd (∑ j : Fin t, δ j.succ) r) :=
  rfl

/-- Evaluation of `finSigmaEquiv` at successor block index `i.succ`. -/
theorem finSigmaEquiv_succ_index {t : ℕ} (δ : Fin (t + 1) → ℕ)
    (i : Fin t) (r : Fin (δ i.succ)) :
    finSigmaEquiv δ ⟨i.succ, r⟩ =
      finCongr (Fin.sum_univ_succ δ).symm
        (Fin.natAdd (δ 0) (finSigmaEquiv (fun j ↦ δ j.succ) ⟨i, r⟩)) :=
  rfl

/-- Equivalence splitting the $d_0$ rows of the Vandermonde quotient evaluation matrix into
the $|\delta|$ polynomial-multiple rows and the $d_0 - |\delta|$ degree-shift rows. -/
def subresRowEquiv {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀) :
    (Σ i : Fin t, Fin (δ i)) ⊕ Fin (d₀ - ∑ i : Fin t, δ i) ≃ Fin d₀ :=
  ((Equiv.sumCongr (finSigmaEquiv δ) (Equiv.refl (Fin (d₀ - ∑ i : Fin t, δ i)))).trans
    finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hδ))

/-- Equivalence splitting the $d_0 + 1$ rows of the numerator matrix in the root-based
subresultant definition into the $|\delta|$ polynomial-multiple rows and the
$1 + d_0 - |\delta|$ Vandermonde-tail rows. -/
def subresNumRowEquiv {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀) :
    (Σ i : Fin t, Fin (δ i)) ⊕ Fin (1 + d₀ - ∑ i : Fin t, δ i) ≃ Fin (d₀ + 1) :=
  ((Equiv.sumCongr (finSigmaEquiv δ) (Equiv.refl (Fin (1 + d₀ - ∑ i : Fin t, δ i)))).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- Evaluation of `subresRowEquiv` on the left polynomial-multiple block. -/
theorem subresRowEquiv_inl {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (p : Σ i : Fin t, Fin (δ i)) :
    subresRowEquiv δ hδ (Sum.inl p) =
      finCongr (Nat.add_sub_of_le hδ) (Fin.castAdd (d₀ - ∑ i : Fin t, δ i) (finSigmaEquiv δ p)) :=
  rfl

/-- Evaluation of `subresRowEquiv` on the right degree-shift block. -/
theorem subresRowEquiv_inr {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (r : Fin (d₀ - ∑ i : Fin t, δ i)) :
    subresRowEquiv δ hδ (Sum.inr r) =
      finCongr (Nat.add_sub_of_le hδ) (Fin.natAdd (∑ i : Fin t, δ i) r) :=
  rfl

/-- Evaluation of `subresNumRowEquiv` on the left polynomial-multiple block. -/
theorem subresNumRowEquiv_inl {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (p : Σ i : Fin t, Fin (δ i)) :
    subresNumRowEquiv δ hδ (Sum.inl p) =
      finCongr (by omega) (Fin.castAdd (1 + d₀ - ∑ i : Fin t, δ i) (finSigmaEquiv δ p)) :=
  rfl

/-- Evaluation of `subresNumRowEquiv` on the right Vandermonde-tail block. -/
theorem subresNumRowEquiv_inr {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (r : Fin (1 + d₀ - ∑ i : Fin t, δ i)) :
    subresNumRowEquiv δ hδ (Sum.inr r) =
      finCongr (by omega) (Fin.natAdd (∑ i : Fin t, δ i) r) :=
  rfl

/-- Underlying natural-number index of `subresRowEquiv` on the left block. -/
@[simp, grind =]
theorem subresRowEquiv_inl_val {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (p : Σ i : Fin t, Fin (δ i)) :
    (subresRowEquiv δ hδ (Sum.inl p)).1 = (finSigmaEquiv δ p).1 :=
  rfl

/-- Underlying natural-number index of `subresRowEquiv` on the right block. -/
@[simp, grind =]
theorem subresRowEquiv_inr_val {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (r : Fin (d₀ - ∑ i : Fin t, δ i)) :
    (subresRowEquiv δ hδ (Sum.inr r)).1 = (∑ i : Fin t, δ i) + r.1 :=
  rfl

/-- Underlying natural-number index of `subresNumRowEquiv` on the left block. -/
@[simp, grind =]
theorem subresNumRowEquiv_inl_val {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (p : Σ i : Fin t, Fin (δ i)) :
    (subresNumRowEquiv δ hδ (Sum.inl p)).1 = (finSigmaEquiv δ p).1 :=
  rfl

/-- Underlying natural-number index of `subresNumRowEquiv` on the right block. -/
@[simp, grind =]
theorem subresNumRowEquiv_inr_val {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i : Fin t, δ i ≤ d₀)
    (r : Fin (1 + d₀ - ∑ i : Fin t, δ i)) :
    (subresNumRowEquiv δ hδ (Sum.inr r)).1 = (∑ i : Fin t, δ i) + r.1 :=
  rfl

/-! ### Generic Vandermonde quotient and numerator determinant -/

/-- The $d_0$-tuple of univariate polynomials in `Polynomial R[X]` whose Vandermonde quotient
equals the polynomial quotient in the root-based definition of $S_\delta(F)$. -/
noncomputable def subresRowPolys {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    Fin (F 0).natDegree → Polynomial R[X] :=
  fun row ↦
    match (subresRowEquiv δ hδ).symm row with
    | Sum.inl ⟨i, r⟩ => (F i.succ).map Polynomial.C * Polynomial.X ^ r.1
    | Sum.inr r => Polynomial.C Polynomial.X * Polynomial.X ^ r.1 - Polynomial.X ^ (r.1 + 1)

/-- Definitional unfolding of `subresRowPolys`. -/
theorem subresRowPolys_def {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresRowPolys F δ hδ =
      fun row ↦
        match (subresRowEquiv δ hδ).symm row with
        | Sum.inl ⟨i, r⟩ => (F i.succ).map Polynomial.C * Polynomial.X ^ r.1
        | Sum.inr r => Polynomial.C Polynomial.X * Polynomial.X ^ r.1 - Polynomial.X ^ (r.1 + 1) :=
  rfl

/-- Evaluation of `subresRowPolys` on a polynomial-multiple row index. -/
theorem subresRowPolys_inl {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (i : Fin t) (r : Fin (δ i)) :
    subresRowPolys F δ hδ (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) =
      (F i.succ).map Polynomial.C * Polynomial.X ^ r.1 := by
  simp [subresRowPolys]

/-- Evaluation of `subresRowPolys` on a degree-shift row index. -/
theorem subresRowPolys_inr {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    (r : Fin ((F 0).natDegree - ∑ i : Fin t, δ i)) :
    subresRowPolys F δ hδ (subresRowEquiv δ hδ (Sum.inr r)) =
      Polynomial.C Polynomial.X * Polynomial.X ^ r.1 - Polynomial.X ^ (r.1 + 1) := by
  simp [subresRowPolys]

/-- The $(d_0 + 1) \times (d_0 + 1)$ numerator matrix in the root-based definition of
$S_\delta(F)$ over `MvPolynomial (Fin d₀) R[X]`. -/
noncomputable def subresNumMatrix {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    Matrix (Fin ((F 0).natDegree + 1)) (Fin ((F 0).natDegree + 1))
      (MvPolynomial (Fin (F 0).natDegree) R[X]) :=
  Matrix.of fun row col ↦
    match (subresNumRowEquiv δ hδ).symm row with
    | Sum.inl ⟨i, r⟩ =>
      Fin.lastCases 0
        (fun c ↦ MvPolynomial.X c ^ r.1 *
          Polynomial.aeval (MvPolynomial.X c) ((F i.succ).map Polynomial.C))
        col
    | Sum.inr r =>
      Fin.lastCases (MvPolynomial.C (Polynomial.X ^ r.1))
        (fun c ↦ MvPolynomial.X c ^ r.1)
        col

/-- Definitional unfolding of `subresNumMatrix`. -/
theorem subresNumMatrix_def {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresNumMatrix F δ hδ =
      Matrix.of fun row col ↦
        match (subresNumRowEquiv δ hδ).symm row with
        | Sum.inl ⟨i, r⟩ =>
          Fin.lastCases 0
            (fun c ↦ MvPolynomial.X c ^ r.1 *
              Polynomial.aeval (MvPolynomial.X c) ((F i.succ).map Polynomial.C))
            col
        | Sum.inr r =>
          Fin.lastCases (MvPolynomial.C (Polynomial.X ^ r.1))
            (fun c ↦ MvPolynomial.X c ^ r.1)
            col :=
  rfl

/-- Entrywise evaluation of `subresNumMatrix`. -/
@[simp, grind =]
theorem subresNumMatrix_apply {R : Type*} [CommRing R] {t : ℕ} (F : Fin (t + 1) → R[X])
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    (row col : Fin ((F 0).natDegree + 1)) :
    subresNumMatrix F δ hδ row col =
      match (subresNumRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        Fin.lastCases 0
          (fun c ↦ MvPolynomial.X c ^ r.1 *
            Polynomial.aeval (MvPolynomial.X c) ((F i.succ).map Polynomial.C))
          col
      | Sum.inr r =>
        Fin.lastCases (MvPolynomial.C (Polynomial.X ^ r.1))
          (fun c ↦ MvPolynomial.X c ^ r.1)
          col :=
  rfl

/-- The generic symmetric polynomial quotient $Q_\delta(F) \in R[X][\alpha_1, \dots, \alpha_{d_0}]$
obtained by dividing the numerator determinant by the Vandermonde determinant. -/
noncomputable def subresVandermondeQuot {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    MvPolynomial (Fin (F 0).natDegree) R[X] :=
  Polynomial.vandermondeQuot (subresRowPolys F δ hδ)

/-- Definitional unfolding of `subresVandermondeQuot`. -/
theorem subresVandermondeQuot_def {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresVandermondeQuot F δ hδ = Polynomial.vandermondeQuot (subresRowPolys F δ hδ) :=
  rfl

private theorem det_subresNumMatrix_eq_det_bialternantMatrix {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (subresNumMatrix F δ hδ).det = (TauCeti.bialternantMatrix (subresRowPolys F δ hδ)).det := by
  set d₀ : ℕ := (F 0).natDegree
  set m : ℕ := ∑ i : Fin t, δ i
  set k : ℕ := d₀ - m
  have hmk : m + k = d₀ := Nat.add_sub_of_le hδ
  have hmk1 : m + k + 1 = d₀ + 1 := by omega
  let eCol : Fin (m + k) ≃ Fin d₀ := finCongr hmk
  let eRow1 : Fin (m + k + 1) ≃ Fin (d₀ + 1) := finCongr hmk1
  let U : Matrix (Fin m) (Fin (m + k)) (MvPolynomial (Fin d₀) R[X]) :=
    Matrix.of fun u c ↦
      let p := (finSigmaEquiv δ).symm u
      MvPolynomial.X (eCol c) ^ p.2.1 *
        Polynomial.aeval (MvPolynomial.X (eCol c)) ((F p.1.succ).map Polynomial.C)
  let V : Matrix (Fin (k + 1)) (Fin (m + k)) (MvPolynomial (Fin d₀) R[X]) :=
    Matrix.of fun r c ↦ MvPolynomial.X (eCol c) ^ r.1
  let x : MvPolynomial (Fin d₀) R[X] := MvPolynomial.C Polynomial.X
  have hblock :
      subresNumMatrix F δ hδ =
        (Matrix.blockVandermondeMatrix U V x).submatrix eRow1.symm eRow1.symm := by
    ext row col
    rw [Matrix.submatrix_apply, subresNumMatrix_apply, Matrix.blockVandermondeMatrix_apply]
    obtain ⟨s, hs⟩ := (subresNumRowEquiv δ hδ).surjective row
    subst hs
    rcases s with ⟨i, r⟩ | r
    · have hrow_eq :
          eRow1.symm (subresNumRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) =
            Fin.castAdd (k + 1) (finSigmaEquiv δ ⟨i, r⟩) := by
        apply eRow1.injective
        rw [Equiv.apply_symm_apply, subresNumRowEquiv_inl]
        ext
        simp [eRow1, m, k]
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [hrow_eq, Fin.append_left]
      refine Fin.lastCases ?_ (fun c ↦ ?_) col
      · have hcol_eq : eRow1.symm (Fin.last d₀) = Fin.last (m + k) := by
          apply eRow1.injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [eRow1]
        rw [Fin.lastCases_last, hcol_eq, Fin.snoc_last]
      · have hcol_eq : eRow1.symm c.castSucc = (eCol.symm c).castSucc := by
          apply eRow1.injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [eRow1, eCol]
        rw [Fin.lastCases_castSucc]
        dsimp only [U]
        rw [hcol_eq, Fin.snoc_castSucc, Matrix.of_apply, Equiv.symm_apply_apply]
        dsimp only
        rw [Equiv.apply_symm_apply]
    · let hr' : Fin (k + 1) := finCongr (by omega) r
      have hrow_eq :
          eRow1.symm (subresNumRowEquiv δ hδ (Sum.inr r)) = Fin.natAdd m hr' := by
        apply eRow1.injective
        rw [Equiv.apply_symm_apply, subresNumRowEquiv_inr]
        ext
        simp [eRow1, hr', m, k]
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [hrow_eq, Fin.append_right]
      refine Fin.lastCases ?_ (fun c ↦ ?_) col
      · have hcol_eq : eRow1.symm (Fin.last d₀) = Fin.last (m + k) := by
          apply eRow1.injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [eRow1]
        rw [Fin.lastCases_last, hcol_eq, Fin.snoc_last]
        dsimp only [x]
        rw [← map_pow]
        simp [hr']
      · have hcol_eq : eRow1.symm c.castSucc = (eCol.symm c).castSucc := by
          apply eRow1.injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [eRow1, eCol]
        rw [Fin.lastCases_castSucc]
        dsimp only [V]
        rw [hcol_eq, Fin.snoc_castSucc]
        simp [hr']
  have helim :
      TauCeti.bialternantMatrix (subresRowPolys F δ hδ) =
        (Matrix.elimVandermondeMatrix U V x).submatrix eCol.symm eCol.symm := by
    ext row col
    rw [Matrix.submatrix_apply, TauCeti.bialternantMatrix_apply, Matrix.elimVandermondeMatrix_apply]
    obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
    subst hs
    rcases s with ⟨i, r⟩ | r
    · have hrow_eq :
          eCol.symm (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) =
            Fin.castAdd k (finSigmaEquiv δ ⟨i, r⟩) := by
        apply eCol.injective
        rw [Equiv.apply_symm_apply, subresRowEquiv_inl]
      rw [subresRowPolys_inl, hrow_eq, Fin.append_left]
      dsimp only [U]
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
      dsimp only
      rw [Equiv.apply_symm_apply, map_mul, map_pow, Polynomial.aeval_X, mul_comm]
    · let hr' : Fin k := r
      have hrow_eq :
          eCol.symm (subresRowEquiv δ hδ (Sum.inr r)) = Fin.natAdd m hr' := by
        apply eCol.injective
        rw [Equiv.apply_symm_apply, subresRowEquiv_inr]
      rw [subresRowPolys_inr, hrow_eq, Fin.append_right]
      simp [V, x, hr', pow_succ]
  rw [hblock, helim, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockVandermondeMatrix]

/-- Universal Vandermonde divisibility for the subresultant numerator matrix: multiplying
`subresVandermondeQuot F δ hδ` by the generic Vandermonde determinant equals
`(subresNumMatrix F δ hδ).det`. -/
theorem subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix {R : Type*} [CommRing R]
    {t : ℕ} (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresVandermondeQuot F δ hδ *
        (Matrix.vandermonde
          (MvPolynomial.X : Fin (F 0).natDegree → MvPolynomial (Fin (F 0).natDegree) R[X])).det =
      (subresNumMatrix F δ hδ).det := by
  rw [subresVandermondeQuot_def, Polynomial.vandermondeQuot_mul_det_vandermonde,
    det_subresNumMatrix_eq_det_bialternantMatrix]

/-- Symmetry of `subresVandermondeQuot F δ hδ` in the root variables $\alpha_1, \dots,
\alpha_{d_0}$. -/
theorem isSymmetric_subresVandermondeQuot {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (subresVandermondeQuot F δ hδ).IsSymmetric :=
  Polynomial.isSymmetric_vandermondeQuot (subresRowPolys F δ hδ)

private theorem rename_orderIso_vandermondeQuot {B : Type*} [CommRing B] {m n : ℕ}
    (e : Fin m ≃o Fin n) (p : Fin m → B[X]) :
    MvPolynomial.rename e.toEquiv (Polynomial.vandermondeQuot p) =
      Polynomial.vandermondeQuot (p ∘ e.symm.toEquiv) := by
  refine Polynomial.eq_vandermondeQuot_of_mul_det_vandermonde_eq ?_
  have hvand :
      (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det =
        MvPolynomial.rename e.toEquiv
          (Matrix.vandermonde (MvPolynomial.X : Fin m → MvPolynomial (Fin m) B)).det := by
    symm
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, map_prod]
    refine Finset.prod_bij (fun i _ ↦ e i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h) (fun j _ ↦ ⟨e.symm j, Finset.mem_univ _, by simp⟩)
      fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_Ioi.mpr (e.lt_iff_lt.mpr (Finset.mem_Ioi.mp hj)))
      (fun _ _ _ _ h ↦ e.injective h)
      (fun k hk ↦ ⟨e.symm k, Finset.mem_Ioi.mpr (e.lt_iff_lt.mp (by simpa using hk)), by simp⟩)
      fun j _ ↦ ?_
    simp
  have heval :
      (TauCeti.bialternantMatrix (p ∘ e.symm.toEquiv)).det =
        MvPolynomial.rename e.toEquiv (TauCeti.bialternantMatrix p).det := by
    rw [AlgHom.map_det, ← Matrix.det_reindex_self e.toEquiv]
    congr 1
    refine Matrix.ext fun r c ↦ ?_
    change Polynomial.aeval (MvPolynomial.X c) (p (e.symm r)) =
      MvPolynomial.rename e.toEquiv (Polynomial.aeval (MvPolynomial.X (e.symm c)) (p (e.symm r)))
    induction p (e.symm r) using Polynomial.induction_on with
    | C b => simp
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
    | monomial k b _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Polynomial.aeval_X, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [show e.toEquiv (e.symm c) = c from e.apply_symm_apply c]
  rw [hvand, ← map_mul, Polynomial.vandermondeQuot_mul_det_vandermonde, heval]

/-- Compatibility of `subresVandermondeQuot` with coefficient-ring homomorphisms preserving
$\deg F_0$. -/
theorem map_subresVandermondeQuot {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {t : ℕ} (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    (hdeg : ((F 0).map φ).natDegree = (F 0).natDegree) :
    MvPolynomial.map (Polynomial.mapRingHom φ) (subresVandermondeQuot F δ hδ) =
      MvPolynomial.rename (finCongr hdeg)
        (subresVandermondeQuot (fun i ↦ (F i).map φ) δ (hdeg ▸ hδ)) := by
  let e : Fin ((F 0).map φ).natDegree ≃o Fin (F 0).natDegree :=
    { toEquiv := finCongr hdeg
      map_rel_iff' := Iff.rfl }
  rw [subresVandermondeQuot_def, subresVandermondeQuot_def, Polynomial.map_vandermondeQuot,
    rename_orderIso_vandermondeQuot e]
  congr 1
  ext row
  simp only [Function.comp_apply]
  obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
  subst hs
  rcases s with ⟨i, r⟩ | r
  · have hrow_eq :
        e.symm.toEquiv (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) =
          subresRowEquiv δ (hdeg ▸ hδ) (Sum.inl ⟨i, r⟩) := by
      ext
      simp [e, subresRowEquiv_inl]
    rw [subresRowPolys_inl, hrow_eq, subresRowPolys_inl]
    have hcomp : (Polynomial.mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ := by
      ext x
      simp
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_map, hcomp]
  · have hrow_eq :
        e.symm.toEquiv (subresRowEquiv δ hδ (Sum.inr r)) =
          subresRowEquiv δ (hdeg ▸ hδ) (Sum.inr (finCongr (by omega) r)) := by
      ext
      simp [e, subresRowEquiv_inr]
    rw [subresRowPolys_inr, hrow_eq, subresRowPolys_inr]
    simp [Polynomial.coe_mapRingHom]

/-- Vanishing of `subresVandermondeQuot` whenever $\delta_0 < 0$. -/
theorem subresVandermondeQuot_eq_zero_of_deltaZero_neg {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    (hneg : deltaZero F δ < 0) :
    subresVandermondeQuot F δ hδ = 0 := by
  have h1 : 1 - ∑ i : Fin t, (δ i : ℤ) < 0 :=
    lt_of_le_of_lt (le_deltaZero_one_sub_sum F δ) hneg
  have hcast : ∑ i : Fin t, (δ i : ℤ) = ((∑ i : Fin t, δ i : ℕ) : ℤ) := by
    push_cast
    rfl
  have hsum2 : 2 ≤ ∑ i : Fin t, δ i := by omega
  have hd0 : 2 ≤ (F 0).natDegree := le_trans hsum2 hδ
  rw [subresVandermondeQuot_def]
  refine Polynomial.vandermondeQuot_eq_zero_of_degree_lt (by omega) fun row ↦ ?_
  obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
  subst hs
  rcases s with ⟨i, r⟩ | r
  · rw [subresRowPolys_inl]
    have hsucc : (δ i : ℤ) + ((F i.succ).natDegree : ℤ) - ((F 0).natDegree : ℤ) < 0 :=
      lt_of_le_of_lt (le_deltaZero_succ F δ i) hneg
    have hdeg_lt : (F i.succ).natDegree + r.1 < (F 0).natDegree - 1 := by
      have hr : r.1 < δ i := r.2
      omega
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add
      (Polynomial.degree_map_le.trans Polynomial.degree_le_natDegree)
      (Polynomial.degree_X_pow_le r.1)) ?_
    exact_mod_cast hdeg_lt
  · rw [subresRowPolys_inr]
    have hr : r.1 < (F 0).natDegree - ∑ i : Fin t, δ i := r.2
    have hdeg_lt : r.1 + 1 < (F 0).natDegree - 1 := by omega
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
    rw [max_lt_iff]
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add Polynomial.degree_C_le
        (Polynomial.degree_X_pow_le r.1)) ?_
      rw [zero_add]
      exact_mod_cast (by omega : r.1 < (F 0).natDegree - 1)
    · refine lt_of_le_of_lt (Polynomial.degree_X_pow_le (r.1 + 1)) ?_
      exact_mod_cast hdeg_lt

private theorem eval₂Hom_aeval_map_C {R : Type*} [CommRing R] {d₀ : ℕ}
    (c : Fin d₀) (p : R[X]) :
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
        (fun j : Fin d₀ ↦ Polynomial.C (MvPolynomial.X j))
        (Polynomial.aeval (MvPolynomial.X c) (p.map Polynomial.C)) =
      Polynomial.C (p.eval₂ MvPolynomial.C (MvPolynomial.X c)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Polynomial.map_C, Polynomial.eval₂_C]
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.map_add, map_add, map_add, Polynomial.eval₂_add, map_add, h₁, h₂]
  | monomial k a _ =>
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.aeval_X,
      map_mul, map_pow, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
      MvPolynomial.eval₂Hom_X', Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]

/-- Degree bound $\deg \mathrm{eval}_{\alpha}(Q_\delta(F)) < \varepsilon$ for any root tuple
$\alpha \in R^{d_0}$. -/
theorem natDegree_eval_subresVandermondeQuot_lt {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (α : Fin (F 0).natDegree → R) :
    (MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ)).natDegree <
      subresultantEpsilon F δ := by
  let d₀ : ℕ := (F 0).natDegree
  let ε : ℕ := subresultantEpsilon F δ
  have hε : 1 ≤ ε := one_le_subresultantEpsilon hδ
  let B := MvPolynomial (Fin d₀) R
  let φ : MvPolynomial (Fin d₀) R[X] →+* B[X] :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
      (fun c : Fin d₀ ↦ Polynomial.C (MvPolynomial.X c))
  have hnum_coeff : ∀ k : ℕ, ε ≤ k → (φ (subresNumMatrix F δ hδ).det).coeff k = 0 := by
    intro k hk
    have hmap_det : φ (subresNumMatrix F δ hδ).det = ((subresNumMatrix F δ hδ).map φ).det :=
      RingHom.map_det φ (subresNumMatrix F δ hδ)
    rw [hmap_det, Matrix.det_succ_column _ (Fin.last d₀), Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun row _ ↦ ?_
    obtain ⟨s, hs⟩ := (subresNumRowEquiv δ hδ).surjective row
    subst hs
    rcases s with ⟨i, r⟩ | r
    · rw [Matrix.map_apply, subresNumMatrix_apply, Equiv.symm_apply_apply]
      dsimp only
      rw [Fin.lastCases_last]
      simp [φ]
    · have hr_lt : r.1 < ε := r.2
      have hminor_const :
          ∃ m : B,
            (((subresNumMatrix F δ hδ).map φ).submatrix
              (subresNumRowEquiv δ hδ (Sum.inr r)).succAbove
              (Fin.last d₀).succAbove).det = Polynomial.C m := by
        let M₀ : Matrix (Fin d₀) (Fin d₀) B :=
          Matrix.of fun row' c ↦
            match (subresNumRowEquiv δ hδ).symm
                ((subresNumRowEquiv δ hδ (Sum.inr r)).succAbove row') with
            | Sum.inl ⟨i', r'⟩ =>
              MvPolynomial.X c ^ r'.1 * (F i'.succ).eval₂ MvPolynomial.C (MvPolynomial.X c)
            | Sum.inr r' => MvPolynomial.X c ^ r'.1
        refine ⟨M₀.det, ?_⟩
        rw [RingHom.map_det]
        congr 1
        ext row' c
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Fin.succAbove_last, Matrix.map_apply, subresNumMatrix_apply]
        dsimp only [M₀]
        rw [Matrix.of_apply]
        cases (subresNumRowEquiv δ hδ).symm
            ((subresNumRowEquiv δ hδ (Sum.inr r)).succAbove row') with
        | inl p =>
          rcases p with ⟨i', r'⟩
          dsimp only
          rw [Fin.lastCases_castSucc]
          dsimp only [φ]
          rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X', eval₂Hom_aeval_map_C,
            ← Polynomial.C_pow, ← Polynomial.C_mul]
        | inr r' =>
          dsimp only
          rw [Fin.lastCases_castSucc]
          dsimp only [φ]
          rw [map_pow, MvPolynomial.eval₂Hom_X', ← Polynomial.C_pow]
      obtain ⟨m, hm⟩ := hminor_const
      have hentry :
          (subresNumMatrix F δ hδ).map φ (subresNumRowEquiv δ hδ (Sum.inr r)) (Fin.last d₀) =
            (Polynomial.X : B[X]) ^ r.1 := by
        rw [Matrix.map_apply, subresNumMatrix_apply, Equiv.symm_apply_apply]
        dsimp only
        rw [Fin.lastCases_last]
        simp [φ, Polynomial.coe_mapRingHom]
      rw [hentry, hm]
      have hprod_eq :
          (-1 : B[X]) ^ ((subresNumRowEquiv δ hδ (Sum.inr r)).1 + d₀) *
              (Polynomial.X : B[X]) ^ r.1 * Polynomial.C m =
            Polynomial.C ((-1 : B) ^ ((subresNumRowEquiv δ hδ (Sum.inr r)).1 + d₀) * m) *
              (Polynomial.X : B[X]) ^ r.1 := by
        rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
        ring
      rw [Fin.val_last, hprod_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hvand :
      φ (Matrix.vandermonde
          (MvPolynomial.X : Fin d₀ → MvPolynomial (Fin d₀) R[X])).det =
        Polynomial.C
          (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [φ]
  have hq_coeff : ∀ k : ℕ, ε ≤ k → (φ (subresVandermondeQuot F δ hδ)).coeff k = 0 := by
    intro k hk
    have hmul := congrArg φ (subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix F δ hδ)
    rw [map_mul, hvand] at hmul
    have hcoeff := congrArg (fun p : B[X] ↦ p.coeff k) hmul
    rw [Polynomial.coeff_mul_C, hnum_coeff k hk] at hcoeff
    have hreg :
        IsRightRegular
          (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det :=
      (Matrix.isRegular_det_vandermonde_X (B := R) d₀).right
    have hcoeff' :
        (φ (subresVandermondeQuot F δ hδ)).coeff k *
            (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det =
          0 * (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det := by
      rw [hcoeff, zero_mul]
    exact hreg hcoeff'
  have hcomp :
      (Polynomial.mapRingHom (MvPolynomial.eval α)).comp φ =
        MvPolynomial.eval (fun c : Fin d₀ ↦ Polynomial.C (α c)) := by
    refine MvPolynomial.ringHom_ext (fun p ↦ ?_) (fun c ↦ ?_)
    · simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom,
        MvPolynomial.eval_C, Polynomial.map_map]
      have hid : (MvPolynomial.eval α).comp MvPolynomial.C = RingHom.id R := by
        ext x
        simp
      rw [hid, Polynomial.map_id]
    · simp [φ]
  have heval_coeff :
      ∀ k : ℕ, ε ≤ k →
        (MvPolynomial.eval (fun c ↦ Polynomial.C (α c))
          (subresVandermondeQuot F δ hδ)).coeff k = 0 := by
    intro k hk
    have h1 := RingHom.congr_fun hcomp (subresVandermondeQuot F δ hδ)
    rw [← h1]
    simp [hq_coeff k hk]
  have hle :
      (MvPolynomial.eval (fun c ↦ Polynomial.C (α c))
        (subresVandermondeQuot F δ hδ)).natDegree ≤ ε - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact heval_coeff k (by omega)
  dsimp only [ε] at hle hε
  omega

/-- Generic Vandermonde quotient identity at $\delta = 0$:
$Q_0(F)(\alpha) = \prod_{c = 1}^{d_0} (X - \alpha_c)$. -/
theorem eval_subresVandermondeQuot_zero {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (h0 : ∑ i : Fin t, (0 : Fin t → ℕ) i ≤ (F 0).natDegree)
    (α : Fin (F 0).natDegree → R) :
    MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F 0 h0) =
      ∏ c : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α c)) := by
  let d₀ : ℕ := (F 0).natDegree
  have hquot :
      subresVandermondeQuot F 0 h0 =
        ∏ c : Fin d₀, (MvPolynomial.C Polynomial.X - MvPolynomial.X c) := by
    symm
    refine Polynomial.eq_vandermondeQuot_of_mul_det_vandermonde_eq ?_
    rw [← det_subresNumMatrix_eq_det_bialternantMatrix]
    let v : Fin (d₀ + 1) → MvPolynomial (Fin d₀) R[X] :=
      Fin.snoc (fun c : Fin d₀ ↦ MvPolynomial.X c) (MvPolynomial.C Polynomial.X)
    have hmat : subresNumMatrix F 0 h0 = (Matrix.vandermonde v).transpose := by
      ext row col
      rw [subresNumMatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      obtain ⟨s, hs⟩ := (subresNumRowEquiv (0 : Fin t → ℕ) h0).surjective row
      subst hs
      rcases s with ⟨i, r⟩ | r
      · exact Fin.elim0 r
      · rw [Equiv.symm_apply_apply]
        dsimp only
        have hr_val : (subresNumRowEquiv (0 : Fin t → ℕ) h0 (Sum.inr r)).1 = r.1 := by
          simp [subresNumRowEquiv_inr]
        rw [hr_val]
        refine Fin.lastCases ?_ (fun c ↦ ?_) col
        · rw [Fin.lastCases_last]
          dsimp only [v]
          rw [Fin.snoc_last, map_pow]
        · rw [Fin.lastCases_castSucc]
          dsimp only [v]
          rw [Fin.snoc_castSucc]
    conv_rhs => rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
    have hIoi_last : Finset.Ioi (Fin.last d₀) = ∅ := by
      ext j
      simp [Fin.le_last]
    rw [hIoi_last, Finset.prod_empty, mul_one]
    have hsplit :
        ∀ c : Fin d₀,
          ∏ j ∈ Finset.Ioi c.castSucc, (v j - v c.castSucc) =
            (MvPolynomial.C Polynomial.X - MvPolynomial.X c) *
              ∏ c' ∈ Finset.Ioi c, (MvPolynomial.X c' - MvPolynomial.X c) := by
      intro c
      have hset :
          Finset.Ioi c.castSucc =
            insert (Fin.last d₀) ((Finset.Ioi c).map Fin.castSuccEmb) := by
        ext j
        refine Fin.lastCases ?_ (fun c' ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · rw [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map]
          refine ⟨fun h ↦ Or.inr ⟨c', Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp h), rfl⟩,
            fun h ↦ ?_⟩
          rcases h with heq | ⟨a, ha, hcast⟩
          · exact absurd heq (Fin.castSucc_lt_last c').ne
          · exact Fin.castSucc_lt_castSucc_iff.mpr
              ((Fin.castSucc_inj.mp hcast) ▸ Finset.mem_Ioi.mp ha)
      have hnotmem : Fin.last d₀ ∉ (Finset.Ioi c).map Fin.castSuccEmb := by
        rw [Finset.mem_map]
        rintro ⟨c', _, heq⟩
        exact (Fin.castSucc_lt_last c').ne heq
      rw [hset, Finset.prod_insert hnotmem, Finset.prod_map]
      simp [v]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, ← Matrix.det_vandermonde]
  rw [hquot, map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp

end Papers.arxiv_2112_15370

end
