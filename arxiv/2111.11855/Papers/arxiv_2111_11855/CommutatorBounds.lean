module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarProjection
public import Papers.arxiv_2111_11855.DirectSumDiscrepancy
public import Papers.arxiv_2111_11855.DiscrepancyClasses
public import Papers.arxiv_2111_11855.Discussion
public import TauCeti.Algebra.Star.PartialIsometry

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Commutator and Generalized Commutator Bounds via Discrepancy Values

First half of Section 5 (`application.tex`, lines 1--164) of
`arXiv:2111.11855v3`: eq. (5.1), partial isometries and projections, Lemmas 5.1--5.2, Theorem 5.3,
Corollary 5.4, Remark 5.5, Corollary 5.6, eq. (5.8), skew-part/quadratic bounds, and
Proposition 5.7.

## Main declarations

* Eq. (5.1) scalar-shift invariance: `mul_sub_mul_sub_smul_one`, `lie_sub_smul_one_right`,
  `lie_sub_smul_one_left`.
* Partial isometries and orthogonal projections (reusing `TauCeti.IsPartialIsometry` and
  `IsStarProjection`): `isPartialIsometry_iff_singularValuesVec`,
  `mem_partialIsometryOrderSet_imp_isPartialIsometry`.
* Decompositions & main bounds: `exists_sum_partialIsometryOrderSet_decomposition` (Lemma 5.2),
  `exists_sum_orthogonalProjection_decomposition_of_posSemidef`,
  `isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul` (Theorem 5.3),
  `isWeaklyMajorizedBy_singularValuesVec_commutator_left` / `_right` (Corollary 5.4),
  Remark 5.5, Corollary 5.6, eq. (5.8), line 153 source note & repairs, Proposition 5.7.

## Formalization notes

* Line 153 (`application.tex:153`) asserts $\boldsymbol{\delta}(A, A^*) = \boldsymbol{\delta}(A)$
  for general square matrices. On $A = \mathrm{diag}(i, 0) \in M_2(\mathbb{C})$, this and its
  three deduced majorization bounds fail (`not_pairDiscrepancyValues_self_conjTranspose_complex`).
  Repaired bounds hold for complex $A$ with $\boldsymbol{\delta}(A, A^*)$ and for real $A$ with
  $\boldsymbol{\delta}(A)$.
-/

public section
noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Generalized commutator shift invariance (eq. 5.1) and partial isometries -/

section ShiftAndPartialIsometry
variable {n k : ℕ}

/-- **Eq. (5.1)** (`application.tex:4-10`):
$(A - \alpha I_n) X - X (B - \alpha I_n) = A X - X B$. -/
theorem mul_sub_mul_sub_smul_one (A B X : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
    (A - α • 1) * X - X * (B - α • 1) = A * X - X * B := by
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel

/-- Right scalar-shift invariance: $\lbrack A, B - \alpha I_n \rbrack = \lbrack A, B \rbrack$. -/
theorem lie_sub_smul_one_right (A B : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
    ⁅A, B - α • 1⁆ = ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, ← neg_sub (B * A), ← neg_sub ((B - α • 1) * A),
    mul_sub_mul_sub_smul_one B B A α]

/-- Left scalar-shift invariance: $\lbrack A - \alpha I_n, B \rbrack = \lbrack A, B \rbrack$. -/
theorem lie_sub_smul_one_left (A B : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
    ⁅A - α • 1, B⁆ = ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def]; exact mul_sub_mul_sub_smul_one A A B α

/-- $X \in M_n(\mathbb{C})$ is a partial isometry (`TauCeti.IsPartialIsometry X`) iff every
singular value is $0$ or $1$. -/
theorem isPartialIsometry_iff_singularValuesVec (X : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsPartialIsometry X ↔
      ∀ i : Fin n, singularValuesVec X i = 0 ∨ singularValuesVec X i = 1 := by
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary X
  let σ := singularValuesVec X
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (σ i : ℂ)
  have hX : X = U.1 * D * V.1 := by simpa [D, σ, singularValuesVec_apply] using hSVD
  have hU1 : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hV2 : V.1 * V.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  have hDh : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, conjTranspose_apply, hij, Ne.symm]
  have hXXX : X * Xᴴ * X = U.1 * (D * D * D) * V.1 := by
    rw [hX, conjTranspose_mul, conjTranspose_mul, hDh]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.1 V.1ᴴ, hV2, one_mul, ← Matrix.mul_assoc U.1ᴴ U.1, hU1, one_mul]
  have hiff : X * Xᴴ * X = X ↔ D * D * D = D := ⟨fun h ↦ by
    have h1 := congrArg (fun M ↦ U.1ᴴ * M * V.1ᴴ) (hXXX.symm.trans h)
    simp only [hX, Matrix.mul_assoc] at h1
    rw [hV2, mul_one, ← Matrix.mul_assoc U.1ᴴ, hU1, one_mul,
      ← Matrix.mul_assoc U.1ᴴ, hU1, one_mul, ← Matrix.mul_assoc] at h1
    exact h1, fun h ↦ by rw [hXXX, h, ← hX]⟩
  rw [TauCeti.isPartialIsometry_iff, star_eq_conjTranspose, hiff]
  have hD_iff : D * D * D = D ↔ ∀ i : Fin n, σ i ^ 3 = σ i := by
    dsimp only [D]; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact ⟨fun h i ↦ by
      have hi := congr_fun (congr_fun h i) i; simp only [diagonal_apply, ↓reduceIte] at hi
      exact_mod_cast (show (σ i : ℂ) ^ 3 = σ i by rw [pow_succ, pow_two]; linear_combination hi),
    fun h ↦ by
      ext i j; simp only [diagonal_apply]; split_ifs with hij
      · subst hij; exact_mod_cast (show (σ i : ℂ) * σ i * σ i = σ i by
          calc (σ i : ℂ) * σ i * σ i = (σ i : ℂ) ^ 3 := by ring
            _ = σ i := by exact_mod_cast h i)
      · rfl⟩
  rw [hD_iff]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ?_, fun h ↦ by
    dsimp only [σ]; rcases h with h | h <;> rw [h] <;> norm_num⟩
  have hnn := singularValuesVec_nonneg X i
  rcases mul_eq_zero.mp (show σ i * (σ i - 1) * (σ i + 1) = 0 by linarith [hi]) with h0 | h1
  · rcases mul_eq_zero.mp h0 with h0' | h1'
    · exact Or.inl h0'
    · exact Or.inr (sub_eq_zero.mp h1')
  · linarith

/-- Every matrix in `partialIsometryOrderSet n k` is a partial isometry. -/
theorem mem_partialIsometryOrderSet_imp_isPartialIsometry {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ partialIsometryOrderSet n k) : TauCeti.IsPartialIsometry X := by
  obtain ⟨U, V, hU, hV, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hX
  rw [TauCeti.isPartialIsometry_iff, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, (isMatrixIsometry_iff U).mp hU, Matrix.one_mul,
    ← Matrix.mul_assoc Vᴴ V, (isMatrixIsometry_iff V).mp hV, Matrix.one_mul]

end ShiftAndPartialIsometry

/-! ### 2. Lemma 5.1 and Lemma 5.2 (partial-isometry and projection decompositions) -/

section Lemma51And52
variable {n : ℕ}

/-- **Lemma 5.1** (`application.tex:47-57`): for any partial isometry
$X \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(A X - X B) \prec_w 2 \boldsymbol{\delta}(A, B) \boldsymbol{\sigma}(X)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul_of_isPartialIsometry
    (A B : Matrix (Fin n) (Fin n) ℂ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : TauCeti.IsPartialIsometry X) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * X - X * B))
      ((2 : ℝ) • (pairDiscrepancyValues A B * singularValuesVec X)) := by
  classical
  refine ⟨antitone_singularValuesVec _, fun _ _ hij ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul (antitone_pairDiscrepancyValues A B hij) (antitone_singularValuesVec X hij)
        (singularValuesVec_nonneg X _) (pairDiscrepancyValues_nonneg A B _)) zero_le_two,
    singularValuesVec_nonneg _, fun i ↦ mul_nonneg zero_le_two
      (mul_nonneg (pairDiscrepancyValues_nonneg A B i) (singularValuesVec_nonneg X i)), fun k ↦ ?_⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k ((2 : ℝ) • _), TauCeti.prefixSum_smul,
    smul_eq_mul]
  set m := min k n; have hm : m ≤ n := min_le_right k n
  let S := Finset.univ.filter (fun i : Fin n ↦ singularValuesVec X i ≠ 0)
  have hS_eq := filter_eq_lt_card_of_downward (P := fun i : Fin n ↦ singularValuesVec X i ≠ 0)
    fun a b hab hb ha0 ↦ hb (le_antisymm
      ((antitone_singularValuesVec X hab).trans_eq ha0) (singularValuesVec_nonneg X b))
  have hx1 (i : Fin n) (hi : (i : ℕ) < S.card) : singularValuesVec X i = 1 :=
    ((isPartialIsometry_iff_singularValuesVec X).mp hX i).resolve_left (Finset.mem_filter.mp
      ((Finset.ext_iff.mp hS_eq i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).2
  have hx0 (i : Fin n) (hi : S.card ≤ (i : ℕ)) : singularValuesVec X i = 0 := by
    by_contra hne
    have him : i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < S.card) :=
      hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [Finset.mem_filter] at him; omega
  set q := min m S.card; have hqm : q ≤ m := min_le_left m S.card; have hqn : q ≤ n := hqm.trans hm
  have htrunc (v : Fin n → ℝ) : TauCeti.prefixSum m (v * singularValuesVec X) =
      TauCeti.prefixSum q v := by
    rw [prefixSum_eq_sum_fin_ite _ hm, prefixSum_eq_sum_fin_ite _ hqn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiq : (i : ℕ) < q
    · simp only [hiq, lt_of_lt_of_le hiq hqm, ↓reduceIte, Pi.mul_apply]
      rw [hx1 i (lt_of_lt_of_le hiq (min_le_right m S.card)), mul_one]
    · by_cases him : (i : ℕ) < m
      · have hqi : q ≤ (i : ℕ) := not_lt.mp hiq
        simp only [hiq, him, ↓reduceIte, Pi.mul_apply, hx0 i (by omega), mul_zero]
      · simp [hiq, him]
  rw [htrunc, prefixSum_pairDiscrepancyValues A B hqn]
  obtain ⟨⟨α, hα⟩, _⟩ := isLeast_pairDiscrepancyNorm A B q; rw [← hα]; dsimp only
  have hadd := (isWeaklyMajorizedBy_singularValuesVec_add ((A - α • 1) * X)
    (-(X * (B - α • 1)))).prefixSum_le m
  have hneg : singularValuesVec (-(X * (B - α • 1))) = singularValuesVec (X * (B - α • 1)) := by
    simpa using singularValuesVec_smul (-1 : ℂ) (X * (B - α • 1))
  rw [← sub_eq_add_neg, mul_sub_mul_sub_smul_one, TauCeti.prefixSum_add, hneg] at hadd
  have hmul1 := (isWeaklyMajorizedBy_singularValuesVec_mul (A - α • 1) X).prefixSum_le m
  have hmul2 := (isWeaklyMajorizedBy_singularValuesVec_mul X (B - α • 1)).prefixSum_le m
  rw [htrunc, ← kyFanNorm_eq_prefixSum_singularValuesVec (A - α • 1) q] at hmul1
  rw [mul_comm (singularValuesVec X), htrunc,
    ← kyFanNorm_eq_prefixSum_singularValuesVec (B - α • 1) q] at hmul2
  linarith

private lemma telescoping_diff_sum {n : ℕ} (σ : Fin n → ℝ) (r : Fin n) :
    let σ' : ℕ → ℝ := fun j ↦ if hj : j < n then σ ⟨j, hj⟩ else 0
    (∑ i : Fin n, if (r : ℕ) ≤ (i : ℕ) then σ' i - σ' (i + 1) else 0) = σ r := by
  intro σ'
  let f : ℕ → ℝ := fun i ↦ if (r : ℕ) ≤ i then σ' i - σ' (i + 1) else 0
  change (∑ i : Fin n, f i) = σ r
  rw [Fin.sum_univ_eq_sum_range f, ← Finset.sum_filter, show (Finset.range n).filter
      (fun i ↦ (r : ℕ) ≤ i) = Finset.Ico (r : ℕ) n by ext i; simp; omega,
    Finset.sum_Ico_eq_sum_range]
  simp_rw [add_assoc]
  rw [Finset.sum_range_sub' (fun x ↦ σ' ((r : ℕ) + x)) (n - (r : ℕ)),
    add_zero, Nat.add_sub_cancel' r.isLt.le]
  simp [σ', r.isLt]

private lemma partialIsometryOrderSet_decomposition_of_svd (A : Matrix (Fin n) (Fin n) ℂ)
    (U V : unitaryGroup (Fin n) ℂ)
    (hSVD : A = U.1 * diagonal (fun r ↦ (singularValuesVec A r : ℂ)) * V.1) :
    let σ' : ℕ → ℝ := fun j ↦ if hj : j < n then singularValuesVec A ⟨j, hj⟩ else 0
    let α : Fin n → ℝ := fun i ↦ σ' i - σ' (i + 1)
    let X : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i ↦
      U.1 * diagonal (fun r : Fin n ↦ if (r : ℕ) ≤ (i : ℕ) then (1 : ℂ) else 0) * V.1
    (∀ i, 0 ≤ α i) ∧ (∀ i : Fin n, X i ∈ partialIsometryOrderSet n ((i : ℕ) + 1)) ∧
      (∀ i : Fin n, singularValuesVec (X i) = indicatorVec n ((i : ℕ) + 1)) ∧
      (∑ i : Fin n, (α i : ℂ) • X i = A) ∧
      (∑ i : Fin n, α i • singularValuesVec (X i) = singularValuesVec A) := by
  intro σ' α X
  have hsv (i : Fin n) : singularValuesVec (X i) = indicatorVec n ((i : ℕ) + 1) := by
    ext r; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (X i)
      (indicatorVec n ((i : ℕ) + 1)) (indicatorVec_nonneg n ((i : ℕ) + 1))
      (antitone_indicatorVec n ((i : ℕ) + 1)) U V
      (by dsimp only [X]; congr 2; ext a b
          simp only [diagonal_apply, indicatorVec_apply]; split_ifs <;> first | rfl | omega) r
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, hsv, ?_, ?_⟩
  · dsimp only [α, σ']; split_ifs with h1 h2
    · exact sub_nonneg.mpr (antitone_singularValuesVec A (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    · rw [sub_zero]; exact singularValuesVec_nonneg A _
    · exact False.elim (h1 i.isLt)
    · rw [sub_self]
  · let k := (i : ℕ) + 1; have hkn : k ≤ n := i.isLt; let emb := Fin.castLEEmb hkn
    have hIso {W : Matrix (Fin n) (Fin n) ℂ} (hW : Wᴴ * W = 1) :
        IsMatrixIsometry (Matrix.of fun r (c : Fin k) ↦ W r (emb c)) := by
      rw [isMatrixIsometry_iff]; ext a b
      have h1 : ((Matrix.of fun r c ↦ W r (emb c))ᴴ *
          Matrix.of fun r c ↦ W r (emb c)) a b = (Wᴴ * W) (emb a) (emb b) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [h1, hW]; simp [Matrix.one_apply, emb.injective.eq_iff]
    have hU1 : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    have hV2 : (V.1ᴴ)ᴴ * V.1ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V
    refine (mem_partialIsometryOrderSet_iff).mpr
      ⟨_, _, hIso hV2, hIso hU1, ?_⟩
    ext r s; dsimp only [X]; rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [mul_diagonal]
    have hsplit : ∑ x : Fin n, (U.1 r x * if (x : ℕ) ≤ (i : ℕ) then (1 : ℂ) else 0) * V.1 x s =
        ∑ x : Fin n, if (x : ℕ) < k then U.1 r x * V.1 x s else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases hxi : (x : ℕ) ≤ (i : ℕ) <;> simp [k, hxi]
    rw [hsplit, ← Finset.sum_filter, filter_lt_eq_map_castLE hkn, Finset.sum_map]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [emb, conjTranspose_apply]
  · have hsum_diag : ∑ i : Fin n, (α i : ℂ) • diagonal (fun r : Fin n ↦
        if (r : ℕ) ≤ (i : ℕ) then (1 : ℂ) else 0) =
        diagonal (fun r : Fin n ↦ (singularValuesVec A r : ℂ)) := by
      ext r s; rw [Matrix.sum_apply, diagonal_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply]
      by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
        have ht := congrArg (Complex.ofReal : ℝ → ℂ) (telescoping_diff_sum (singularValuesVec A) r)
        rw [Complex.ofReal_sum] at ht
        exact (Finset.sum_congr rfl fun i _ ↦ by
          by_cases hri : (r : ℕ) ≤ (i : ℕ) <;> simp [α, σ', hri]).trans ht
      · simp [hrs]
    rw [Finset.sum_congr rfl fun i _ ↦ show (α i : ℂ) • X i = U.1 * ((α i : ℂ) •
        diagonal (fun r : Fin n ↦ if (r : ℕ) ≤ (i : ℕ) then (1 : ℂ) else 0)) * V.1 from by
        simp only [X, smul_mul_assoc, mul_smul_comm], ← Finset.sum_mul, ← Finset.mul_sum,
      hsum_diag, ← hSVD]
  · ext r; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, hsv, indicatorVec_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      by_cases hri : (r : ℕ) ≤ (i : ℕ) <;> simp [α, σ', hri]).trans
      (telescoping_diff_sum (singularValuesVec A) r)

/-- **Lemma 5.2** (`application.tex:60-74`): every $A \in M_n(\mathbb{C})$ decomposes as
$A = \sum_i \alpha_i X_i$ with $\alpha_i \ge 0$, $X_i \in \mathcal{P}_i(n)$,
$\boldsymbol{\sigma}(X_i) = \mathbf{1}_i$, and $\sum_i \alpha_i \boldsymbol{\sigma}(X_i) =
\boldsymbol{\sigma}(A)$. -/
theorem exists_sum_partialIsometryOrderSet_decomposition (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (α : Fin n → ℝ) (X : Fin n → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, 0 ≤ α i) ∧ (∀ i : Fin n, X i ∈ partialIsometryOrderSet n ((i : ℕ) + 1)) ∧
      (∀ i : Fin n, singularValuesVec (X i) = indicatorVec n ((i : ℕ) + 1)) ∧
      (∑ i : Fin n, (α i : ℂ) • X i = A) ∧
      (∑ i : Fin n, α i • singularValuesVec (X i) = singularValuesVec A) := by
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary A
  exact ⟨_, _, partialIsometryOrderSet_decomposition_of_svd A U V
    (by simpa [singularValuesVec_apply] using hSVD)⟩

/-- **Remark following Lemma 5.2** (`application.tex:74`, PSD generalization): for $A \succeq 0$,
the decomposition of Lemma 5.2 holds with orthogonal projections (`IsStarProjection`) $X_i$. -/
theorem exists_sum_orthogonalProjection_decomposition_of_posSemidef
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ∃ (α : Fin n → ℝ) (X : Fin n → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, 0 ≤ α i) ∧ (∀ i : Fin n, IsStarProjection (X i)) ∧
      (∀ i : Fin n, singularValuesVec (X i) = indicatorVec n ((i : ℕ) + 1)) ∧
      (∑ i : Fin n, (α i : ℂ) • X i = A) ∧
      (∑ i : Fin n, α i • singularValuesVec (X i) = singularValuesVec A) := by
  let hAh := hA.isHermitian
  have hlam_sv (i : Fin n) : singularValuesVec A i = eigVal hAh i :=
    singularValuesVec_of_eigenvalues₀_nonneg hAh hA.eigenvalues₀_nonneg i
  let π : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  let P := permUnitary π.symm
  have hconj : P.1 * diagonal (fun i : Fin n ↦ (eigVal hAh i : ℂ)) * P.1ᴴ =
      diagonal (RCLike.ofReal ∘ hAh.eigenvalues) := by
    ext i j
    change ∑ r : Fin n, (P.1 * diagonal fun s : Fin n ↦ (eigVal hAh s : ℂ)) i r * (P.1ᴴ) r j = _
    rw [Finset.sum_eq_single (π i)]
    · simp only [P, permUnitary_apply, mul_diagonal, conjTranspose_apply, Equiv.symm_apply_apply,
        ↓reduceIte, one_mul, diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, star_one, mul_one, eigVal_apply,
          Matrix.IsHermitian.eigenvalues, π, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      · simp [hij, Ne.symm hij]
    · intro r _ hr; have hne : i ≠ π.symm r := fun h ↦ hr (by rw [h, Equiv.apply_symm_apply])
      simp [P, permUnitary_apply, mul_diagonal, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U : unitaryGroup (Fin n) ℂ := hAh.eigenvectorUnitary * P
  have hspec := hAh.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  have hSVD : A = U.1 * diagonal (fun i ↦ (singularValuesVec A i : ℂ)) * (star U).1 := by
    rw [show diagonal (fun i : Fin n ↦ (singularValuesVec A i : ℂ)) =
        diagonal (fun i : Fin n ↦ (eigVal hAh i : ℂ)) by congr 1; ext i; rw [hlam_sv]]
    conv_lhs => rw [hspec]
    simp only [U, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      Matrix.mul_assoc]
    rw [← hconj]; simp only [Matrix.mul_assoc]
  obtain ⟨hα, _, hsv, hsumA, hsumσ⟩ :=
    partialIsometryOrderSet_decomposition_of_svd A U (star U) hSVD
  refine ⟨_, _, hα, fun i ↦ ?_, hsv, hsumA, hsumσ⟩
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun r : Fin n ↦ if (r : ℕ) ≤ (i : ℕ) then 1 else 0
  have hDh : Dᴴ = D := by
    ext a b; by_cases hab : a = b <;> simp [D, conjTranspose_apply, hab, Ne.symm]
  have hDD : D * D = D := by
    dsimp only [D]; rw [diagonal_mul_diagonal]
    ext a b; simp only [diagonal_apply]; split_ifs <;> simp
  have hUU : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  rw [isStarProjection_iff']
  change (U.1 * D * (star U).1) * (U.1 * D * (star U).1) = U.1 * D * (star U).1 ∧
    star (U.1 * D * (star U).1) = U.1 * D * (star U).1
  simp only [Unitary.coe_star, star_eq_conjTranspose]
  refine ⟨?_, by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDh,
    Matrix.mul_assoc]⟩
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.1ᴴ, hUU, one_mul, ← Matrix.mul_assoc D, hDD]

/-- Specialized orthogonal-projection decomposition (`application.tex:74`) for $A \succ 0$. -/
theorem exists_sum_orthogonalProjection_decomposition_of_posDef
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    ∃ (α : Fin n → ℝ) (X : Fin n → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, 0 ≤ α i) ∧ (∀ i : Fin n, IsStarProjection (X i)) ∧
      (∀ i : Fin n, singularValuesVec (X i) = indicatorVec n ((i : ℕ) + 1)) ∧
      (∑ i : Fin n, (α i : ℂ) • X i = A) ∧
      (∑ i : Fin n, α i • singularValuesVec (X i) = singularValuesVec A) :=
  exists_sum_orthogonalProjection_decomposition_of_posSemidef hA.posSemidef

end Lemma51And52

/-! ### 3. Theorem 5.3, Corollary 5.4, and Remark 5.5 -/

section MainInequalityAndCommutators
variable {m n : ℕ}

private lemma isWeaklyMajorizedBy_zero {y : Fin n → ℝ} (hy_anti : Antitone y) (hy_nn : 0 ≤ y) :
    TauCeti.IsWeaklyMajorizedBy (0 : Fin n → ℝ) y :=
  ⟨antitone_const, hy_anti, fun _ ↦ le_rfl, hy_nn, fun m ↦ by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ hy_nn i⟩

/-- Triangle inequality for the Ky Fan $k$-norm over finite sums. -/
theorem kyFanNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin m) (Fin n) ℂ)
    (k : ℕ) : kyFanNorm (∑ r ∈ s, F r) k ≤ ∑ r ∈ s, kyFanNorm (F r) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    linarith [kyFanNorm_add_le (F a) (∑ r ∈ t, F r) k]

/-- Finite-sum subadditivity of singular values in weak majorization:
$\boldsymbol{\sigma}\bigl(\sum_{r \in s} F(r)\bigr) \prec_w
\sum_{r \in s} \boldsymbol{\sigma}(F(r))$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sum {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin m) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (∑ r ∈ s, F r))
      (∑ r ∈ s, singularValuesVec (F r)) := by
  refine ⟨antitone_singularValuesVec _, fun _ _ hij ↦ by
      simp only [Finset.sum_apply]; exact Finset.sum_le_sum fun r _ ↦
        antitone_singularValuesVec (F r) hij,
    singularValuesVec_nonneg _, fun i ↦ by
      rw [Finset.sum_apply]; exact Finset.sum_nonneg fun r _ ↦ singularValuesVec_nonneg (F r) i,
    fun k ↦ ?_⟩
  rw [← TauCeti.prefixSum_min k (singularValuesVec _), ← TauCeti.prefixSum_min k (∑ r ∈ s, _),
    ← kyFanNorm_eq_prefixSum_singularValuesVec, prefixSum_eq_sum_fin_ite _ (min_le_right k n)]
  have hswap : (∑ i : Fin n, if (i : ℕ) < min k n then (∑ r ∈ s, singularValuesVec (F r)) i
      else 0) = ∑ r ∈ s, kyFanNorm (F r) (min k n) := by
    calc (∑ i : Fin n, if (i : ℕ) < min k n then (∑ r ∈ s, singularValuesVec (F r)) i else 0)
        = ∑ i : Fin n, ∑ r ∈ s, if (i : ℕ) < min k n then singularValuesVec (F r) i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.sum_apply]; split_ifs <;> simp
      _ = ∑ r ∈ s, ∑ i : Fin n, if (i : ℕ) < min k n then singularValuesVec (F r) i else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ s, kyFanNorm (F r) (min k n) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [← prefixSum_eq_sum_fin_ite _ (min_le_right k n),
              ← kyFanNorm_eq_prefixSum_singularValuesVec]
  rw [hswap]; exact kyFanNorm_sum_le s F (min k n)

private lemma isWeaklyMajorizedBy_sum {ι : Type*} {n : ℕ} (s : Finset ι) {x y : ι → Fin n → ℝ}
    (h : ∀ r ∈ s, TauCeti.IsWeaklyMajorizedBy (x r) (y r)) :
    TauCeti.IsWeaklyMajorizedBy (∑ r ∈ s, x r) (∑ r ∈ s, y r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact TauCeti.IsWeaklyMajorizedBy.refl antitone_const le_rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))

/-- **Theorem 5.3** (`application.tex:76-94`): for all
$A, B, X \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(A X - X B) \prec_w 2 \boldsymbol{\delta}(A, B) \boldsymbol{\sigma}(X)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul (A B X : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * X - X * B))
      ((2 : ℝ) • (pairDiscrepancyValues A B * singularValuesVec X)) := by
  obtain ⟨α, Xᵢ, hα, hXᵢ, _, hsumX, hsumσ⟩ := exists_sum_partialIsometryOrderSet_decomposition X
  have hdecomp : A * X - X * B = ∑ i : Fin n, (α i : ℂ) • (A * Xᵢ i - Xᵢ i * B) := by
    conv_lhs => rw [← hsumX]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have h1 := isWeaklyMajorizedBy_singularValuesVec_sum Finset.univ
    (fun i : Fin n ↦ (α i : ℂ) • (A * Xᵢ i - Xᵢ i * B))
  rw [← hdecomp, Finset.sum_congr rfl fun i _ ↦ by
    rw [singularValuesVec_smul, Complex.norm_real, Real.norm_of_nonneg (hα i)]] at h1
  have h2 := isWeaklyMajorizedBy_sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul_of_isPartialIsometry A B
      (mem_partialIsometryOrderSet_imp_isPartialIsometry (hXᵢ i))).smul (hα i)
  have hrhs : (∑ i : Fin n, α i • ((2 : ℝ) • (pairDiscrepancyValues A B *
      singularValuesVec (Xᵢ i)))) =
      (2 : ℝ) • (pairDiscrepancyValues A B * singularValuesVec X) := by
    rw [← hsumσ]; ext r
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs] at h2; exact h1.trans h2

/-- **Corollary 5.4** (`application.tex:97-103`), left discrepancy form:
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\sigma}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_left
    (B A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * singularValuesVec A)) := by
  rw [Ring.lie_def, ← pairDiscrepancyValues_self B]
  exact isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul B B A

/-- **Corollary 5.4** (`application.tex:97-103`), right discrepancy form:
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\sigma}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_right
    (B A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (singularValuesVec B * discrepancyValues A)) := by
  have hneg : singularValuesVec ⁅B, A⁆ = singularValuesVec ⁅A, B⁆ := by
    rw [Ring.lie_def, Ring.lie_def, ← neg_sub (A * B)]
    simpa using singularValuesVec_smul (-1 : ℂ) (A * B - B * A)
  rw [hneg, mul_comm (singularValuesVec B) (discrepancyValues A)]
  exact isWeaklyMajorizedBy_singularValuesVec_commutator_left A B

private lemma singularValuesVec_of_mem_partialIsometryOrderSet {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ partialIsometryOrderSet n k) :
    singularValuesVec M = indicatorVec n k := by
  obtain ⟨U, V, hU, hV, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hM
  let toIso {W : Matrix (Fin n) (Fin k) ℂ} (hW : IsMatrixIsometry W) :
      EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toLinearMap := toEuclideanLin W
      norm_map' := fun y ↦ by
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin W (1 : Matrix (Fin n) (Fin n) ℂ) y
        rw [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, (isMatrixIsometry_iff W).mp hW,
          toLpLin_one, LinearMap.id_apply] at h
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h] }
  have hcomp : toEuclideanLin (V * Uᴴ) =
      ((toIso hV).toLinearMap ∘ₗ toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℂ)) ∘ₗ
        LinearMap.adjoint (toIso hU).toLinearMap := by
    ext y r; simp only [LinearMap.comp_apply]
    rw [show (toIso hV).toLinearMap = toEuclideanLin V from rfl,
      show (toIso hU).toLinearMap = toEuclideanLin U from rfl,
      ← toEuclideanLin_conjTranspose_eq_adjoint U, toLpLin_one, LinearMap.id_apply]
    simp [toLpLin_apply, Matrix.mulVec_mulVec]
  refine TauCeti.eq_of_forall_prefixSum_eq fun m ↦ ?_
  rw [← kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_def, LinearMap.kyFanSum_def, hcomp,
    LinearMap.singularValues_comp_adjoint_linearIsometry,
    LinearMap.singularValues_linearIsometry_comp, ← LinearMap.kyFanSum_def, ← kyFanNorm_def,
    kyFanNorm_eq_prefixSum_singularValuesVec, singularValuesVec_one, Pi.one_def,
    TauCeti.prefixSum_eq_sum_range m (fun _ : ℕ ↦ (1 : ℝ)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, prefixSum_indicatorVec, min_eq_left hk]

/-- **Remark 5.5** (`application.tex:104-107`), traceless partial-isometry
subclass: if $A \in \mathcal{P}_k^0(n)$, then
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_mem_tracelessPartialIsometrySet
    {k : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ tracelessPartialIsometrySet n k) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  have hdisc : discrepancyValues A = indicatorVec n k :=
    (mem_unitDiscrepancyRankSet_iff).mp
      (tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet n k hA)
  have hsv : singularValuesVec A = discrepancyValues A := by
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨hAp, _⟩ := (mem_tracelessPartialIsometrySet_iff).mp hA
      obtain ⟨U, V, _, _, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hAp
      rw [Subsingleton.elim U 0, Subsingleton.elim V 0, Matrix.zero_mul, singularValuesVec_zero,
        discrepancyValues_zero]
    · rw [hdisc]
      exact singularValuesVec_of_mem_partialIsometryOrderSet
        ((tracelessPartialIsometrySet_nonempty_iff.mp ⟨A, hA⟩).resolve_left hk0).2
        ((mem_tracelessPartialIsometrySet_iff).mp hA).1
  rw [← hsv]; exact isWeaklyMajorizedBy_singularValuesVec_commutator_left B A

/-- **Remark 5.5** (`application.tex:104-107`), unit-discrepancy subclass via
Theorem 4.11: if $A \in \Psi(n)$, then
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_mem_unitDiscrepancySet
    (B : Matrix (Fin n) (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ unitDiscrepancySet n) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  obtain ⟨M, α, _, rfl⟩ := mem_unitDiscrepancySet_iff_exists_traceless_unitary_sub_smul.mp hA
  have hdisc : discrepancyValues (M.1 - α • 1) = 1 := by
    ext i; exact (mem_unitDiscrepancySet_iff).mp hA i
  have hsv : singularValuesVec M.1 = 1 := by
    rw [show M.1 = M.1 * 1 by simp, singularValuesVec_unitary_mul, singularValuesVec_one]
  rw [lie_sub_smul_one_right B M.1 α, hdisc, ← hsv]
  exact isWeaklyMajorizedBy_singularValuesVec_commutator_left B M.1

private lemma colVec_isMatrixIsometry {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (hw : ‖w‖ = 1) :
    IsMatrixIsometry (Matrix.of fun i (_ : Fin 1) ↦ w.ofLp i) := by
  rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
  have hw2 : ∑ x : Fin n, ‖w.ofLp x‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw; rwa [PiLp.norm_sq_eq_of_L2, one_pow] at h
  change ∑ x : Fin n, star (w.ofLp x) * w.ofLp x = 1
  rw [show ∑ x : Fin n, star (w.ofLp x) * w.ofLp x = ((∑ x : Fin n, ‖w.ofLp x‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow], hw2]; simp

/-- **Remark 5.5** (`application.tex:104-107`), rank $\le 1$ subclass: for
$k \le 1$, if $A \in \Psi_k(n)$ then
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_mem_unitDiscrepancyRankSet_le_one
    {k : ℕ} (hk : k ≤ 1) (B : Matrix (Fin n) (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ unitDiscrepancyRankSet n k) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  have hanti_r (M : Matrix (Fin n) (Fin n) ℂ) :
      Antitone ((2 : ℝ) • (discrepancyValues B * discrepancyValues M)) := fun _ _ hij ↦
    mul_le_mul_of_nonneg_left (mul_le_mul (antitone_discrepancyValues B hij)
      (antitone_discrepancyValues M hij) (discrepancyValues_nonneg M _)
      (discrepancyValues_nonneg B _)) zero_le_two
  have hnn_r (M : Matrix (Fin n) (Fin n) ℂ) :
      0 ≤ (2 : ℝ) • (discrepancyValues B * discrepancyValues M) := fun i ↦
    mul_nonneg zero_le_two
      (mul_nonneg (discrepancyValues_nonneg B i) (discrepancyValues_nonneg M i))
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Subsingleton.elim ⁅B, A⁆ 0, singularValuesVec_zero]
    exact isWeaklyMajorizedBy_zero (hanti_r A) (hnn_r A)
  have hkn : k ≤ n := hk.trans (Nat.pos_of_ne_zero hn0)
  obtain ⟨hrank, _⟩ := (mem_unitDiscrepancyRankSet_iff_discrepancyRank_and_eq_one hkn).mp hA
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · obtain ⟨α, rfl⟩ := discrepancyRank_eq_zero_iff.mp hrank
    have hcomm : ⁅B, α • (1 : Matrix (Fin n) (Fin n) ℂ)⁆ = 0 := by
      have h := lie_sub_smul_one_right B (0 : Matrix (Fin n) (Fin n) ℂ) (-α)
      rw [zero_sub, neg_smul, neg_neg] at h; rw [h, Ring.lie_def, mul_zero, zero_mul, sub_self]
    rw [hcomm, singularValuesVec_zero]; exact isWeaklyMajorizedBy_zero (hanti_r _) (hnn_r _)
  · obtain ⟨β, α, u, v, _, hu, hv, huv, rfl⟩ := discrepancyRank_eq_one_iff.mp hrank
    let M₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)
    let U₁ : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ u.ofLp i
    let V₁ : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ v.ofLp i
    have hM₁_eq : M₁ = U₁ * V₁ᴴ := by
      ext i j; simp [M₁, U₁, V₁, Matrix.mul_apply, conjTranspose_apply]
    have hM₁_mem : M₁ ∈ tracelessPartialIsometrySet n 1 := by
      refine (mem_tracelessPartialIsometrySet_iff).mpr ⟨(mem_partialIsometryOrderSet_iff).mpr
        ⟨V₁, U₁, colVec_isMatrixIsometry v hv, colVec_isMatrixIsometry u hu, hM₁_eq⟩, ?_⟩
      rw [hM₁_eq, trace_mul_comm, show (V₁ᴴ * U₁).trace = inner ℂ v u by
        simp [U₁, V₁, Matrix.trace, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
          RCLike.inner_apply, mul_comm], ← inner_conj_symm, huv, map_zero]
    have hM₁_sv : singularValuesVec M₁ = indicatorVec n 1 :=
      singularValuesVec_of_mem_partialIsometryOrderSet hkn
        ((mem_tracelessPartialIsometrySet_iff).mp hM₁_mem).1
    have hM₁_disc : discrepancyValues M₁ = indicatorVec n 1 :=
      (mem_unitDiscrepancyRankSet_iff).mp
        (tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet n 1 hM₁_mem)
    have hnormβ : ‖β‖ = 1 := by
      have h0 := congr_fun ((mem_unitDiscrepancyRankSet_iff).mp hA) ⟨0, Nat.pos_of_ne_zero hn0⟩
      change (discrepancyValues (β • M₁ + α • 1)) ⟨0, Nat.pos_of_ne_zero hn0⟩ = _ at h0
      rw [discrepancyValues_add_smul_one, discrepancyValues_smul, hM₁_disc, Pi.smul_apply,
        smul_eq_mul, indicatorVec_apply] at h0; simpa using h0
    have hcomm : ⁅B, β • M₁ + α • 1⁆ = ⁅B, β • M₁⁆ := by
      have h := lie_sub_smul_one_right B (β • M₁) (-α); simpa [sub_neg_eq_add] using h
    have hsv_eq : singularValuesVec (β • M₁) = discrepancyValues (β • M₁ + α • 1) := by
      rw [singularValuesVec_smul, hnormβ, one_smul, hM₁_sv, discrepancyValues_add_smul_one,
        discrepancyValues_smul, hnormβ, one_smul, hM₁_disc]
    rw [hcomm, ← hsv_eq]; exact isWeaklyMajorizedBy_singularValuesVec_commutator_left B (β • M₁)

/-- **Remark 5.5** (`application.tex:104-107`), sharp shift repair: whenever
$\exists \alpha \in \mathbb{C},\; \boldsymbol{\sigma}(A - \alpha I_n) = \boldsymbol{\delta}(A)$
(covering $\mathcal{P}_k^0(n)$, $\Psi(n)$, $k \le 1$, and collinear cases like
$\mathrm{diag}(2, 3, 4)$), minimizing the RHS of Corollary 5.4 at $\alpha$ yields
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_exists_sub_smul
    (B : Matrix (Fin n) (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hshift : ∃ α : ℂ, singularValuesVec (A - α • 1) = discrepancyValues A) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  obtain ⟨α, hα⟩ := hshift
  rw [← lie_sub_smul_one_right B A α, ← hα]
  exact isWeaklyMajorizedBy_singularValuesVec_commutator_left B (A - α • 1)

/-- Counterexample showing why Remark 5.5's shift-minimization proof fails for general
$A \in \Psi_k(n)$ when $k \ge 2$ (`application.tex:104-107`): for
$A = \mathrm{diag}(1, -1, 1) \in \Psi_2(3)$, no $\alpha \in \mathbb{C}$ satisfies
$\boldsymbol{\sigma}(A - \alpha I_3) \prec_w \boldsymbol{\delta}(A)$ (indeed
$\alpha = 0$ gives $\boldsymbol{\sigma}(A) = (1, 1, 1)$ while $\alpha \ne 0$ gives
$\sigma_1(A - \alpha I_3) > 1$). -/
theorem not_isWeaklyMajorizedBy_sub_smul_diag_one_neg_one_one :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, 1]
    A ∈ unitDiscrepancyRankSet 3 2 ∧
      ∀ α : ℂ, ¬ TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A - α • 1))
        (discrepancyValues A) := by
  intro A
  let P := permUnitary (Equiv.swap (1 : Fin 3) 2)
  have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := Equiv.swap_apply_left 1 2
  have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := Equiv.swap_apply_right 1 2
  have hconj : A = P.1 * diagonal (fun i : Fin 3 ↦ (![(1 : ℝ), 1, -1] i : ℂ)) * P.1ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, permUnitary_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
        hs0, hs1, hs2]
  have hanti : Antitone ![(1 : ℝ), 1, -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hdisc : discrepancyValues A = ![1, 1, 0] := by
    rw [hconj, discrepancyValues_unitary_conj]
    ext i; fin_cases i <;>
      (rw [discrepancyValues_diagonal_of_antitone hanti]; norm_num)
  have hmem : A ∈ unitDiscrepancyRankSet 3 2 := by
    rw [mem_unitDiscrepancyRankSet_iff, hdisc]
    ext i; fin_cases i <;> simp [indicatorVec_apply]
  refine ⟨hmem, fun α hwm ↦ ?_⟩
  have hsub : A - α • 1 = diagonal ![1 - α, -1 - α, 1 - α] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have h1 := hwm.prefixSum_le 1
  have h3 := hwm.prefixSum_le 3
  rw [← kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_succ (by decide : 0 < 3),
    TauCeti.prefixSum_zero, zero_add, hdisc] at h1
  rw [← kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le (le_refl 3),
    hdisc, Fin.sum_univ_three] at h3
  have hk1_ge (r : Fin 3) : ‖(![1 - α, -1 - α, 1 - α] : Fin 3 → ℂ) r‖ ≤
      kyFanNorm (A - α • 1) 1 := by
    rw [hsub]
    obtain ⟨s, hscard, hsval⟩ :=
      (isGreatest_kyFanNorm_diagonal (k := 1) (by decide) (d := ![1 - α, -1 - α, 1 - α])).1
    dsimp only at hsval
    have hle := (isGreatest_kyFanNorm_diagonal (k := 1) (by decide)
      (d := ![1 - α, -1 - α, 1 - α])).2 ⟨{r}, by simp, rfl⟩
    simpa [Finset.sum_singleton] using hle
  have h_one_sub : ‖1 - α‖ ≤ 1 := (hk1_ge 0).trans (by simpa using h1)
  have h_neg_sub : ‖-1 - α‖ ≤ 1 := (hk1_ge 1).trans (by simpa using h1)
  have hα0 : α = 0 := by
    have hadd : ‖(1 - α) + (1 + α)‖ ≤ ‖1 - α‖ + ‖1 + α‖ := norm_add_le _ _
    have hneg : ‖1 + α‖ = ‖-1 - α‖ := by rw [← norm_neg (1 + α)]; ring_nf
    have h11 : ‖1 - α‖ = 1 := by linarith [show ‖(1 - α) + (1 + α)‖ = 2 by ring_nf; norm_num]
    have h12 : ‖1 + α‖ = 1 := by linarith [show ‖(1 - α) + (1 + α)‖ = 2 by ring_nf; norm_num]
    have hre1 : (1 - α.re) ^ 2 + (-α.im) ^ 2 = 1 := by
      have := congrArg (· ^ 2) h11
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hre2 : (1 + α.re) ^ 2 + α.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) h12
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hαre : α.re = 0 := by linarith
    have hαim2 : α.im ^ 2 = 0 := by rw [hαre] at hre2; linarith
    have hαim : α.im = 0 := sq_eq_zero_iff.mp hαim2
    exact Complex.ext hαre hαim
  rw [hα0, zero_smul, sub_zero] at h3
  have hk3 : kyFanNorm A 3 = 3 := by
    rw [show A = diagonal ![1, -1, 1] from rfl]
    obtain ⟨s, hscard, hsval⟩ :=
      (isGreatest_kyFanNorm_diagonal (k := 3) le_rfl (d := ![(1 : ℂ), -1, 1])).1
    rw [← hsval, Finset.eq_univ_of_card s (by simpa using hscard)]
    dsimp only; rw [Fin.sum_univ_three]
    norm_num
  norm_num [hk3] at h3

end MainInequalityAndCommutators

/-! ### 4. Corollary 5.6, eq. (5.8), skew-part/quadratic bounds, and Proposition 5.7 -/

section CorollariesAndProp57
variable {n : ℕ}

/-- **Corollary 5.6 (1)** (`application.tex:130-134`):
$\boldsymbol{\sigma}(A X - X B) \prec_w
2 \mu_2(\boldsymbol{\delta}(A \oplus B)) \boldsymbol{\sigma}(X)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul_blockAvg
    (A B X : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * X - X * B))
      ((2 : ℝ) • (blockAvg 2 n (discrepancyValues (blockMatrix2 A 0 0 B)) *
        singularValuesVec X)) :=
  (isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul A B X).trans
    ((isWeaklyMajorizedBy_mul_right_of_antitone
      (isWeaklyMajorizedBy_pairDiscrepancyValues_blockAvg_two A B)
      (antitone_singularValuesVec X) (singularValuesVec_nonneg X)).smul zero_le_two)

/-- **Corollary 5.6 (2a)** (`application.tex:135-138`):
$\boldsymbol{\sigma}(A - B) \prec_w 2 \boldsymbol{\delta}(A, B)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sub_pairDiscrepancyValues
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A - B))
      ((2 : ℝ) • pairDiscrepancyValues A B) := by
  simpa [singularValuesVec_one, mul_one] using
    isWeaklyMajorizedBy_singularValuesVec_mul_sub_mul A B 1

/-- **Corollary 5.6 (2b)** (`application.tex:135-138`):
$2 \boldsymbol{\delta}(A, B) \prec_w 2 \mu_2(\boldsymbol{\delta}(A \oplus B))$. -/
theorem isWeaklyMajorizedBy_two_smul_pairDiscrepancyValues_blockAvg
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy ((2 : ℝ) • pairDiscrepancyValues A B)
      ((2 : ℝ) • blockAvg 2 n (discrepancyValues (blockMatrix2 A 0 0 B))) :=
  (isWeaklyMajorizedBy_pairDiscrepancyValues_blockAvg_two A B).smul zero_le_two

/-- **Corollary 5.6 (2), combined** (`application.tex:135-138`):
$\boldsymbol{\sigma}(A - B) \prec_w 2 \mu_2(\boldsymbol{\delta}(A \oplus B))$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sub_blockAvg (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A - B))
      ((2 : ℝ) • blockAvg 2 n (discrepancyValues (blockMatrix2 A 0 0 B))) :=
  (isWeaklyMajorizedBy_singularValuesVec_sub_pairDiscrepancyValues A B).trans
    (isWeaklyMajorizedBy_two_smul_pairDiscrepancyValues_blockAvg A B)

/-- Block diagonal of two Hermitian matrices is Hermitian. -/
theorem isHermitian_blockMatrix2_diag {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (blockMatrix2 A 0 0 B).IsHermitian := by
  rw [IsHermitian, blockMatrix2_conjTranspose, conjTranspose_zero, hA.eq, hB.eq]

/-- **Spectral spread identity** (`application.tex:141`): for Hermitian $A, B \in M_n(\mathbb{C})$,
$2 \mu_2(\boldsymbol{\delta}(A \oplus B)) = \mathrm{spr}^+(A \oplus B)$. -/
theorem two_smul_blockAvg_blockMatrix2_of_isHermitian {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (2 : ℝ) • blockAvg 2 n (discrepancyValues (blockMatrix2 A 0 0 B)) =
      spectralSpread (isHermitian_blockMatrix2_diag hA hB) ∘
        Fin.cast (Nat.mul_div_cancel_left n zero_lt_two).symm := by
  rw [blockAvg_two_discrepancyValues_of_isHermitian (isHermitian_blockMatrix2_diag hA hB),
    smul_smul]
  norm_num

/-- **Eq. (5.8)** (`application.tex:143-151`):
$\boldsymbol{\sigma}(A) = 2 \boldsymbol{\delta}(A, 0)$. -/
theorem singularValuesVec_eq_two_smul_pairDiscrepancyValues_zero (A : Matrix (Fin n) (Fin n) ℂ) :
    singularValuesVec A = (2 : ℝ) • pairDiscrepancyValues A 0 := by
  have hnorm (k : ℕ) : pairDiscrepancyNorm A 0 k = kyFanNorm A k / 2 :=
    (isLeast_pairDiscrepancyNorm A 0 k).unique ⟨⟨0, by simp⟩, by
      rintro _ ⟨α, rfl⟩
      have htri := kyFanNorm_add_le (A - α • 1) (α • (1 : Matrix (Fin n) (Fin n) ℂ)) k
      rw [sub_add_cancel] at htri
      have h0 : kyFanNorm ((0 : Matrix (Fin n) (Fin n) ℂ) - α • 1) k =
          kyFanNorm (α • (1 : Matrix (Fin n) (Fin n) ℂ)) k := by rw [zero_sub, kyFanNorm_neg]
      dsimp only; rw [h0]; linarith⟩
  ext i; rw [Pi.smul_apply, smul_eq_mul, pairDiscrepancyValues_apply, hnorm ((i : ℕ) + 1),
    hnorm i, kyFanNorm_succ, singularValuesVec_apply]; ring

private lemma kyFanNorm_transpose (Z : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm Zᵀ k = kyFanNorm Z k := by
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary Z
  have hWt (W : unitaryGroup (Fin n) ℂ) : W.1ᵀ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hWW : W.1 * W.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self W
    rw [show (W.1ᵀ)ᴴ = (W.1ᴴ)ᵀ by ext i j; simp, ← transpose_mul, hWW, transpose_one]
  have hfac : Zᵀ = (⟨V.1ᵀ, hWt V⟩ : unitaryGroup (Fin n) ℂ).1 *
      diagonal (fun i : Fin n ↦ (singularValuesVec Z i : ℂ)) *
      (⟨U.1ᵀ, hWt U⟩ : unitaryGroup (Fin n) ℂ).1 := by
    calc Zᵀ = (U.1 * diagonal (fun i ↦ (singularValuesVec Z i : ℂ)) * V.1)ᵀ := by
          simpa [singularValuesVec_apply] using congrArg Matrix.transpose hSVD
      _ = V.1ᵀ * diagonal (fun i ↦ (singularValuesVec Z i : ℂ)) * U.1ᵀ := by
          rw [transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hsv : singularValuesVec Zᵀ = singularValuesVec Z := by
    ext i; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary Zᵀ (singularValuesVec Z)
      (singularValuesVec_nonneg Z) (antitone_singularValuesVec Z) ⟨V.1ᵀ, hWt V⟩ ⟨U.1ᵀ, hWt U⟩ hfac i
  rw [kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_eq_prefixSum_singularValuesVec, hsv]

/-- Hermitian operator representing the skew-Hermitian part $i \cdot \frac{A - A^*}{2}$. -/
theorem isHermitian_skewPart (A : Matrix (Fin n) (Fin n) ℂ) :
    (Complex.I • ((1 / 2 : ℂ) • (A - Aᴴ))).IsHermitian := by
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [one_div, map_inv₀, map_ofNat]
  rw [IsHermitian, conjTranspose_smul, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_I, hhalf, neg_smul, ← smul_neg,
    ← smul_neg, neg_sub]

/-- Repaired complex bound (`application.tex:153`):
$\boldsymbol{\sigma}(A - A^*) \prec_w 2 \boldsymbol{\delta}(A, A^*)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sub_conjTranspose_pair
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A - Aᴴ))
      ((2 : ℝ) • pairDiscrepancyValues A Aᴴ) :=
  isWeaklyMajorizedBy_singularValuesVec_sub_pairDiscrepancyValues A Aᴴ

/-- Repaired complex skew-part eigenvalue bound (`application.tex:153`):
$|\boldsymbol{\lambda}(i \frac{A - A^*}{2})|_\downarrow \prec_w \boldsymbol{\delta}(A, A^*)$. -/
theorem isWeaklyMajorizedBy_abs_eigVal_skewPart_pairDiscrepancyValues
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort fun i : Fin n ↦ |eigVal (isHermitian_skewPart A) i|)
      (pairDiscrepancyValues A Aᴴ) := by
  rw [← singularValuesVec_eq_decSort_abs_eigVal (isHermitian_skewPart A), singularValuesVec_smul,
    singularValuesVec_smul, Complex.norm_I, one_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h := (isWeaklyMajorizedBy_singularValuesVec_sub_conjTranspose_pair A).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h

/-- Repaired complex quadratic bound (`application.tex:153`):
$\boldsymbol{\sigma}(A^2 - A A^*) \prec_w 2 \boldsymbol{\sigma}(A) \boldsymbol{\delta}(A, A^*)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sq_sub_mul_conjTranspose_pair
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 - A * Aᴴ))
      ((2 : ℝ) • (singularValuesVec A * pairDiscrepancyValues A Aᴴ)) := by
  rw [show A ^ 2 - A * Aᴴ = A * (A - Aᴴ) by rw [sq, mul_sub]]
  have hprod := isWeaklyMajorizedBy_mul
    (TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec A) (singularValuesVec_nonneg A))
    (isWeaklyMajorizedBy_singularValuesVec_sub_conjTranspose_pair A)
  rw [show singularValuesVec A * ((2 : ℝ) • pairDiscrepancyValues A Aᴴ) =
      (2 : ℝ) • (singularValuesVec A * pairDiscrepancyValues A Aᴴ) by ext i; simp; ring] at hprod
  exact (isWeaklyMajorizedBy_singularValuesVec_mul A (A - Aᴴ)).trans hprod

/-- **Line 153 identity for real matrices**:
$\boldsymbol{\delta}(A, A^*) = \boldsymbol{\delta}(A)$. -/
theorem pairDiscrepancyValues_self_conjTranspose (A : Matrix (Fin n) (Fin n) ℝ) :
    pairDiscrepancyValues (A.map Complex.ofReal) (A.map Complex.ofReal)ᴴ =
      discrepancyValues (A.map Complex.ofReal) := by
  let AC := A.map Complex.ofReal
  have hAC : ACᴴ = ACᵀ := by ext i j; simp [AC]
  have hnorm (k : ℕ) : pairDiscrepancyNorm AC ACᴴ k = discrepancyNorm AC k := by
    have h1 := isLeast_pairDiscrepancyNorm AC ACᴴ k
    have hrange :
        (Set.range fun α : ℂ ↦ (kyFanNorm (AC - α • 1) k + kyFanNorm (ACᴴ - α • 1) k) / 2) =
        Set.range fun α : ℂ ↦ kyFanNorm (AC - α • 1) k := by
      ext r; simp only [Set.mem_range]; refine exists_congr fun α ↦ ?_
      rw [hAC, show ACᵀ - α • (1 : Matrix (Fin n) (Fin n) ℂ) = (AC - α • 1)ᵀ by
        rw [transpose_sub, transpose_smul, transpose_one], kyFanNorm_transpose]; ring_nf
    rw [hrange] at h1; exact h1.unique (isLeast_kyFanNorm_sub_smul (k := k) AC)
  ext i; simp only [pairDiscrepancyValues_apply, discrepancyValues_apply]; rw [hnorm, hnorm]

/-- **Line 153 skew-difference bound for real matrices**:
$\boldsymbol{\sigma}(A - A^*) \prec_w 2 \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sub_conjTranspose (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.IsWeaklyMajorizedBy
      (singularValuesVec (A.map Complex.ofReal - (A.map Complex.ofReal)ᴴ))
      ((2 : ℝ) • discrepancyValues (A.map Complex.ofReal)) := by
  rw [← pairDiscrepancyValues_self_conjTranspose A]
  exact isWeaklyMajorizedBy_singularValuesVec_sub_conjTranspose_pair (A.map Complex.ofReal)

/-- **Line 153 skew-part eigenvalue bound for real matrices**:
$|\boldsymbol{\lambda}(i \frac{A - A^*}{2})|_\downarrow \prec_w \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_abs_eigVal_skewPart_discrepancyValues (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort fun i : Fin n ↦ |eigVal (isHermitian_skewPart (A.map Complex.ofReal)) i|)
      (discrepancyValues (A.map Complex.ofReal)) := by
  rw [← pairDiscrepancyValues_self_conjTranspose A]
  exact isWeaklyMajorizedBy_abs_eigVal_skewPart_pairDiscrepancyValues (A.map Complex.ofReal)

/-- **Line 153 quadratic bound for real matrices**:
$\boldsymbol{\sigma}(A^2 - A A^*) \prec_w 2 \boldsymbol{\sigma}(A) \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_sq_sub_mul_conjTranspose
    (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ((A.map Complex.ofReal) ^ 2 -
        A.map Complex.ofReal * (A.map Complex.ofReal)ᴴ))
      ((2 : ℝ) • (singularValuesVec (A.map Complex.ofReal) *
        discrepancyValues (A.map Complex.ofReal))) := by
  rw [← pairDiscrepancyValues_self_conjTranspose A]
  exact isWeaklyMajorizedBy_singularValuesVec_sq_sub_mul_conjTranspose_pair (A.map Complex.ofReal)

/-- **Source note disproof (line 153, complex matrices)**: on
$A = \mathrm{diag}(i, 0) \in M_2(\mathbb{C})$,
$\boldsymbol{\delta}(A, A^*) \ne \boldsymbol{\delta}(A)$ and all three majorization claims in
line 153 fail. -/
theorem not_pairDiscrepancyValues_self_conjTranspose_complex :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 0]
    pairDiscrepancyValues A Aᴴ ≠ discrepancyValues A ∧
      ¬ TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A - Aᴴ)) ((2 : ℝ) • discrepancyValues A) ∧
      ¬ TauCeti.IsWeaklyMajorizedBy
          (TauCeti.decSort fun i : Fin 2 ↦ |eigVal (isHermitian_skewPart A) i|)
          (discrepancyValues A) ∧
      ¬ TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 - A * Aᴴ))
          ((2 : ℝ) • (singularValuesVec A * discrepancyValues A)) := by
  intro A
  have hdisc_A : discrepancyValues A = ![1 / 2, 1 / 2] := by
    have hA_eq : A = (Complex.I / 2 : ℂ) • (diagonal fun i : Fin 2 ↦ (![(1 : ℝ), -1] i : ℂ)) +
        (Complex.I / 2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hanti : Antitone ![(1 : ℝ), -1] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [hA_eq, discrepancyValues_add_smul_one, discrepancyValues_smul]
    ext i; fin_cases i <;>
      (rw [Pi.smul_apply, smul_eq_mul, discrepancyValues_diagonal_of_antitone hanti]; simp)
  have hAh : Aᴴ = diagonal ![-Complex.I, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hk1 (d : Fin 2 → ℂ) : ‖d 0‖ ≤ kyFanNorm (diagonal d) 1 := by
    simpa using (isGreatest_kyFanNorm_diagonal (k := 1) (by decide) (d := d)).2
      ⟨{0}, Finset.card_singleton 0, rfl⟩
  have hpd1 : 1 ≤ pairDiscrepancyNorm A Aᴴ 1 := by
    obtain ⟨⟨α, hα⟩, _⟩ := isLeast_pairDiscrepancyNorm A Aᴴ 1; rw [← hα]; dsimp only
    have h1 : ‖Complex.I - α‖ ≤ kyFanNorm (A - α • 1) 1 := by
      simpa [show diagonal ![Complex.I - α, -α] = A - α • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]] using hk1 ![Complex.I - α, -α]
    have h2 : ‖-Complex.I - α‖ ≤ kyFanNorm (Aᴴ - α • 1) 1 := by
      simpa [show diagonal ![-Complex.I - α, -α] = Aᴴ - α • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hAh]] using hk1 ![-Complex.I - α, -α]
    have htri := norm_add_le (Complex.I - α) (-(-Complex.I - α))
    rw [norm_neg, ← sub_eq_add_neg, show (Complex.I - α) - (-Complex.I - α) = 2 * Complex.I by
      ring, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at htri; linarith
  have hne : pairDiscrepancyValues A Aᴴ ≠ discrepancyValues A := fun h ↦ by
    have h0 := congr_fun h 0; rw [pairDiscrepancyValues_apply, hdisc_A] at h0
    have h0' : pairDiscrepancyNorm A Aᴴ 0 = 0 := by
      obtain ⟨⟨α, hα⟩, _⟩ := isLeast_pairDiscrepancyNorm A Aᴴ 0; simpa using hα.symm
    change pairDiscrepancyNorm A Aᴴ 1 - pairDiscrepancyNorm A Aᴴ 0 = 1 / 2 at h0
    rw [h0', sub_zero] at h0; linarith
  have hkf_sub : 2 ≤ kyFanNorm (A - Aᴴ) 1 := by
    simpa [norm_mul, show diagonal ![2 * Complex.I, 0] = A - Aᴴ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, hAh]; ring] using hk1 ![2 * Complex.I, 0]
  have hkf_sq : 2 ≤ kyFanNorm (A ^ 2 - A * Aᴴ) 1 := by
    simpa [show diagonal ![-2, 0] = A ^ 2 - A * Aᴴ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, A, hAh]; norm_num] using hk1 ![-2, 0]
  have hsv0 : singularValuesVec A 0 = 1 := by
    have hlo : 1 ≤ kyFanNorm A 1 := by simpa using hk1 ![Complex.I, 0]
    obtain ⟨s, hsc, hs⟩ :=
      (isGreatest_kyFanNorm_diagonal (k := 1) (by decide) (d := ![Complex.I, 0])).1
    dsimp only at hs
    have hhi : kyFanNorm A 1 ≤ 1 := by
      rw [← hs]; obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hsc
      rw [hr, Finset.sum_singleton]; fin_cases r <;> simp
    have hkfA : kyFanNorm A 1 = singularValuesVec A 0 := by
      rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_succ (by decide : 0 < 2),
        TauCeti.prefixSum_zero, zero_add]; rfl
    linarith
  refine ⟨hne, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.prefixSum_le 1
    rw [← kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_succ (by decide : 0 < 2),
      TauCeti.prefixSum_zero, zero_add, hdisc_A, Pi.smul_apply, smul_eq_mul] at h1
    norm_num at h1; linarith
  · have h1 := h.prefixSum_le 1
    rw [← singularValuesVec_eq_decSort_abs_eigVal (isHermitian_skewPart A),
      ← kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_smul, kyFanNorm_smul, Complex.norm_I,
      one_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, TauCeti.prefixSum_succ (by decide : 0 < 2),
      TauCeti.prefixSum_zero, zero_add, hdisc_A] at h1
    norm_num at h1; linarith
  · have h1 := h.prefixSum_le 1
    rw [← kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_succ (by decide : 0 < 2),
      TauCeti.prefixSum_zero, zero_add, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      show singularValuesVec A ⟨0, by decide⟩ = singularValuesVec A 0 from rfl, hsv0,
      hdisc_A] at h1
    norm_num at h1; linarith

/-- **Proposition 5.7 (1)** (`application.tex:154-158`): for every $X \in M_n(\mathbb{C})$,
$\|(X, X^*)\|_{(k)}^\delta = \min_{\alpha \in \mathbb{R}} \|X + \alpha I_n\|_{(k)}$. -/
theorem isLeast_pairDiscrepancyNorm_self_conjTranspose (X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    IsLeast (Set.range fun α : ℝ ↦ kyFanNorm (X + (α : ℂ) • 1) k)
      (pairDiscrepancyNorm X Xᴴ k) := by
  obtain ⟨⟨z₀, hz₀⟩, hmin⟩ := isLeast_pairDiscrepancyNorm X Xᴴ k
  have hlower (α : ℝ) : pairDiscrepancyNorm X Xᴴ k ≤ kyFanNorm (X + (α : ℂ) • 1) k := by
    refine hmin ⟨-(α : ℂ), ?_⟩
    change (kyFanNorm (X - (-(α : ℂ)) • 1) k + kyFanNorm (Xᴴ - (-(α : ℂ)) • 1) k) / 2 = _
    have h1 : X - (-(α : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) = X + (α : ℂ) • 1 := by
      rw [neg_smul, sub_neg_eq_add]
    have h2 : (Xᴴ - (-(α : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = X + (α : ℂ) • 1 := by
      rw [conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one,
        RCLike.star_def, map_neg, Complex.conj_ofReal, neg_smul, sub_neg_eq_add]
    rw [h1, ← kyFanNorm_conjTranspose (Xᴴ - (-(α : ℂ)) • 1) k, h2]; ring
  let α₀ : ℝ := -z₀.re
  have hupper : kyFanNorm (X + (α₀ : ℂ) • 1) k ≤ pairDiscrepancyNorm X Xᴴ k := by
    have havg : X + (α₀ : ℂ) • 1 =
        (1 / 2 : ℂ) • ((X - z₀ • 1) + (X - starRingEnd ℂ z₀ • 1)) := by
      have hzc : z₀ + starRingEnd ℂ z₀ = ((2 * z₀.re : ℝ) : ℂ) := by rw [Complex.add_conj]
      calc X + (α₀ : ℂ) • 1
          = (1 / 2 : ℂ) • ((2 : ℂ) • X - ((2 * z₀.re : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) := by
            rw [smul_sub, smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul,
              sub_eq_add_neg, ← neg_smul]
            congr 2; simp only [α₀, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
            ring
        _ = (1 / 2 : ℂ) • ((X - z₀ • 1) + (X - starRingEnd ℂ z₀ • 1)) := by
            rw [← hzc, add_smul, two_smul]; congr 1; abel
    have hconj : kyFanNorm (X - starRingEnd ℂ z₀ • 1) k = kyFanNorm (Xᴴ - z₀ • 1) k := by
      rw [← kyFanNorm_conjTranspose (Xᴴ - z₀ • 1) k, conjTranspose_sub, conjTranspose_conjTranspose,
        conjTranspose_smul, conjTranspose_one, RCLike.star_def]
    rw [havg, kyFanNorm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri := kyFanNorm_add_le (X - z₀ • 1) (X - starRingEnd ℂ z₀ • 1) k
    rw [hconj] at htri; dsimp only at hz₀; linarith
  exact ⟨⟨α₀, le_antisymm hupper (hlower α₀)⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ hlower α⟩

/-- **Proposition 5.7 (2)** (`application.tex:159-163`): for every $X \in M_n(\mathbb{C})$,
$\|(-X, X^*)\|_{(k)}^\delta = \min_{\alpha \in \mathbb{R}} \|X + i\alpha I_n\|_{(k)}$. -/
theorem isLeast_pairDiscrepancyNorm_neg_self_conjTranspose (X : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) :
    IsLeast (Set.range fun α : ℝ ↦ kyFanNorm (X + ((α : ℂ) * Complex.I) • 1) k)
      (pairDiscrepancyNorm (-X) Xᴴ k) := by
  let Y : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • X
  have hY : pairDiscrepancyNorm Y Yᴴ k = pairDiscrepancyNorm (-X) Xᴴ k := by
    rw [pairDiscrepancyNorm_def, pairDiscrepancyNorm_def]; congr 1; ext r; simp only [Set.mem_range]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨-Complex.I * z, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨Complex.I * w, ?_⟩⟩
    · have h1 : Y - z • 1 = Complex.I • (-X - (-Complex.I * z) • 1) := by
        dsimp only [Y]; rw [smul_sub, smul_neg, ← neg_smul, smul_smul]
        congr 2; ring_nf; simp [Complex.I_sq]
      have h2 : Yᴴ - z • 1 = Complex.I • (Xᴴ - (-Complex.I * z) • 1) := by
        simp only [Y, conjTranspose_smul, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
          smul_sub, smul_smul]; congr 2; ring_nf; simp [Complex.I_sq]
      rwa [h1, h2, kyFanNorm_smul, kyFanNorm_smul, Complex.norm_I, one_mul, one_mul] at hz
    · have h1 : Y - (Complex.I * w) • 1 = Complex.I • (-X - w • 1) := by
        rw [smul_sub, smul_neg, ← neg_smul, smul_smul]
      have h2 : Yᴴ - (Complex.I * w) • 1 = Complex.I • (Xᴴ - w • 1) := by
        simp only [Y, conjTranspose_smul, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
          smul_sub, smul_smul]
      rw [h1, h2, kyFanNorm_smul, kyFanNorm_smul, Complex.norm_I, one_mul, one_mul]
      exact hw
  have hrange : (Set.range fun α : ℝ ↦ kyFanNorm (Y + (α : ℂ) • 1) k) =
      Set.range fun α : ℝ ↦ kyFanNorm (X + ((α : ℂ) * Complex.I) • 1) k := by
    ext r; simp only [Set.mem_range]; refine exists_congr fun α ↦ ?_
    have hmat : Y + (α : ℂ) • 1 = (-Complex.I) • (X + ((α : ℂ) * Complex.I) • 1) := by
      simp only [Y, smul_add, smul_smul]; congr 2; ring_nf; simp [Complex.I_sq]
    rw [hmat, kyFanNorm_smul, norm_neg, Complex.norm_I, one_mul]
  simpa only [hY, hrange] using isLeast_pairDiscrepancyNorm_self_conjTranspose Y k

end CorollariesAndProp57

end Papers.arxiv_2111_11855
