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

public import Papers.arxiv_2111_11855.BlockMajorization
public import Papers.arxiv_2111_11855.HermitianInterlacing

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrepancy Values of Direct Sums, Block Averaging, and Spectral Spread

Section 4.5 (`properties.tex`, lines 577--635) of
*Introducing Discrepancy Values of Matrices and their Application to Bounding Norms of
Commutators* by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`): unitary invariance of
pair discrepancy values (eq. 4.10), block-averaging prefix sums, Proposition 4.23 on direct sums
$A \oplus B$, the even-dimension Hermitian spectral-spread identity
$\mu_2(\boldsymbol{\delta}(A)) = \frac{1}{2}\mathrm{spr}^+(A)$, Proposition 4.24 repaired to
weak majorization $\mu_k(\boldsymbol{\delta}(A)) \prec_w \mu_k(\boldsymbol{\sigma}(A))$ with a
positive semidefinite counterexample to entrywise inequality, and Lemma 4.25 on $k$-fold direct
sums $\bigoplus_{i=1}^k A$ together with a counterexample when copies of $A$ are replaced by
$A^*$.

## Main declarations

* Eq. (4.10) unitary invariance: `pairDiscrepancyNorm_unitary_conj`,
  `pairDiscrepancyValues_unitary_conj`, `pairDiscrepancyNorm_self_unitary_conj`,
  `pairDiscrepancyValues_self_unitary_conj`.
* Block averaging and Proposition 4.23: `prefixSum_blockAvg`, `prefixSum_div_nat`,
  `decSort_sumElim_self_of_antitone`, `weaklySubmajorizedBy_half_add_decSort_sumElim`,
  `isWeaklyMajorizedBy_half_add_decSort_sumElim`, `singularValuesVec_blockMatrix2_diag`,
  `isWeaklyMajorizedBy_pairDiscrepancyValues_blockMatrix2`,
  `isWeaklyMajorizedBy_decSort_sumElim_pairDiscrepancyValues_blockMatrix2`,
  `isWeaklyMajorizedBy_pairDiscrepancyValues_blockAvg_two`.
* Even-dimension spectral spread identity: `blockAvg_two_discrepancyValues_of_isHermitian`.
* Proposition 4.24 repaired & Counterexample:
  `isWeaklyMajorizedBy_blockAvg_discrepancyValues_singularValuesVec`,
  `isWeaklyMajorizedBy_blockAvg_two_discrepancyValues_singularValuesVec`,
  `isWeaklyMajorizedBy_half_spectralSpread_blockAvg_two_of_posSemidef`,
  `not_blockAvg_two_discrepancyValues_le_singularValuesVec_psd`.
* Lemma 4.25 & $A^*$ Counterexample: `directSumRepeat`, `directSumRepeat_def`,
  `directSumRepeat_apply`, `singularValuesVec_directSumRepeat`, `kyFanNorm_directSumRepeat`,
  `discrepancyNorm_directSumRepeat`, `blockAvg_discrepancyValues_directSumRepeat`,
  `not_blockAvg_two_discrepancyValues_blockMatrix2_conjTranspose`.

## Source correspondence

* `properties.tex`:
  eq. (4.10) (`lines 581--583`), Proposition 4.23 (`lines 585--601, 607`), even-dimension
  spectral spread (`line 607`), Proposition 4.24 (`lines 608--613`), Lemma 4.25 (`lines
  615--635`).

## Formalization notes

* Proposition 4.24 (`properties.tex`, lines 608--613) asserts entrywise inequality
  $\mu_2(\boldsymbol{\delta}(A)) \le \mu_2(\boldsymbol{\sigma}(A))$ for PSD matrices $A$. This
  fails on $A = \mathrm{diag}(3, 1, 0, 0) \succeq 0$, where $\mu_2(\boldsymbol{\delta}(A))_1 =
  1/2 > 0 = \mu_2(\boldsymbol{\sigma}(A))_1$
  (`not_blockAvg_two_discrepancyValues_le_singularValuesVec_psd`). The repaired bound is weak
  majorization $\mu_k(\boldsymbol{\delta}(A)) \prec_w \mu_k(\boldsymbol{\sigma}(A))$ for all
  $k > 0$ and all $A \in M_{kn}(\mathbb{C})$.
* The remark following Lemma 4.25 (`properties.tex`, line 635) asserts that the identity
  $\mu_k(\boldsymbol{\delta}(A \oplus \dots \oplus A)) = \boldsymbol{\delta}(A)$ remains valid
  when copies of $A$ are arbitrarily replaced by $A^*$. This fails already at $k = 2$ on
  $A = \mathrm{diag}(i, 0) \in M_2(\mathbb{C})$, where $\mu_2(\boldsymbol{\delta}(A \oplus
  A^*))_0 = 1 \ne 1/2 = \delta_0(A)$
  (`not_blockAvg_two_discrepancyValues_blockMatrix2_conjTranspose`).
-/

public section
noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Unitary invariance of pair discrepancy norms and values (eq. 4.10) -/

section PairUnitaryInvariance
variable {n : ℕ}

private lemma unitary_conj_sub_smul_one (Q : unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
    (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (Q : Matrix (Fin n) (Fin n) ℂ) - α • 1 =
      (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (M - α • 1) * (Q : Matrix (Fin n) (Fin n) ℂ) := by
  have hQQ : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hQQ]

private lemma kyFanNorm_conjTranspose_unitary_mul (Q : unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (Q : Matrix (Fin n) (Fin n) ℂ)) k =
      kyFanNorm M k := by
  have hQh : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      ((star Q : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    simp [star_eq_conjTranspose]
  rw [hQh, kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]

/-- Unitary similarity invariance of `pairDiscrepancyNorm`:
$\|(Q^* A Q, Q^* B Q)\|_{(k)}^\delta = \|(A, B)\|_{(k)}^\delta$. -/
@[simp] theorem pairDiscrepancyNorm_unitary_conj (Q : unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    pairDiscrepancyNorm
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ))
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * B * (Q : Matrix (Fin n) (Fin n) ℂ)) k =
      pairDiscrepancyNorm A B k := by
  rw [pairDiscrepancyNorm_def, pairDiscrepancyNorm_def]
  congr 1; ext r; simp only [Set.mem_range]
  exact exists_congr fun α ↦ by
    rw [unitary_conj_sub_smul_one, unitary_conj_sub_smul_one,
      kyFanNorm_conjTranspose_unitary_mul, kyFanNorm_conjTranspose_unitary_mul]

/-- Unitary similarity invariance of `pairDiscrepancyValues`:
$\boldsymbol{\delta}(Q^* A Q, Q^* B Q) = \boldsymbol{\delta}(A, B)$. -/
@[simp] theorem pairDiscrepancyValues_unitary_conj (Q : unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    pairDiscrepancyValues
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ))
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * B * (Q : Matrix (Fin n) (Fin n) ℂ)) =
      pairDiscrepancyValues A B := by
  ext i; simp [pairDiscrepancyValues_apply]

/-- Self-conjugation pair discrepancy norm (`properties.tex`, line 583):
$\|(A, Q^* A Q)\|_{(k)}^\delta = \|A\|_{(k)}^\delta$ for every $Q \in \mathbf{U}(n)$. -/
@[simp] theorem pairDiscrepancyNorm_self_unitary_conj (Q : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    pairDiscrepancyNorm A
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ)) k =
      discrepancyNorm A k := by
  rw [← pairDiscrepancyNorm_self A k, pairDiscrepancyNorm_def, pairDiscrepancyNorm_def]
  congr 1; ext r; simp only [Set.mem_range]
  exact exists_congr fun α ↦ by
    rw [unitary_conj_sub_smul_one, kyFanNorm_conjTranspose_unitary_mul]

/-- Self-conjugation pair discrepancy values (`properties.tex`, line 583):
$\boldsymbol{\delta}(A, Q^* A Q) = \boldsymbol{\delta}(A)$ for every $Q \in \mathbf{U}(n)$. -/
@[simp] theorem pairDiscrepancyValues_self_unitary_conj (Q : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    pairDiscrepancyValues A
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ)) =
      discrepancyValues A := by
  ext i; simp [pairDiscrepancyValues_apply]

end PairUnitaryInvariance

/-! ### 2. Block averaging, direct-sum singular values, and Proposition 4.23 -/

section DirectSumProp423

private abbrev twoMulEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm

private lemma mul_min_left (k m n : ℕ) : k * min m n = min (k * m) (k * n) := by
  rcases le_total m n with h | h <;> simp [h, Nat.mul_le_mul_left k h]

private lemma div_lt_of_fin_mul {k n : ℕ} (j : Fin (k * n)) : (j : ℕ) / k < n :=
  Nat.div_lt_of_lt_mul j.isLt

private lemma blockMatrix2_sub {n : ℕ}
    (A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockMatrix2 A₁₁ A₁₂ A₂₁ A₂₂ - blockMatrix2 B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMatrix2 (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  ext i j
  simp only [Matrix.sub_apply, blockMatrix2_def, submatrix_apply]
  cases twoMulEquiv n i <;> cases twoMulEquiv n j <;> simp

private lemma blockMatrix2_smul {n : ℕ} (c : ℂ)
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    c • blockMatrix2 A₁₁ A₁₂ A₂₁ A₂₂ =
      blockMatrix2 (c • A₁₁) (c • A₁₂) (c • A₂₁) (c • A₂₂) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, blockMatrix2_def, submatrix_apply]
  cases twoMulEquiv n i <;> cases twoMulEquiv n j <;> simp

/-- Prefix sum of length $m$ of `blockAvg k n x` equals $1 / k$ times the prefix sum of length
$k m$ of $x$. -/
theorem prefixSum_blockAvg (k n m : ℕ) (x : Fin (k * n) → ℝ) :
    TauCeti.prefixSum m (blockAvg k n x) = TauCeti.prefixSum (k * m) x / (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [TauCeti.prefixSum_def, blockAvg_def]
  rw [← TauCeti.prefixSum_min m, ← TauCeti.prefixSum_min (k * m), ← mul_min_left]
  set r := min m n
  have hr : r ≤ n := min_le_right m n
  have hkr : k * r ≤ k * n := Nat.mul_le_mul_left k hr
  rw [TauCeti.prefixSum_eq_sum_castLE hr, TauCeti.prefixSum_eq_sum_castLE hkr]
  simp_rw [blockAvg_apply, ← Finset.sum_div]
  congr 1
  let e : Fin r × Fin k ≃ Fin (k * r) := finProdFinEquiv.trans (finCongr (Nat.mul_comm r k))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg x (Fin.ext ?_)
  change k * (i : ℕ) + (j : ℕ) = (j : ℕ) + k * (i : ℕ)
  ring

/-- Prefix sum of length $k m$ of a $k$-fold duplicated tuple `j ↦ y ⟨j / k, _⟩` equals
$k$ times the length-$m$ prefix sum of `y`. -/
theorem prefixSum_div_nat {k n : ℕ} (y : Fin n → ℝ) (m : ℕ) :
    TauCeti.prefixSum (k * m)
        (fun j : Fin (k * n) ↦ y ⟨(j : ℕ) / k, Nat.div_lt_of_lt_mul j.isLt⟩) =
      (k : ℝ) * TauCeti.prefixSum m y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [← TauCeti.prefixSum_min (k * m), ← TauCeti.prefixSum_min m, ← mul_min_left]
  set r := min m n
  have hr : r ≤ n := min_le_right m n
  have hkr : k * r ≤ k * n := Nat.mul_le_mul_left k hr
  rw [TauCeti.prefixSum_eq_sum_castLE hkr, TauCeti.prefixSum_eq_sum_castLE hr]
  let e : Fin r × Fin k ≃ Fin (k * r) := finProdFinEquiv.trans (finCongr (Nat.mul_comm r k))
  have hcomp (p : Fin r × Fin k) :
      y ⟨(Fin.castLE hkr (e p) : ℕ) / k, div_lt_of_fin_mul (Fin.castLE hkr (e p))⟩ =
        y (Fin.castLE hr p.1) := by
    have hdiv : (Fin.castLE hkr (e p) : ℕ) / k = (p.1 : ℕ) := by
      change ((p.2 : ℕ) + k * (p.1 : ℕ)) / k = (p.1 : ℕ)
      rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt p.2.isLt, zero_add]
    exact congrArg y (Fin.ext hdiv)
  rw [← e.sum_comp fun j ↦ y ⟨(Fin.castLE hkr j : ℕ) / k, div_lt_of_fin_mul (Fin.castLE hkr j)⟩]
  simp_rw [hcomp]
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Odd-length prefix sum $(2q + 1)$ of a $2$-fold duplicated tuple equals the sum of the
length-$q$ and length-$(q + 1)$ prefix sums. -/
theorem prefixSum_two_mul_add_one_div_two {n q : ℕ} (hq : q < n) (y : Fin n → ℝ) :
    TauCeti.prefixSum (2 * q + 1)
        (fun j : Fin (2 * n) ↦ y ⟨(j : ℕ) / 2, by omega⟩) =
      TauCeti.prefixSum q y + TauCeti.prefixSum (q + 1) y := by
  have hlt : 2 * q < 2 * n := by omega
  rw [TauCeti.prefixSum_succ hlt]
  have hdiv2 : (fun j : Fin (2 * n) ↦ y ⟨(j : ℕ) / 2, by omega⟩) =
      fun j : Fin (2 * n) ↦ y ⟨(j : ℕ) / 2, Nat.div_lt_of_lt_mul j.isLt⟩ := rfl
  rw [hdiv2, prefixSum_div_nat y q, TauCeti.prefixSum_succ hq]
  have hidx : (⟨(2 * q : ℕ) / 2, by omega⟩ : Fin n) = ⟨q, hq⟩ := Fin.ext (by dsimp; omega)
  dsimp only; rw [hidx]; ring

/-- The decreasing rearrangement of `Sum.elim z z` (for antitone `z : Fin n → ℝ`) duplicates each
entry in pairs `j ↦ z ⟨j / 2, _⟩`. -/
theorem decSort_sumElim_self_of_antitone {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) :
    TauCeti.decSort
        (Sum.elim z z ∘ (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm) =
      fun j : Fin (2 * n) ↦ z ⟨(j : ℕ) / 2, by omega⟩ := by
  let τ : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := fun s ↦ match s with
        | Sum.inl r => ⟨2 * (r : ℕ), by omega⟩
        | Sum.inr r => ⟨2 * (r : ℕ) + 1, by omega⟩
      invFun := fun j ↦ if (j : ℕ) % 2 = 0
        then Sum.inl ⟨(j : ℕ) / 2, by omega⟩ else Sum.inr ⟨(j : ℕ) / 2, by omega⟩
      left_inv := fun s ↦ by
        rcases s with r | r
        · simp only [show (2 * (r : ℕ)) % 2 = 0 by omega, ↓reduceIte, Sum.inl.injEq]
          ext; dsimp; omega
        · simp only [show ¬ (2 * (r : ℕ) + 1) % 2 = 0 by omega, ↓reduceIte, Sum.inr.injEq]
          ext; dsimp; omega
      right_inv := fun j ↦ by dsimp only; split_ifs <;> (ext; dsimp; omega) }
  let σ : Equiv.Perm (Fin (2 * n)) := τ.symm.trans (twoMulEquiv n).symm
  have hperm : (Sum.elim z z ∘ twoMulEquiv n) ∘ σ =
      fun j : Fin (2 * n) ↦ z ⟨(j : ℕ) / 2, by omega⟩ := by
    ext j
    simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.apply_symm_apply]
    rcases hj : τ.symm j with r | r
    · have hval : (j : ℕ) = 2 * (r : ℕ) := by
        simpa [τ] using congrArg Fin.val ((Equiv.symm_apply_eq τ).mp hj)
      simp only [Sum.elim_inl]
      exact congrArg z (Fin.ext (by dsimp; omega))
    · have hval : (j : ℕ) = 2 * (r : ℕ) + 1 := by
        simpa [τ] using congrArg Fin.val ((Equiv.symm_apply_eq τ).mp hj)
      simp only [Sum.elim_inr]
      exact congrArg z (Fin.ext (by dsimp; omega))
  have hperm_symm : (Sum.elim z z ∘ twoMulEquiv n) =
      (fun j : Fin (2 * n) ↦ z ⟨(j : ℕ) / 2, by omega⟩) ∘ σ.symm := by
    rw [← hperm, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hanti : Antitone (fun j : Fin (2 * n) ↦ z ⟨(j : ℕ) / 2, by omega⟩) :=
    fun a b hab ↦ hz (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))
  rw [hperm_symm, TauCeti.decSort_comp_perm, TauCeti.decSort_eq_self_of_antitone hanti]

/-- Vector majorization lemma (`properties.tex`, lines 592--595) in `WeaklySubmajorizedBy` form:
for arbitrary $x, y \in \mathbb{R}^n$,
$\bigl(\frac{x^\downarrow + y^\downarrow}{2}, \frac{x^\downarrow + y^\downarrow}{2}\bigr) \prec_w
(x, y)^\downarrow$. -/
theorem weaklySubmajorizedBy_half_add_decSort_sumElim {n : ℕ} (x y : Fin n → ℝ) :
    TauCeti.WeaklySubmajorizedBy
      (fun j : Fin (2 * n) ↦
        (TauCeti.decSort x ⟨(j : ℕ) / 2, by omega⟩ +
          TauCeti.decSort y ⟨(j : ℕ) / 2, by omega⟩) / 2)
      (Sum.elim x y ∘ (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm) := by
  let lhs : Fin (2 * n) → ℝ := fun j ↦
    (TauCeti.decSort x ⟨(j : ℕ) / 2, by omega⟩ + TauCeti.decSort y ⟨(j : ℕ) / 2, by omega⟩) / 2
  let rhs : Fin (2 * n) → ℝ := Sum.elim x y ∘ twoMulEquiv n
  have hlhs_anti : Antitone lhs := fun a b hab ↦
    div_le_div_of_nonneg_right
      (add_le_add (TauCeti.decSort_antitone x (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab)))
        (TauCeti.decSort_antitone y (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))))
      zero_le_two
  have hpair_le {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
      TauCeti.prefixSum a (TauCeti.decSort x) + TauCeti.prefixSum b (TauCeti.decSort y) ≤
        TauCeti.prefixSum (a + b) (TauCeti.decSort rhs) := by
    obtain ⟨S₁, hS₁card, hS₁⟩ := exists_finset_sum_eq_prefixSum_decSort x ha
    obtain ⟨S₂, hS₂card, hS₂⟩ := exists_finset_sum_eq_prefixSum_decSort y hb
    let eL : Fin n ↪ Fin (2 * n) :=
      ⟨fun i ↦ (twoMulEquiv n).symm (Sum.inl i),
        fun u v h ↦ Sum.inl.inj ((twoMulEquiv n).symm.injective h)⟩
    let eR : Fin n ↪ Fin (2 * n) :=
      ⟨fun i ↦ (twoMulEquiv n).symm (Sum.inr i),
        fun u v h ↦ Sum.inr.inj ((twoMulEquiv n).symm.injective h)⟩
    have hdisj : Disjoint (S₁.map eL) (S₂.map eR) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨u, -, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨v, -, hv⟩
      exact Sum.inr_ne_inl ((twoMulEquiv n).symm.injective hv)
    let T := S₁.map eL ∪ S₂.map eR
    have hTcard : T.card = a + b := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hS₁card, hS₂card]
    have heL (i : Fin n) : rhs (eL i) = x i := by
      change Sum.elim x y (twoMulEquiv n ((twoMulEquiv n).symm (Sum.inl i))) = x i
      rw [Equiv.apply_symm_apply, Sum.elim_inl]
    have heR (i : Fin n) : rhs (eR i) = y i := by
      change Sum.elim x y (twoMulEquiv n ((twoMulEquiv n).symm (Sum.inr i))) = y i
      rw [Equiv.apply_symm_apply, Sum.elim_inr]
    have hTsum : ∑ j ∈ T, rhs j =
        TauCeti.prefixSum a (TauCeti.decSort x) + TauCeti.prefixSum b (TauCeti.decSort y) := by
      rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, hS₁, hS₂]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ heL i
      · exact Finset.sum_congr rfl fun i _ ↦ heR i
    rw [← hTsum, ← hTcard]
    exact TauCeti.sum_le_prefixSum_decSort rhs T
  refine TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_
  rw [TauCeti.decSort_eq_self_of_antitone hlhs_anti, ← TauCeti.prefixSum_min k lhs,
    ← TauCeti.prefixSum_min k (TauCeti.decSort rhs)]
  set m := min k (2 * n)
  have hm : m ≤ 2 * n := min_le_right k (2 * n)
  let avg : Fin n → ℝ := fun r ↦ (TauCeti.decSort x r + TauCeti.decSort y r) / 2
  have havg_sum (r : ℕ) :
      TauCeti.prefixSum r avg =
        (TauCeti.prefixSum r (TauCeti.decSort x) + TauCeti.prefixSum r (TauCeti.decSort y)) /
          2 := by
    simp only [TauCeti.prefixSum_def, avg, ← Finset.sum_div, Finset.sum_add_distrib]
  have hlhs_eq : lhs =
      fun j : Fin (2 * n) ↦ avg ⟨(j : ℕ) / 2, Nat.div_lt_of_lt_mul j.isLt⟩ := rfl
  rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩
  · rw [hq, hlhs_eq, prefixSum_div_nat avg q, havg_sum q]
    have hq_le : q ≤ n := by omega
    have hle := hpair_le hq_le hq_le
    rw [show q + q = 2 * q by omega] at hle
    linarith
  · have hqn : q < n := by omega
    have hlhs_eq' : lhs = fun j : Fin (2 * n) ↦ avg ⟨(j : ℕ) / 2, by omega⟩ := rfl
    rw [hq, hlhs_eq', prefixSum_two_mul_add_one_div_two hqn avg, havg_sum q, havg_sum (q + 1)]
    have h1 := hpair_le (by omega : q + 1 ≤ n) (by omega : q ≤ n)
    have h2 := hpair_le (by omega : q ≤ n) (by omega : q + 1 ≤ n)
    rw [show q + 1 + q = 2 * q + 1 by omega] at h1
    rw [show q + (q + 1) = 2 * q + 1 by omega] at h2
    linarith

/-- Vector majorization lemma (`properties.tex`, lines 592--595) in `TauCeti.IsWeaklyMajorizedBy`
form for antitone nonnegative $x, y : \mathrm{Fin}\;n \to \mathbb{R}$. -/
theorem isWeaklyMajorizedBy_half_add_decSort_sumElim {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    TauCeti.IsWeaklyMajorizedBy
      (fun j : Fin (2 * n) ↦ (x ⟨(j : ℕ) / 2, by omega⟩ + y ⟨(j : ℕ) / 2, by omega⟩) / 2)
      (TauCeti.decSort
        (Sum.elim x y ∘ (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm)) := by
  have hsub := weaklySubmajorizedBy_half_add_decSort_sumElim x y
  rw [TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy] at hsub
  have hanti : Antitone
      (fun j : Fin (2 * n) ↦ (x ⟨(j : ℕ) / 2, by omega⟩ + y ⟨(j : ℕ) / 2, by omega⟩) / 2) :=
    fun a b hab ↦ div_le_div_of_nonneg_right
      (add_le_add (hx (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab)))
        (hy (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))))
      zero_le_two
  have hnn_l : 0 ≤
      fun j : Fin (2 * n) ↦ (x ⟨(j : ℕ) / 2, by omega⟩ + y ⟨(j : ℕ) / 2, by omega⟩) / 2 :=
    fun j ↦ div_nonneg (add_nonneg (hx0 _) (hy0 _)) zero_le_two
  have hnn_r : 0 ≤ TauCeti.decSort (Sum.elim x y ∘ twoMulEquiv n) := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, Function.comp_apply]
    cases twoMulEquiv n (Tuple.sortDesc (Sum.elim x y ∘ twoMulEquiv n) j) with
    | inl r => exact hx0 r
    | inr r => exact hy0 r
  rw [TauCeti.isWeaklyMajorizedBy_iff_weaklySubmajorizedBy]
  refine ⟨hanti, TauCeti.decSort_antitone _, hnn_l, hnn_r, ?_⟩
  simpa only [TauCeti.weaklySubmajorizedBy_iff, TauCeti.decSort_decSort] using hsub

/-- Singular values of the $2 \times 2$ block-diagonal matrix `blockMatrix2 A 0 0 B` equal the
decreasing rearrangement of `(singularValuesVec A, singularValuesVec B)`. -/
theorem singularValuesVec_blockMatrix2_diag {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    singularValuesVec (blockMatrix2 A 0 0 B) =
      TauCeti.decSort (Sum.elim (singularValuesVec A) (singularValuesVec B) ∘
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm) := by
  obtain ⟨U₁, V₁, hSVD₁⟩ := exists_unitary_mul_diagonal_mul_unitary A
  obtain ⟨U₂, V₂, hSVD₂⟩ := exists_unitary_mul_diagonal_mul_unitary B
  let d₁ : Fin n → ℂ := fun i ↦ (singularValuesVec A i : ℂ)
  let d₂ : Fin n → ℂ := fun i ↦ (singularValuesVec B i : ℂ)
  let U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := blockMatrix2 U₁.1 0 0 U₂.1
  let V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := blockMatrix2 V₁.1 0 0 V₂.1
  have hU : U ∈ unitaryGroup (Fin (2 * n)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have h1 : U₁.1ᴴ * U₁.1 = 1 := by simpa [star_eq_conjTranspose] using U₁.2.1
    have h2 : U₂.1ᴴ * U₂.1 = 1 := by simpa [star_eq_conjTranspose] using U₂.2.1
    simp [U, blockMatrix2_conjTranspose, blockMatrix2_mul, h1, h2, blockMatrix2_one]
  have hV : V ∈ unitaryGroup (Fin (2 * n)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have h1 : V₁.1ᴴ * V₁.1 = 1 := by simpa [star_eq_conjTranspose] using V₁.2.1
    have h2 : V₂.1ᴴ * V₂.1 = 1 := by simpa [star_eq_conjTranspose] using V₂.2.1
    simp [V, blockMatrix2_conjTranspose, blockMatrix2_mul, h1, h2, blockMatrix2_one]
  let w : Fin (2 * n) → ℝ :=
    Sum.elim (singularValuesVec A) (singularValuesVec B) ∘ twoMulEquiv n
  let σ : Equiv.Perm (Fin (2 * n)) := Tuple.sortDesc w
  let P : unitaryGroup (Fin (2 * n)) ℂ := permUnitary σ
  have hdiag_perm :
      diagonal (fun j : Fin (2 * n) ↦ (w j : ℂ)) =
        (P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) *
          diagonal (fun j : Fin (2 * n) ↦ ((TauCeti.decSort w j : ℝ) : ℂ)) *
          (P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [diagonal_apply, P, permUnitary_apply, Matrix.mul_apply, conjTranspose_apply,
      RCLike.star_def, TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (σ.symm i)]
      · by_cases hij : i = j
        · subst hij; simp [σ]
        · simp [hij, Ne.symm hij]
      · intro r _ hr
        have hne : σ.symm i ≠ r := hr.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      have hne : i ≠ σ r := fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfac : blockMatrix2 A 0 0 B =
      ((⟨U, hU⟩ * P : unitaryGroup (Fin (2 * n)) ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) *
        diagonal (fun j : Fin (2 * n) ↦ ((TauCeti.decSort w j : ℝ) : ℂ)) *
        ((star P * ⟨V, hV⟩ : unitaryGroup (Fin (2 * n)) ℂ) :
          Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) := by
    have hA : A = U₁.1 * diagonal d₁ * V₁.1 := by
      simpa [d₁, singularValuesVec_apply] using hSVD₁
    have hB : B = U₂.1 * diagonal d₂ * V₂.1 := by
      simpa [d₂, singularValuesVec_apply] using hSVD₂
    have hblock : blockMatrix2 A 0 0 B = U * diagonal (fun j : Fin (2 * n) ↦ (w j : ℂ)) * V := by
      have hw : (fun j : Fin (2 * n) ↦ (w j : ℂ)) = Sum.elim d₁ d₂ ∘ twoMulEquiv n := by
        ext j; dsimp only [w, d₁, d₂, Function.comp_apply]
        cases twoMulEquiv n j <;> simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hw, ← blockMatrix2_diagonal d₁ d₂]
      simp only [U, V, blockMatrix2_mul, zero_mul, mul_zero, add_zero, zero_add]
      rw [← hA, ← hB]
    rw [hblock, hdiag_perm]
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
  have hnn : ∀ j : Fin (2 * n), 0 ≤ TauCeti.decSort w j := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    dsimp only [w, Function.comp_apply]
    cases twoMulEquiv n (σ j) with
    | inl r => exact singularValuesVec_nonneg A r
    | inr r => exact singularValuesVec_nonneg B r
  ext i
  rw [singularValuesVec_apply]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (blockMatrix2 A 0 0 B)
    (TauCeti.decSort w) hnn (TauCeti.decSort_antitone w)
    (⟨U, hU⟩ * P) (star P * ⟨V, hV⟩) hfac i

/-- **Proposition 4.23, doubled-vector form** (`properties.tex`, lines 585--601):
$(\boldsymbol{\delta}(A, B), \boldsymbol{\delta}(A, B)) \prec_w
\boldsymbol{\delta}(A \oplus B)$. -/
theorem isWeaklyMajorizedBy_pairDiscrepancyValues_blockMatrix2 {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun j : Fin (2 * n) ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, by omega⟩)
      (discrepancyValues (blockMatrix2 A 0 0 B)) := by
  let f : Fin (2 * n) → ℝ :=
    fun j ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, by omega⟩
  have hf_anti : Antitone f := fun a b hab ↦
    antitone_pairDiscrepancyValues A B (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))
  have hf_nn : 0 ≤ f := fun j ↦ pairDiscrepancyValues_nonneg A B _
  refine ⟨hf_anti, antitone_discrepancyValues _, hf_nn, discrepancyValues_nonneg _, fun k ↦ ?_⟩
  rw [← TauCeti.prefixSum_min k f, ← TauCeti.prefixSum_min k (discrepancyValues _)]
  set m := min k (2 * n)
  have hm : m ≤ 2 * n := min_le_right k (2 * n)
  rw [prefixSum_discrepancyValues_eq]
  obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := m) (blockMatrix2 A 0 0 B)
  rw [← hα]; dsimp only
  have hshift : blockMatrix2 A 0 0 B - α • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) =
      blockMatrix2 (A - α • 1) 0 0 (B - α • 1) := by
    rw [← blockMatrix2_one (n := n), blockMatrix2_smul, blockMatrix2_sub]
    simp
  rw [hshift, kyFanNorm_eq_prefixSum_singularValuesVec, singularValuesVec_blockMatrix2_diag]
  let x := singularValuesVec (A - α • 1)
  let y := singularValuesVec (B - α • 1)
  have hvec := (isWeaklyMajorizedBy_half_add_decSort_sumElim
    (antitone_singularValuesVec (A - α • 1)) (antitone_singularValuesVec (B - α • 1))
    (singularValuesVec_nonneg _) (singularValuesVec_nonneg _)).prefixSum_le m
  refine le_trans ?_ hvec
  let g : Fin n → ℝ := fun r ↦ (x r + y r) / 2
  have hg_sum (r : ℕ) :
      TauCeti.prefixSum r g =
        (TauCeti.prefixSum r x + TauCeti.prefixSum r y) / 2 := by
    simp only [TauCeti.prefixSum_def, g, ← Finset.sum_div, Finset.sum_add_distrib]
  have hf_eq : f = fun j : Fin (2 * n) ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, by omega⟩ := rfl
  have hf_div : (fun j : Fin (2 * n) ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, by omega⟩) =
      fun j : Fin (2 * n) ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, div_lt_of_fin_mul j⟩ := rfl
  have hxy_eq : (fun j : Fin (2 * n) ↦
      (x ⟨(j : ℕ) / 2, by omega⟩ + y ⟨(j : ℕ) / 2, by omega⟩) / 2) =
      fun j : Fin (2 * n) ↦ g ⟨(j : ℕ) / 2, by omega⟩ := rfl
  have hxy_div : (fun j : Fin (2 * n) ↦
      (x ⟨(j : ℕ) / 2, by omega⟩ + y ⟨(j : ℕ) / 2, by omega⟩) / 2) =
      fun j : Fin (2 * n) ↦ g ⟨(j : ℕ) / 2, div_lt_of_fin_mul j⟩ := rfl
  have hpair (q : ℕ) :
      pairDiscrepancyNorm A B q ≤ (TauCeti.prefixSum q x + TauCeti.prefixSum q y) / 2 := by
    rw [← kyFanNorm_eq_prefixSum_singularValuesVec, ← kyFanNorm_eq_prefixSum_singularValuesVec]
    exact (isLeast_pairDiscrepancyNorm A B q).2 ⟨α, rfl⟩
  rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩
  · have hqn : q ≤ n := by omega
    rw [hq, hf_eq, hf_div, hxy_div, prefixSum_div_nat (pairDiscrepancyValues A B) q,
      prefixSum_div_nat g q, hg_sum q, prefixSum_pairDiscrepancyValues A B hqn]
    norm_num; linarith [hpair q]
  · have hqn : q < n := by omega
    rw [hq, hf_eq, hxy_eq,
      prefixSum_two_mul_add_one_div_two hqn (pairDiscrepancyValues A B),
      prefixSum_two_mul_add_one_div_two hqn g, hg_sum q, hg_sum (q + 1),
      prefixSum_pairDiscrepancyValues A B hqn.le,
      prefixSum_pairDiscrepancyValues A B (Nat.succ_le_of_lt hqn)]
    linarith [hpair q, hpair (q + 1)]

/-- **Proposition 4.23, sorted concatenated form**:
$(\boldsymbol{\delta}(A, B), \boldsymbol{\delta}(A, B))^\downarrow \prec_w
\boldsymbol{\delta}(A \oplus B)$. -/
theorem isWeaklyMajorizedBy_decSort_sumElim_pairDiscrepancyValues_blockMatrix2 {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort (Sum.elim (pairDiscrepancyValues A B) (pairDiscrepancyValues A B) ∘
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm))
      (discrepancyValues (blockMatrix2 A 0 0 B)) := by
  rw [decSort_sumElim_self_of_antitone (antitone_pairDiscrepancyValues A B)]
  exact isWeaklyMajorizedBy_pairDiscrepancyValues_blockMatrix2 A B

/-- **Proposition 4.23, block-averaged form** (`properties.tex`, line 607):
$\boldsymbol{\delta}(A, B) \prec_w \mu_2(\boldsymbol{\delta}(A \oplus B))$. -/
theorem isWeaklyMajorizedBy_pairDiscrepancyValues_blockAvg_two {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (pairDiscrepancyValues A B)
      (blockAvg 2 n (discrepancyValues (blockMatrix2 A 0 0 B))) := by
  refine ⟨antitone_pairDiscrepancyValues A B,
    antitone_blockAvg zero_lt_two (antitone_discrepancyValues _),
    pairDiscrepancyValues_nonneg A B, blockAvg_nonneg (discrepancyValues_nonneg _), fun m ↦ ?_⟩
  rw [prefixSum_blockAvg]
  have h2 := (isWeaklyMajorizedBy_pairDiscrepancyValues_blockMatrix2 A B).prefixSum_le (2 * m)
  have hdiv : (fun j : Fin (2 * n) ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, by omega⟩) =
      fun j : Fin (2 * n) ↦ pairDiscrepancyValues A B ⟨(j : ℕ) / 2, div_lt_of_fin_mul j⟩ := rfl
  rw [hdiv, prefixSum_div_nat] at h2
  norm_num at h2 ⊢; linarith

end DirectSumProp423

/-! ### 3. Even-dimension spectral spread identity and Proposition 4.24 -/

section SpectralSpreadAndProp424

/-- **Even-dimension spectral spread identity** (`properties.tex`, line 607): for any Hermitian
matrix $A \in M_{2m}(\mathbb{C})$,
$\mu_2(\boldsymbol{\delta}(A)) = \frac{1}{2}\mathrm{spr}^+(A)$. -/
theorem blockAvg_two_discrepancyValues_of_isHermitian {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hA : A.IsHermitian) :
    blockAvg 2 m (discrepancyValues A) =
      (1 / 2 : ℝ) •
        (spectralSpread hA ∘ Fin.cast (Nat.mul_div_cancel_left m zero_lt_two).symm) := by
  ext i
  rw [blockAvg_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  let r : Fin ((2 * m) / 2) := Fin.cast (Nat.mul_div_cancel_left m zero_lt_two).symm i
  obtain ⟨h0, h1⟩ := discrepancyValues_of_isHermitian_pair hA r
  simp only [Fin.val_zero, Fin.val_one]
  have hi0 : (⟨2 * (i : ℕ) + 0, by omega⟩ : Fin (2 * m)) =
      ⟨2 * (r : ℕ), by omega⟩ := Fin.ext (by simp [r])
  have hi1 : (⟨2 * (i : ℕ) + 1, by omega⟩ : Fin (2 * m)) =
      ⟨2 * (r : ℕ) + 1, by omega⟩ := Fin.ext (by simp [r])
  rw [hi0, hi1, h0, h1]
  ring

/-- **Repaired Proposition 4.24, general $k$-block form**: for any $k > 0$ and any square matrix
$A \in M_{kn}(\mathbb{C})$, $\mu_k(\boldsymbol{\delta}(A)) \prec_w
\mu_k(\boldsymbol{\sigma}(A))$. -/
theorem isWeaklyMajorizedBy_blockAvg_discrepancyValues_singularValuesVec {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (blockAvg k n (discrepancyValues A))
      (blockAvg k n (singularValuesVec A)) :=
  ⟨antitone_blockAvg hk (antitone_discrepancyValues A),
    antitone_blockAvg hk (antitone_singularValuesVec A),
    blockAvg_nonneg (discrepancyValues_nonneg A),
    blockAvg_nonneg (singularValuesVec_nonneg A), fun m ↦ by
      rw [prefixSum_blockAvg, prefixSum_blockAvg]
      exact div_le_div_of_nonneg_right
        ((isWeaklyMajorizedBy_discrepancyValues_singularValuesVec A).prefixSum_le (k * m))
        (Nat.cast_nonneg k)⟩

/-- **Repaired Proposition 4.24, $k = 2$ specialization**:
$\mu_2(\boldsymbol{\delta}(A)) \prec_w \mu_2(\boldsymbol{\sigma}(A))$ for every
$A \in M_{2m}(\mathbb{C})$. -/
theorem isWeaklyMajorizedBy_blockAvg_two_discrepancyValues_singularValuesVec {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (blockAvg 2 m (discrepancyValues A))
      (blockAvg 2 m (singularValuesVec A)) :=
  isWeaklyMajorizedBy_blockAvg_discrepancyValues_singularValuesVec zero_lt_two A

/-- **Repaired Proposition 4.24 for positive semidefinite matrices**:
$\frac{1}{2}\mathrm{spr}^+(A) \prec_w \mu_2(\boldsymbol{\lambda}(A))$ when $A \succeq 0$. -/
theorem isWeaklyMajorizedBy_half_spectralSpread_blockAvg_two_of_posSemidef {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hA : A.PosSemidef) :
    TauCeti.IsWeaklyMajorizedBy
      ((1 / 2 : ℝ) •
        (spectralSpread hA.isHermitian ∘
          Fin.cast (Nat.mul_div_cancel_left m zero_lt_two).symm))
      (blockAvg 2 m (eigVal hA.isHermitian)) := by
  rw [← blockAvg_two_discrepancyValues_of_isHermitian hA.isHermitian,
    ← show singularValuesVec A = eigVal hA.isHermitian from
      funext (singularValuesVec_of_eigenvalues₀_nonneg hA.isHermitian hA.eigenvalues₀_nonneg)]
  exact isWeaklyMajorizedBy_blockAvg_two_discrepancyValues_singularValuesVec A

/-- **Source note disproof (Proposition 4.24, `properties.tex:608-613`)**:
the $4 \times 4$ positive semidefinite matrix $A = \mathrm{diag}(3, 1, 0, 0)$ satisfies
$\mu_2(\boldsymbol{\delta}(A))_1 = 1 / 2 > 0 = \mu_2(\boldsymbol{\sigma}(A))_1$, refuting
the entrywise inequality $\mu_2(\boldsymbol{\delta}(A)) \le \mu_2(\boldsymbol{\sigma}(A))$. -/
theorem not_blockAvg_two_discrepancyValues_le_singularValuesVec_psd :
    let A : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![3, 1, 0, 0]
    A.PosSemidef ∧
      ¬ ∀ i : Fin 2,
        blockAvg 2 2 (discrepancyValues A) i ≤ blockAvg 2 2 (singularValuesVec A) i := by
  intro A
  let d : Fin 4 → ℝ := ![3, 1, 0, 0]
  have hAd : A = diagonal fun i : Fin 4 ↦ (d i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, d]
  have hd_nn : ∀ i : Fin 4, 0 ≤ d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [d]
  have hA_psd : A.PosSemidef := by
    rw [hAd, posSemidef_diagonal_iff]
    intro i; simp [Complex.le_def, hd_nn i]
  have hsv : singularValuesVec A = d := by
    ext i; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A d hd_nn hd_anti 1 1
      (by simp [hAd]) i
  have hdisc2 : discrepancyValues A 2 = 1 / 2 := by
    rw [hAd, discrepancyValues_diagonal_of_antitone hd_anti 2]; norm_num [d]
  have hdisc3 : discrepancyValues A 3 = 1 / 2 := by
    rw [hAd, discrepancyValues_diagonal_of_antitone hd_anti 3]; norm_num [d]
  have hmu_disc : blockAvg 2 2 (discrepancyValues A) 1 = 1 / 2 := by
    rw [blockAvg_apply, Fin.sum_univ_two]
    simp only [Fin.val_one, Fin.val_zero]
    rw [show (⟨2 * 1 + 0, by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨2 * 1 + 1, by decide⟩ : Fin 4) = 3 from rfl, hdisc2, hdisc3]
    norm_num
  have hmu_sv : blockAvg 2 2 (singularValuesVec A) 1 = 0 := by
    rw [blockAvg_apply, Fin.sum_univ_two, hsv]
    simp only [Fin.val_one, Fin.val_zero]
    norm_num [d]
  refine ⟨hA_psd, fun hle ↦ ?_⟩
  have h1 := hle 1
  rw [hmu_disc, hmu_sv] at h1
  linarith

end SpectralSpreadAndProp424

/-! ### 4. Repeated direct sums (Lemma 4.25) and the $A^*$ Counterexample -/

section DirectSumRepeat

/-- $k$-fold direct sum $\bigoplus_{r = 1}^k A \in M_{kn}(\mathbb{C})$ of a square matrix
$A \in M_n(\mathbb{C})$. -/
def directSumRepeat (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (k * n)) (Fin (k * n)) ℂ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      A (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0

theorem directSumRepeat_def (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    directSumRepeat k n A = Matrix.of fun i j ↦
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        A (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := by rfl

@[simp, grind =] theorem directSumRepeat_apply (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin (k * n)) :
    directSumRepeat k n A i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        A (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := by rfl

@[simp] theorem directSumRepeat_one (k n : ℕ) :
    directSumRepeat k n (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  rw [directSumRepeat_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · split_ifs with h1 h2
    · exact absurd (finProdFinEquiv.symm.injective (Prod.ext h1 h2)) hij
    · rfl
    · rfl

@[simp] theorem directSumRepeat_conjTranspose (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (directSumRepeat k n A)ᴴ = directSumRepeat k n Aᴴ := by
  ext i j
  rw [conjTranspose_apply, directSumRepeat_apply, directSumRepeat_apply, conjTranspose_apply]
  change (starRingEnd ℂ) (if j.divNat = i.divNat then A j.modNat i.modNat else 0) =
    if i.divNat = j.divNat then (starRingEnd ℂ) (A j.modNat i.modNat) else 0
  by_cases h : i.divNat = j.divNat
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] theorem directSumRepeat_smul (k n : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    directSumRepeat k n (c • A) = c • directSumRepeat k n A := by
  ext i j
  simp only [directSumRepeat_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem directSumRepeat_sub (k n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    directSumRepeat k n (A - B) = directSumRepeat k n A - directSumRepeat k n B := by
  ext i j
  simp only [directSumRepeat_apply, Matrix.sub_apply]
  split_ifs <;> ring

theorem directSumRepeat_mul (k n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    directSumRepeat k n (A * B) = directSumRepeat k n A * directSumRepeat k n B := by
  ext i j
  rw [directSumRepeat_apply]
  conv_rhs => rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  simp only [directSumRepeat_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  change (if i.divNat = j.divNat then (A * B) i.modNat j.modNat else 0) =
    ∑ x : Fin k, ∑ y : Fin n,
      (if i.divNat = x then A i.modNat y else 0) * (if x = j.divNat then B y j.modNat else 0)
  by_cases hij : i.divNat = j.divNat
  · rw [← hij]
    simp only [↓reduceIte, Matrix.mul_apply]
    symm
    rw [Finset.sum_eq_single i.divNat]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hij
    · simp
    · simp
    · simp

theorem directSumRepeat_diagonal (k n : ℕ) (d : Fin n → ℂ) :
    directSumRepeat k n (diagonal d) =
      diagonal (fun i : Fin (k * n) ↦ d (finProdFinEquiv.symm i).2) := by
  ext i j
  rw [directSumRepeat_apply, diagonal_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · split_ifs with h1 h2
    · exact absurd (finProdFinEquiv.symm.injective (Prod.ext h1 h2)) hij
    · rfl
    · rfl

theorem directSumRepeat_mem_unitaryGroup {k n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    directSumRepeat k n U ∈ unitaryGroup (Fin (k * n)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, directSumRepeat_conjTranspose,
    ← directSumRepeat_mul]
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  rw [h1, directSumRepeat_one]

/-- Singular values of `directSumRepeat k n A` duplicate `singularValuesVec A` in blocks of
size $k$: $\sigma_j\bigl(\bigoplus_{r=1}^k A\bigr) = \sigma_{\lfloor j / k \rfloor}(A)$. -/
theorem singularValuesVec_directSumRepeat (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin (k * n)) :
    singularValuesVec (directSumRepeat k n A) j =
      singularValuesVec A ⟨(j : ℕ) / k, Nat.div_lt_of_lt_mul j.isLt⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 (Fin.cast (Nat.zero_mul n) j)
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let d : Fin n → ℂ := fun i ↦ (singularValuesVec A i : ℂ)
  let Urep : unitaryGroup (Fin (k * n)) ℂ :=
    ⟨directSumRepeat k n U.1, directSumRepeat_mem_unitaryGroup U.2⟩
  let Vrep : unitaryGroup (Fin (k * n)) ℂ :=
    ⟨directSumRepeat k n V.1, directSumRepeat_mem_unitaryGroup V.2⟩
  let w : Fin (k * n) → ℝ := fun r ↦ singularValuesVec A ⟨(r : ℕ) / k, div_lt_of_fin_mul r⟩
  have hw_nn : ∀ r : Fin (k * n), 0 ≤ w r := fun r ↦ singularValuesVec_nonneg A _
  have hw_anti : Antitone w := fun a b hab ↦
    antitone_singularValuesVec A (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))
  let π : Equiv.Perm (Fin (k * n)) :=
    ((finCongr (Nat.mul_comm k n)).trans (finProdFinEquiv (m := n) (n := k)).symm).trans
      ((Equiv.prodComm (Fin n) (Fin k)).trans (finProdFinEquiv (m := k) (n := n)))
  have hπ_snd (r : Fin (k * n)) :
      ((finProdFinEquiv (m := k) (n := n)).symm (π r)).2 =
        ⟨(r : ℕ) / k, div_lt_of_fin_mul r⟩ := by
    simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply]
    ext; simp [Fin.divNat]
  let P : unitaryGroup (Fin (k * n)) ℂ := permUnitary π
  have hdiag_perm :
      directSumRepeat k n (diagonal d) =
        (P : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) *
          diagonal (fun r : Fin (k * n) ↦ (w r : ℂ)) *
          (P : Matrix (Fin (k * n)) (Fin (k * n)) ℂ)ᴴ := by
    rw [directSumRepeat_diagonal]
    ext a b
    rw [Matrix.mul_assoc]
    simp only [diagonal_apply, P, permUnitary_apply, Matrix.mul_apply, conjTranspose_apply,
      RCLike.star_def, d, w]
    rw [Finset.sum_eq_single (π.symm a)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (π.symm a)]
      · simp only [↓reduceIte]
        by_cases hab : a = b
        · subst hab
          have h := hπ_snd (π.symm a)
          rw [Equiv.apply_symm_apply] at h
          rw [h]; simp
        · simp [hab, Ne.symm hab]
      · intro r _ hr
        have hne : π.symm a ≠ r := hr.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      have hne : a ≠ π r := fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfac : directSumRepeat k n A =
      ((Urep * P : unitaryGroup (Fin (k * n)) ℂ) : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) *
        diagonal (fun r : Fin (k * n) ↦ (w r : ℂ)) *
        ((star P * Vrep : unitaryGroup (Fin (k * n)) ℂ) :
          Matrix (Fin (k * n)) (Fin (k * n)) ℂ) := by
    have hA : A = U.1 * diagonal d * V.1 := by
      simpa [d, singularValuesVec_apply] using hSVD
    conv_lhs => rw [hA, directSumRepeat_mul, directSumRepeat_mul, hdiag_perm]
    simp only [Urep, Vrep, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose,
      Matrix.mul_assoc]
  rw [singularValuesVec_apply]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (directSumRepeat k n A) w hw_nn hw_anti (Urep * P) (star P * Vrep) hfac j

/-- Ky Fan $(km)$-norm of `directSumRepeat k n A` (`properties.tex`, line 624):
$\bigl\|\bigoplus_{r=1}^k A\bigr\|_{(km)} = k\,\|A\|_{(m)}$. -/
theorem kyFanNorm_directSumRepeat {n : ℕ} (k m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    kyFanNorm (directSumRepeat k n A) (k * m) = (k : ℝ) * kyFanNorm A m := by
  rw [kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_eq_prefixSum_singularValuesVec]
  have hsv : singularValuesVec (directSumRepeat k n A) = fun j : Fin (k * n) ↦
      singularValuesVec A ⟨(j : ℕ) / k, div_lt_of_fin_mul j⟩ :=
    funext (singularValuesVec_directSumRepeat k n A)
  rw [hsv, prefixSum_div_nat]

/-- Discrepancy $(km)$-norm of `directSumRepeat k n A` (`properties.tex`, lines 629--630):
$\bigl\|\bigoplus_{r=1}^k A\bigr\|_{(km)}^\delta = k\,\|A\|_{(m)}^\delta$. -/
theorem discrepancyNorm_directSumRepeat {n : ℕ} (k m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyNorm (directSumRepeat k n A) (k * m) = (k : ℝ) * discrepancyNorm A m := by
  obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := m) A
  obtain ⟨⟨β, hβ⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := k * m) (directSumRepeat k n A)
  dsimp only at hα hβ
  have hshift (c : ℂ) :
      kyFanNorm (directSumRepeat k n A - c • (1 : Matrix (Fin (k * n)) (Fin (k * n)) ℂ))
          (k * m) =
        (k : ℝ) * kyFanNorm (A - c • 1) m := by
    rw [← directSumRepeat_one k n, ← directSumRepeat_smul, ← directSumRepeat_sub,
      kyFanNorm_directSumRepeat]
  refine le_antisymm ?_ ?_
  · calc discrepancyNorm (directSumRepeat k n A) (k * m)
        ≤ kyFanNorm (directSumRepeat k n A - α • 1) (k * m) :=
          discrepancyNorm_le_kyFanNorm_sub_smul _ α (k * m)
      _ = (k : ℝ) * kyFanNorm (A - α • 1) m := hshift α
      _ = (k : ℝ) * discrepancyNorm A m := by rw [hα]
  · calc (k : ℝ) * discrepancyNorm A m
        ≤ (k : ℝ) * kyFanNorm (A - β • 1) m :=
          mul_le_mul_of_nonneg_left (discrepancyNorm_le_kyFanNorm_sub_smul A β m)
            (Nat.cast_nonneg k)
      _ = kyFanNorm (directSumRepeat k n A - β • 1) (k * m) := (hshift β).symm
      _ = discrepancyNorm (directSumRepeat k n A) (k * m) := hβ

/-- **Lemma 4.25** (`properties.tex`, lines 615--634): for every $k > 0$ and
$A \in M_n(\mathbb{C})$,
$\mu_k\bigl(\boldsymbol{\delta}(\bigoplus_{r=1}^k A)\bigr) = \boldsymbol{\delta}(A)$. -/
theorem blockAvg_discrepancyValues_directSumRepeat {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    blockAvg k n (discrepancyValues (directSumRepeat k n A)) = discrepancyValues A := by
  refine TauCeti.eq_of_forall_prefixSum_eq fun m ↦ ?_
  rw [prefixSum_blockAvg, prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq,
    discrepancyNorm_directSumRepeat, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- **Source note disproof (Lemma 4.25 $A^*$ remark, `properties.tex:635`)**:
on $A = \mathrm{diag}(i, 0) \in M_2(\mathbb{C})$, $|i - \alpha| + |-i - \alpha| \ge 2$ for every
$\alpha \in \mathbb{C}$, so $\|A \oplus A^*\|_{(2)}^\delta = 2$ and
$\mu_2(\boldsymbol{\delta}(A \oplus A^*))_0 = 1 \ne 1/2 = \delta_0(A)$. -/
theorem not_blockAvg_two_discrepancyValues_blockMatrix2_conjTranspose :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 0]
    blockAvg 2 2 (discrepancyValues (blockMatrix2 A 0 0 Aᴴ)) ≠ discrepancyValues A := by
  intro A
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hA_eq : A = (Complex.I / 2 : ℂ) • H + (Complex.I / 2 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, H]
  have hHd : H = diagonal fun i : Fin 2 ↦ (![(1 : ℝ), -1] i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_anti : Antitone ![(1 : ℝ), -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hdisc_H0 : discrepancyValues H 0 = 1 := by
    rw [hHd, discrepancyValues_diagonal_of_antitone hH_anti 0]; norm_num
  have hdisc_A0 : discrepancyValues A 0 = 1 / 2 := by
    rw [hA_eq, discrepancyValues_add_smul_one, discrepancyValues_smul, Pi.smul_apply, smul_eq_mul,
      hdisc_H0, mul_one, norm_div, Complex.norm_I, Complex.norm_ofNat]
  let B := blockMatrix2 A 0 0 Aᴴ
  have hAh : Aᴴ = diagonal ![-Complex.I, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  let d : Fin 4 → ℂ := Sum.elim ![Complex.I, 0] ![-Complex.I, 0] ∘ twoMulEquiv 2
  have hBd : B = diagonal d := by
    dsimp only [B, d]; rw [show A = diagonal ![Complex.I, 0] from rfl, hAh, blockMatrix2_diagonal]
  have hd0 : d 0 = Complex.I := by dsimp [d, twoMulEquiv]; rfl
  have hd2 : d 2 = -Complex.I := by dsimp [d, twoMulEquiv]; rfl
  obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := 2) B
  have hBsub : B - α • 1 = diagonal fun j : Fin 4 ↦ d j - α := by
    ext i j; rw [Matrix.sub_apply, hBd, diagonal_apply, diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hsum2 : (2 : ℝ) ≤ ‖d 0 - α‖ + ‖d 2 - α‖ := by
    rw [hd0, hd2]
    have hdiff : (Complex.I - α) - (-Complex.I - α) = (2 : ℂ) * Complex.I := by ring
    have htri := norm_add_le (Complex.I - α) (-(-Complex.I - α))
    rw [norm_neg, ← sub_eq_add_neg, hdiff, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      at htri
    exact htri
  have hdiscB2 : (2 : ℝ) ≤ discrepancyNorm B 2 := by
    rw [← hα]; dsimp only; rw [hBsub]
    have hmem : ({0, 2} : Finset (Fin 4)) ∈ {s : Finset (Fin 4) | s.card = 2} := by decide
    have hle := (isGreatest_kyFanNorm_diagonal (k := 2) (by decide)
      (d := fun j : Fin 4 ↦ d j - α)).2 ⟨{0, 2}, hmem, rfl⟩
    dsimp only at hle
    rw [Finset.sum_pair (by decide)] at hle
    exact hsum2.trans hle
  have hmuB0 : (1 : ℝ) ≤ blockAvg 2 2 (discrepancyValues B) 0 := by
    rw [blockAvg_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add]
    rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
      show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
      discrepancyValues_apply, discrepancyValues_apply]
    simp only [Fin.val_zero, Fin.val_one, zero_add, discrepancyNorm_zero_right]
    linarith
  intro heq
  have h0 := congr_fun heq 0
  linarith

end DirectSumRepeat

end Papers.arxiv_2111_11855
