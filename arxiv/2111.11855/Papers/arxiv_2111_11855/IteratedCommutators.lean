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

public import Papers.arxiv_2111_11855.MaximalNoncommutativity
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Iterated Commutator Bounds, Higher-Order Maximizers, and `argmax` Counterexamples

Second half of Section 5.2 (`application.tex`, lines 496--528) of
*Introducing discrepancy values of matrices with application to bounding norms of commutators*
by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`):

* Recursive definitions `rightIteratedComm` and `leftIteratedComm`.
* Proposition (`application.tex:497-506`): unconditional iterated bounds
  `isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm`,
  `isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm`, endpoint-Hermitian bounds
  `isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_last`,
  `isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_penult`, and
  `isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm_of_isHermitian_head`, and literal
  right-nested forms under `CommutatorDiscrepancyConjecture` and unconditionally for $n \le 2$.
* Corollary (`application.tex:508-513`): all-Hermitian iterated commutator majorization for
  $k \ge 2$ (`isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_eigVal`,
  `weaklySubmajorizedBy_singularValuesVec_rightIteratedComm_eigVal`), plus $k = 1$ disproof
  (`not_isWeaklyMajorizedBy_rightIteratedComm_fin_one`).
* Proposition (`application.tex:515-523`): sharpness and membership of $Q R_n(\pi/4) V^*$ in each
  `argmax` (`isMaxOn_pairedRotation_iteratedComm_three`, `_five_left`, `_five_alt`), and a
  $2 \times 2$ non-diagonal joint witness (`witness_pairedRotation_iteratedComm_two`); the
  $4 \times 4$ `argmax` inequality counterexamples live in
  `Papers/arxiv_2111_11855/IteratedMaximizerCounterexamples.lean`.

## Formalization notes

* `application.tex:500-513`: repeated application of
  $\boldsymbol{\sigma}([X, Y]) \prec_w 2 \boldsymbol{\delta}(X) \boldsymbol{\sigma}(Y)$ on the
  right-nested commutator yields $2^{k-1}\boldsymbol{\delta}(A_1)\cdots\boldsymbol{\delta}(A_{k-1})
  \boldsymbol{\sigma}(A_k)$ unconditionally (whereas $2^{k-1}\boldsymbol{\sigma}(A_1)
  \boldsymbol{\delta}(A_2)\cdots\boldsymbol{\delta}(A_k)$ arises unconditionally from left nesting
  or from `CommutatorDiscrepancyConjecture` / $n \le 2$), and the all-$\boldsymbol{\delta}$
  bounds at lines 505 and 511 omit $k \ge 2$ (failing at $k = 1$ on $I_2$).
* `application.tex:516-523`: omits nonincreasing eigenvalue order on $\Lambda, D$ and asserts
  equality of the three `argmax` sets, which fails for positive-definite unitarily invariant norms
  on $4 \times 4$ diagonal matrices.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Recursive Iterated Commutators -/

section IteratedDefs
variable {n : ℕ}

/-- Right-nested iterated commutator
$\lbrack A_0, \lbrack A_1, \dots, \lbrack A_{k-2}, A_{k-1} \rbrack \dots \rbrack \rbrack$. -/
def rightIteratedComm : ∀ {k : ℕ}, (Fin k → Matrix (Fin n) (Fin n) ℂ) →
    Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 0
  | 1, A => A 0
  | _ + 2, A => ⁅A 0, rightIteratedComm (fun i ↦ A i.succ)⁆

/-- Left-nested iterated commutator
$\lbrack \dots \lbrack \lbrack A_0, A_1 \rbrack, A_2 \rbrack, \dots, A_{k-1} \rbrack$. -/
def leftIteratedComm : ∀ {k : ℕ}, (Fin k → Matrix (Fin n) (Fin n) ℂ) →
    Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 0
  | 1, A => A 0
  | k + 2, A => ⁅leftIteratedComm (fun i : Fin (k + 1) ↦ A i.castSucc), A (Fin.last (k + 1))⁆

@[simp] theorem rightIteratedComm_zero (A : Fin 0 → Matrix (Fin n) (Fin n) ℂ) :
    rightIteratedComm A = 0 := by rfl

@[simp] theorem rightIteratedComm_one (A : Fin 1 → Matrix (Fin n) (Fin n) ℂ) :
    rightIteratedComm A = A 0 := by rfl

theorem rightIteratedComm_succ_succ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ) :
    rightIteratedComm A = ⁅A 0, rightIteratedComm (fun i : Fin (k + 1) ↦ A i.succ)⁆ := by rfl

theorem rightIteratedComm_two (A B : Matrix (Fin n) (Fin n) ℂ) :
    rightIteratedComm ![A, B] = ⁅A, B⁆ := by rfl

theorem rightIteratedComm_three (A B C : Matrix (Fin n) (Fin n) ℂ) :
    rightIteratedComm ![A, B, C] = ⁅A, ⁅B, C⁆⁆ := by rfl

@[simp] theorem leftIteratedComm_zero (A : Fin 0 → Matrix (Fin n) (Fin n) ℂ) :
    leftIteratedComm A = 0 := by rfl

@[simp] theorem leftIteratedComm_one (A : Fin 1 → Matrix (Fin n) (Fin n) ℂ) :
    leftIteratedComm A = A 0 := by rfl

theorem leftIteratedComm_succ_succ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ) :
    leftIteratedComm A =
      ⁅leftIteratedComm (fun i : Fin (k + 1) ↦ A i.castSucc), A (Fin.last (k + 1))⁆ := by rfl

theorem leftIteratedComm_two (A B : Matrix (Fin n) (Fin n) ℂ) :
    leftIteratedComm ![A, B] = ⁅A, B⁆ := by rfl

theorem leftIteratedComm_three (A B C : Matrix (Fin n) (Fin n) ℂ) :
    leftIteratedComm ![A, B, C] = ⁅⁅A, B⁆, C⁆ := by rfl

end IteratedDefs

/-! ### 2. Iterated Commutator Majorization Bounds (`application.tex`, lines 497--513) -/

section IteratedBounds
variable {n : ℕ}

private lemma isWeaklyMajorizedBy_mul_left_of_antitone {x y w : Fin n → ℝ}
    (hxy : TauCeti.IsWeaklyMajorizedBy x y) (hw : Antitone w) (hw0 : 0 ≤ w) :
    TauCeti.IsWeaklyMajorizedBy (w * x) (w * y) := by
  simpa only [mul_comm w] using isWeaklyMajorizedBy_mul_right_of_antitone hxy hw hw0

private lemma antitone_prod_discrepancyValues {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℂ) :
    Antitone (∏ j ∈ s, discrepancyValues (A j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact antitone_const
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hnn : 0 ≤ ∏ j ∈ t, discrepancyValues (A j) := fun i ↦ by
      simpa only [Pi.zero_apply, Finset.prod_apply] using
        Finset.prod_nonneg fun j _ ↦ discrepancyValues_nonneg (A j) i
    intro x y hxy
    exact mul_le_mul (antitone_discrepancyValues (A a) hxy) (ih hxy) (hnn y)
      (discrepancyValues_nonneg (A a) x)

private lemma nonneg_prod_discrepancyValues {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ ∏ j ∈ s, discrepancyValues (A j) := fun i ↦ by
  simpa only [Pi.zero_apply, Finset.prod_apply] using
    Finset.prod_nonneg fun j _ ↦ discrepancyValues_nonneg (A j) i

private lemma isWeaklyMajorizedBy_smul_left {x y : Fin n → ℝ} (c : ℝ) (hc : 0 ≤ c)
    (hxy : TauCeti.IsWeaklyMajorizedBy x y) :
    TauCeti.IsWeaklyMajorizedBy (c • x) (c • y) :=
  ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_left (hxy.antitone_left h) hc,
   fun _ _ h ↦ mul_le_mul_of_nonneg_left (hxy.antitone_right h) hc,
   fun i ↦ mul_nonneg hc (hxy.nonneg_left i),
   fun i ↦ mul_nonneg hc (hxy.nonneg_right i),
   fun k ↦ by
     rw [TauCeti.prefixSum_smul, TauCeti.prefixSum_smul, smul_eq_mul, smul_eq_mul]
     exact mul_le_mul_of_nonneg_left (hxy.prefixSum_le k) hc⟩

/-- Unconditional right-nested iterated commutator bound (`application.tex`, lines 497--503):
$\boldsymbol{\sigma}([A_0, [\dots, [A_{k-1}, A_k]\dots]]) \prec_w
2^k \boldsymbol{\delta}(A_0)\cdots\boldsymbol{\delta}(A_{k-1})\boldsymbol{\sigma}(A_k)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm :
    ∀ {k : ℕ} (A : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ k : ℝ) • ((∏ j : Fin k, discrepancyValues (A j.castSucc)) *
          singularValuesVec (A (Fin.last k))))
  | 0, A => by
    simp only [rightIteratedComm_one, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      one_smul]
    exact TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec _)
      (singularValuesVec_nonneg _)
  | k + 1, A => by
    rw [rightIteratedComm_succ_succ]
    have hstep := isWeaklyMajorizedBy_singularValuesVec_commutator_left (A 0)
      (rightIteratedComm (fun i : Fin (k + 1) ↦ A i.succ))
    have ih := isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm
      (fun i : Fin (k + 1) ↦ A i.succ)
    have hmul := isWeaklyMajorizedBy_mul_left_of_antitone ih
      (antitone_discrepancyValues (A 0)) (discrepancyValues_nonneg (A 0))
    have hsmul := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two hmul
    have hrhs : (2 : ℝ) • (discrepancyValues (A 0) *
          ((2 ^ k : ℝ) • ((∏ j : Fin k, discrepancyValues (A j.succ.castSucc)) *
            singularValuesVec (A (Fin.last k).succ)))) =
        ((2 ^ (k + 1) : ℝ) • ((∏ j : Fin (k + 1), discrepancyValues (A j.castSucc)) *
          singularValuesVec (A (Fin.last (k + 1))))) := by
      ext i
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.succ_last, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul, Finset.prod_apply]
      rw [pow_succ]; ring
    exact hstep.trans (hrhs ▸ hsmul)

private lemma rightIteratedComm_all_step {k : ℕ}
    (A : Fin (k + 3) → Matrix (Fin n) (Fin n) ℂ)
    (ih : TauCeti.IsWeaklyMajorizedBy
      (singularValuesVec (rightIteratedComm (fun i : Fin (k + 2) ↦ A i.succ)))
      ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j.succ))) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
      ((2 ^ (k + 1 + 1) : ℝ) • ∏ j : Fin (k + 3), discrepancyValues (A j)) := by
  rw [rightIteratedComm_succ_succ]
  have hstep := isWeaklyMajorizedBy_singularValuesVec_commutator_left (A 0)
    (rightIteratedComm (fun i : Fin (k + 2) ↦ A i.succ))
  have hmul := isWeaklyMajorizedBy_mul_left_of_antitone ih
    (antitone_discrepancyValues (A 0)) (discrepancyValues_nonneg (A 0))
  have hsmul := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two hmul
  have hrhs : (2 : ℝ) • (discrepancyValues (A 0) *
        ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j.succ))) =
      (2 ^ (k + 1 + 1) : ℝ) • ∏ j : Fin (k + 3), discrepancyValues (A j) := by
    ext i
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.prod_apply]
    rw [pow_succ]; ring
  exact hstep.trans (hrhs ▸ hsmul)

/-- Unconditional right-nested bound when the innermost right factor $A_{k+1}$ is Hermitian
($k + 2 \ge 2$ factors). -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_last :
    ∀ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ),
      (A (Fin.last (k + 1))).IsHermitian →
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j))
  | 0, A, hlast => by
    rw [rightIteratedComm_succ_succ, rightIteratedComm_one]
    have hcomm := isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian_right (A 0) hlast
    have hrhs : (2 : ℝ) • (discrepancyValues (A 0) * discrepancyValues (A 1)) =
        (2 ^ (0 + 1) : ℝ) • ∏ j : Fin 2, discrepancyValues (A j) := by
      ext i; simp [Fin.prod_univ_two]
    exact hrhs ▸ hcomm
  | k + 1, A, hlast =>
    rightIteratedComm_all_step A
      (isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_last
        (fun i : Fin (k + 2) ↦ A i.succ) (by simpa [Fin.succ_last] using hlast))

/-- Unconditional right-nested bound when the penultimate factor $A_k$ is Hermitian
($k + 2 \ge 2$ factors). -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_penult :
    ∀ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ),
      (A (Fin.castSucc (Fin.last k))).IsHermitian →
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j))
  | 0, A, hpen => by
    rw [rightIteratedComm_succ_succ, rightIteratedComm_one]
    have hcomm := isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hpen (A 1)
    have hrhs : (2 : ℝ) • (discrepancyValues (A 0) * discrepancyValues (A 1)) =
        (2 ^ (0 + 1) : ℝ) • ∏ j : Fin 2, discrepancyValues (A j) := by
      ext i; simp [Fin.prod_univ_two]
    exact hrhs ▸ hcomm
  | k + 1, A, hpen =>
    rightIteratedComm_all_step A
      (isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_penult
        (fun i : Fin (k + 2) ↦ A i.succ)
        (by simpa [Fin.succ_castSucc, Fin.succ_last] using hpen))

/-- Unconditional left-nested iterated commutator bound (`application.tex`, line 500 RHS):
$\boldsymbol{\sigma}([\dots[A_0, A_1],\dots, A_k]) \prec_w
2^k \boldsymbol{\sigma}(A_0)\boldsymbol{\delta}(A_1)\cdots\boldsymbol{\delta}(A_k)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm :
    ∀ {k : ℕ} (A : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (leftIteratedComm A))
        ((2 ^ k : ℝ) • (singularValuesVec (A 0) * ∏ j : Fin k, discrepancyValues (A j.succ)))
  | 0, A => by
    simp only [leftIteratedComm_one, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      one_smul]
    exact TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec _)
      (singularValuesVec_nonneg _)
  | k + 1, A => by
    rw [leftIteratedComm_succ_succ]
    have hstep := isWeaklyMajorizedBy_singularValuesVec_commutator_right
      (leftIteratedComm (fun i : Fin (k + 1) ↦ A i.castSucc)) (A (Fin.last (k + 1)))
    have ih := isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm
      (fun i : Fin (k + 1) ↦ A i.castSucc)
    have hmul := isWeaklyMajorizedBy_mul_right_of_antitone ih
      (antitone_discrepancyValues (A (Fin.last (k + 1))))
      (discrepancyValues_nonneg (A (Fin.last (k + 1))))
    have hsmul := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two hmul
    have hrhs : (2 : ℝ) • (((2 ^ k : ℝ) • (singularValuesVec (A 0) *
            ∏ j : Fin k, discrepancyValues (A j.castSucc.succ))) *
          discrepancyValues (A (Fin.last (k + 1)))) =
        ((2 ^ (k + 1) : ℝ) • (singularValuesVec (A 0) *
          ∏ j : Fin (k + 1), discrepancyValues (A j.succ))) := by
      ext i
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.succ_last, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul, Finset.prod_apply]
      rw [pow_succ]; ring
    exact hstep.trans (hrhs ▸ hsmul)

/-- Unconditional left-nested bound when the innermost head $A_0$ is Hermitian
($k + 2 \ge 2$ factors), matching the proof sketch at `application.tex:503-506`. -/
theorem isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm_of_isHermitian_head :
    ∀ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ),
      (A 0).IsHermitian →
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (leftIteratedComm A))
        ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j))
  | 0, A, h0 => by
    rw [leftIteratedComm_succ_succ, leftIteratedComm_one]
    have hcomm := isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian h0 (A 1)
    have hrhs : (2 : ℝ) • (discrepancyValues (A 0) * discrepancyValues (A 1)) =
        (2 ^ (0 + 1) : ℝ) • ∏ j : Fin 2, discrepancyValues (A j) := by
      ext i; simp [Fin.prod_univ_two]
    exact hrhs ▸ hcomm
  | k + 1, A, h0 => by
    rw [leftIteratedComm_succ_succ]
    have hstep := isWeaklyMajorizedBy_singularValuesVec_commutator_right
      (leftIteratedComm (fun i : Fin (k + 2) ↦ A i.castSucc)) (A (Fin.last (k + 2)))
    have ih := isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm_of_isHermitian_head
      (fun i : Fin (k + 2) ↦ A i.castSucc) h0
    have hmul := isWeaklyMajorizedBy_mul_right_of_antitone ih
      (antitone_discrepancyValues (A (Fin.last (k + 2))))
      (discrepancyValues_nonneg (A (Fin.last (k + 2))))
    have hsmul := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two hmul
    have hrhs : (2 : ℝ) • (((2 ^ (k + 1) : ℝ) •
            ∏ j : Fin (k + 2), discrepancyValues (A j.castSucc)) *
          discrepancyValues (A (Fin.last (k + 2)))) =
        (2 ^ (k + 1 + 1) : ℝ) • ∏ j : Fin (k + 3), discrepancyValues (A j) := by
      ext i
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.prod_apply]
      rw [pow_succ]; ring
    exact hstep.trans (hrhs ▸ hsmul)

/-- Right-nested all-discrepancy iterated commutator bound ($k + 2 \ge 2$) under
`CommutatorDiscrepancyConjecture`. -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_conjecture
    (hconj : CommutatorDiscrepancyConjecture) :
    ∀ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j))
  | 0, A => by
    rw [rightIteratedComm_succ_succ, rightIteratedComm_one]
    have hrhs : (2 : ℝ) • (discrepancyValues (A 0) * discrepancyValues (A 1)) =
        (2 ^ (0 + 1) : ℝ) • ∏ j : Fin 2, discrepancyValues (A j) := by
      ext i; simp [Fin.prod_univ_two]
    exact hrhs ▸ (commutatorDiscrepancyConjecture_iff.mp hconj) n (A 0) (A 1)
  | k + 1, A =>
    rightIteratedComm_all_step A
      (isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_conjecture hconj
        (fun i : Fin (k + 2) ↦ A i.succ))

/-- Literal right-nested bound (`application.tex`, line 500) under
`CommutatorDiscrepancyConjecture`. -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_conjecture
    (hconj : CommutatorDiscrepancyConjecture) :
    ∀ {k : ℕ} (A : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ k : ℝ) • (singularValuesVec (A 0) * ∏ j : Fin k, discrepancyValues (A j.succ)))
  | 0, A => by
    simp only [rightIteratedComm_one, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      one_smul]
    exact TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec _)
      (singularValuesVec_nonneg _)
  | 1, A => by
    rw [rightIteratedComm_succ_succ, rightIteratedComm_one]
    have hrhs : (2 : ℝ) • (singularValuesVec (A 0) * discrepancyValues (A 1)) =
        (2 ^ 1 : ℝ) • (singularValuesVec (A 0) * ∏ j : Fin 1, discrepancyValues (A j.succ)) := by
      ext i; simp
    exact hrhs ▸ isWeaklyMajorizedBy_singularValuesVec_commutator_right (A 0) (A 1)
  | m + 2, A => by
    rw [rightIteratedComm_succ_succ]
    have hstep := isWeaklyMajorizedBy_singularValuesVec_commutator_right (A 0)
      (rightIteratedComm (fun i : Fin (m + 2) ↦ A i.succ))
    have hδσ := isWeaklyMajorizedBy_discrepancyValues_singularValuesVec
      (rightIteratedComm (fun i : Fin (m + 2) ↦ A i.succ))
    have h1 := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two
      (isWeaklyMajorizedBy_mul_left_of_antitone hδσ (antitone_singularValuesVec (A 0))
        (singularValuesVec_nonneg (A 0)))
    have htail := isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_conjecture hconj
      (fun i : Fin (m + 2) ↦ A i.succ)
    have h2 := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two
      (isWeaklyMajorizedBy_mul_left_of_antitone htail (antitone_singularValuesVec (A 0))
        (singularValuesVec_nonneg (A 0)))
    have hrhs : (2 : ℝ) • (singularValuesVec (A 0) *
          ((2 ^ (m + 1) : ℝ) • ∏ j : Fin (m + 2), discrepancyValues (A j.succ))) =
        (2 ^ (m + 2) : ℝ) • (singularValuesVec (A 0) *
          ∏ j : Fin (m + 2), discrepancyValues (A j.succ)) := by
      ext i
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.prod_apply]
      rw [pow_succ]; ring
    exact hstep.trans (h1.trans (hrhs ▸ h2))

/-- Unconditional $n \le 2$ right-nested all-discrepancy bound ($k + 2 \ge 2$ factors). -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_le_two (hn : n ≤ 2) :
    ∀ {k : ℕ} (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j))
  | 0, A => by
    rw [rightIteratedComm_succ_succ, rightIteratedComm_one]
    have hrhs : (2 : ℝ) • (discrepancyValues (A 0) * discrepancyValues (A 1)) =
        (2 ^ (0 + 1) : ℝ) • ∏ j : Fin 2, discrepancyValues (A j) := by
      ext i; simp [Fin.prod_univ_two]
    exact hrhs ▸ commutatorDiscrepancy_of_le_two hn (A 0) (A 1)
  | k + 1, A =>
    rightIteratedComm_all_step A
      (isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_le_two hn
        (fun i : Fin (k + 2) ↦ A i.succ))

/-- Unconditional $n \le 2$ literal right-nested bound (`application.tex`, line 500). -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_le_two (hn : n ≤ 2) :
    ∀ {k : ℕ} (A : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ k : ℝ) • (singularValuesVec (A 0) * ∏ j : Fin k, discrepancyValues (A j.succ)))
  | 0, A => by
    simp only [rightIteratedComm_one, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      one_smul]
    exact TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec _)
      (singularValuesVec_nonneg _)
  | 1, A => by
    rw [rightIteratedComm_succ_succ, rightIteratedComm_one]
    have hrhs : (2 : ℝ) • (singularValuesVec (A 0) * discrepancyValues (A 1)) =
        (2 ^ 1 : ℝ) • (singularValuesVec (A 0) * ∏ j : Fin 1, discrepancyValues (A j.succ)) := by
      ext i; simp
    exact hrhs ▸ isWeaklyMajorizedBy_singularValuesVec_commutator_right (A 0) (A 1)
  | m + 2, A => by
    rw [rightIteratedComm_succ_succ]
    have hstep := isWeaklyMajorizedBy_singularValuesVec_commutator_right (A 0)
      (rightIteratedComm (fun i : Fin (m + 2) ↦ A i.succ))
    have hδσ := isWeaklyMajorizedBy_discrepancyValues_singularValuesVec
      (rightIteratedComm (fun i : Fin (m + 2) ↦ A i.succ))
    have h1 := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two
      (isWeaklyMajorizedBy_mul_left_of_antitone hδσ (antitone_singularValuesVec (A 0))
        (singularValuesVec_nonneg (A 0)))
    have htail := isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_le_two hn
      (fun i : Fin (m + 2) ↦ A i.succ)
    have h2 := isWeaklyMajorizedBy_smul_left (2 : ℝ) zero_le_two
      (isWeaklyMajorizedBy_mul_left_of_antitone htail (antitone_singularValuesVec (A 0))
        (singularValuesVec_nonneg (A 0)))
    have hrhs : (2 : ℝ) • (singularValuesVec (A 0) *
          ((2 ^ (m + 1) : ℝ) • ∏ j : Fin (m + 2), discrepancyValues (A j.succ))) =
        (2 ^ (m + 2) : ℝ) • (singularValuesVec (A 0) *
          ∏ j : Fin (m + 2), discrepancyValues (A j.succ)) := by
      ext i
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.prod_apply]
      rw [pow_succ]; ring
    exact hstep.trans (h1.trans (hrhs ▸ h2))

/-- **Corollary (`application.tex`, lines 508--513)**, discrepancy form (right-nested, $k + 2 \ge 2$
Hermitian factors). -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian {k : ℕ}
    (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
      ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j)) :=
  isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian_last A
    (hA (Fin.last (k + 1)))

/-- **Corollary (`application.tex`, lines 508--513)**, discrepancy form (left-nested, $k + 2 \ge 2$
Hermitian factors). -/
theorem isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm_of_isHermitian {k : ℕ}
    (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (leftIteratedComm A))
      ((2 ^ (k + 1) : ℝ) • ∏ j : Fin (k + 2), discrepancyValues (A j)) :=
  isWeaklyMajorizedBy_singularValuesVec_leftIteratedComm_of_isHermitian_head A (hA 0)

/-- Decreasing rearrangement of
$\bigl(\prod_{j=0}^k |\lambda_i^\downarrow(A_j) - \lambda_i^\uparrow(A_j)|\bigr) / 2$ for
Hermitian matrices $A_0, \dots, A_k$ equals $2^k \prod_{j=0}^k \boldsymbol{\delta}(A_j)$. -/
theorem decSort_prod_abs_eigVal_sub_rev_div_two_eq {k : ℕ}
    (A : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).IsHermitian) :
    TauCeti.decSort (fun i : Fin n ↦
        (∏ j : Fin (k + 1), |eigVal (hA j) i - eigVal (hA j) i.rev|) / 2) =
      (2 ^ k : ℝ) • ∏ j : Fin (k + 1), discrepancyValues (A j) := by
  refine decSort_eq_of_pairPerm (fun _ _ hij ↦ mul_le_mul_of_nonneg_left
      (antitone_prod_discrepancyValues Finset.univ A hij) (by positivity)) fun i ↦ ?_
  have hprod : (∏ j : Fin (k + 1),
        |eigVal (hA j) (pairPerm n i) - eigVal (hA j) (pairPerm n i).rev|) =
      2 ^ (k + 1) * ∏ j : Fin (k + 1), discrepancyValues (A j) i := by
    simp_rw [abs_eigVal_sub_rev_pairPerm (hA _) i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin]
  rw [hprod, pow_succ]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
  ring

/-- **Corollary (`application.tex`, lines 508--513)**, sorted eigenvalue-difference form ($k + 2 \ge
2$ Hermitian matrices). -/
theorem isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_eigVal {k : ℕ}
    (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
      (TauCeti.decSort fun i : Fin n ↦
        (∏ j : Fin (k + 2), |eigVal (hA j) i - eigVal (hA j) i.rev|) / 2) := by
  rw [decSort_prod_abs_eigVal_sub_rev_div_two_eq A hA]
  exact isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian A hA

/-- **Corollary (`application.tex`, lines 508--513)**, weak submajorization form matching the
literal RHS $\bigl(\prod_{j=1}^k |\lambda^\downarrow(A_j) - \lambda^\uparrow(A_j)|\bigr) / 2$
for $k \ge 2$. -/
theorem weaklySubmajorizedBy_singularValuesVec_rightIteratedComm_eigVal {k : ℕ}
    (A : Fin (k + 2) → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).IsHermitian) :
    TauCeti.WeaklySubmajorizedBy (singularValuesVec (rightIteratedComm A))
      (fun i : Fin n ↦ (∏ j : Fin (k + 2), |eigVal (hA j) i - eigVal (hA j) i.rev|) / 2) := by
  have h :=
    (isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_eigVal A hA).weaklySubmajorizedBy
  rw [TauCeti.weaklySubmajorizedBy_iff] at h ⊢
  simpa [TauCeti.decSort_decSort] using h

/-- **Source note disproof (`application.tex`, lines 505 and 511, $k = 1$)**: the
all-$\boldsymbol{\delta}$ iterated commutator bounds omit $k \ge 2$; at $k = 1$ with Hermitian
$A_0 = I_2 \in M_2(\mathbb{C})$, $\boldsymbol{\sigma}(A_0) = (1, 1)$ is not weakly majorized by
$\boldsymbol{\delta}(A_0) = (0, 0)$ nor by $|\boldsymbol{\lambda}^\downarrow(A_0) -
\boldsymbol{\lambda}^\uparrow(A_0)| / 2$. -/
theorem not_isWeaklyMajorizedBy_rightIteratedComm_fin_one :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    have hA : ∀ j, (A j).IsHermitian := fun _ ↦ isHermitian_one
    ¬ TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
        ((2 ^ 0 : ℝ) • ∏ j : Fin 1, discrepancyValues (A j)) ∧
      ¬ TauCeti.WeaklySubmajorizedBy (singularValuesVec (rightIteratedComm A))
        (fun i : Fin 2 ↦ (∏ j : Fin 1, |eigVal (hA j) i - eigVal (hA j) i.rev|) / 2) := by
  intro A hA
  have h1 : (A 0).IsHermitian := hA 0
  have hsv : singularValuesVec (rightIteratedComm A) = 1 := by
    rw [rightIteratedComm_one]; exact singularValuesVec_one
  have hdisc : discrepancyValues (A 0) = 0 := discrepancyValues_one
  have hfail1 : ¬ TauCeti.IsWeaklyMajorizedBy (singularValuesVec (rightIteratedComm A))
      ((2 ^ 0 : ℝ) • ∏ j : Fin 1, discrepancyValues (A j)) := by
    intro h
    have hp := h.prefixSum_le 1
    rw [hsv, pow_zero, one_smul, Fin.prod_univ_one, hdisc,
      TauCeti.prefixSum_succ (by decide : 0 < 2), TauCeti.prefixSum_succ (by decide : 0 < 2),
      TauCeti.prefixSum_zero, zero_add] at hp
    norm_num at hp
  refine ⟨hfail1, fun h ↦ ?_⟩
  have hp := TauCeti.weaklySubmajorizedBy_def.mp h 1
  rw [TauCeti.decSort_eq_self_of_antitone (antitone_singularValuesVec _),
    decSort_prod_abs_eigVal_sub_rev_div_two_eq A hA, hsv, pow_zero, one_smul, Fin.prod_univ_one,
    hdisc, TauCeti.prefixSum_succ (by decide : 0 < 2),
    TauCeti.prefixSum_succ (by decide : 0 < 2), TauCeti.prefixSum_zero, zero_add] at hp
  norm_num at hp

end IteratedBounds

/-! ### 3. Higher-Order Maximizers and `argmax` Counterexamples (`application.tex`,
  lines 515--523) -/

section HigherOrderMaximizer
variable {n : ℕ}

private lemma isHermitian_unitary_conj' {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian)
    (U : unitaryGroup (Fin n) ℂ) : (U.1 * B * U.1ᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB.eq,
    Matrix.mul_assoc]

private lemma pairedBlock_conj_eq {Q : unitaryGroup (Fin n) ℂ}
    {X Y : Matrix (Fin n) (Fin n) ℂ} :
    ⁅Q.1 * X * Q.1ᴴ, Q.1 * Y * Q.1ᴴ⁆ = Q.1 * ⁅X, Y⁆ * Q.1ᴴ := by
  have hQQ : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul]
  have h1 : (Q.1 * X * Q.1ᴴ) * (Q.1 * Y * Q.1ᴴ) = Q.1 * (X * Y) * Q.1ᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᴴ Q.1, hQQ, one_mul]
  have h2 : (Q.1 * Y * Q.1ᴴ) * (Q.1 * X * Q.1ᴴ) = Q.1 * (Y * X) * Q.1ᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᴴ Q.1, hQQ, one_mul]
  rw [h1, h2]

private lemma symm_pairedBlock_left_coeffs {n : ℕ} (d : Fin n → ℝ) :
    let γ : Fin n → ℂ := fun i ↦ ((d i : ℂ) + (d i.rev : ℂ)) / 2
    let η : Fin n → ℂ := fun i ↦
      if i < i.rev then ((d i : ℂ) - (d i.rev : ℂ)) / 2
      else ((d i.rev : ℂ) - (d i : ℂ)) / 2
    (∀ i, γ i.rev = γ i) ∧ (∀ i, η i.rev = η i) := by
  intro γ η
  refine ⟨fun i ↦ by dsimp [γ]; rw [Fin.rev_rev, add_comm], fun i ↦ ?_⟩
  dsimp [η]
  rw [Fin.rev_rev]
  rcases lt_trichotomy i i.rev with hlt | heq | hgt
  · have h1 : ¬ i.rev < i := not_lt.mpr hlt.le
    simp only [hlt, h1, ↓reduceIte]
  · simp only [← heq, lt_self_iff_false, ↓reduceIte, sub_self, zero_div]
  · have h1 : ¬ i < i.rev := not_lt.mpr hgt.le
    simp only [h1, hgt, ↓reduceIte]

private lemma lie_three_diagonal_pairedBlock {α γ η : Fin n → ℂ} :
    ⁅diagonal α, ⁅diagonal α, pairedBlock γ η⁆⁆ =
      pairedBlock 0 (fun i ↦ (α i - α i.rev) ^ 2 * η i) := by
  rw [lie_diagonal_pairedBlock, lie_diagonal_pairedBlock]
  congr 1; ext i; ring

private lemma lie_five_left_diagonal_pairedBlock {α γ η : Fin n → ℂ} :
    ⁅diagonal α, ⁅diagonal α, ⁅diagonal α, ⁅diagonal α, pairedBlock γ η⁆⁆⁆⁆ =
      pairedBlock 0 (fun i ↦ (α i - α i.rev) ^ 4 * η i) := by
  rw [lie_diagonal_pairedBlock, lie_diagonal_pairedBlock, lie_diagonal_pairedBlock,
    lie_diagonal_pairedBlock]
  congr 1; ext i; ring

private lemma lie_five_alt_diagonal_pairedBlock {α γ η : Fin n → ℂ}
    (hγ : ∀ i, γ i.rev = γ i) (hη : ∀ i, η i.rev = η i) :
    ⁅diagonal α, ⁅pairedBlock γ η, ⁅pairedBlock γ η, ⁅pairedBlock γ η, diagonal α⁆⁆⁆⁆ =
      pairedBlock 0 (fun i ↦ -4 * (α i - α i.rev) ^ 2 * η i ^ 3) := by
  have h1 : ⁅pairedBlock γ η, diagonal α⁆ =
      pairedBlock 0 (fun i ↦ η i * (α i.rev - α i)) := by
    rw [← pairedBlock_diagonal, lie_pairedBlock_of_symm hγ hη]
    congr 1; ext i; simp
  have h2 : ⁅pairedBlock γ η, pairedBlock 0 (fun i ↦ η i * (α i.rev - α i))⁆ =
      diagonal (fun i ↦ 2 * η i ^ 2 * (α i - α i.rev)) := by
    rw [lie_pairedBlock_of_symm hγ hη, ← pairedBlock_diagonal]
    congr 1
    · ext i; simp [hη i, Fin.rev_rev]; ring
    · ext i; simp
  have h3 : ⁅pairedBlock γ η, diagonal (fun i ↦ 2 * η i ^ 2 * (α i - α i.rev))⁆ =
      pairedBlock 0 (fun i ↦ 4 * η i ^ 3 * (α i.rev - α i)) := by
    rw [← pairedBlock_diagonal, lie_pairedBlock_of_symm hγ hη]
    congr 1
    · ext i; simp
    · ext i; simp [hη i, Fin.rev_rev]; ring
  rw [h1, h2, h3, lie_diagonal_pairedBlock]
  congr 1; ext i; ring

private lemma singularValuesVec_pairedBlock_power (Q : unitaryGroup (Fin n) ℂ)
    (lam d : Fin n → ℝ) (hlam : Antitone lam) (hd : Antitone d)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (V : unitaryGroup (Fin n) ℂ)
    (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ)
    (β : Fin n → ℂ) (p q : ℕ) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁)
    (hnorm : ∀ i : Fin n, ‖if i = i.rev then (0 : ℂ) else β i‖ =
      c₁ * |lam i - lam i.rev| ^ p * |d i - d i.rev| ^ q)
    (hc₂ : c₁ * 2 ^ p * 2 ^ q = c₂) :
    singularValuesVec (Q.1 * pairedBlock 0 β * Q.1ᴴ) =
      c₂ • (discrepancyValues A ^ p * discrepancyValues B ^ q) := by
  have hQ1 : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  rw [show Q.1 * pairedBlock 0 β * Q.1ᴴ = Q.1 * pairedBlock 0 β * (star Q).1 by rfl,
    singularValuesVec_mul_unitary, singularValuesVec_unitary_mul,
    singularValuesVec_pairedBlock_zero]
  simp_rw [hnorm]
  refine decSort_eq_of_pairPerm (fun _ _ hij ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (discrepancyValues_nonneg A _)
          (antitone_discrepancyValues A hij) p)
        (pow_le_pow_left₀ (discrepancyValues_nonneg B _)
          (antitone_discrepancyValues B hij) q)
        (pow_nonneg (discrepancyValues_nonneg B _) q)
        (pow_nonneg (discrepancyValues_nonneg A _) p)) (hc₂ ▸ by positivity)) fun i ↦ ?_
  have hdiscA : discrepancyValues (diagonal fun j : Fin n ↦ (lam j : ℂ)) = discrepancyValues A := by
    rw [hA_eq, discrepancyValues_unitary_conj]
  have hdiscB : discrepancyValues (diagonal fun j : Fin n ↦ (d j : ℂ)) = discrepancyValues B := by
    rw [hB_eq, discrepancyValues_unitary_conj]
  rw [abs_sub_rev_pairPerm_of_antitone hlam i, abs_sub_rev_pairPerm_of_antitone hd i,
    hdiscA, hdiscB, mul_pow, mul_pow]
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  rw [← hc₂]; ring

private lemma abs_half_sub_ite (a b : ℝ) (P : Prop) [Decidable P] :
    ‖if P then ((a : ℂ) - (b : ℂ)) / 2 else ((b : ℂ) - (a : ℂ)) / 2‖ = |a - b| / 2 := by
  split_ifs
  · rw [show ((a : ℂ) - (b : ℂ)) / 2 = (((a - b) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  · rw [show ((b : ℂ) - (a : ℂ)) / 2 = (((b - a) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, ← abs_neg, neg_sub]

private lemma conjugated_pairedRotation_pi_div_four_eq
    (Q V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℂ)
    (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R * star V
    U.1 * B * U.1ᴴ = Q.1 *
      pairedBlock (fun i ↦ ((d i : ℂ) + (d i.rev : ℂ)) / 2)
        (fun i ↦ if i < i.rev then ((d i : ℂ) - (d i.rev : ℂ)) / 2
          else ((d i.rev : ℂ) - (d i : ℂ)) / 2) * Q.1ᴴ := by
  intro R U
  have hV1 : V.1ᴴ * V.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hUBU : U.1 * B * U.1ᴴ =
      Q.1 * (R.1 * diagonal (fun i ↦ (d i : ℂ)) * R.1ᴴ) * Q.1ᴴ := by
    rw [hB_eq]
    simp only [U, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.1ᴴ V.1, hV1, one_mul, ← Matrix.mul_assoc V.1ᴴ V.1, hV1, one_mul]
  rw [hUBU]
  congr 2
  exact pairedRotation_pi_div_four_mul_diagonal_mul_conjTranspose _

/-- Exact singular values vector of $\lbrack A, \lbrack A, U B U^* \rbrack \rbrack$ at
$U = Q R_n(\pi/4) V^*$. -/
theorem singularValuesVec_iteratedComm_three_pairedRotation
    (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ) (hlam : Antitone lam) (hd : Antitone d)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R * star V
    singularValuesVec ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆ =
      (4 : ℝ) • (discrepancyValues A ^ 2 * discrepancyValues B) := by
  intro R U
  let γ : Fin n → ℂ := fun i ↦ ((d i : ℂ) + (d i.rev : ℂ)) / 2
  let η : Fin n → ℂ := fun i ↦
    if i < i.rev then ((d i : ℂ) - (d i.rev : ℂ)) / 2
    else ((d i.rev : ℂ) - (d i : ℂ)) / 2
  have hU := conjugated_pairedRotation_pi_div_four_eq Q V d B hB_eq
  dsimp only at hU
  have hcomm : ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆ =
      Q.1 * pairedBlock 0 (fun i ↦ ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 2 * η i) * Q.1ᴴ := by
    rw [hU, hA_eq, pairedBlock_conj_eq, pairedBlock_conj_eq, lie_three_diagonal_pairedBlock]
  rw [hcomm]
  have hnorm : ∀ i : Fin n, ‖if i = i.rev then (0 : ℂ)
      else ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 2 * η i‖ =
      (1 / 2 : ℝ) * |lam i - lam i.rev| ^ 2 * |d i - d i.rev| ^ 1 := by
    intro i; split_ifs with h
    · rw [← h, sub_self, abs_zero, zero_pow two_ne_zero]; simp
    · rw [norm_mul, norm_pow, show (lam i : ℂ) - (lam i.rev : ℂ) =
          ((lam i - lam i.rev : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        pow_one, abs_half_sub_ite]; ring
  simpa using singularValuesVec_pairedBlock_power Q lam d hlam hd A B hA_eq V hB_eq
    (fun i ↦ ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 2 * η i) 2 1 (1 / 2) 4 (by norm_num) hnorm
    (by norm_num)

/-- Exact singular values vector of
$\lbrack A, \lbrack A, \lbrack A, \lbrack A, U B U^* \rbrack \rbrack \rbrack \rbrack$ at
$U = Q R_n(\pi/4) V^*$. -/
theorem singularValuesVec_iteratedComm_five_left_pairedRotation
    (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ) (hlam : Antitone lam) (hd : Antitone d)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R * star V
    singularValuesVec ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆ =
      (16 : ℝ) • (discrepancyValues A ^ 4 * discrepancyValues B) := by
  intro R U
  let γ : Fin n → ℂ := fun i ↦ ((d i : ℂ) + (d i.rev : ℂ)) / 2
  let η : Fin n → ℂ := fun i ↦
    if i < i.rev then ((d i : ℂ) - (d i.rev : ℂ)) / 2
    else ((d i.rev : ℂ) - (d i : ℂ)) / 2
  have hU := conjugated_pairedRotation_pi_div_four_eq Q V d B hB_eq
  dsimp only at hU
  have hcomm : ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆ =
      Q.1 * pairedBlock 0 (fun i ↦ ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 4 * η i) * Q.1ᴴ := by
    rw [hU, hA_eq, pairedBlock_conj_eq, pairedBlock_conj_eq, pairedBlock_conj_eq,
      pairedBlock_conj_eq, lie_five_left_diagonal_pairedBlock]
  rw [hcomm]
  have hnorm : ∀ i : Fin n, ‖if i = i.rev then (0 : ℂ)
      else ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 4 * η i‖ =
      (1 / 2 : ℝ) * |lam i - lam i.rev| ^ 4 * |d i - d i.rev| ^ 1 := by
    intro i; split_ifs with h
    · rw [← h, sub_self, abs_zero, zero_pow (by decide)]; simp
    · rw [norm_mul, norm_pow, show (lam i : ℂ) - (lam i.rev : ℂ) =
          ((lam i - lam i.rev : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        pow_one, abs_half_sub_ite]; ring
  simpa using singularValuesVec_pairedBlock_power Q lam d hlam hd A B hA_eq V hB_eq
    (fun i ↦ ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 4 * η i) 4 1 (1 / 2) 16 (by norm_num) hnorm
    (by norm_num)

/-- Exact singular values vector of
$\lbrack A, \lbrack M, \lbrack M, \lbrack M, A \rbrack \rbrack \rbrack \rbrack$ ($M = U B U^*$) at
$U = Q R_n(\pi/4) V^*$. -/
theorem singularValuesVec_iteratedComm_five_alt_pairedRotation
    (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ) (hlam : Antitone lam) (hd : Antitone d)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R * star V
    singularValuesVec
        ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆ =
      (16 : ℝ) • (discrepancyValues A ^ 2 * discrepancyValues B ^ 3) := by
  intro R U
  let γ : Fin n → ℂ := fun i ↦ ((d i : ℂ) + (d i.rev : ℂ)) / 2
  let η : Fin n → ℂ := fun i ↦
    if i < i.rev then ((d i : ℂ) - (d i.rev : ℂ)) / 2
    else ((d i.rev : ℂ) - (d i : ℂ)) / 2
  obtain ⟨hγ, hη⟩ := symm_pairedBlock_left_coeffs d
  have hU := conjugated_pairedRotation_pi_div_four_eq Q V d B hB_eq
  dsimp only at hU
  have hcomm : ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆ =
      Q.1 * pairedBlock 0 (fun i ↦ -4 * ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 2 * η i ^ 3) *
        Q.1ᴴ := by
    rw [hU, hA_eq, pairedBlock_conj_eq, pairedBlock_conj_eq, pairedBlock_conj_eq,
      pairedBlock_conj_eq, lie_five_alt_diagonal_pairedBlock hγ hη]
  rw [hcomm]
  have hnorm : ∀ i : Fin n, ‖if i = i.rev then (0 : ℂ)
      else -4 * ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 2 * η i ^ 3‖ =
      (1 / 2 : ℝ) * |lam i - lam i.rev| ^ 2 * |d i - d i.rev| ^ 3 := by
    intro i; split_ifs with h
    · rw [← h, sub_self, abs_zero, zero_pow two_ne_zero]; simp
    · rw [norm_mul, norm_mul, norm_neg, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_pow, norm_pow,
        show (lam i : ℂ) - (lam i.rev : ℂ) = ((lam i - lam i.rev : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_half_sub_ite]
      ring
  exact singularValuesVec_pairedBlock_power Q lam d hlam hd A B hA_eq V hB_eq
    (fun i ↦ -4 * ((lam i : ℂ) - (lam i.rev : ℂ)) ^ 2 * η i ^ 3) 2 3 (1 / 2) 16
    (by norm_num) hnorm (by norm_num)

private lemma isHermitian_of_unitary_conj_diagonal_ofReal (Q : unitaryGroup (Fin n) ℂ)
    (r : Fin n → ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A = Q.1 * diagonal (fun i ↦ (r i : ℂ)) * Q.1ᴴ) : A.IsHermitian := by
  rw [hA, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j; simp [diagonal_apply, Complex.conj_ofReal]

/-- **Proposition (`application.tex`, lines 515--523, repaired)**: for Hermitian $A = Q \Lambda Q^*$
and $B = V D V^*$ with nonincreasing eigenvalues, $Q R_n(\pi/4) V^*$ maximizes
$\vertiii{[A, [A, U B U^*]]}$ over $U \in \mathbf{U}(n)$ for every unitarily invariant seminorm.
-/
theorem isMaxOn_pairedRotation_iteratedComm_three
    (A B : Matrix (Fin n) (Fin n) ℂ) (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ)
    (hlam : Antitone lam) (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hd : Antitone d) (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    IsMaxOn (fun U : unitaryGroup (Fin n) ℂ ↦
        N (toEuclideanLin ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆))
      Set.univ (Q * R * star V) := by
  intro R U _
  have hA_herm := isHermitian_of_unitary_conj_diagonal_ofReal Q lam hA_eq
  have hB_herm := isHermitian_of_unitary_conj_diagonal_ofReal V d hB_eq
  let F : Fin 3 → Matrix (Fin n) (Fin n) ℂ := ![A, A, U.1 * B * U.1ᴴ]
  have hF : ∀ j, (F j).IsHermitian := fun j ↦ by
    fin_cases j <;> [exact hA_herm; exact hA_herm; exact isHermitian_unitary_conj' hB_herm U]
  have hmaj := isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian F hF
  have hrhs : (2 ^ (1 + 1) : ℝ) • ∏ j : Fin 3, discrepancyValues (F j) =
      (4 : ℝ) • (discrepancyValues A ^ 2 * discrepancyValues B) := by
    ext i
    simp [F, Fin.prod_univ_three, discrepancyValues_unitary_conj]
    ring
  rw [rightIteratedComm_three] at hmaj
  rw [hrhs, ← singularValuesVec_iteratedComm_three_pairedRotation Q V lam d hlam hd A B hA_eq
    hB_eq] at hmaj
  exact (forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy _ _).mpr hmaj N

/-- **Proposition (`application.tex`, lines 515--523, repaired)**: $Q R_n(\pi/4) V^*$ maximizes
$\vertiii{[A, [A, [A, [A, U B U^*]]]]}$ over $U \in \mathbf{U}(n)$ for every unitarily invariant
seminorm. -/
theorem isMaxOn_pairedRotation_iteratedComm_five_left
    (A B : Matrix (Fin n) (Fin n) ℂ) (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ)
    (hlam : Antitone lam) (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hd : Antitone d) (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    IsMaxOn (fun U : unitaryGroup (Fin n) ℂ ↦
        N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆))
      Set.univ (Q * R * star V) := by
  intro R U _
  have hA_herm := isHermitian_of_unitary_conj_diagonal_ofReal Q lam hA_eq
  have hB_herm := isHermitian_of_unitary_conj_diagonal_ofReal V d hB_eq
  let F : Fin 5 → Matrix (Fin n) (Fin n) ℂ := ![A, A, A, A, U.1 * B * U.1ᴴ]
  have hF : ∀ j, (F j).IsHermitian := fun j ↦ by
    fin_cases j <;> first | exact hA_herm | exact isHermitian_unitary_conj' hB_herm U
  have hmaj := isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian F hF
  have hrhs : (2 ^ (3 + 1) : ℝ) • ∏ j : Fin 5, discrepancyValues (F j) =
      (16 : ℝ) • (discrepancyValues A ^ 4 * discrepancyValues B) := by
    ext i
    simp [F, Fin.prod_univ_succ, discrepancyValues_unitary_conj]
    ring
  change TauCeti.IsWeaklyMajorizedBy
      (singularValuesVec ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆) _ at hmaj
  rw [hrhs, ← singularValuesVec_iteratedComm_five_left_pairedRotation Q V lam d hlam hd A B hA_eq
    hB_eq] at hmaj
  exact (forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy _ _).mpr hmaj N

/-- **Proposition (`application.tex`, lines 515--523, repaired)**: $Q R_n(\pi/4) V^*$ maximizes
$\vertiii{[A, [M, [M, [M, A]]]}$ ($M = U B U^*$) over $U \in \mathbf{U}(n)$ for every unitarily
invariant seminorm. -/
theorem isMaxOn_pairedRotation_iteratedComm_five_alt
    (A B : Matrix (Fin n) (Fin n) ℂ) (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ)
    (hlam : Antitone lam) (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hd : Antitone d) (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    IsMaxOn (fun U : unitaryGroup (Fin n) ℂ ↦
        N (toEuclideanLin ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆))
      Set.univ (Q * R * star V) := by
  intro R U _
  have hA_herm := isHermitian_of_unitary_conj_diagonal_ofReal Q lam hA_eq
  have hB_herm := isHermitian_of_unitary_conj_diagonal_ofReal V d hB_eq
  let F : Fin 5 → Matrix (Fin n) (Fin n) ℂ :=
    ![A, U.1 * B * U.1ᴴ, U.1 * B * U.1ᴴ, U.1 * B * U.1ᴴ, A]
  have hF : ∀ j, (F j).IsHermitian := fun j ↦ by
    fin_cases j <;> first | exact hA_herm | exact isHermitian_unitary_conj' hB_herm U
  have hmaj := isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_isHermitian F hF
  have hrhs : (2 ^ (3 + 1) : ℝ) • ∏ j : Fin 5, discrepancyValues (F j) =
      (16 : ℝ) • (discrepancyValues A ^ 2 * discrepancyValues B ^ 3) := by
    ext i
    simp [F, Fin.prod_univ_succ, discrepancyValues_unitary_conj]
    ring
  change TauCeti.IsWeaklyMajorizedBy
      (singularValuesVec ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆)
      _ at hmaj
  rw [hrhs, ← singularValuesVec_iteratedComm_five_alt_pairedRotation Q V lam d hlam hd A B hA_eq
    hB_eq] at hmaj
  exact (forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy _ _).mpr hmaj N

private lemma half_sqrt_two_sq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [sq, ← Complex.ofReal_mul]
  have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hsq]; norm_num

/-- Non-diagonal $2 \times 2$ joint witness verifying `isMaxOn_pairedRotation_iteratedComm_three`,
`_five_left`, and `_five_alt` with $Q \ne I_2, V \ne I_2$, and non-diagonal $A$. -/
theorem witness_pairedRotation_iteratedComm_two :
    let Q : unitaryGroup (Fin 2) ℂ :=
      ⟨pairedRotation 2 (Real.pi / 4), pairedRotation_mem_unitaryGroup 2 (Real.pi / 4)⟩
    let V : unitaryGroup (Fin 2) ℂ :=
      ⟨exchangeMatrix 2 ℂ, exchangeMatrix_mem_unitaryGroup 2 ℂ⟩
    let lam : Fin 2 → ℝ := ![3, 1]
    let d : Fin 2 → ℝ := ![4, 0]
    let A : Matrix (Fin 2) (Fin 2) ℂ := Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ
    let B : Matrix (Fin 2) (Fin 2) ℂ := V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ
    let N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
      TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1
    let Utilde : unitaryGroup (Fin 2) ℂ := Q * Q * star V
    Q ≠ 1 ∧ V ≠ 1 ∧ A 0 1 ≠ 0 ∧ B = diagonal ![0, 4] ∧
      ⁅A, ⁅A, Utilde.1 * B * Utilde.1ᴴ⁆⁆ ≠ 0 ∧
      IsMaxOn (fun U : unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆))
        Set.univ Utilde ∧
      IsMaxOn (fun U : unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆))
        Set.univ Utilde ∧
      IsMaxOn (fun U : unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆))
        Set.univ Utilde := by
  intro Q V lam d A B N Utilde
  have hQ_ne : Q ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun U : unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h
    have hrev : (0 : Fin 2) ≠ Fin.rev 0 := by decide
    simp only [Q, OneMemClass.coe_one, Matrix.one_apply, ↓reduceIte, pairedRotation_apply, hrev]
      at h00
    have hre := congrArg Complex.re h00
    simp only [Real.cos_pi_div_four, Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hV_ne : V ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun U : unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h
    simp [V, exchangeMatrix_apply] at h00
  have hQ_eq : Q.1 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![(1 : ℂ), -1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, pairedRotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hQh_eq : Q.1ᴴ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; -1, 1] := by
    rw [hQ_eq, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA_val : A = !![(2 : ℂ), 1; 1, 2] := by
    change Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ = _
    rw [hQh_eq, hQ_eq]
    have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← sq]; exact half_sqrt_two_sq
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hhalf]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
        Fin.isValue, lam, Matrix.of_apply] <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hB_val : B = diagonal ![0, 4] := by
    change V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, d, exchangeMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hlam : Antitone lam := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hd : Antitone d := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d]
  have hcomm_ne : ⁅A, ⁅A, Utilde.1 * B * Utilde.1ᴴ⁆⁆ ≠ 0 := by
    have hsv :=
      singularValuesVec_iteratedComm_three_pairedRotation Q V lam d hlam hd A B rfl rfl
    dsimp only at hsv
    intro h0
    rw [h0, singularValuesVec_zero] at hsv
    have h0val := congr_fun hsv 0
    have hA_d : discrepancyValues A 0 = 1 := by
      change discrepancyValues (Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ) 0 = 1
      rw [discrepancyValues_unitary_conj, discrepancyValues_diagonal_of_antitone hlam]
      norm_num [lam]
    have hB_d : discrepancyValues B 0 = 2 := by
      change discrepancyValues (V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) 0 = 2
      rw [discrepancyValues_unitary_conj, discrepancyValues_diagonal_of_antitone hd]
      norm_num [d]
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, hA_d, hB_d]
      at h0val
    norm_num at h0val
  exact ⟨hQ_ne, hV_ne, by rw [hA_val]; norm_num, hB_val, hcomm_ne,
    isMaxOn_pairedRotation_iteratedComm_three A B Q V lam d hlam rfl hd rfl N,
    isMaxOn_pairedRotation_iteratedComm_five_left A B Q V lam d hlam rfl hd rfl N,
    isMaxOn_pairedRotation_iteratedComm_five_alt A B Q V lam d hlam rfl hd rfl N⟩

end HigherOrderMaximizer

end Papers.arxiv_2111_11855
