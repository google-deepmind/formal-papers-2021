module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.HorizonCharacterization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Map and Majorization Cone

This module formalizes Section 4.4.5 (Proposition 53, lines 1752–1810) of
`arXiv:2107.00117v1` under standard Lean axioms:

1. **The spectral map** $\lambda : \mathbb{S}^n \to \mathbb{R}^n$: ordered nonincreasing
   eigenvalues `spectralMap n`, trace identity, range characterization on antitone vectors, and
   continuity via Weyl's perturbation bound.
2. **The majorization cone** $K_n$ (Eq. (17)): `majorizationCone n`, closedness,
   convexity, pointedness, and dual/polar cone characterizations via Abel summation.
3. **$K_n$-convexity and $K_n$-closedness of $\lambda$**: proved directly from the Schur–Horn
   diagonal inequality and Weyl continuity.
4. **Characterization of $K_n\text{-}\mathrm{epi}\, \lambda =
   \overline{\mathrm{conv}}(\mathrm{gph}\, \lambda)$**: equivalence of
   `majorizationCone n ⊆ dualCone (majorizationCone n)`, `n ≤ 2`, and `kEpigraph`-hull equality,
   with the $n = 2$ subspace $C^{b_1}$ analysis showing absence of affine majorants.

## Main declarations

- Spectral map: `diagonalSym`, `spectralMap`, `spectralMap_def`, `spectralMap_apply`,
  `spectralMap_antitone`, `sum_spectralMap_eq_trace`, `rangeMap_liftTotal_spectralMap`,
  `continuous_spectralMap`.
- Majorization cone (Eq. (17), Proposition 53a): `majorizationCone`,
  `isCone_majorizationCone`, `isClosed_majorizationCone`, `convex_majorizationCone`,
  `isPointedCone_majorizationCone`, `dualCone_majorizationCone_eq`,
  `polarCone_majorizationCone_eq`, `exists_antitone_not_mem_polarCone_majorizationCone`.
- Convexity/closedness (Proposition 53b): `isKConvex_majorizationCone_spectralMap`,
  `isKClosed_majorizationCone_spectralMap`.
- Epigraph/hull equivalence (Proposition 53c): `subspaceB1`, `mem_subspaceB1_iff`,
  `spectralMap_diagonalTwo_eq`, `scalarize_b1_diagonalTwo_eq`,
  `scalarize_b1_add_charIndicator_mem_gamma0Set`, `not_hasAffineMajorantOn_scalarize_b1`,
  `spectralMap_kEpigraph_eq_closedConvexHull_tfae`, and the three pairwise equivalences.

## Formalization Notes

- In `arXiv:2107.00117v1`, Section 4.4.5, Proposition 53a (line 1767) writes
  $K_n^\circ = \{w \in \mathbb{R}^n \mid w_1 \ge \dots \ge w_n\}$, omitting the minus sign for the
  dual cone $-K_n^\circ$ (compare part (c)(i) $K_n \subset -K_n^\circ$ and line 1790). Here
  `dualCone (majorizationCone n) = {w | Antitone w.ofLp}` (`= -K_n^\circ`) and
  `polarCone (majorizationCone n) = {w | Monotone w.ofLp}` (`= K_n^\circ`), with a counterexample
  for `2 ≤ n` in `exists_antitone_not_mem_polarCone_majorizationCone`.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### The spectral map on symmetric matrices -/

private lemma finrank_euc (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- Diagonal real `n × n` matrix viewed as an element of
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def diagonalSym {n : ℕ} (d : Fin n → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.diagonal d, by
    change IsSelfAdjoint (Matrix.diagonal d)
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]; simp⟩

/-- Underlying matrix coercion of `diagonalSym`. -/
@[simp] lemma coe_diagonalSym {n : ℕ} (d : Fin n → ℝ) :
    (diagonalSym d : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := by rfl

/-- The spectral map $\lambda : \mathbb{S}^n \to \mathbb{R}^n$ sending a real symmetric matrix
`A` to its vector of eigenvalues in nonincreasing order. -/
noncomputable def spectralMap (n : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (selfAdjoint.isHermitian_coe A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional equality for `spectralMap`. -/
lemma spectralMap_def (n : ℕ) (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    spectralMap n A = WithLp.toLp 2 fun i : Fin n ↦
      (selfAdjoint.isHermitian_coe A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

/-- Coordinate evaluation of `spectralMap`. -/
@[simp, grind =] lemma spectralMap_apply (n : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    (spectralMap n A).ofLp i =
      (selfAdjoint.isHermitian_coe A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

private lemma spectralMap_apply_eq_eigenvalues {n : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    (spectralMap n A).ofLp i =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (selfAdjoint.isHermitian_coe A)).eigenvalues
        (finrank_euc n) i := by
  rw [spectralMap_apply, Matrix.IsHermitian.eigenvalues₀,
    LinearMap.IsSymmetric.eigenvalues_cast _ _ (finrank_euc n) (Fintype.card_fin n)]
  simp

/-- The coordinates of `spectralMap n A` are ordered nonincreasingly. -/
theorem spectralMap_antitone (n : ℕ) (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Antitone (spectralMap n A).ofLp := fun _ _ hij ↦
  (selfAdjoint.isHermitian_coe A).eigenvalues₀_antitone hij

/-- The sum of the ordered eigenvalues equals the matrix trace. -/
theorem sum_spectralMap_eq_trace (n : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ∑ i : Fin n, (spectralMap n A).ofLp i = (A : Matrix (Fin n) (Fin n) ℝ).trace := by
  have hA := selfAdjoint.isHermitian_coe A
  rw [hA.trace_eq_sum_eigenvalues]
  simp only [spectralMap_apply, Matrix.IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id, id_eq]
  let e₁ : Fin n ≃ Fin (Fintype.card (Fin n)) := Fin.castOrderIso (Fintype.card_fin n).symm
  let e₂ : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  change ∑ i : Fin n, hA.eigenvalues₀ (e₁ i) = ∑ i : Fin n, hA.eigenvalues₀ (e₂ i)
  rw [e₁.sum_comp hA.eigenvalues₀, e₂.sum_comp hA.eigenvalues₀]

private lemma spectralMap_diagonal_eq_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d) :
    spectralMap n (diagonalSym d) = WithLp.toLp 2 d := by
  let A := diagonalSym d
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (selfAdjoint.isHermitian_coe A)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have heig : ∀ i : Fin n, (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (e i) = d i • e i :=
    fun i ↦ by ext j; simp [A, e, Matrix.toLpLin_apply]
  ext i
  rw [spectralMap_apply_eq_eigenvalues A i,
    hT.eigenvalues_eq_of_eigenbasis (finrank_euc n) e hd heig]

/-- The finite-value range of `liftTotal (spectralMap n)` is the set of antitone vectors in
`EuclideanSpace ℝ (Fin n)`. -/
theorem rangeMap_liftTotal_spectralMap (n : ℕ) :
    rangeMap (liftTotal (spectralMap n)) = {w : EuclideanSpace ℝ (Fin n) | Antitone w.ofLp} := by
  rw [rangeMap_liftTotal]; ext w; refine ⟨?_, fun hw ↦ ⟨diagonalSym w.ofLp, ?_⟩⟩
  · rintro ⟨A, rfl⟩; exact spectralMap_antitone n A
  · simpa using spectralMap_diagonal_eq_of_antitone hw

private lemma abs_sub_entry_le_norm {n : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (i j : Fin n) :
    |(A : Matrix (Fin n) (Fin n) ℝ) i j - (B : Matrix (Fin n) (Fin n) ℝ) i j| ≤ ‖A - B‖ := by
  let M : Matrix (Fin n) (Fin n) ℝ := ((A - B : selfAdjoint.submodule ℝ _) : Matrix _ _ _)
  have hsq_le : M i j ^ 2 ≤ ‖A - B‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, selfAdjoint.coe_inner,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hrow : M i j ^ 2 ≤ ∑ b : Fin n, M i b * M i b := by
      simpa [sq] using Finset.single_le_sum (f := fun b ↦ M i b * M i b)
        (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    exact hrow.trans (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, M a b * M a b)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
  change |M i j| ≤ ‖A - B‖
  exact (sq_le_sq.mp (by simpa [Real.norm_eq_abs] using hsq_le)).trans_eq
    (abs_of_nonneg (norm_nonneg _))

/-- `spectralMap n` is continuous on symmetric matrices (by Weyl's perturbation bound). -/
theorem continuous_spectralMap (n : ℕ) : Continuous (spectralMap n) := by
  have hcomp : Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      fun i : Fin n ↦ (spectralMap n A).ofLp i := by
    refine continuous_pi fun i ↦ Metric.continuous_iff.mpr fun A ε hε ↦ ?_
    refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), fun B hB ↦ ?_⟩
    have hweyl := (selfAdjoint.isHermitian_coe B).abs_eigenvalues₀_sub_le_of_entry_le
      (selfAdjoint.isHermitian_coe A)
      (fun a b ↦ by simpa [Real.norm_eq_abs] using abs_sub_entry_le_norm B A a b)
      (Fin.cast (Fintype.card_fin n).symm i)
    have hle : dist ((spectralMap n B).ofLp i) ((spectralMap n A).ofLp i) ≤
        (n : ℝ) * dist B A := by
      simpa [Real.dist_eq, dist_eq_norm, Fintype.card_fin, spectralMap_apply] using hweyl
    calc dist ((spectralMap n B).ofLp i) ((spectralMap n A).ofLp i)
      _ ≤ (n : ℝ) * dist B A := hle
      _ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hB.le (Nat.cast_nonneg n)
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hcomp

/-! ### The majorization cone $K_n$ and its dual/polar cones (part a) -/

/-- The majorization cone $K_n \subset \mathbb{R}^n$ (Eq. (17), line 1758): vectors with
nonnegative prefix sums and zero total sum. -/
def majorizationCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (∀ k : Fin n, 0 ≤ ∑ i : Fin n, if i ≤ k then v.ofLp i else 0) ∧
    ∑ i : Fin n, v.ofLp i = 0}

/-- Definitional equality for `majorizationCone`. -/
lemma majorizationCone_def (n : ℕ) :
    majorizationCone n =
      {v : EuclideanSpace ℝ (Fin n) |
        (∀ k : Fin n, 0 ≤ ∑ i : Fin n, if i ≤ k then v.ofLp i else 0) ∧
          ∑ i : Fin n, v.ofLp i = 0} := by rfl

/-- Membership characterization for `majorizationCone`. -/
@[simp, grind =] lemma mem_majorizationCone_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ majorizationCone n ↔
      (∀ k : Fin n, 0 ≤ ∑ i : Fin n, if i ≤ k then v.ofLp i else 0) ∧
        ∑ i : Fin n, v.ofLp i = 0 := by rfl

/-- Membership in `majorizationCone` written with `Finset.Iic`. -/
theorem mem_majorizationCone_iff_sum_Iic {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ majorizationCone n ↔
      (∀ k : Fin n, 0 ≤ ∑ i ∈ Finset.Iic k, v.ofLp i) ∧ ∑ i : Fin n, v.ofLp i = 0 := by
  simp only [mem_majorizationCone_iff, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) = Finset.Iic k := by ext i; simp
  rw [hfilter]

/-- `majorizationCone n` is a cone. -/
theorem isCone_majorizationCone (n : ℕ) : IsCone (majorizationCone n) := by
  refine isCone_iff.mpr ⟨⟨0, by simp⟩, fun v hv t ht ↦ ?_⟩
  rcases mem_majorizationCone_iff_sum_Iic.mp hv with ⟨hpre, hsum⟩
  refine mem_majorizationCone_iff_sum_Iic.mpr ⟨fun k ↦ ?_, ?_⟩
  · simpa [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] using mul_nonneg ht (hpre k)
  · simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum]

private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

/-- `majorizationCone n` is closed. -/
theorem isClosed_majorizationCone (n : ℕ) : IsClosed (majorizationCone n) := by
  have hEq : majorizationCone n =
      (⋂ k : Fin n, {v : EuclideanSpace ℝ (Fin n) | 0 ≤ ∑ i ∈ Finset.Iic k, v.ofLp i}) ∩
      {v : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, v.ofLp i = 0} := by
    ext v; rw [mem_majorizationCone_iff_sum_Iic]; simp
  rw [hEq]
  exact (isClosed_iInter fun k ↦ isClosed_le continuous_const
    (continuous_sum_fin _ _ fun i ↦ PiLp.continuous_apply 2 _ i)).inter
    (isClosed_eq (continuous_sum_fin _ _ fun i ↦ PiLp.continuous_apply 2 _ i) continuous_const)

/-- `majorizationCone n` is convex. -/
theorem convex_majorizationCone (n : ℕ) : Convex ℝ (majorizationCone n) := by
  intro u hu v hv a b ha hb _
  rcases mem_majorizationCone_iff_sum_Iic.mp hu with ⟨hu_pre, hu_sum⟩
  rcases mem_majorizationCone_iff_sum_Iic.mp hv with ⟨hv_pre, hv_sum⟩
  refine mem_majorizationCone_iff_sum_Iic.mpr ⟨fun k ↦ ?_, ?_⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      using add_nonneg (mul_nonneg ha (hu_pre k)) (mul_nonneg hb (hv_pre k))
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu_sum, hv_sum]

/-- `majorizationCone n` is pointed. -/
theorem isPointedCone_majorizationCone (n : ℕ) : IsPointedCone (majorizationCone n) := by
  refine isPointedCone_iff.mpr ⟨isCone_majorizationCone n, Set.Subset.antisymm ?_ ?_⟩
  · rintro v ⟨hv, hnv⟩
    rw [Set.mem_neg, mem_majorizationCone_iff_sum_Iic] at hnv
    rw [mem_majorizationCone_iff_sum_Iic] at hv
    have hpre (k : Fin n) : ∑ i ∈ Finset.Iic k, v.ofLp i = 0 := by
      have h2 := hnv.1 k; simp only [PiLp.neg_apply, Finset.sum_neg_distrib, neg_nonneg] at h2
      linarith [hv.1 k]
    rw [Set.mem_singleton_iff]; ext ⟨k, hk⟩
    cases k with
    | zero =>
      have hIic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff, Fin.le_def]
      simpa [hIic] using hpre ⟨0, hk⟩
    | succ k' =>
      have hIic : Finset.Iic (⟨k' + 1, hk⟩ : Fin n) =
          insert ⟨k' + 1, hk⟩ (Finset.Iic ⟨k', by omega⟩) := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega
      have hsum := hpre ⟨k' + 1, hk⟩
      rwa [hIic, Finset.sum_insert (by simp [Fin.le_def]), hpre ⟨k', by omega⟩, add_zero] at hsum
  · intro v hv; rw [Set.mem_singleton_iff.mp hv]
    exact ⟨(isCone_majorizationCone n).zero_mem, by simp [(isCone_majorizationCone n).zero_mem]⟩

private lemma inner_euc_eq_sum {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v w = ∑ i : Fin n, v.ofLp i * w.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma sum_telescoping (m : ℕ) (f : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    (∑ k : Fin m, if j ≤ k.castSucc then f k.castSucc - f k.succ else 0) =
      f j - f (Fin.last m) := by
  induction m with
  | zero => rw [Fin.eq_zero j]; simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have htail := ih (f ∘ Fin.succ) 0
      simp only [Function.comp_apply, Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero,
        Fin.zero_le, ↓reduceIte] at htail ⊢
      rw [htail]; ring
    · have hnot : ¬ j'.succ ≤ (0 : Fin (m + 1)).castSucc := Fin.not_le.mpr (Fin.succ_pos j')
      have htail := ih (f ∘ Fin.succ) j'
      simp only [Function.comp_apply, Fin.succ_last] at htail
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_add]
      simp_rw [← Fin.succ_castSucc, Fin.succ_le_succ_iff]
      exact htail

private lemma abel_summation {m : ℕ} (v w : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), v i * w i =
      (∑ k : Fin m, (∑ i : Fin (m + 1), if i ≤ k.castSucc then v i else 0) *
        (w k.castSucc - w k.succ)) + (∑ i : Fin (m + 1), v i) * w (Fin.last m) := by
  have hw (i : Fin (m + 1)) :
      w i = (∑ k : Fin m, if i ≤ k.castSucc then w k.castSucc - w k.succ else 0) +
        w (Fin.last m) := by rw [sum_telescoping m w i, sub_add_cancel]
  calc ∑ i : Fin (m + 1), v i * w i
    _ = ∑ i, ((∑ k : Fin m, if i ≤ k.castSucc then v i * (w k.castSucc - w k.succ) else 0) +
          v i * w (Fin.last m)) := Finset.sum_congr rfl fun i _ ↦ by
      conv_lhs => rw [hw i, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma single_sub_single_mem_majorizationCone {n : ℕ} {i j : Fin n} (hij : i < j) :
    (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) ∈ majorizationCone n := by
  refine mem_majorizationCone_iff_sum_Iic.mpr ⟨fun k ↦ ?_, ?_⟩
  · simp only [PiLp.sub_apply, PiLp.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_Iic]
    by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
    · simp only [hik, hjk, ↓reduceIte, sub_self, le_rfl]
    · simp only [hik, hjk, ↓reduceIte, sub_zero, zero_le_one]
    · exact absurd (hij.le.trans hjk) hik
    · simp only [hik, hjk, ↓reduceIte, sub_self, le_rfl]
  · simp [PiLp.sub_apply, PiLp.single_apply, Finset.sum_sub_distrib]

/-- Part (a) (repaired dual cone, Proposition 53a, line 1767):
`dualCone (majorizationCone n)` is the cone of nonincreasing vectors
$\{w \in \mathbb{R}^n \mid w_1 \ge \dots \ge w_n\}$. -/
theorem dualCone_majorizationCone_eq (n : ℕ) :
    dualCone (majorizationCone n) = {w : EuclideanSpace ℝ (Fin n) | Antitone w.ofLp} := by
  ext w; rw [mem_dualCone_iff]
  constructor
  · intro hw i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hinn := hw _ (single_sub_single_mem_majorizationCone hlt)
      rw [inner_euc_eq_sum] at hinn
      have heq : (∑ r : Fin n, (EuclideanSpace.single i (1 : ℝ) -
          EuclideanSpace.single j (1 : ℝ)).ofLp r * w.ofLp r) = w.ofLp i - w.ofLp j := by
        simp [PiLp.sub_apply, PiLp.single_apply, sub_mul, Finset.sum_sub_distrib]
      linarith
  · intro hw v hv
    cases n with
    | zero => simp [inner_euc_eq_sum]
    | succ m =>
      rcases mem_majorizationCone_iff.mp hv with ⟨hpre, hsum⟩
      rw [inner_euc_eq_sum, abel_summation v.ofLp w.ofLp, hsum, zero_mul, add_zero]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hpre k.castSucc) (sub_nonneg.mpr (hw k.castSucc_le_succ))

/-- Part (a) (polar cone, Proposition 53a, line 1767):
`polarCone (majorizationCone n)` is the cone of nondecreasing vectors
$\{w \in \mathbb{R}^n \mid w_1 \le \dots \le w_n\}$. -/
theorem polarCone_majorizationCone_eq (n : ℕ) :
    polarCone (majorizationCone n) = {w : EuclideanSpace ℝ (Fin n) | Monotone w.ofLp} := by
  ext w
  rw [show w ∈ polarCone (majorizationCone n) ↔ -w ∈ dualCone (majorizationCone n) by
    rw [dualCone_def, Set.mem_neg, neg_neg], dualCone_majorizationCone_eq]
  simp only [Set.mem_ofPred_eq, Antitone, Monotone, PiLp.neg_apply, neg_le_neg_iff]

/-- Counterexample for `n ≥ 2` demonstrating the omitted minus sign in `main.tex` line 1767:
the antitone vector `(1, 0, ..., 0)` lies in `dualCone (majorizationCone n)` (`-K_n^\circ`)
rather than `polarCone (majorizationCone n)` (`K_n^\circ`). -/
theorem exists_antitone_not_mem_polarCone_majorizationCone {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : EuclideanSpace ℝ (Fin n), Antitone w.ofLp ∧ w ∉ polarCone (majorizationCone n) := by
  let w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  refine ⟨w, fun i j hij ↦ ?_, fun hw ↦ ?_⟩
  · by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩ <;>
      simp only [w, PiLp.single_apply, hi, hj, ↓reduceIte, le_rfl, zero_le_one]
    exact absurd (Fin.ext (Nat.le_zero.mp (by rw [hj] at hij; exact Fin.le_def.mp hij))) hi
  · rw [polarCone_majorizationCone_eq] at hw
    have hle := hw (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
    have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦
      absurd (congrArg Fin.val h) (by simp)
    simp only [w, PiLp.single_apply, h01, ↓reduceIte] at hle; norm_num at hle

/-! ### $K_n$-convexity and $K_n$-closedness of the spectral map (part b) -/

/-- Part (b) (Proposition 53b, line 1768): `spectralMap n` is $K_n$-convex. -/
theorem isKConvex_majorizationCone_spectralMap (n : ℕ) :
    IsKConvex (majorizationCone n) (liftTotal (spectralMap n)) := by
  rw [isKConvex_iff_forall_dualCone (isCone_majorizationCone n)
    (isClosed_majorizationCone n) (convex_majorizationCone n), dualCone_majorizationCone_eq]
  intro w hw
  rw [isConvexFun_iff_secant (scalarize_ne_bot w (liftTotal (spectralMap n))),
    effDom_scalarize, domMap_liftTotal]
  refine ⟨convex_univ, fun A _ B _ α hα ↦ ?_⟩
  rw [scalarize_liftTotal_apply, scalarize_liftTotal_apply, scalarize_liftTotal_apply,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  let C := α • A + (1 - α) • B
  let hT (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (selfAdjoint.isHermitian_coe X)
  let e := (hT C).eigenvectorBasis (finrank_euc n)
  have he_diag (i : Fin n) : inner ℝ ((C : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (e i)) (e i) =
      (hT C).eigenvalues (finrank_euc n) i := by
    rw [(hT C).apply_eigenvectorBasis (finrank_euc n) i, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have hleX (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      ∑ i : Fin n, w.ofLp i *
          inner ℝ ((X : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (e i)) (e i) ≤
        ∑ i : Fin n, w.ofLp i * (hT X).eigenvalues (finrank_euc n) i := by
    simpa [RCLike.re_to_real] using
      (hT X).sum_mul_re_inner_apply_self_le_sum_mul_eigenvalues (finrank_euc n) e hw
  have hTC_eq : (C : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin =
      α • (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin +
      (1 - α) • (B : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin := by
    dsimp only [C]; rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add,
      map_smul, map_smul]
  have heqC : inner ℝ w (spectralMap n C) =
      α * (∑ i : Fin n, w.ofLp i *
          inner ℝ ((A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (e i)) (e i)) +
      (1 - α) * (∑ i : Fin n, w.ofLp i *
          inner ℝ ((B : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (e i)) (e i)) := by
    rw [inner_euc_eq_sum]
    simp_rw [spectralMap_apply_eq_eigenvalues C, ← he_diag, hTC_eq, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_left, real_inner_smul_left, mul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have heqX (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      inner ℝ w (spectralMap n X) =
        ∑ i : Fin n, w.ofLp i * (hT X).eigenvalues (finrank_euc n) i := by
    rw [inner_euc_eq_sum]; simp_rw [spectralMap_apply_eq_eigenvalues X]
  rw [heqC, heqX A, heqX B]
  exact add_le_add (mul_le_mul_of_nonneg_left (hleX A) hα.1.le)
    (mul_le_mul_of_nonneg_left (hleX B) (sub_nonneg.mpr hα.2.le))

/-- Part (b) (Proposition 53b, line 1768): `spectralMap n` is $K_n$-closed. -/
theorem isKClosed_majorizationCone_spectralMap (n : ℕ) :
    IsKClosed (majorizationCone n) (liftTotal (spectralMap n)) :=
  isKClosed_liftTotal_of_continuous (isClosed_majorizationCone n) (continuous_spectralMap n)

/-! ### Characterization of $K_n\text{-}\mathrm{epi}\, \lambda =
\overline{\mathrm{conv}}(\mathrm{gph}\, \lambda)$ (part c) -/

/-- The 1-dimensional diagonal subspace
$C^{b_1} = \{\mathrm{diag}(\alpha, -\alpha) \mid \alpha \in \mathbb{R}\}$ (`main.tex` lines
1791–1801). -/
def subspaceB1 : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :=
  Submodule.span ℝ {diagonalSym ![1, -1]}

/-- Membership characterization for `subspaceB1`. -/
theorem mem_subspaceB1_iff (A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    A ∈ subspaceB1 ↔ ∃ α : ℝ, A = diagonalSym ![α, -α] := by
  rw [subspaceB1, Submodule.mem_span_singleton]
  refine exists_congr fun α ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i j <;>
    have hij := congrArg (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) i j) h <;>
    fin_cases i <;> fin_cases j <;> simpa [eq_comm] using hij

/-- On $C^{b_1}$, `spectralMap 2 (diagonalSym ![α, -α]) = |α| • WithLp.toLp 2 ![1, -1]`. -/
theorem spectralMap_diagonalTwo_eq (α : ℝ) :
    spectralMap 2 (diagonalSym ![α, -α]) =
      |α| • (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) := by
  let A := diagonalSym ![α, -α]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (selfAdjoint.isHermitian_coe A)
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then |α| else -|α|
  have hμ : Antitone μ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  let σ : Equiv.Perm (Fin 2) := if 0 ≤ α then Equiv.refl _ else Equiv.swap 0 1
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).reindex σ
  have heig : ∀ i : Fin 2, (A : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (e i) = μ i • e i :=
    fun i ↦ by
      by_cases hα : 0 ≤ α <;> fin_cases i <;> ext j <;> fin_cases j <;>
        simp [A, e, σ, μ, Matrix.toLpLin_apply, hα, abs_of_nonneg, abs_of_nonpos, le_of_not_ge]
  have hspec : spectralMap 2 A = WithLp.toLp 2 μ := by
    ext i; rw [spectralMap_apply_eq_eigenvalues A i,
      hT.eigenvalues_eq_of_eigenbasis (finrank_euc 2) e hμ heig]
  rw [hspec]; ext i; fin_cases i <;> simp [μ]

/-- Along $b_1 = (1, -1)$, the scalarized spectral map on $C^{b_1}$ evaluates to $2|\alpha|$
(`main.tex` lines 1796–1800). -/
theorem scalarize_b1_diagonalTwo_eq (α : ℝ) :
    inner ℝ (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))
        (spectralMap 2 (diagonalSym ![α, -α])) = 2 * |α| := by
  rw [spectralMap_diagonalTwo_eq, real_inner_smul_right, inner_euc_eq_sum, Fin.sum_univ_two]
  norm_num; ring

/-- The scalarized map $\langle b_1, \lambda \rangle + \delta_{C^{b_1}}$ belongs to
$\Gamma_0(\mathbb{S}^2)$ (`main.tex` line 1801). -/
theorem scalarize_b1_add_charIndicator_mem_gamma0Set :
    (scalarize (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))
        (liftTotal (spectralMap 2)) +
        VariationalAnalysis.charIndicator (subspaceB1 : Set _)) ∈
      gamma0Set (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) := by
  let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let g := scalarize b₁ (liftTotal (spectralMap 2))
  let f := g + VariationalAnalysis.charIndicator (subspaceB1 : Set _)
  have hb₁_dual : b₁ ∈ dualCone (majorizationCone 2) := by
    rw [dualCone_majorizationCone_eq]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [b₁] at hij ⊢
  have hf_bot : ∀ A, f A ≠ ⊥ := fun A ↦ by
    simp only [f, g, Pi.add_apply, scalarize_liftTotal_apply]
    by_cases hA : A ∈ subspaceB1 <;> simp [hA]
  have hepi : epigraph f = epigraph g ∩ ((subspaceB1 : Set _) ×ˢ Set.univ) := by
    ext ⟨A, r⟩
    simp only [mem_epigraph_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, f, g,
      Pi.add_apply, scalarize_liftTotal_apply]
    by_cases hA : A ∈ subspaceB1 <;> simp [hA]
  have hconv_scal := (isKConvex_iff_forall_dualCone (isCone_majorizationCone 2)
    (isClosed_majorizationCone 2) (convex_majorizationCone 2)).mp
    (isKConvex_majorizationCone_spectralMap 2) b₁ hb₁_dual
  have hg_cont : Continuous g := by
    have hEq : g = fun A ↦ ((inner ℝ b₁ (spectralMap 2 A) : ℝ) : EReal) :=
      funext fun A ↦ scalarize_liftTotal_apply b₁ (spectralMap 2) A
    rw [hEq]
    exact continuous_coe_real_ereal.comp (continuous_const.inner (continuous_spectralMap 2))
  have hsub_cl : IsClosed (subspaceB1 : Set
      (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))) :=
    Submodule.isClosed_of_finiteDimensional subspaceB1
  refine mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr ⟨⟨0, ?_⟩, hf_bot⟩,
    ?_⟩, ?_⟩
  · simp [mem_effDom_iff, EReal.coe_lt_top]
  · rw [isConvexFun_iff, hepi]
    exact (isConvexFun_iff.mp hconv_scal).inter (subspaceB1.convex.prod convex_univ)
  · rw [isClosedFun_iff, hepi]
    exact (isClosedFun_iff.mp (isClosedFun_iff_lowerSemicontinuous.mpr
      hg_cont.lowerSemicontinuous)).inter (hsub_cl.prod isClosed_univ)

/-- $\langle b_1, \lambda \rangle$ has no affine majorant on $C^{b_1}$ (`main.tex` line 1801). -/
theorem not_hasAffineMajorantOn_scalarize_b1 :
    ¬ HasAffineMajorantOn (subspaceB1 : Set _)
      (scalarize (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))
        (liftTotal (spectralMap 2))) := by
  intro hmaj; obtain ⟨φ, hφ⟩ := hasAffineMajorantOn_iff.mp hmaj
  let D₁ := diagonalSym ![1, -1]
  have hD_smul (α : ℝ) : diagonalSym ![α, -α] = α • D₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁]
  have hlin (α : ℝ) : φ (diagonalSym ![α, -α]) = α * φ.linear D₁ + φ 0 := by
    rw [hD_smul]; simpa [map_smul, smul_eq_mul] using
      φ.map_vadd (0 : selfAdjoint.submodule ℝ _) (α • D₁)
  have hbound (α : ℝ) : 2 * |α| ≤ α * φ.linear D₁ + φ 0 := by
    have hle := isAffineMajorantOn_iff.mp hφ (diagonalSym ![α, -α])
      ((mem_subspaceB1_iff _).mpr ⟨α, rfl⟩)
    rwa [scalarize_liftTotal_apply, scalarize_b1_diagonalTwo_eq, EReal.coe_le_coe_iff,
      hlin] at hle
  let M : ℝ := |φ.linear D₁| + |φ 0| + 1
  have hM : 0 < M := by positivity
  have h1 := hbound M; have h2 := hbound (-M)
  rw [abs_of_pos hM] at h1; rw [abs_neg, abs_of_pos hM] at h2
  have hsum : 4 * M ≤ 2 * φ 0 := by linarith
  dsimp only [M] at hsum; linarith [abs_nonneg (φ.linear D₁), abs_nonneg (φ 0), le_abs_self (φ 0)]

private lemma mem_majorizationCone_two_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ majorizationCone 2 ↔
      ∃ α : ℝ, 0 ≤ α ∧ v = α • (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) := by
  constructor
  · intro hv; rcases mem_majorizationCone_iff.mp hv with ⟨hpre, hsum⟩
    have h0 : 0 ≤ v.ofLp 0 := by simpa [Fin.sum_univ_two] using hpre 0
    have h1 : v.ofLp 1 = -v.ofLp 0 := by rw [Fin.sum_univ_two] at hsum; linarith
    refine ⟨v.ofLp 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1]
  · rintro ⟨α, hα, rfl⟩
    refine mem_majorizationCone_iff.mpr ⟨fun k ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases k <;> simp [Fin.sum_univ_two, hα]

private lemma prod_majorizationCone_two_subset_convexHull_graphMap :
    ({0} : Set (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))) ×ˢ majorizationCone 2 ⊆
      convexHull ℝ (graphMap (liftTotal (spectralMap 2))) := by
  rintro ⟨A, v⟩ ⟨hA, hv⟩; obtain rfl : A = 0 := Set.mem_singleton_iff.mp hA
  obtain ⟨α, hα, rfl⟩ := (mem_majorizationCone_two_iff v).mp hv
  let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let D₁ := diagonalSym ![α, -α]; let D₂ := diagonalSym ![-α, α]
  have hD₁ : (D₁, α • b₁) ∈ graphMap (liftTotal (spectralMap 2)) := by
    rw [mem_graphMap_liftTotal_iff, spectralMap_diagonalTwo_eq, abs_of_nonneg hα]
  have hD₂ : (D₂, α • b₁) ∈ graphMap (liftTotal (spectralMap 2)) := by
    rw [mem_graphMap_liftTotal_iff, show D₂ = diagonalSym ![-α, -(-α)] by simp [D₂],
      spectralMap_diagonalTwo_eq, abs_neg, abs_of_nonneg hα]
  have hmid : (1 / 2 : ℝ) • (D₁, α • b₁) + (1 / 2 : ℝ) • (D₂, α • b₁) =
      ((0 : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)), α • b₁) :=
    Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, D₂])
      (by ext i; simp; ring)
  rw [← hmid]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hD₁) (subset_convexHull ℝ _ hD₂)
    (by norm_num) (by norm_num) (by norm_num)

/-- Part (c): 3-way TFAE characterizing when
`kEpigraph (majorizationCone n) (liftTotal (spectralMap n))` coincides with
`closedConvexHull ℝ (graphMap (liftTotal (spectralMap n)))`. -/
theorem spectralMap_kEpigraph_eq_closedConvexHull_tfae (n : ℕ) :
    [majorizationCone n ⊆ dualCone (majorizationCone n),
      n ≤ 2,
      kEpigraph (majorizationCone n) (liftTotal (spectralMap n)) =
        closedConvexHull ℝ (graphMap (liftTotal (spectralMap n)))].TFAE := by
  tfae_have 1 → 2 := fun hsub ↦ by
    by_contra hlt; push Not at hlt
    let i : Fin n := ⟨n - 2, by omega⟩; let j : Fin n := ⟨n - 1, by omega⟩
    let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i 1 - PiLp.single 2 j 1
    have hv_dual : v ∈ dualCone (majorizationCone n) :=
      hsub (single_sub_single_mem_majorizationCone (Fin.mk_lt_mk.mpr (by omega)))
    rw [dualCone_majorizationCone_eq] at hv_dual
    have hle := hv_dual (a := ⟨0, by omega⟩) (b := i) (Fin.mk_le_mk.mpr (by omega))
    have h0i : (⟨0, by omega⟩ : Fin n) ≠ i := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    have hij : i ≠ j := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    simp only [v, PiLp.sub_apply, PiLp.single_apply, h0i, h0j, hij, ↓reduceIte, sub_zero,
      sub_self] at hle; norm_num at hle
  tfae_have 2 → 3 := fun hn ↦ by
    refine kEpigraph_eq_closedConvexHull_of_subset (isCone_majorizationCone n)
      (isClosed_majorizationCone n) (convex_majorizationCone n)
      (isKConvex_majorizationCone_spectralMap n) (isKClosed_majorizationCone_spectralMap n) ?_
    interval_cases n
    · rintro ⟨A, v⟩ ⟨hA, _⟩; obtain rfl : A = 0 := Set.mem_singleton_iff.mp hA
      exact subset_closedConvexHull (𝕜 := ℝ)
        (mem_graphMap_liftTotal_iff.mpr (Subsingleton.elim _ _))
    · have hcone1 : majorizationCone 1 = {0} := by
        ext v; simp only [mem_majorizationCone_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, hsum⟩ ↦ by ext i; fin_cases i; simpa using hsum, fun hv ↦ by simp [hv]⟩
      have h0 : spectralMap 1 0 = 0 := by
        simpa [show diagonalSym (0 : Fin 1 → ℝ) = 0 by ext i j; simp] using
          spectralMap_diagonal_eq_of_antitone (n := 1) (d := 0) (fun _ _ _ ↦ le_rfl)
      rintro ⟨A, v⟩ ⟨hA, hv⟩; obtain rfl : A = 0 := Set.mem_singleton_iff.mp hA
      obtain rfl : v = 0 := Set.mem_singleton_iff.mp (hcone1 ▸ hv)
      exact subset_closedConvexHull (𝕜 := ℝ) (mem_graphMap_liftTotal_iff.mpr h0)
    · exact prod_majorizationCone_two_subset_convexHull_graphMap.trans
        (convexHull_subset_closedConvexHull (𝕜 := ℝ))
  tfae_have 3 → 1 := fun hEq ↦ by
    refine subset_dualCone_self_of_rangeMap_subset_dualCone (isCone_majorizationCone n)
      (isProperMap_liftTotal (spectralMap n)) hEq ?_
    rw [rangeMap_liftTotal_spectralMap, dualCone_majorizationCone_eq]
  tfae_finish

/-- Equivalence between (i) and (ii) in Proposition 53(c). -/
theorem majorizationCone_subset_dualCone_iff (n : ℕ) :
    majorizationCone n ⊆ dualCone (majorizationCone n) ↔ n ≤ 2 :=
  (spectralMap_kEpigraph_eq_closedConvexHull_tfae n).out 1 2

/-- Equivalence between (iii) and (ii) in Proposition 53(c). -/
theorem kEpigraph_majorizationCone_spectralMap_eq_closedConvexHull_iff (n : ℕ) :
    kEpigraph (majorizationCone n) (liftTotal (spectralMap n)) =
        closedConvexHull ℝ (graphMap (liftTotal (spectralMap n))) ↔ n ≤ 2 :=
  (spectralMap_kEpigraph_eq_closedConvexHull_tfae n).out 3 2

/-- Equivalence between (iii) and (i) in Proposition 53(c). -/
theorem kEpigraph_majorizationCone_spectralMap_eq_closedConvexHull_iff_subset_dualCone (n : ℕ) :
    kEpigraph (majorizationCone n) (liftTotal (spectralMap n)) =
        closedConvexHull ℝ (graphMap (liftTotal (spectralMap n))) ↔
      majorizationCone n ⊆ dualCone (majorizationCone n) :=
  (spectralMap_kEpigraph_eq_closedConvexHull_tfae n).out 3 1

end Papers.arxiv_2107_00117

end
