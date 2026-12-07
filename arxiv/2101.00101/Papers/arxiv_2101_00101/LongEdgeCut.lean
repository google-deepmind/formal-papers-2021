module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_00101.Defs

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Long-Edge Simplex Cut Operators and Enclosure in Levin's Dual Matrix Algorithm

This module formalizes the initial simplex ball bound, long-edge cut operators, and feasibility
enclosure from Section 3 (`Digits.`) of Leonid A. Levin's Dual Matrix Algorithm (DMA):

1. Every vertex $v^o_k = (B^o A)^{-1} \overline{e}_k$ of the initial simplex $\triangleleft^o$
   lies inside the Euclidean ball of radius $4^L$ around the origin when
   $A \in \mathbb{Z}^{m \times n}$ has entries bounded by $2^l$, $1 \le n < 2^l$, $n \le m$,
   and $L = n l$.
2. For an edge $(v_i, v_j)$ with direction $w = v_j - v_i$, initial support maximum
   $M = \max_k w \cdot v^o_k$, initial width $m = \max_{k_1, k_2} w \cdot (v^o_{k_1} - v^o_{k_2})$,
   and excess $t' = (w \cdot v_j - M) / m$, the cut normal $h_{i,j} = t (M u - w)$ with
   $t = \max\{0, t' - 1\} / (|w|^2 d_i)$ satisfies $h_{i,j} = b_{i,j} A$ for an entrywise
   nonnegative row multiplier $b_{i,j} = t (M \mathbf{1} - w V^o) B^o \ge \mathbf{0}$.
3. Replacing rows $c_i, c_j$ of $C = B A$ with $c_i + h_{i,j}$ and $c_j + h_{j,i}$ preserves
   entrywise nonnegativity of $B$ and keeps all feasible solutions of $A x \ge \mathbf{0}$,
   $u \cdot x \le 1$ (as well as $\triangleleft^B \cap \triangleleft^o$) in $\triangleleft^{B'}$.
   Slab thickness and determinant gain bounds are proved in
   `Papers.«arxiv-2101.00101».LongEdgeCutGain`.

## Main declarations

- `Papers.«arxiv-2101.00101».initial_simplexVertex_norm_le`: $4^L$ Euclidean norm bound on initial
  vertices $v^o_k$.
- `Papers.«arxiv-2101.00101».edgeDiffVec`, `Papers.«arxiv-2101.00101».initSupportMax`,
  `Papers.«arxiv-2101.00101».initWidth`, `Papers.«arxiv-2101.00101».cutExcess`,
  `Papers.«arxiv-2101.00101».cutScale`, `Papers.«arxiv-2101.00101».cutNormal`,
  `Papers.«arxiv-2101.00101».cutRowMultiplier`, `Papers.«arxiv-2101.00101».cutDualMatrix`:
  long-edge cut operators and updated selector matrix $B'$.
- `Papers.«arxiv-2101.00101».cutRowMultiplier_nonneg`,
  `Papers.«arxiv-2101.00101».cutRowMultiplier_vecMul_eq`,
  `Papers.«arxiv-2101.00101».cutNormal_dotProduct_nonneg_on_initialSimplex`,
  `Papers.«arxiv-2101.00101».mem_cutSimplex_of_nonneg`,
  `Papers.«arxiv-2101.00101».inter_initialSimplex_subset_cutSimplex`:
  nonnegativity, $b_{i,j} A = h_{i,j}$, and feasibility enclosure.

## Source correspondence

- `main.tex`, Section 3 (`Some Improvements`, paragraph `Digits.`,
  lines 169–181).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Initial Simplex Vertex Norm Bound -/

private theorem abs_det_initialSelector_mul_intToRealMatrix_ge_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A))) :
    (1 : ℝ) ≤ |(dualMatrix (initialSelector n m) (intToRealMatrix A)).det| := by
  let CInt : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c ↦ A (Fin.castLE hnm r) c
  have hmap : dualMatrix (initialSelector n m) (intToRealMatrix A) = CInt.map Int.cast := by
    ext r c
    simp [CInt, dualMatrix_apply, initialSelector_mul_apply hnm, intToRealMatrix_apply]
  have hdet_cast :
      (dualMatrix (initialSelector n m) (intToRealMatrix A)).det = (CInt.det : ℝ) := by
    rw [hmap]
    exact ((Int.castRingHom ℝ).map_det CInt).symm
  have hdet_ne : (dualMatrix (initialSelector n m) (intToRealMatrix A)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hC0).ne_zero
  rw [hdet_cast] at hdet_ne ⊢
  have hint_ne : CInt.det ≠ 0 := Int.cast_ne_zero.mp hdet_ne
  have hint_one : (1 : ℤ) ≤ |CInt.det| := Int.one_le_abs hint_ne
  exact_mod_cast hint_one

private theorem abs_initial_simplexVertex_coord_le {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| ≤ (2 : ℝ) ^ l)
    (hn : 1 ≤ n) (hnl : n ≤ 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A))) (k j : Fin n) :
    |simplexVertex (initialSelector n m) (intToRealMatrix A) k j| ≤ (4 : ℝ) ^ ((n - 1) * l) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
  rw [Nat.succ_sub_one]
  set C0 := dualMatrix (initialSelector n'.succ m) (intToRealMatrix A)
  have hdet_ge : (1 : ℝ) ≤ |C0.det| :=
    abs_det_initialSelector_mul_intToRealMatrix_ge_one A hnm hC0
  have hd0 : dualWeights (initialSelector n'.succ m) (intToRealMatrix A) k = 1 := by
    rw [dualWeights_initialSelector (intToRealMatrix A) hC0]
  have hv_entry :
      simplexVertex (initialSelector n'.succ m) (intToRealMatrix A) k j = C0⁻¹ j k := by
    rw [simplexVertex_apply, hd0, inv_one, one_mul, invDualMatrix_def]
  rw [hv_entry, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul,
    Ring.inverse_eq_inv, abs_inv]
  have hinv_le : |C0.det|⁻¹ * |C0.adjugate j k| ≤ 1 * |C0.adjugate j k| := by
    gcongr
    exact inv_le_one_of_one_le₀ hdet_ge
  rw [one_mul] at hinv_le
  refine hinv_le.trans ?_
  rw [Matrix.adjugate_apply]
  refine (Matrix.abs_det_le_prod_sum_abs (C0.updateRow k (Pi.single j (1 : ℝ)))).trans ?_
  have hrow : ∀ r : Fin n'.succ,
      (∑ c : Fin n'.succ, |(C0.updateRow k (Pi.single j (1 : ℝ))) r c|) ≤
        if r = k then (1 : ℝ) else (4 : ℝ) ^ l := by
    intro r
    by_cases hrk : r = k
    · subst hrk
      simp only [ite_true, Matrix.updateRow_self]
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        simp [hcj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · simp only [hrk, ite_false, Matrix.updateRow_ne hrk]
      have hentry : ∀ c ∈ (Finset.univ : Finset (Fin n'.succ)), |C0 r c| ≤ (2 : ℝ) ^ l := by
        intro c _
        simp only [C0, dualMatrix_apply, initialSelector_mul_apply hnm, intToRealMatrix_apply]
        exact hA _ _
      refine (Finset.sum_le_sum hentry).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hns_le : (n'.succ : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hnl
      calc
        (n'.succ : ℝ) * (2 : ℝ) ^ l ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ l := by gcongr
        _ = ((2 : ℝ) * 2) ^ l := by rw [← mul_pow]
        _ = (4 : ℝ) ^ l := by norm_num
  refine (Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg _)
    (fun r _ ↦ hrow r)).trans ?_
  rw [Finset.prod_ite, Finset.filter_eq' Finset.univ k, Finset.filter_ne' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, Nat.succ_sub_one, one_mul,
    ← pow_mul]
  rw [mul_comm]

/-- Every vertex $v^o_k = (B^o A)^{-1} \overline{e}_k$ of the initial simplex $\triangleleft^o$
lies in the Euclidean ball of radius $4^L$ around the origin when $A \in \mathbb{Z}^{m \times n}$
has entries bounded by $2^l$, $1 \le n < 2^l$, $n \le m$, and $L = n l$. -/
theorem initial_simplexVertex_norm_le {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A))) (k : Fin n) :
    ‖WithLp.toLp 2 (simplexVertex (initialSelector n m) (intToRealMatrix A) k)‖ ≤
      (4 : ℝ) ^ (n * l) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ j ∈ (Finset.univ : Finset (Fin n'.succ)),
      ‖simplexVertex (initialSelector n'.succ m) (intToRealMatrix A) k j‖ ^ 2 ≤
        ((4 : ℝ) ^ (n' * l)) ^ 2 := by
    intro j _
    rw [Real.norm_eq_abs]
    have hc := abs_initial_simplexVertex_coord_le A (fun r c ↦ le_of_lt (hA r c))
      hn (le_of_lt hnl) hnm hC0 k j
    rw [Nat.succ_sub_one] at hc
    nlinarith [abs_nonneg (simplexVertex (initialSelector n'.succ m) (intToRealMatrix A) k j)]
  have hsum : (∑ j : Fin n'.succ,
      ‖simplexVertex (initialSelector n'.succ m) (intToRealMatrix A) k j‖ ^ 2) ≤
      ((4 : ℝ) ^ (n'.succ * l)) ^ 2 := by
    refine (Finset.sum_le_sum hcoord).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_le : (n'.succ : ℝ) ≤ (4 : ℝ) ^ l := by
      have h1 : (n'.succ : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast le_of_lt hnl
      have h2 : (2 : ℝ) ^ l ≤ (4 : ℝ) ^ l := by
        gcongr
        norm_num
      exact h1.trans h2
    have hexp : l + n' * l * 2 ≤ 2 * (n'.succ * l) := by
      rw [Nat.succ_eq_add_one]
      nlinarith
    calc
      (n'.succ : ℝ) * ((4 : ℝ) ^ (n' * l)) ^ 2
        ≤ (4 : ℝ) ^ l * ((4 : ℝ) ^ (n' * l)) ^ 2 := by gcongr
      _ = (4 : ℝ) ^ (l + n' * l * 2) := by rw [← pow_mul, ← pow_add]
      _ ≤ (4 : ℝ) ^ (2 * (n'.succ * l)) := by
        gcongr
        norm_num
      _ = ((4 : ℝ) ^ (n'.succ * l)) ^ 2 := by rw [pow_mul']
  exact (Real.sqrt_le_sqrt hsum).trans (le_of_eq (Real.sqrt_sq (by positivity)))

/-! ### Long-Edge Cut Operators and Basic Identities -/

/-- Edge direction vector $w = v_j - v_i$ between vertices $v_i$ and $v_j$ of $\triangleleft^B$. -/
noncomputable def edgeDiffVec {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Fin n → ℝ :=
  simplexVertex B A j - simplexVertex B A i

theorem edgeDiffVec_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    edgeDiffVec B A i j = simplexVertex B A j - simplexVertex B A i := by rfl

@[simp]
theorem edgeDiffVec_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j r : Fin n) :
    edgeDiffVec B A i j r = simplexVertex B A j r - simplexVertex B A i r := by rfl

theorem edgeDiffVec_swap {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    edgeDiffVec B A j i = -edgeDiffVec B A i j := by
  ext r
  simp [edgeDiffVec_apply]

theorem edgeDiffVec_self {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    edgeDiffVec B A i i = 0 := by
  ext r
  simp [edgeDiffVec_apply]

theorem edgeDiffVec_dotProduct_self_eq_sum_sq {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j = ∑ r : Fin n, edgeDiffVec B A i j r ^ 2 := by
  simp [dotProduct, sq]

theorem edgeDiffVec_dotProduct_self_eq_norm_sq {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j =
      ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun r _ ↦ sq_nonneg _),
    edgeDiffVec_dotProduct_self_eq_sum_sq]
  simp [Real.norm_eq_abs, sq_abs]

theorem edgeDiffVec_dotProduct_self_nonneg {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j := by
  rw [edgeDiffVec_dotProduct_self_eq_sum_sq]
  exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- Sum of squared entries of `edgeDiffVec B A j i` equals `w ⬝ᵥ w` for `w = edgeDiffVec B A i j`.
-/
theorem sum_sq_edgeDiffVec_swap {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    (∑ r : Fin n, edgeDiffVec B A j i r ^ 2) =
      edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j := by
  rw [edgeDiffVec_swap, edgeDiffVec_dotProduct_self_eq_sum_sq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.neg_apply, neg_sq]

/-- Initial support maximum $M = \max_k (w \cdot v^o_k)$ of $w = v_j - v_i$ over the nonzero
vertices $v^o_k$ of $\triangleleft^o$. -/
noncomputable def initSupportMax {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) fun k : Fin n ↦
    edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k

theorem initSupportMax_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    initSupportMax B A i j =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) fun k : Fin n ↦
        edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k := by rfl

theorem dotProduct_initial_simplexVertex_le_initSupportMax {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (i j k : Fin n) :
    edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k ≤ initSupportMax B A i j :=
  Finset.le_sup'
    (f := fun k' : Fin n ↦ edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k')
    (Finset.mem_univ k)

theorem exists_dotProduct_initial_simplexVertex_eq_initSupportMax {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    ∃ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k = initSupportMax B A i j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
    (fun k' : Fin n ↦ edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k')
  exact ⟨k, hk.symm⟩

/-- Initial width $m = \max_{k_1, k_2} w \cdot (v^o_{k_1} - v^o_{k_2})$ of $\triangleleft^o$
along the edge direction $w = v_j - v_i$. -/
noncomputable def initWidth {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(i, i)⟩) fun p : Fin n × Fin n ↦
    edgeDiffVec B A i j ⬝ᵥ
      (simplexVertex (initialSelector n m) A p.1 - simplexVertex (initialSelector n m) A p.2)

theorem initWidth_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    initWidth B A i j =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(i, i)⟩) fun p : Fin n × Fin n ↦
        edgeDiffVec B A i j ⬝ᵥ
          (simplexVertex (initialSelector n m) A p.1 -
            simplexVertex (initialSelector n m) A p.2) := by rfl

theorem initWidth_nonneg {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ initWidth B A i j := by
  rw [initWidth_def]
  refine Finset.le_sup'_of_le
    (f := fun p : Fin n × Fin n ↦
      edgeDiffVec B A i j ⬝ᵥ
        (simplexVertex (initialSelector n m) A p.1 - simplexVertex (initialSelector n m) A p.2))
    (Finset.mem_univ (i, i)) ?_
  simp

theorem initWidth_swap {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    initWidth B A j i = initWidth B A i j := by
  apply le_antisymm
  · rw [initWidth_def, initWidth_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hle := Finset.le_sup'
      (f := fun q : Fin n × Fin n ↦
        edgeDiffVec B A i j ⬝ᵥ
          (simplexVertex (initialSelector n m) A q.1 -
            simplexVertex (initialSelector n m) A q.2))
      (Finset.mem_univ (p.2, p.1))
    have heq :
        edgeDiffVec B A j i ⬝ᵥ
          (simplexVertex (initialSelector n m) A p.1 -
            simplexVertex (initialSelector n m) A p.2) =
        edgeDiffVec B A i j ⬝ᵥ
          (simplexVertex (initialSelector n m) A p.2 -
            simplexVertex (initialSelector n m) A p.1) := by
      rw [edgeDiffVec_swap, neg_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    linarith
  · rw [initWidth_def, initWidth_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hle := Finset.le_sup'
      (f := fun q : Fin n × Fin n ↦
        edgeDiffVec B A j i ⬝ᵥ
          (simplexVertex (initialSelector n m) A q.1 -
            simplexVertex (initialSelector n m) A q.2))
      (Finset.mem_univ (p.2, p.1))
    have heq :
        edgeDiffVec B A i j ⬝ᵥ
          (simplexVertex (initialSelector n m) A p.1 -
            simplexVertex (initialSelector n m) A p.2) =
        edgeDiffVec B A j i ⬝ᵥ
          (simplexVertex (initialSelector n m) A p.2 -
            simplexVertex (initialSelector n m) A p.1) := by
      rw [edgeDiffVec_swap, neg_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    linarith

theorem initSupportMax_add_swap_eq_initWidth {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    initSupportMax B A i j + initSupportMax B A j i = initWidth B A i j := by
  apply le_antisymm
  · obtain ⟨k1, hk1⟩ := exists_dotProduct_initial_simplexVertex_eq_initSupportMax B A i j
    obtain ⟨k2, hk2⟩ := exists_dotProduct_initial_simplexVertex_eq_initSupportMax B A j i
    rw [initWidth_def]
    have hle := Finset.le_sup'
      (f := fun p : Fin n × Fin n ↦
        edgeDiffVec B A i j ⬝ᵥ
          (simplexVertex (initialSelector n m) A p.1 -
            simplexVertex (initialSelector n m) A p.2))
      (Finset.mem_univ (k1, k2))
    rw [dotProduct_sub, hk1] at hle
    have hk2' : edgeDiffVec B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k2 =
        -initSupportMax B A j i := by
      rw [edgeDiffVec_swap, neg_dotProduct] at hk2
      linarith
    linarith
  · rw [initWidth_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [dotProduct_sub]
    have h1 := dotProduct_initial_simplexVertex_le_initSupportMax B A i j p.1
    have h2 := dotProduct_initial_simplexVertex_le_initSupportMax B A j i p.2
    rw [edgeDiffVec_swap, neg_dotProduct] at h2
    linarith

theorem initWidth_le_two_mul_four_pow {m n l : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A))) (i j : Fin n) :
    initWidth B (intToRealMatrix A) i j ≤
      2 * (4 : ℝ) ^ (n * l) * ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖ := by
  rw [initWidth_def]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  set w := edgeDiffVec B (intToRealMatrix A) i j
  set d := simplexVertex (initialSelector n m) (intToRealMatrix A) p.1 -
    simplexVertex (initialSelector n m) (intToRealMatrix A) p.2
  have hinner : w ⬝ᵥ d = inner ℝ (WithLp.toLp 2 d) (WithLp.toLp 2 w) := by
    simp [PiLp.inner_apply, dotProduct]
  rw [hinner]
  refine (real_inner_le_norm (WithLp.toLp 2 d) (WithLp.toLp 2 w)).trans ?_
  have hd_norm : ‖WithLp.toLp 2 d‖ ≤ 2 * (4 : ℝ) ^ (n * l) := by
    have hsub : WithLp.toLp 2 d =
        WithLp.toLp 2 (simplexVertex (initialSelector n m) (intToRealMatrix A) p.1) -
        WithLp.toLp 2 (simplexVertex (initialSelector n m) (intToRealMatrix A) p.2) := rfl
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    have h1 := initial_simplexVertex_norm_le A hA hn hnl hnm hC0 p.1
    have h2 := initial_simplexVertex_norm_le A hA hn hnl hnm hC0 p.2
    linarith
  exact mul_le_mul_of_nonneg_right hd_norm (norm_nonneg _)

/-- Dimensionless cut excess $t' = (w \cdot v_j - M) / m$ measuring how far $v_j$ extends beyond
the initial simplex $\triangleleft^o$ in units of the initial width $m$. -/
noncomputable def cutExcess {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j - initSupportMax B A i j) / initWidth B A i j

theorem cutExcess_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    cutExcess B A i j =
      (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j - initSupportMax B A i j) /
        initWidth B A i j := by rfl

theorem cutExcess_add_swap {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n} (hm : initWidth B A i j ≠ 0) :
    cutExcess B A i j + cutExcess B A j i =
      (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) / initWidth B A i j - 1 := by
  have hswap_w : initWidth B A j i = initWidth B A i j := initWidth_swap B A i j
  rw [cutExcess_def, cutExcess_def, hswap_w]
  have hw2 : edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j =
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j - edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i := by
    rw [edgeDiffVec_def, dotProduct_sub]
  have hM : initSupportMax B A i j + initSupportMax B A j i = initWidth B A i j :=
    initSupportMax_add_swap_eq_initWidth B A i j
  have hswap : edgeDiffVec B A j i ⬝ᵥ simplexVertex B A i =
      -(edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i) := by
    rw [edgeDiffVec_swap, neg_dotProduct]
  rw [hswap]
  field_simp
  linarith

/-- Cut scale factor $t = \max\{0, t' - 1\} / (|w|^2 d_i)$. -/
noncomputable def cutScale {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  max 0 (cutExcess B A i j - 1) /
    ((∑ r : Fin n, edgeDiffVec B A i j r ^ 2) * dualWeights B A i)

theorem cutScale_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    cutScale B A i j =
      max 0 (cutExcess B A i j - 1) /
        ((∑ r : Fin n, edgeDiffVec B A i j r ^ 2) * dualWeights B A i) := by rfl

theorem cutScale_nonneg {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin n} (hdi : 0 ≤ dualWeights B A i) (j : Fin n) :
    0 ≤ cutScale B A i j := by
  rw [cutScale_def]
  refine div_nonneg (le_max_left 0 _) (mul_nonneg ?_ hdi)
  exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- Cut normal vector $h_{i,j} = t (M u - w)$ added to row $c_i$ of $C = B A$. -/
noncomputable def cutNormal {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Fin n → ℝ :=
  cutScale B A i j • (initSupportMax B A i j • leadingRowSum A - edgeDiffVec B A i j)

theorem cutNormal_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    cutNormal B A i j =
      cutScale B A i j •
        (initSupportMax B A i j • leadingRowSum A - edgeDiffVec B A i j) := by rfl

@[simp]
theorem cutNormal_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j r : Fin n) :
    cutNormal B A i j r =
      cutScale B A i j * (initSupportMax B A i j * leadingRowSum A r - edgeDiffVec B A i j r) := by
  rfl

/-- Nonnegative constraint row multiplier $b_{i,j} = t (M \mathbf{1} - w V^o) B^o$ realizing
$b_{i,j} A = h_{i,j}$. -/
noncomputable def cutRowMultiplier {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Fin m → ℝ :=
  cutScale B A i j •
    (((fun _ : Fin n ↦ initSupportMax B A i j) -
      edgeDiffVec B A i j ᵥ* invDualMatrix (initialSelector n m) A) ᵥ*
      initialSelector n m)

theorem cutRowMultiplier_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    cutRowMultiplier B A i j =
      cutScale B A i j •
        (((fun _ : Fin n ↦ initSupportMax B A i j) -
          edgeDiffVec B A i j ᵥ* invDualMatrix (initialSelector n m) A) ᵥ*
          initialSelector n m) := by rfl

/-- Updated selector matrix $B' = B + \overline{e}_i b_{i,j} + \overline{e}_j b_{j,i}$
replacing faces $c_i, c_j$ of $\triangleleft^B$ with $c_i + h_{i,j}$ and $c_j + h_{j,i}$. -/
noncomputable def cutDualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  B + Matrix.of fun r c ↦
    (if r = i then cutRowMultiplier B A i j c else 0) +
    (if r = j then cutRowMultiplier B A j i c else 0)

theorem cutDualMatrix_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    cutDualMatrix B A i j =
      B + Matrix.of fun r c ↦
        (if r = i then cutRowMultiplier B A i j c else 0) +
        (if r = j then cutRowMultiplier B A j i c else 0) := by rfl

@[simp]
theorem cutDualMatrix_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j r : Fin n) (c : Fin m) :
    cutDualMatrix B A i j r c =
      B r c + (if r = i then cutRowMultiplier B A i j c else 0) +
        (if r = j then cutRowMultiplier B A j i c else 0) := by
  simp [cutDualMatrix_def, add_assoc]

/-! ### Algebraic and Enclosure Properties -/

private theorem vecMul_invDualMatrix_initialSelector_eq_dotProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (w : Fin n → ℝ) (k : Fin n) :
    (w ᵥ* invDualMatrix (initialSelector n m) A) k =
      w ⬝ᵥ simplexVertex (initialSelector n m) A k := by
  have hd0 : dualWeights (initialSelector n m) A k = 1 := by
    rw [dualWeights_initialSelector A hC0]
  simp [Matrix.vecMul, dotProduct, simplexVertex_apply, hd0]

/-- Every entry of the cut row multiplier $b_{i,j}$ is nonnegative when $C^o = B^o A$ is
invertible and $d_i \ge 0$. -/
theorem cutRowMultiplier_nonneg {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i : Fin n} (hdi : 0 ≤ dualWeights B A i) (j : Fin n) (c : Fin m) :
    0 ≤ cutRowMultiplier B A i j c := by
  rw [cutRowMultiplier_def, Pi.smul_apply, smul_eq_mul]
  refine mul_nonneg (cutScale_nonneg B A hdi j) ?_
  simp_rw [Matrix.vecMul, dotProduct, Pi.sub_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (initialSelector_nonneg n m k c)
  rw [vecMul_invDualMatrix_initialSelector_eq_dotProduct A hC0]
  exact sub_nonneg.mpr (dotProduct_initial_simplexVertex_le_initSupportMax B A i j k)

/-- The row multiplier satisfies $b_{i,j} A = h_{i,j}$ whenever $C^o = B^o A$ is invertible. -/
theorem cutRowMultiplier_vecMul_eq {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (i j : Fin n) :
    cutRowMultiplier B A i j ᵥ* A = cutNormal B A i j := by
  rw [cutRowMultiplier_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← dualMatrix_def,
    Matrix.sub_vecMul, Matrix.vecMul_vecMul, invDualMatrix_def]
  have hdet : IsUnit (dualMatrix (initialSelector n m) A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hC0
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one, cutNormal_def]
  congr 1
  ext r
  simp [leadingRowSum_def, Matrix.vecMul, dotProduct, Finset.mul_sum]

/-- Multiplying `cutDualMatrix B A i j` on the right by $A$ adds $h_{i,j}$ to row $i$ and
$h_{j,i}$ to row $j$ of $C = B A$. -/
theorem dualMatrix_cutDualMatrix_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (i j r c : Fin n) :
    dualMatrix (cutDualMatrix B A i j) A r c =
      dualMatrix B A r c +
        (if r = i then cutNormal B A i j c else 0) +
        (if r = j then cutNormal B A j i c else 0) := by
  rw [dualMatrix_def, cutDualMatrix_def, Matrix.add_mul, Matrix.add_apply, dualMatrix_def]
  have hrow : ((Matrix.of fun r' c' ↦
        (if r' = i then cutRowMultiplier B A i j c' else 0) +
          (if r' = j then cutRowMultiplier B A j i c' else 0)) * A) r c =
      (if r = i then cutNormal B A i j c else 0) +
        (if r = j then cutNormal B A j i c else 0) := by
    simp only [Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases hri : r = i
      · subst hri
        simp only [ite_true]
        exact congrFun (cutRowMultiplier_vecMul_eq B A hC0 r j) c
      · simp [hri]
    · by_cases hrj : r = j
      · subst hrj
        simp only [ite_true]
        exact congrFun (cutRowMultiplier_vecMul_eq B A hC0 r i) c
      · simp [hrj]
  rw [hrow, add_assoc]

/-- Every point $x \in \triangleleft^o$ satisfies $h_{i,j} \cdot x \ge 0$. -/
theorem cutNormal_dotProduct_nonneg_on_initialSimplex {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i : Fin n} (hdi : 0 ≤ dualWeights B A i) (j : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ dmaSimplex (initialSelector n m) A) :
    0 ≤ cutNormal B A i j ⬝ᵥ x := by
  rw [mem_dmaSimplex_iff] at hx
  rw [← cutRowMultiplier_vecMul_eq B A hC0 i j, cutRowMultiplier_def, Matrix.smul_vecMul,
    smul_dotProduct, smul_eq_mul]
  refine mul_nonneg (cutScale_nonneg B A hdi j) ?_
  rw [Matrix.vecMul_vecMul, ← dualMatrix_def, ← Matrix.dotProduct_mulVec]
  simp only [dotProduct, Pi.sub_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hx.1 k)
  rw [vecMul_invDualMatrix_initialSelector_eq_dotProduct A hC0]
  exact sub_nonneg.mpr (dotProduct_initial_simplexVertex_le_initSupportMax B A i j k)

/-- Every vertex $v^o_k$ of $\triangleleft^o$ satisfies $h_{i,j} \cdot v^o_k \ge 0$. -/
theorem cutNormal_dotProduct_initial_simplexVertex_nonneg {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i : Fin n} (hdi : 0 ≤ dualWeights B A i) (j k : Fin n) :
    0 ≤ cutNormal B A i j ⬝ᵥ simplexVertex (initialSelector n m) A k := by
  refine cutNormal_dotProduct_nonneg_on_initialSimplex B A hC0 hdi j ?_
  rw [mem_dmaSimplex_iff]
  have hd0 : dualWeights (initialSelector n m) A k = 1 := by
    rw [dualWeights_initialSelector A hC0]
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [dualMatrix_mulVec_simplexVertex hC0 k r, hd0]
    split_ifs
    · norm_num
    · norm_num
  · refine le_of_eq (leadingRowSum_dotProduct_simplexVertex ?_)
    rw [hd0]
    exact one_ne_zero

/-- If $B$ is entrywise nonnegative and $d_i, d_j \ge 0$, then
$B' = \mathrm{cutDualMatrix}\ B\ A\ i\ j$ remains entrywise nonnegative. -/
theorem cutDualMatrix_nonneg {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ r c, 0 ≤ B r c) {A : Matrix (Fin m) (Fin n) ℝ}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i j : Fin n} (hdi : 0 ≤ dualWeights B A i) (hdj : 0 ≤ dualWeights B A j)
    (r : Fin n) (c : Fin m) :
    0 ≤ cutDualMatrix B A i j r c := by
  rw [cutDualMatrix_apply]
  refine add_nonneg (add_nonneg (hB r c) ?_) ?_
  · split_ifs
    · exact cutRowMultiplier_nonneg B A hC0 hdi j c
    · exact le_rfl
  · split_ifs
    · exact cutRowMultiplier_nonneg B A hC0 hdj i c
    · exact le_rfl

/-- Every feasible point $x$ satisfying $A x \ge \mathbf{0}$ and $u \cdot x \le 1$ remains in
$\triangleleft^{B'}$ after a long-edge cut. -/
theorem mem_cutSimplex_of_nonneg {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ r c, 0 ≤ B r c) {A : Matrix (Fin m) (Fin n) ℝ}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i j : Fin n} (hdi : 0 ≤ dualWeights B A i) (hdj : 0 ≤ dualWeights B A j)
    {x : Fin n → ℝ} (hAx : ∀ c : Fin m, 0 ≤ (A *ᵥ x) c) (hux : leadingRowSum A ⬝ᵥ x ≤ 1) :
    x ∈ dmaSimplex (cutDualMatrix B A i j) A := by
  rw [mem_dmaSimplex_iff]
  refine ⟨fun r ↦ ?_, hux⟩
  rw [dualMatrix_def, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (cutDualMatrix_nonneg hB hC0 hdi hdj r c) (hAx c)

private theorem dualMatrix_cutDualMatrix_mulVec {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (i j r : Fin n) (x : Fin n → ℝ) :
    (dualMatrix (cutDualMatrix B A i j) A *ᵥ x) r =
      (dualMatrix B A *ᵥ x) r +
        (if r = i then cutNormal B A i j ⬝ᵥ x else 0) +
        (if r = j then cutNormal B A j i ⬝ᵥ x else 0) := by
  simp only [Matrix.mulVec, dotProduct, dualMatrix_cutDualMatrix_apply B A hC0 i j r,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    split_ifs
    · simp
    · simp
  · split_ifs
    · simp
    · simp

/-- The slice $\triangleleft^B \cap \triangleleft^o$ is contained in $\triangleleft^{B'}$. -/
theorem inter_initialSimplex_subset_cutSimplex {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i j : Fin n} (hdi : 0 ≤ dualWeights B A i) (hdj : 0 ≤ dualWeights B A j) :
    dmaSimplex B A ∩ dmaSimplex (initialSelector n m) A ⊆
      dmaSimplex (cutDualMatrix B A i j) A := by
  intro x ⟨hxB, hx0⟩
  rw [mem_dmaSimplex_iff] at hxB ⊢
  refine ⟨fun r ↦ ?_, hxB.2⟩
  rw [dualMatrix_cutDualMatrix_mulVec B A hC0 i j r x]
  refine add_nonneg (add_nonneg (hxB.1 r) ?_) ?_
  · split_ifs
    · exact cutNormal_dotProduct_nonneg_on_initialSimplex B A hC0 hdi j hx0
    · exact le_rfl
  · split_ifs
    · exact cutNormal_dotProduct_nonneg_on_initialSimplex B A hC0 hdj i hx0
    · exact le_rfl

/-- Along a longest edge $(v_i, v_j)$ of $\triangleleft^B$, every vertex $v_k$ satisfies
$w \cdot v_k \le w \cdot v_j$ for $w = v_j - v_i$. -/
theorem edgeDiffVec_dotProduct_le_of_longest_edge {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hlong : ∀ r s : Fin n,
      ‖WithLp.toLp 2 (edgeDiffVec B A r s)‖ ≤ ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖)
    (k : Fin n) :
    edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j := by
  have hnorm_sq :
      ‖WithLp.toLp 2 (edgeDiffVec B A i k)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2 := by
    have h1 := hlong i k
    nlinarith [norm_nonneg (WithLp.toLp 2 (edgeDiffVec B A i k))]
  rw [← edgeDiffVec_dotProduct_self_eq_norm_sq, ← edgeDiffVec_dotProduct_self_eq_norm_sq,
    edgeDiffVec_dotProduct_self_eq_sum_sq, edgeDiffVec_dotProduct_self_eq_sum_sq] at hnorm_sq
  have hdecomp : ∀ r : Fin n,
      edgeDiffVec B A i k r ^ 2 =
        edgeDiffVec B A i j r ^ 2 +
          2 * edgeDiffVec B A i j r * (simplexVertex B A k r - simplexVertex B A j r) +
          (simplexVertex B A k r - simplexVertex B A j r) ^ 2 := by
    intro r
    simp only [edgeDiffVec_apply]
    ring
  simp_rw [hdecomp, Finset.sum_add_distrib] at hnorm_sq
  have hsq_nonneg :
      0 ≤ ∑ r : Fin n, (simplexVertex B A k r - simplexVertex B A j r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hcross :
      2 * (edgeDiffVec B A i j ⬝ᵥ (simplexVertex B A k - simplexVertex B A j)) =
        ∑ r : Fin n,
          2 * edgeDiffVec B A i j r * (simplexVertex B A k r - simplexVertex B A j r) := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [dotProduct_sub] at hcross
  linarith

/-- Along a longest edge $(v_i, v_j)$ of $\triangleleft^B$, every vertex $v_k$ satisfies
$w \cdot v_i \le w \cdot v_k$ for $w = v_j - v_i$. -/
theorem le_edgeDiffVec_dotProduct_of_longest_edge {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hlong : ∀ r s : Fin n,
      ‖WithLp.toLp 2 (edgeDiffVec B A r s)‖ ≤ ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖)
    (k : Fin n) :
    edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k := by
  have hlong_swap : ∀ r s : Fin n,
      ‖WithLp.toLp 2 (edgeDiffVec B A r s)‖ ≤ ‖WithLp.toLp 2 (edgeDiffVec B A j i)‖ := by
    intro r s
    have heq : ‖WithLp.toLp 2 (edgeDiffVec B A j i)‖ ^ 2 =
        ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2 := by
      rw [← edgeDiffVec_dotProduct_self_eq_norm_sq, ← edgeDiffVec_dotProduct_self_eq_norm_sq,
        edgeDiffVec_dotProduct_self_eq_sum_sq, sum_sq_edgeDiffVec_swap]
    have hnorm_eq : ‖WithLp.toLp 2 (edgeDiffVec B A j i)‖ =
        ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (edgeDiffVec B A j i)),
        norm_nonneg (WithLp.toLp 2 (edgeDiffVec B A i j))]
    rw [hnorm_eq]
    exact hlong r s
  have hle := edgeDiffVec_dotProduct_le_of_longest_edge hlong_swap k
  rw [edgeDiffVec_swap, neg_dotProduct, neg_dotProduct] at hle
  linarith

end Papers.arxiv_2101_00101
