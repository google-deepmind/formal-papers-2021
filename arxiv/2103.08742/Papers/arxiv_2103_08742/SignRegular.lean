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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2103_08742.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Partial TP is Co-NP-complete

Formalizes Section 3 (*Partial TP is Co-NP-complete*) of Daniel Carter and Charles Johnson,
*The Complexity of Checking Partial Total Positivity* (`arXiv:2103.08742v2`, lines 66–105):
1. **Sign regularity API (line 69)**: `IsSignSignature`, `IsWeaklySignRegular` (WSR),
   `IsStrictlySignRegular` (SSR), `IsPartialWSR`, `IsPartialSSR`, specialization to
   `allOnesSignature`, `toPartialMatrix`, transposition, and submatrices.
2. **Lemma 1 (`lem`, lines 77–80)**: `exists_isStrictlySignRegular` and
   `exists_isWeaklySignRegular` for any $m, n \in \mathbb{N}$ and signature $e$ over a linearly
   ordered field $K$, proved by inductive bordering with sequential row perturbations.
3. **Transformation from Clique to Balanced Biclique (line 71, [Joh87])**: `cliqueToBipartite Γ k`
   and `exists_isNClique_iff_hasBalancedBiclique_cliqueToBipartite`.
4. **Theorem 1 (lines 84–95) and Corollary 1 (lines 99–104)**: `flipSignatureFrom`,
   `bipartiteReductionMatrix`, `hasBalancedBiclique_iff_exists_isSpecifiedSubmatrix`, and the
   algebraic/combinatorial co-NP-hardness reductions and `MinorWitness` characterizations.

`SignRegular.lean` covers the algebraic/combinatorial co-NP-hardness reductions and `MinorWitness`
characterizations, while polynomial-time determinant/matrix verification, co-NP membership, and
co-NP-completeness live in `PolyTimeDet.lean`, `PolyTimeSSR.lean`, `MinorVerifier.lean`,
`CoNPHardness.lean`, and `CoNPCompleteness.lean`.
-/

public section

namespace Papers.arxiv_2103_08742

open Matrix Finset

/-! ### 1. Basic Sign Regularity API (Section 3, line 69) -/

section SignRegularAPI
variable {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R] {e : ℕ → ℤ}
  {A : Matrix (Fin m) (Fin n) R} {M : PartialMatrix m n R}

/-- For any sign signature $e$ and minor order $k \ge 1$, $e_k^2 = 1$ in $\mathbb{Z}$. -/
theorem IsSignSignature.mul_self (he : IsSignSignature e) {k : ℕ} (hk : 1 ≤ k) : e k * e k = 1 := by
  rcases he hk with h | h <;> simp [h]

/-- For any sign signature $e$ and minor order $k \ge 1$, $(e_k : S) \cdot (e_k : S) = 1$. -/
theorem IsSignSignature.cast_mul_self {S : Type*} [Ring S] (he : IsSignSignature e) {k : ℕ}
    (hk : 1 ≤ k) : (e k : S) * (e k : S) = 1 := by rcases he hk with h | h <;> simp [h]

/-- Every strictly sign regular matrix with signature $e$ is weakly sign regular. -/
theorem IsStrictlySignRegular.isWeaklySignRegular (hA : IsStrictlySignRegular e A) :
    IsWeaklySignRegular e A := fun _ hk r c ↦ le_of_lt (hA hk r c)

/-- Every partial SSR matrix with signature $e$ is partial WSR. -/
theorem IsPartialSSR.isPartialWSR (hM : IsPartialSSR e M) : IsPartialWSR e M :=
  fun _ hk r c hspec ↦ le_of_lt (hM hk r c hspec)

/-- Strict sign regularity with the all-ones signature is equivalent to total positivity. -/
@[simp] theorem isStrictlySignRegular_allOnes_iff :
    IsStrictlySignRegular allOnesSignature A ↔ IsTotallyPositive A := by
  simp [isStrictlySignRegular_def, isTotallyPositive_def]

/-- Weak sign regularity with the all-ones signature is equivalent to total nonnegativity. -/
@[simp] theorem isWeaklySignRegular_allOnes_iff :
    IsWeaklySignRegular allOnesSignature A ↔ IsTotallyNonnegative A := by
  simp [isWeaklySignRegular_def, isTotallyNonnegative_def]

/-- Partial SSR with the all-ones signature is equivalent to partial TP. -/
@[simp] theorem isPartialSSR_allOnes_iff : IsPartialSSR allOnesSignature M ↔ IsPartialTP M := by
  simp [isPartialSSR_def, isPartialTP_def]

/-- Partial WSR with the all-ones signature is equivalent to partial TN. -/
@[simp] theorem isPartialWSR_allOnes_iff : IsPartialWSR allOnesSignature M ↔ IsPartialTN M := by
  simp [isPartialWSR_def, isPartialTN_def]

/-- `toPartialMatrix A` is partial SSR with signature $e$ iff `A` is SSR with signature $e$. -/
@[simp] theorem isPartialSSR_toPartialMatrix_iff :
    IsPartialSSR e (toPartialMatrix A) ↔ IsStrictlySignRegular e A := by
  simp [isPartialSSR_def, isStrictlySignRegular_def]

/-- `toPartialMatrix A` is partial WSR with signature $e$ iff `A` is WSR with signature $e$. -/
@[simp] theorem isPartialWSR_toPartialMatrix_iff :
    IsPartialWSR e (toPartialMatrix A) ↔ IsWeaklySignRegular e A := by
  simp [isPartialWSR_def, isWeaklySignRegular_def]

/-- Transposition preserves strict sign regularity with signature $e$. -/
@[simp] theorem isStrictlySignRegular_transpose_iff :
    IsStrictlySignRegular e Aᵀ ↔ IsStrictlySignRegular e A :=
  ⟨fun h _ hk r c ↦ by simpa using h hk c r, fun h _ hk r c ↦ by simpa using h hk c r⟩

theorem IsStrictlySignRegular.transpose (hA : IsStrictlySignRegular e A) :
    IsStrictlySignRegular e Aᵀ := isStrictlySignRegular_transpose_iff.mpr hA

/-- Transposition preserves weak sign regularity with signature $e$. -/
@[simp] theorem isWeaklySignRegular_transpose_iff :
    IsWeaklySignRegular e Aᵀ ↔ IsWeaklySignRegular e A :=
  ⟨fun h _ hk r c ↦ by simpa using h hk c r, fun h _ hk r c ↦ by simpa using h hk c r⟩

theorem IsWeaklySignRegular.transpose (hA : IsWeaklySignRegular e A) :
    IsWeaklySignRegular e Aᵀ := isWeaklySignRegular_transpose_iff.mpr hA

/-- Strict sign regularity with signature $e$ is inherited by all order-embedded submatrices. -/
theorem IsStrictlySignRegular.submatrix {m' n' : ℕ} (hA : IsStrictlySignRegular e A)
    (r₀ : Fin m' ↪o Fin m) (c₀ : Fin n' ↪o Fin n) : IsStrictlySignRegular e (A.submatrix r₀ c₀) :=
  fun _ hk r c ↦ by rw [minor_submatrix]; exact hA hk (r.trans r₀) (c.trans c₀)

/-- Weak sign regularity with signature $e$ is inherited by all order-embedded submatrices. -/
theorem IsWeaklySignRegular.submatrix {m' n' : ℕ} (hA : IsWeaklySignRegular e A)
    (r₀ : Fin m' ↪o Fin m) (c₀ : Fin n' ↪o Fin n) : IsWeaklySignRegular e (A.submatrix r₀ c₀) :=
  fun _ hk r c ↦ by rw [minor_submatrix]; exact hA hk (r.trans r₀) (c.trans c₀)

end SignRegularAPI

/-! ### 2. Fact 1 (Lemma 1, lines 77–80): Existence of SSR and WSR Matrices by Bordering -/

section InductiveBordering
variable {m n p : ℕ} {R K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def prependRow (v : Fin n → R) (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m + 1)) (Fin n) R := Matrix.of (Fin.cons v A)

@[simp] private lemma prependRow_zero (v : Fin n → R) (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    prependRow v A 0 j = v j := rfl

@[simp] private lemma prependRow_succ (v : Fin n → R) (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : prependRow v A i.succ j = A i j := rfl

private lemma updateRow_prependRow_zero (v w : Fin n → R) (A : Matrix (Fin m) (Fin n) R) :
    (prependRow v A).updateRow 0 w = prependRow w A := by
  ext i j; refine Fin.cases (by simp) (fun _ ↦ by simp) i

private lemma det_prependRow_add [CommRing R] (u w : Fin (p + 1) → R)
    (B : Matrix (Fin p) (Fin (p + 1)) R) :
    (prependRow (u + w) B).det = (prependRow u B).det + (prependRow w B).det := by
  rw [← updateRow_prependRow_zero u (u + w) B, Matrix.det_updateRow_add,
    updateRow_prependRow_zero, updateRow_prependRow_zero]

private lemma det_prependRow_smul [CommRing R] (a : R) (u : Fin (p + 1) → R)
    (B : Matrix (Fin p) (Fin (p + 1)) R) :
    (prependRow (a • u) B).det = a * (prependRow u B).det := by
  rw [← updateRow_prependRow_zero u (a • u) B, Matrix.det_updateRow_smul,
    updateRow_prependRow_zero]

private def IsPrefixSaturated (t : ℕ) {p : ℕ} (r₀ : Fin p ↪o Fin m) : Prop :=
  t ≤ p ∧ ∀ a : Fin p, a.1 < t → (r₀ a).1 = a.1

private lemma isPrefixSaturated_zero (r₀ : Fin p ↪o Fin m) : IsPrefixSaturated 0 r₀ :=
  ⟨Nat.zero_le p, fun _ ha ↦ absurd ha (Nat.not_lt_zero _)⟩

private lemma id_le_val (r₀ : Fin p ↪o Fin m) (a : Fin p) : a.1 ≤ (r₀ a).1 := by
  rcases a with ⟨k, hk⟩; induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change k + 1 ≤ (r₀ ⟨k + 1, hk⟩).1
    have hlt : (r₀ ⟨k, by omega⟩).1 < (r₀ ⟨k + 1, hk⟩).1 :=
      r₀.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle : k ≤ (r₀ ⟨k, by omega⟩).1 := ih (by omega); omega

private lemma eq_of_isPrefixSaturated_self (r₀ : Fin p ↪o Fin m) (h : IsPrefixSaturated m r₀) :
    p = m := le_antisymm (by simpa using Fintype.card_le_of_injective r₀ r₀.injective) h.1

private def insertPrefixOrderEmb {t : ℕ} (htm : t < m) {p : ℕ} (r₀ : Fin p ↪o Fin m)
    (hsat : IsPrefixSaturated t r₀) (hmiss : ∀ ht : t < p, t < (r₀ ⟨t, ht⟩).1) :
    Fin (p + 1) ↪o Fin m :=
  let k₀ : Fin (p + 1) := ⟨t, Nat.lt_succ_of_le hsat.1⟩
  let t_fin : Fin m := ⟨t, htm⟩
  OrderEmbedding.ofStrictMono (Fin.insertNth (α := fun _ ↦ Fin m) k₀ t_fin (fun a ↦ r₀ a)) (by
    intro a; refine k₀.succAboveCases ?_ ?_ a
    · intro b; refine k₀.succAboveCases (fun hab ↦ absurd hab (lt_irrefl k₀)) ?_ b
      intro j hab; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.lt_def]
      have htj : t ≤ j.1 := by
        by_contra hlt; have hlt' : j.castSucc < k₀ := Nat.lt_of_not_ge hlt
        rw [Fin.succAbove_of_castSucc_lt k₀ j hlt'] at hab; exact not_lt_of_gt hlt' hab
      have htp : t < p := Nat.lt_of_le_of_lt htj j.2
      have h1 : t < (r₀ ⟨t, htp⟩).1 := hmiss htp
      have h2 : (r₀ ⟨t, htp⟩).1 ≤ (r₀ j).1 := r₀.monotone (Fin.mk_le_mk.mpr htj)
      change t < (r₀ j).1; omega
    · intro i b; refine k₀.succAboveCases ?_ ?_ b
      · intro hab; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, Fin.lt_def]
        have hit : i.1 < t := by
          by_contra hge; have hle : k₀ ≤ i.castSucc := Nat.le_of_not_lt hge
          rw [Fin.succAbove_of_le_castSucc k₀ i hle] at hab
          exact not_lt_of_ge (le_trans hle (le_of_lt Fin.castSucc_lt_succ)) hab
        have hri : (r₀ i).1 = i.1 := hsat.2 i hit
        change (r₀ i).1 < t; omega
      · intro j hab; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact r₀.strictMono (Fin.succAbove_lt_succAbove_iff.mp hab))

private lemma det_prependRow_insertPrefix [CommRing R] {t : ℕ} (htm : t < m) {p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n)
    (hsat : IsPrefixSaturated t r₀) (hmiss : ∀ ht : t < p, t < (r₀ ⟨t, ht⟩).1) :
    (prependRow (fun j ↦ A ⟨t, htm⟩ (c j)) (A.submatrix r₀ c)).det =
      (-1 : R) ^ t * minor A (insertPrefixOrderEmb htm r₀ hsat hmiss) c := by
  let k₀ : Fin (p + 1) := ⟨t, Nat.lt_succ_of_le hsat.1⟩
  let t_fin : Fin m := ⟨t, htm⟩
  let r₀' := insertPrefixOrderEmb htm r₀ hsat hmiss
  let σ : Equiv.Perm (Fin (p + 1)) := k₀.cycleRange⁻¹
  have hsub : prependRow (fun j ↦ A t_fin (c j)) (A.submatrix r₀ c) =
      (A.submatrix r₀' c).submatrix σ id := by
    ext i j
    have hfun : ∀ x : Fin (p + 1),
        r₀' (k₀.cycleRange.symm x) = (Fin.cons t_fin (fun a ↦ r₀ a) : Fin (p + 1) → Fin m) x :=
      fun x ↦ Fin.insertNth_apply_cycleRange_symm (α := Fin m) k₀ t_fin (fun a ↦ r₀ a) x
    refine Fin.cases (congrArg (fun idx ↦ A idx (c j)) (hfun 0).symm)
      (fun i₀ ↦ congrArg (fun idx ↦ A idx (c j)) (hfun i₀.succ).symm) i
  rw [hsub, Matrix.det_permute, minor_def]; simp [σ, k₀, r₀']

private lemma exists_pos_forall_add_mul_pos {α : Type*} [Finite α] (a b : α → K)
    (ha : ∀ i, 0 < a i) : ∃ ε : K, 0 < ε ∧ ∀ i, 0 < a i + ε * b i := by
  classical
  cases nonempty_fintype α
  have hfin : ∀ s : Finset α, ∃ ε : K, 0 < ε ∧ ∀ i ∈ s, 0 < a i + ε * b i := fun s ↦ by
    refine Finset.induction_on s ⟨1, zero_lt_one, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩ ?_
    intro i s _ ih; rcases ih with ⟨ε₀, hε₀, hs⟩
    by_cases hbi : 0 ≤ b i
    · refine ⟨ε₀, hε₀, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with hji | hjs
      · rw [hji]; exact add_pos_of_pos_of_nonneg (ha i) (mul_nonneg (le_of_lt hε₀) hbi)
      · exact hs j hjs
    · have hneg : 0 < -b i := neg_pos.mpr (not_le.mp hbi)
      have hquot : 0 < a i / (-b i) := div_pos (ha i) hneg
      let ε := min ε₀ (a i / (-b i) / 2)
      have hε : 0 < ε := lt_min hε₀ (half_pos hquot)
      refine ⟨ε, hε, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with hji | hjs
      · rw [hji]
        have hlt : ε < a i / (-b i) := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hquot)
        have hmul : ε * (-b i) < a i := (lt_div_iff₀ hneg).mp hlt; linarith
      · have hle : ε ≤ ε₀ := min_le_left _ _
        by_cases hbj : 0 ≤ b j
        · exact add_pos_of_pos_of_nonneg (ha j) (mul_nonneg (le_of_lt hε) hbj)
        · have h1 : ε₀ * b j ≤ ε * b j := mul_le_mul_of_nonpos_right hle (le_of_lt (not_le.mp hbj))
          linarith [hs j hjs]
  rcases hfin Finset.univ with ⟨ε, hε, hall⟩
  exact ⟨ε, hε, fun i ↦ hall i (Finset.mem_univ i)⟩

private lemma exists_prefixSaturated_step {e : ℕ → ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : IsStrictlySignRegular e A) {t : ℕ} (htm : t < m) (v_next : Fin n → K)
    (hv_next : ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n),
      IsPrefixSaturated (t + 1) r₀ →
      0 < (e (p + 1) : K) * (prependRow (v_next ∘ c) (A.submatrix r₀ c)).det) :
    ∃ v : Fin n → K, ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n),
      IsPrefixSaturated t r₀ →
      0 < (e (p + 1) : K) * (prependRow (v ∘ c) (A.submatrix r₀ c)).det := by
  classical
  let u : Fin n → K := fun j ↦ (-1 : K) ^ t * A ⟨t, htm⟩ j
  let Idx := Σ p : Fin (m + 1),
    {rc : (Fin p.1 ↪o Fin m) × (Fin (p.1 + 1) ↪o Fin n) //
      IsPrefixSaturated t rc.1 ∧ ∀ ht : t < p.1, t < (rc.1 ⟨t, ht⟩).1}
  let a : Idx → K := fun idx ↦
    (e (idx.1.1 + 1) : K) * (prependRow (u ∘ idx.2.1.2) (A.submatrix idx.2.1.1 idx.2.1.2)).det
  let b : Idx → K := fun idx ↦
    (e (idx.1.1 + 1) : K) * (prependRow (v_next ∘ idx.2.1.2) (A.submatrix idx.2.1.1 idx.2.1.2)).det
  have ha : ∀ idx : Idx, 0 < a idx := fun idx ↦ by
    let p := idx.1.1; let r₀ := idx.2.1.1; let c := idx.2.1.2
    have hsat : IsPrefixSaturated t r₀ := idx.2.2.1
    have hmiss : ∀ ht : t < p, t < (r₀ ⟨t, ht⟩).1 := idx.2.2.2
    change 0 < (e (p + 1) : K) * (prependRow (u ∘ c) (A.submatrix r₀ c)).det
    have hcomp : (u ∘ c) = (-1 : K) ^ t • (fun j ↦ A ⟨t, htm⟩ (c j)) := rfl
    rw [hcomp, det_prependRow_smul, det_prependRow_insertPrefix htm A r₀ c hsat hmiss,
      ← mul_assoc ((-1 : K) ^ t), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact hA (Nat.succ_pos p) (insertPrefixOrderEmb htm r₀ hsat hmiss) c
  rcases exists_pos_forall_add_mul_pos a b ha with ⟨ε, hε, hε_pos⟩
  refine ⟨u + ε • v_next, fun p r₀ c hsat ↦ ?_⟩
  have hcomp : ((u + ε • v_next) ∘ c) = (u ∘ c) + ε • (v_next ∘ c) := rfl
  rw [hcomp, det_prependRow_add, det_prependRow_smul, mul_add, mul_left_comm _ ε]
  by_cases hhit : ∃ ht : t < p, (r₀ ⟨t, ht⟩).1 = t
  · rcases hhit with ⟨ht, hr₀t⟩
    have hsat' : IsPrefixSaturated (t + 1) r₀ := ⟨by omega, fun x hx ↦ by
      rcases (by omega : x.1 < t ∨ x.1 = t) with hlt | heq
      · exact hsat.2 x hlt
      · rw [show x = ⟨t, ht⟩ from Fin.ext heq, hr₀t]⟩
    have hzero' : (prependRow (fun j ↦ A ⟨t, htm⟩ (c j)) (A.submatrix r₀ c)).det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := 0) (j := (⟨t, ht⟩ : Fin p).succ)
        (Fin.succ_ne_zero _).symm ?_
      ext j
      rw [prependRow_zero, prependRow_succ, submatrix_apply, show r₀ ⟨t, ht⟩ = ⟨t, htm⟩ from
        Fin.ext hr₀t]
    have hu_zero : (prependRow (u ∘ c) (A.submatrix r₀ c)).det = 0 := by
      have hc : (u ∘ c) = (-1 : K) ^ t • (fun j ↦ A ⟨t, htm⟩ (c j)) := rfl
      rw [hc, det_prependRow_smul, hzero', mul_zero]
    rw [hu_zero, mul_zero, zero_add]; exact mul_pos hε (hv_next r₀ c hsat')
  · have hmiss : ∀ ht : t < p, t < (r₀ ⟨t, ht⟩).1 := fun ht ↦ by
      have hle : t ≤ (r₀ ⟨t, ht⟩).1 := id_le_val r₀ ⟨t, ht⟩
      have hne : (r₀ ⟨t, ht⟩).1 ≠ t := fun h ↦ hhit ⟨ht, h⟩; omega
    have hpm : p < m + 1 := by
      simpa [Nat.lt_succ_iff] using Fintype.card_le_of_injective r₀ r₀.injective
    exact hε_pos (⟨⟨p, hpm⟩, ⟨(r₀, c), hsat, hmiss⟩⟩ : Idx)

private lemma exists_prefixSaturated_zero_of_self {e : ℕ → ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : IsStrictlySignRegular e A) (v₀ : Fin n → K)
    (hv₀ : ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n),
      IsPrefixSaturated m r₀ →
      0 < (e (p + 1) : K) * (prependRow (v₀ ∘ c) (A.submatrix r₀ c)).det) :
    ∃ v : Fin n → K, ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n),
      0 < (e (p + 1) : K) * (prependRow (v ∘ c) (A.submatrix r₀ c)).det := by
  have hdesc : ∀ s : ℕ, s ≤ m →
      ∃ v : Fin n → K, ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n),
        IsPrefixSaturated (m - s) r₀ →
        0 < (e (p + 1) : K) * (prependRow (v ∘ c) (A.submatrix r₀ c)).det := fun s hs ↦ by
    induction s with
    | zero => simpa using ⟨v₀, hv₀⟩
    | succ s ih =>
      rcases ih (by omega) with ⟨v_next, hv_next⟩
      have htm : m - (s + 1) < m := by omega
      have heq : m - (s + 1) + 1 = m - s := by omega
      rw [← heq] at hv_next; exact exists_prefixSaturated_step hA htm v_next hv_next
  rcases hdesc m le_rfl with ⟨v, hv⟩
  rw [Nat.sub_self] at hv; exact ⟨v, fun p r₀ c ↦ hv r₀ c (isPrefixSaturated_zero r₀)⟩

private def predOrderEmb {q : ℕ} (f : Fin q ↪o Fin (m + 1)) (hpos : ∀ a, 0 < (f a).1) :
    Fin q ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun a ↦ (f a).pred (Fin.ne_of_gt (hpos a))) fun a b hab ↦ by
    rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
    have := f.strictMono hab; have := hpos a; have := hpos b; omega

private lemma isStrictlySignRegular_prependRow [CommRing R] [PartialOrder R] {e : ℕ → ℤ}
    {A : Matrix (Fin m) (Fin n) R} (hA : IsStrictlySignRegular e A) (v : Fin n → R)
    (hv : ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin n),
      0 < (e (p + 1) : R) * (prependRow (v ∘ c) (A.submatrix r₀ c)).det) :
    IsStrictlySignRegular e (prependRow v A) := by
  intro k hk r c; rcases k with _ | p
  · omega
  by_cases hr0 : (r 0).1 = 0
  · have hpos : ∀ a : Fin p, 0 < (r a.succ).1 := fun a ↦ by
      have : (r 0).1 < (r a.succ).1 := r.strictMono (Fin.succ_pos a); omega
    let r₀ : Fin p ↪o Fin m := predOrderEmb ((Fin.succOrderEmb p).trans r) hpos
    have hsub : (prependRow v A).submatrix r c = prependRow (v ∘ c) (A.submatrix r₀ c) := by
      ext i j; refine Fin.cases (by simp [show r 0 = 0 from Fin.ext hr0]) (fun a ↦ ?_) i
      have hra : r a.succ = (r₀ a).succ := (Fin.succ_pred (r a.succ) (Fin.ne_of_gt (hpos a))).symm
      simp [hra]
    rw [minor_def, hsub]; exact hv r₀ c
  · have hpos : ∀ a : Fin (p + 1), 0 < (r a).1 := fun a ↦ by
      have : (r 0).1 ≤ (r a).1 := r.monotone (Fin.zero_le a); omega
    let r' : Fin (p + 1) ↪o Fin m := predOrderEmb r hpos
    have hsub : (prependRow v A).submatrix r c = A.submatrix r' c := by
      ext a j
      have hra : r a = (r' a).succ := (Fin.succ_pred (r a) (Fin.ne_of_gt (hpos a))).symm
      simp [hra]
    rw [minor_def, hsub, ← minor_def]; exact hA (Nat.succ_pos p) r' c

private lemma exists_ssr_succ_self {e : ℕ → ℤ} {A : Matrix (Fin m) (Fin m) K}
    (hA : IsStrictlySignRegular e A) :
    ∃ B : Matrix (Fin (m + 1)) (Fin m) K, IsStrictlySignRegular e B := by
  have hv₀ : ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin m),
      IsPrefixSaturated m r₀ →
      0 < (e (p + 1) : K) * (prependRow ((0 : Fin m → K) ∘ c) (A.submatrix r₀ c)).det := by
    intro p r₀ c hsat
    have hpm : p = m := eq_of_isPrefixSaturated_self r₀ hsat
    have hcard := Fintype.card_le_of_injective c c.injective; simp [hpm] at hcard
  rcases exists_prefixSaturated_zero_of_self hA 0 hv₀ with ⟨v, hv⟩
  exact ⟨prependRow v A, isStrictlySignRegular_prependRow hA v hv⟩

private lemma exists_ssr_succ_succ {e : ℕ → ℤ} (he : IsSignSignature e)
    {A : Matrix (Fin m) (Fin (m + 1)) K} (hA : IsStrictlySignRegular e A) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) K, IsStrictlySignRegular e B := by
  let sgn : K := if m = 0 then (e 1 : K) else (e (m + 1) : K) * (e m : K)
  let v₀ : Fin (m + 1) → K := fun j ↦ if j = 0 then sgn else 0
  have hv₀ : ∀ ⦃p : ℕ⦄ (r₀ : Fin p ↪o Fin m) (c : Fin (p + 1) ↪o Fin (m + 1)),
      IsPrefixSaturated m r₀ →
      0 < (e (p + 1) : K) * (prependRow (v₀ ∘ c) (A.submatrix r₀ c)).det := by
    intro p r₀ c hsat
    obtain rfl : p = m := eq_of_isPrefixSaturated_self r₀ hsat
    have hcomp : v₀ ∘ c = v₀ := by ext a; simp [c.strictMono.apply_eq]
    have hsubA : A.submatrix r₀ c = A := by
      ext a b; simp [r₀.strictMono.apply_eq, c.strictMono.apply_eq]
    rw [hcomp, hsubA, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (p + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, prependRow_zero, v₀, ↓reduceIte]
      let reflEmb : Fin p ↪o Fin p := (OrderIso.refl (Fin p)).toOrderEmbedding
      let succEmb : Fin p ↪o Fin (p + 1) := Fin.succOrderEmb p
      have hdet : ((prependRow v₀ A).submatrix Fin.succ (0 : Fin (p + 1)).succAbove).det =
          minor A reflEmb succEmb := rfl
      rw [hdet]
      rcases p with _ | p'
      · simp [sgn, minor_zero, he.cast_mul_self le_rfl]
      · have h1 : (e (p' + 1 + 1) : K) * (sgn * minor A reflEmb succEmb) =
            ((e (p' + 1 + 1) : K) * (e (p' + 1 + 1) : K)) *
              ((e (p' + 1) : K) * minor A reflEmb succEmb) := by dsimp [sgn]; ring
        rw [h1, he.cast_mul_self (by omega), one_mul]
        exact hA (Nat.succ_pos p') reflEmb succEmb
    · intro j _ hj0; simp [v₀, hj0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rcases exists_prefixSaturated_zero_of_self hA v₀ hv₀ with ⟨v, hv⟩
  exact ⟨prependRow v A, isStrictlySignRegular_prependRow hA v hv⟩

/-- **Fact 1 / Lemma 1 (`lem`, Section 3, lines 77–80) for SSR matrices**: Over any linearly ordered
field `K`, for any dimensions `m n : ℕ` and any sign signature `e : ℕ → ℤ`, there exists an
$m \times n$ strictly sign regular matrix with signature `e`. -/
theorem exists_isStrictlySignRegular (m n : ℕ) (e : ℕ → ℤ) (he : IsSignSignature e) :
    ∃ A : Matrix (Fin m) (Fin n) K, IsStrictlySignRegular e A := by
  have hsq : ∀ N : ℕ, ∃ A : Matrix (Fin N) (Fin N) K, IsStrictlySignRegular e A := fun N ↦ by
    induction N with
    | zero =>
      refine ⟨0, fun k hk r _ ↦ ?_⟩
      have hcard := Fintype.card_le_of_injective r r.injective; simp at hcard; omega
    | succ N ih =>
      rcases ih with ⟨A, hA⟩; rcases exists_ssr_succ_self hA with ⟨B, hB⟩
      exact exists_ssr_succ_succ he hB.transpose
  rcases hsq (m + n) with ⟨A, hA⟩
  exact ⟨A.submatrix (contiguousEmb m 0 (by omega)) (contiguousEmb n 0 (by omega)),
    hA.submatrix _ _⟩

/-- **Fact 1 / Lemma 1 (`lem`, Section 3, lines 77–80) for WSR matrices**: Over any linearly ordered
field `K`, for any dimensions `m n : ℕ` and any sign signature `e : ℕ → ℤ`, there exists an
$m \times n$ weakly sign regular matrix with signature `e`. -/
theorem exists_isWeaklySignRegular (m n : ℕ) (e : ℕ → ℤ) (he : IsSignSignature e) :
    ∃ A : Matrix (Fin m) (Fin n) K, IsWeaklySignRegular e A := by
  rcases exists_isStrictlySignRegular (K := K) m n e he with ⟨A, hA⟩
  exact ⟨A, hA.isWeaklySignRegular⟩

end InductiveBordering

/-! ### 3. Transformation from Clique to Balanced Biclique (Section 3, line 71, [Joh87]) -/

section CliqueToBalancedBiclique
variable {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]

/-- Canonical equivalence between the right part `Γ.edgeFinset ⊕ Fin (v - k)` of the non-incidence
padded bipartite graph and `Fin (#Γ.edgeFinset + (v - k))`. -/
noncomputable def cliqueToBipartiteRightEquiv (k : ℕ) :
    Γ.edgeFinset ⊕ Fin (v - k) ≃ Fin (#Γ.edgeFinset + (v - k)) :=
  (((Fintype.equivFin Γ.edgeFinset).trans
    (finCongr (Fintype.card_coe Γ.edgeFinset))).sumCongr
      (Equiv.refl (Fin (v - k)))).trans finSumFinEquiv

/-- The non-incidence padded bipartite graph constructed from a finite simple graph
`Γ : SimpleGraph (Fin v)` and clique parameter `k : ℕ` (Johnson [Joh87], Section 3, line 71). -/
noncomputable def cliqueToBipartite (k : ℕ) :
    BipartiteGraph (v + k.choose 2) (#Γ.edgeFinset + (v - k)) :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i, (cliqueToBipartiteRightEquiv Γ k).symm j with
    | .inl x, .inl e => decide (x ∉ (e : Sym2 (Fin v)))
    | _, _ => true

private lemma card_edges_subset_le_and_eq_iff_isClique (s : Finset (Fin v)) :
    #{e ∈ Γ.edgeFinset | e.toFinset ⊆ s} ≤ (#s).choose 2 ∧
      (#{e ∈ Γ.edgeFinset | e.toFinset ⊆ s} = (#s).choose 2 ↔ Γ.IsClique (s : Set (Fin v))) := by
  classical
  rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  have hcard_s : Fintype.card s = #s := Fintype.card_coe s
  have hle : #(Γ.induce (s : Set (Fin v))).edgeFinset ≤ (#s).choose 2 := by
    simpa [hcard_s] using SimpleGraph.card_edgeFinset_le_card_choose_two (G := Γ.induce ↑s)
  refine ⟨hle, ?_⟩
  rw [← SimpleGraph.induce_eq_top, ← SimpleGraph.edgeFinset_inj,
    ← hcard_s, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  exact ⟨Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) ∘ ge_of_eq,
    congrArg Finset.card⟩

/-- **Transformation from Clique to Balanced Biclique (Section 3, line 71, [Joh87])**:
For $1 \le k \le v$, a simple graph `Γ : SimpleGraph (Fin v)` contains a $k$-clique if and only if
`cliqueToBipartite Γ k` contains a balanced biclique of half-size $(v - k) + \binom{k}{2}$. -/
theorem exists_isNClique_iff_hasBalancedBiclique_cliqueToBipartite {k : ℕ} (hk1 : 1 ≤ k)
    (hkv : k ≤ v) :
    (∃ s : Finset (Fin v), Γ.IsNClique k s) ↔
      HasBalancedBiclique (cliqueToBipartite Γ k) ((v - k) + k.choose 2) := by
  classical
  let eL : Fin v ⊕ Fin (k.choose 2) ≃ Fin (v + k.choose 2) := finSumFinEquiv
  let eR := cliqueToBipartiteRightEquiv Γ k
  constructor
  · rintro ⟨s, hs⟩
    let A : Finset (Fin v) := sᶜ
    have hAcard : #A = v - k := by rw [Finset.card_compl, Fintype.card_fin, hs.card_eq]
    let Es : Finset Γ.edgeFinset :=
      Finset.univ.filter fun e : Γ.edgeFinset ↦ (e : Sym2 (Fin v)).toFinset ⊆ s
    have hEs_card : #Es = k.choose 2 := by
      have hbij : #Es = #{e ∈ Γ.edgeFinset | e.toFinset ⊆ s} := by
        rw [← Finset.card_map (Function.Embedding.subtype _)]; congr 1; ext e; simp [Es, and_comm]
      rw [hbij, (card_edges_subset_le_and_eq_iff_isClique Γ s).2.mpr hs.isClique, hs.card_eq]
    let I := (A.disjSum (Finset.univ : Finset (Fin (k.choose 2)))).map eL.toEmbedding
    let J := (Es.disjSum (Finset.univ : Finset (Fin (v - k)))).map eR.toEmbedding
    have hIcard : #I = (v - k) + k.choose 2 := by simp [I, hAcard]
    have hJcard : #J = (v - k) + k.choose 2 := by simp [J, hEs_card, add_comm]
    refine ⟨I, J, ⟨?_, hIcard.trans hJcard.symm⟩, le_of_eq hIcard.symm⟩
    intro i hi j hj
    rcases Finset.mem_map.mp hi with ⟨u, hu, rfl⟩; rcases Finset.mem_map.mp hj with ⟨w, hw, rfl⟩
    dsimp [cliqueToBipartite, eL, eR]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases u with x | pL <;> rcases w with e | pR
    · simp only [Finset.mem_disjSum, Sum.inl.injEq, exists_eq_right] at hu hw
      have hxs : x ∉ s := by simpa [A] using hu
      have hes : (e : Sym2 (Fin v)).toFinset ⊆ s := by simpa [Es] using hw
      rw [decide_eq_true_iff, ← Sym2.mem_toFinset]; exact fun hxe ↦ hxs (hes hxe)
    · rfl
    · rfl
    · rfl
  · rintro ⟨I, J, ⟨hbic, hbal⟩, hK⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact ⟨{⟨0, by omega⟩}, by simp⟩
    · let A : Finset (Fin v) := Finset.univ.filter fun x ↦ eL (.inl x) ∈ I
      let PL : Finset (Fin (k.choose 2)) := Finset.univ.filter fun p ↦ eL (.inr p) ∈ I
      have hI_eq : I = (A.disjSum PL).map eL.toEmbedding := by
        ext i; obtain ⟨u, rfl⟩ := eL.surjective i; rcases u with x | p <;> simp [A, PL]
      have hI_le : #I ≤ #A + k.choose 2 := by
        rw [hI_eq, Finset.card_map, Finset.card_disjSum]
        have : #PL ≤ k.choose 2 := le_trans (Finset.card_le_univ _) (by simp); omega
      let E : Finset Γ.edgeFinset := Finset.univ.filter fun e ↦ eR (.inl e) ∈ J
      let PR : Finset (Fin (v - k)) := Finset.univ.filter fun p ↦ eR (.inr p) ∈ J
      have hJ_eq : J = (E.disjSum PR).map eR.toEmbedding := by
        ext j; obtain ⟨w, rfl⟩ := eR.surjective j; rcases w with e | p <;> simp [E, PR]
      have hJ_le : #J ≤ #E + (v - k) := by
        rw [hJ_eq, Finset.card_map, Finset.card_disjSum]
        have : #PR ≤ v - k := le_trans (Finset.card_le_univ _) (by simp); omega
      let s : Finset (Fin v) := Aᶜ
      have hsA : #s + #A = v := by simp [s, add_comm]
      have hE_sub : E.map (Function.Embedding.subtype _) ⊆
          {e ∈ Γ.edgeFinset | e.toFinset ⊆ s} := by
        intro e he; rcases Finset.mem_map.mp he with ⟨⟨e, heΓ⟩, heE, rfl⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at heE
        rw [Finset.mem_filter]; refine ⟨heΓ, fun x hx ↦ ?_⟩
        rw [Finset.mem_compl]; intro hxA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA
        have hadj := hbic (eL (.inl x)) hxA (eR (.inl ⟨e, heΓ⟩)) heE
        change (match eL.symm (eL (.inl x)), eR.symm (eR (.inl ⟨e, heΓ⟩)) with
          | .inl x, .inl e => decide (x ∉ (e : Sym2 (Fin v)))
          | _, _ => true) = true at hadj
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, decide_eq_true_iff] at hadj
        exact hadj (Sym2.mem_toFinset.mp hx)
      have hE_le_filter : #E ≤ #{e ∈ Γ.edgeFinset | e.toFinset ⊆ s} := by
        rw [← Finset.card_map (Function.Embedding.subtype _)]; exact Finset.card_le_card hE_sub
      have hfilter_le := (card_edges_subset_le_and_eq_iff_isClique Γ s).1
      have hs_eq_k : #s = k := by
        by_contra hne
        have h1 : (#s).choose 2 ≤ (k - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        have h2 : (k - 1).choose 2 + (k - 1) = k.choose 2 := by
          simpa [Nat.sub_add_cancel hk1, add_comm] using (Nat.choose_succ_succ' (k - 1) 1).symm
        omega
      have hfilter_eq : #{e ∈ Γ.edgeFinset | e.toFinset ⊆ s} = (#s).choose 2 := by
        rw [hs_eq_k] at hfilter_le ⊢; omega
      exact ⟨s, (card_edges_subset_le_and_eq_iff_isClique Γ s).2.mp hfilter_eq, hs_eq_k⟩

end CliqueToBalancedBiclique

/-! ### 4. Main Theorem (Theorem 1, lines 84–95) and Corollary 1 (lines 99–104) -/

section MainTheoremAndCorollary
variable {m n : ℕ} {R K : Type*}

/-- The flipped signature $(f_i) = (e_1, \dots, e_{k-1}, -e_k, -e_{k+1}, \dots)$ used in the
co-NP-hardness reduction of Theorem 1 (Section 3, line 87). -/
def flipSignatureFrom (e : ℕ → ℤ) (k : ℕ) : ℕ → ℤ := fun i ↦ if i < k then e i else -e i

@[simp] theorem flipSignatureFrom_of_lt (e : ℕ → ℤ) {k i : ℕ} (h : i < k) :
    flipSignatureFrom e k i = e i := by simp [flipSignatureFrom, h]

@[simp] theorem flipSignatureFrom_of_le (e : ℕ → ℤ) {k i : ℕ} (h : k ≤ i) :
    flipSignatureFrom e k i = -e i := by simp [flipSignatureFrom, not_lt.mpr h]

/-- Flipping a sign signature from order $k$ onward produces a valid sign signature. -/
theorem isSignSignature_flipSignatureFrom {e : ℕ → ℤ} (he : IsSignSignature e) (k : ℕ) :
    IsSignSignature (flipSignatureFrom e k) := by
  intro i hi; dsimp [flipSignatureFrom]; split_ifs
  · exact he hi
  · rcases he hi with h | h <;> omega

/-- The $m \times n$ partial matrix $M$ constructed in Theorem 1 (line 87) from a bipartite graph
$G$ and a conventional matrix $X$: entry $M_{i,j}$ is `some (X i j)` if $G_{i,j}$ is an edge and
`none` otherwise. -/
def bipartiteReductionMatrix (G : BipartiteGraph m n) (X : Matrix (Fin m) (Fin n) R) :
    PartialMatrix m n R := Matrix.of fun i j ↦ if G i j then some (X i j) else none

@[simp] theorem bipartiteReductionMatrix_apply (G : BipartiteGraph m n)
    (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    bipartiteReductionMatrix G X i j = if G i j then some (X i j) else none := by rfl

/-- The bipartite pattern graph of `bipartiteReductionMatrix G X` is `G`. -/
@[simp] theorem patternGraph_bipartiteReductionMatrix (G : BipartiteGraph m n)
    (X : Matrix (Fin m) (Fin n) R) : patternGraph (bipartiteReductionMatrix G X) = G := by
  ext i j; cases h : G i j <;> simp [h]

/-- `X` is a completion of `bipartiteReductionMatrix G X`. -/
theorem isCompletion_bipartiteReductionMatrix (G : BipartiteGraph m n)
    (X : Matrix (Fin m) (Fin n) R) : IsCompletion (bipartiteReductionMatrix G X) X := by
  intro i j x hx; dsimp [bipartiteReductionMatrix] at hx; split_ifs at hx; exact Option.some.inj hx

/-- Every fully specified $k \times k$ minor of `bipartiteReductionMatrix G X` equals the
corresponding $k \times k$ minor of `X`. -/
theorem specifiedMinor_bipartiteReductionMatrix [CommRing R] {k : ℕ}
    (G : BipartiteGraph m n) (X : Matrix (Fin m) (Fin n) R) {r : Fin k ↪o Fin m}
    {c : Fin k ↪o Fin n} (hspec : IsSpecifiedSubmatrix (bipartiteReductionMatrix G X) r c) :
    specifiedMinor (bipartiteReductionMatrix G X) r c = minor X r c :=
  (isCompletion_bipartiteReductionMatrix G X).specifiedMinor_eq hspec

/-- For any partial matrix `M`, `patternGraph M` contains a balanced biclique of half-size at least
`k` if and only if `M` has a fully specified $k \times k$ submatrix. -/
theorem hasBalancedBiclique_patternGraph_iff_exists_isSpecifiedSubmatrix
    (M : PartialMatrix m n R) (k : ℕ) :
    HasBalancedBiclique (patternGraph M) k ↔
      ∃ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), IsSpecifiedSubmatrix M r c := by
  constructor
  · rintro ⟨I, J, ⟨hbic, hbal⟩, hk⟩
    obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hk
    obtain ⟨J₀, hJ₀_sub, hJ₀_card⟩ := Finset.exists_subset_card_eq (hbal ▸ hk)
    refine ⟨I₀.orderEmbOfFin hI₀_card, J₀.orderEmbOfFin hJ₀_card, fun a b ↦ ?_⟩
    exact hbic _ (hI₀_sub (Finset.orderEmbOfFin_mem I₀ hI₀_card a))
      _ (hJ₀_sub (Finset.orderEmbOfFin_mem J₀ hJ₀_card b))
  · rintro ⟨r, c, hspec⟩
    let I := Finset.univ.map r.toEmbedding; let J := Finset.univ.map c.toEmbedding
    refine ⟨I, J, ⟨?_, by simp [I, J]⟩, by simp [I]⟩
    intro i hi j hj
    rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩; rcases Finset.mem_map.mp hj with ⟨b, _, rfl⟩
    exact hspec a b

/-- **Section 3 Biclique–Minor Correspondence (line 89)**: A bipartite graph $G$ contains a balanced
biclique of half-size at least $k$ if and only if `bipartiteReductionMatrix G X` has a fully
specified $k \times k$ submatrix. -/
theorem hasBalancedBiclique_iff_exists_isSpecifiedSubmatrix
    (G : BipartiteGraph m n) (X : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    HasBalancedBiclique G k ↔
      ∃ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsSpecifiedSubmatrix (bipartiteReductionMatrix G X) r c := by
  simpa using hasBalancedBiclique_patternGraph_iff_exists_isSpecifiedSubmatrix
    (bipartiteReductionMatrix G X) k

section StrictOrderedReduction
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Theorem 1 Co-NP-Hardness Reduction for Partial SSR (Negated Form, lines 87–90)**. -/
theorem not_hasBalancedBiclique_iff_isPartialSSR (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    (e : ℕ → ℤ) {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom e k) X) :
    ¬ HasBalancedBiclique G k ↔ IsPartialSSR e (bipartiteReductionMatrix G X) := by
  rw [hasBalancedBiclique_iff_exists_isSpecifiedSubmatrix G X k]
  constructor
  · intro hno j hj r c hspec
    rw [specifiedMinor_bipartiteReductionMatrix G X hspec]
    have hlt : j < k := by
      by_contra hge
      let emb : Fin k ↪o Fin j := contiguousEmb k 0 (by omega)
      exact hno ⟨emb.trans r, emb.trans c, fun a b ↦ hspec (emb a) (emb b)⟩
    have hpos := hX hj r c; rwa [flipSignatureFrom_of_lt e hlt] at hpos
  · rintro hSSR ⟨r, c, hspec⟩
    have hpos1 := hSSR hk r c hspec; rw [specifiedMinor_bipartiteReductionMatrix G X hspec] at hpos1
    have hpos2 := hX hk r c; rw [flipSignatureFrom_of_le e le_rfl, Int.cast_neg, neg_mul] at hpos2
    linarith

/-- **Theorem 1 Co-NP-Hardness Reduction for Partial WSR (Negated Form, lines 87–90)**. -/
theorem not_hasBalancedBiclique_iff_isPartialWSR (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    (e : ℕ → ℤ) {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom e k) X) :
    ¬ HasBalancedBiclique G k ↔ IsPartialWSR e (bipartiteReductionMatrix G X) := by
  refine ⟨fun hno ↦ ((not_hasBalancedBiclique_iff_isPartialSSR G hk e hX).mp hno).isPartialWSR, ?_⟩
  rw [hasBalancedBiclique_iff_exists_isSpecifiedSubmatrix G X k]
  rintro hWSR ⟨r, c, hspec⟩
  have hnonneg := hWSR hk r c hspec
  rw [specifiedMinor_bipartiteReductionMatrix G X hspec] at hnonneg
  have hpos := hX hk r c; rw [flipSignatureFrom_of_le e le_rfl, Int.cast_neg, neg_mul] at hpos
  linarith

/-- **Theorem 1 Co-NP-Hardness Reduction for Partial SSR (Section 3, lines 87–90)**. -/
theorem hasBalancedBiclique_iff_not_isPartialSSR (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    (e : ℕ → ℤ) {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom e k) X) :
    HasBalancedBiclique G k ↔ ¬ IsPartialSSR e (bipartiteReductionMatrix G X) := by
  rw [← not_hasBalancedBiclique_iff_isPartialSSR G hk e hX, Classical.not_not]

/-- **Theorem 1 Co-NP-Hardness Reduction for Partial WSR (Section 3, lines 87–90)**. -/
theorem hasBalancedBiclique_iff_not_isPartialWSR (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    (e : ℕ → ℤ) {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom e k) X) :
    HasBalancedBiclique G k ↔ ¬ IsPartialWSR e (bipartiteReductionMatrix G X) := by
  rw [← not_hasBalancedBiclique_iff_isPartialWSR G hk e hX, Classical.not_not]

/-- **Theorem 1 Existence of Reduction Partial Matrix (Section 3, lines 85–90)**. -/
theorem exists_reduction_partialSSR_and_partialWSR (G : BipartiteGraph m n) (k : ℕ) (hk : 1 ≤ k)
    (e : ℕ → ℤ) (he : IsSignSignature e) :
    ∃ M : PartialMatrix m n K, patternGraph M = G ∧
      (HasBalancedBiclique G k ↔ ¬ IsPartialSSR e M) ∧
      (HasBalancedBiclique G k ↔ ¬ IsPartialWSR e M) := by
  rcases exists_isStrictlySignRegular (K := K) m n (flipSignatureFrom e k)
      (isSignSignature_flipSignatureFrom he k) with ⟨X, hX⟩
  exact ⟨bipartiteReductionMatrix G X, patternGraph_bipartiteReductionMatrix G X,
    hasBalancedBiclique_iff_not_isPartialSSR G hk e hX,
    hasBalancedBiclique_iff_not_isPartialWSR G hk e hX⟩

/-- **Corollary 1 Co-NP-Hardness Reduction for Partial TP (Negated Form, lines 99–104)**. -/
theorem not_hasBalancedBiclique_iff_isPartialTP (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom allOnesSignature k) X) :
    ¬ HasBalancedBiclique G k ↔ IsPartialTP (bipartiteReductionMatrix G X) := by
  rw [← isPartialSSR_allOnes_iff, not_hasBalancedBiclique_iff_isPartialSSR G hk allOnesSignature hX]

/-- **Corollary 1 Co-NP-Hardness Reduction for Partial TN (Negated Form, lines 99–104)**. -/
theorem not_hasBalancedBiclique_iff_isPartialTN (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom allOnesSignature k) X) :
    ¬ HasBalancedBiclique G k ↔ IsPartialTN (bipartiteReductionMatrix G X) := by
  rw [← isPartialWSR_allOnes_iff, not_hasBalancedBiclique_iff_isPartialWSR G hk allOnesSignature hX]

/-- **Corollary 1 Co-NP-Hardness Reduction for Partial TP (Section 3, lines 99–104)**. -/
theorem hasBalancedBiclique_iff_not_isPartialTP (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom allOnesSignature k) X) :
    HasBalancedBiclique G k ↔ ¬ IsPartialTP (bipartiteReductionMatrix G X) := by
  rw [← isPartialSSR_allOnes_iff, hasBalancedBiclique_iff_not_isPartialSSR G hk allOnesSignature hX]

/-- **Corollary 1 Co-NP-Hardness Reduction for Partial TN (Section 3, lines 99–104)**. -/
theorem hasBalancedBiclique_iff_not_isPartialTN (G : BipartiteGraph m n) {k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin m) (Fin n) R}
    (hX : IsStrictlySignRegular (flipSignatureFrom allOnesSignature k) X) :
    HasBalancedBiclique G k ↔ ¬ IsPartialTN (bipartiteReductionMatrix G X) := by
  rw [← isPartialWSR_allOnes_iff, hasBalancedBiclique_iff_not_isPartialWSR G hk allOnesSignature hX]

/-- **Corollary 1 Existence of Reduction Partial Matrix for Partial TP and Partial TN
(Section 3, lines 99–104)**. -/
theorem exists_reduction_partialTP_and_partialTN (G : BipartiteGraph m n) (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : PartialMatrix m n K, patternGraph M = G ∧
      (HasBalancedBiclique G k ↔ ¬ IsPartialTP M) ∧
      (HasBalancedBiclique G k ↔ ¬ IsPartialTN M) := by
  rcases exists_reduction_partialSSR_and_partialWSR (K := K) G k hk
      allOnesSignature isSignSignature_allOnesSignature with ⟨M, hpat, hSSR, hWSR⟩
  rw [isPartialSSR_allOnes_iff] at hSSR; rw [isPartialWSR_allOnes_iff] at hWSR
  exact ⟨M, hpat, hSSR, hWSR⟩

end StrictOrderedReduction

section WitnessCharacterization
variable [CommRing R] [LinearOrder R]

/-- **Theorem 1 Co-NP Witness Characterization for Partial SSR (Section 3, lines 91–93)**. -/
theorem not_isPartialSSR_iff_exists_minorWitness (e : ℕ → ℤ) (M : PartialMatrix m n R) :
    ¬ IsPartialSSR e M ↔ ∃ w : MinorWitness m n, IsSpecifiedSubmatrix M w.rows w.cols ∧
      (e w.order : R) * specifiedMinor M w.rows w.cols ≤ 0 := by
  rw [isPartialSSR_def]; push Not
  refine ⟨fun ⟨k, hk, r, c, hspec, hle⟩ ↦ ?_,
    fun ⟨w, hspec, hle⟩ ↦ ⟨w.order, w.one_le_order, w.rows, w.cols, hspec, hle⟩⟩
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective c c.injective
  exact ⟨⟨k, hk, le_min hkm hkn, r, c⟩, hspec, hle⟩

/-- **Theorem 1 Co-NP Witness Characterization for Partial WSR (Section 3, lines 91–93)**. -/
theorem not_isPartialWSR_iff_exists_minorWitness (e : ℕ → ℤ) (M : PartialMatrix m n R) :
    ¬ IsPartialWSR e M ↔ ∃ w : MinorWitness m n, IsSpecifiedSubmatrix M w.rows w.cols ∧
      (e w.order : R) * specifiedMinor M w.rows w.cols < 0 := by
  rw [isPartialWSR_def]; push Not
  refine ⟨fun ⟨k, hk, r, c, hspec, hlt⟩ ↦ ?_,
    fun ⟨w, hspec, hlt⟩ ↦ ⟨w.order, w.one_le_order, w.rows, w.cols, hspec, hlt⟩⟩
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective c c.injective
  exact ⟨⟨k, hk, le_min hkm hkn, r, c⟩, hspec, hlt⟩

/-- **Corollary 1 Co-NP Witness Characterization for Partial TP (Section 3, lines 99–104)**. -/
theorem not_isPartialTP_iff_exists_minorWitness (M : PartialMatrix m n R) :
    ¬ IsPartialTP M ↔ ∃ w : MinorWitness m n,
      IsSpecifiedSubmatrix M w.rows w.cols ∧ specifiedMinor M w.rows w.cols ≤ 0 := by
  simpa [← isPartialSSR_allOnes_iff] using
    not_isPartialSSR_iff_exists_minorWitness allOnesSignature M

/-- **Corollary 1 Co-NP Witness Characterization for Partial TN (Section 3, lines 99–104)**. -/
theorem not_isPartialTN_iff_exists_minorWitness (M : PartialMatrix m n R) :
    ¬ IsPartialTN M ↔ ∃ w : MinorWitness m n,
      IsSpecifiedSubmatrix M w.rows w.cols ∧ specifiedMinor M w.rows w.cols < 0 := by
  simpa [← isPartialWSR_allOnes_iff] using
    not_isPartialWSR_iff_exists_minorWitness allOnesSignature M

end WitnessCharacterization

end MainTheoremAndCorollary

end Papers.arxiv_2103_08742
