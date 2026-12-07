module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manideepa Saha, Sucharita Biswas, Angsuman Das, "On Perfectness of Annihilating-Ideal Graph of
\mathbb{Z}_n", arXiv:2108.12260 (2021-08-26), https://arxiv.org/abs/2108.12260,
DOI: 10.22049/cco.2021.27382.1252. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Graph Symmetries and Prime-Factorization Divisor Helpers

Reusable helper lemmas for induced cycle embeddings (`SimpleGraph.cycleGraph t ↪g G` and
`SimpleGraph.cycleGraph t ↪g Gᶜ`) and `Nat.factorization` divisor exponent calculations
supporting the characterization of when the annihilating-ideal graph of `ℤ/nℤ` is perfect, isolated
inside `namespace Papers.arxiv_2108_12260`.

## Main declarations

### Cycle graph symmetries and odd-hole bridges

* `Papers.arxiv_2108_12260.cycleGraphRotate`, `Papers.arxiv_2108_12260.cycleGraphRotate_apply`,
  `Papers.arxiv_2108_12260.cycleGraphRotate_symm_apply`,
  `Papers.arxiv_2108_12260.cycleGraphReflect`,
  `Papers.arxiv_2108_12260.cycleGraphReflect_apply`,
  `Papers.arxiv_2108_12260.cycleGraphReflect_symm_apply`: shift and reflection automorphisms
  of `SimpleGraph.cycleGraph t`.
* `Papers.arxiv_2108_12260.embeddingRotate`, `Papers.arxiv_2108_12260.embeddingRotate_apply`,
  `Papers.arxiv_2108_12260.embeddingReflect`, `Papers.arxiv_2108_12260.embeddingReflect_apply`:
  rotation and reflection of induced cycle embeddings.
* `Papers.arxiv_2108_12260.not_hasOddHole_iff_forall_embedding_false`,
  `Papers.arxiv_2108_12260.not_hasOddHole_of_three_lt`,
  `Papers.arxiv_2108_12260.not_isPerfect_of_five_cycle`: odd-hole exclusion and `5`-cycle
  imperfection.

### Cycle embedding navigation

* Direct (`3 ≤ t`): `cycleGraph_adj_add_one`, `cycleGraph_adj_sub_one`, `cycleGraph_adj_zero_one`,
  `cycleGraph_adj_zero_neg_one`, `cycleGraph_adj_one_two`, `cycleGraph_adj_two_three`,
  `cycleGraph_adj_three_four`, `cycleGraph_adj_neg_one_neg_two`, `cycleGraph_adj_neg_two_neg_three`.
* Direct non-adjacency and distinctness: `cycleGraph_not_adj_add_nat`,
  `cycleGraph_not_adj_sub_nat`, `cycleGraph_ne_add_nat`, `cycleGraph_ne_sub_nat`,
  `cycleGraph_not_adj_add_two`, `cycleGraph_not_adj_add_three`, `cycleGraph_not_adj_sub_two`,
  `cycleGraph_not_adj_sub_three`, `cycleGraph_not_adj_add_one_sub_one`,
  `cycleGraph_not_adj_zero_two`, `cycleGraph_not_adj_zero_three`, `cycleGraph_not_adj_zero_neg_two`,
  `cycleGraph_not_adj_zero_neg_three`, `cycleGraph_not_adj_one_neg_one`,
  `cycleGraph_not_adj_one_neg_two`, `cycleGraph_not_adj_one_three`, `cycleGraph_not_adj_one_four`,
  `cycleGraph_not_adj_two_four`, `cycleGraph_not_adj_two_neg_one`, `cycleGraph_not_adj_add_four`,
  `cycleGraph_not_adj_sub_four`, `cycleGraph_not_adj_zero_four`, `cycleGraph_not_adj_three_neg_one`,
  `cycleGraph_not_adj_four_neg_one`.
* Complement (`3 ≤ t`, `5 ≤ t`, `7 ≤ t`): `compl_cycleGraph_not_adj_add_one`,
  `compl_cycleGraph_not_adj_sub_one`, `compl_cycleGraph_not_adj_zero_one`,
  `compl_cycleGraph_not_adj_zero_neg_one`, `compl_cycleGraph_not_adj_one_two`,
  `compl_cycleGraph_not_adj_two_three`, `compl_cycleGraph_not_adj_three_four`,
  `compl_cycleGraph_not_adj_neg_one_neg_two`, `compl_cycleGraph_not_adj_neg_two_neg_three`,
  `compl_cycleGraph_adj_add_nat`, `compl_cycleGraph_adj_sub_nat`, `compl_cycleGraph_adj_add_two`,
  `compl_cycleGraph_adj_add_three`, `compl_cycleGraph_adj_sub_two`,
  `compl_cycleGraph_adj_sub_three`, `compl_cycleGraph_adj_add_one_sub_one`,
  `compl_cycleGraph_adj_zero_two`, `compl_cycleGraph_adj_zero_three`,
  `compl_cycleGraph_adj_zero_neg_two`, `compl_cycleGraph_adj_zero_neg_three`,
  `compl_cycleGraph_adj_one_neg_one`, `compl_cycleGraph_adj_one_neg_two`,
  `compl_cycleGraph_adj_one_three`, `compl_cycleGraph_adj_one_four`,
  `compl_cycleGraph_adj_two_four`, `compl_cycleGraph_adj_two_neg_one`,
  `compl_cycleGraph_adj_add_four`, `compl_cycleGraph_adj_sub_four`,
  `compl_cycleGraph_adj_zero_four`, `compl_cycleGraph_adj_three_neg_one`,
  `compl_cycleGraph_adj_four_neg_one`.

### Prime-power divisor and factorization arithmetic

* `dvd_mul_iff_forall_factorization_le`, `eq_of_dvd_of_forall_factorization_eq`,
  `one_lt_iff_exists_factorization_pos_of_dvd`, `lt_iff_exists_factorization_lt_of_dvd`,
  `prod_prime_pow_ne_zero`, `factorization_prod_prime_pow`,
  `factorization_prod_prime_pow_eq_zero_of_not_mem`, `primeFactors_prod_prime_pow`,
  `mem_primeFactors_prod_prime_pow`, `card_primeFactors_prod_prime_pow`,
  `dvd_prod_prime_pow_of_le`, `prod_prime_pow_dvd_iff`, `prod_prime_pow_eq_iff`,
  `prod_prime_pow_lt_of_le_of_lt`, `one_lt_prod_prime_pow_of_pos`,
  `prod_prime_pow_dvd_mul_iff`, `exists_exponents_of_dvd_prod_prime_pow`.
* `exists_exponents_of_dvd_prime_pow_mul`, `prime_pow_mul_dvd_iff`, `prime_pow_mul_eq_iff`,
  `prime_pow_mul_dvd_mul_iff`, `exists_exponents_of_dvd_prime_pow_mul_prime_mul_prime`,
  `three_prime_pows_dvd_mul_iff`, `prime_pow_mul_two_primes_dvd_mul_iff`,
  `exists_exponents_of_dvd_four_primes`, `four_prime_pows_dvd_mul_iff`,
  `four_primes_dvd_mul_iff`.

## Source correspondence

Infrastructure supporting `arXiv:2108.12260v1` (Theorem 1.1 and Lemmas 2.4–2.7).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph
open PaperLib.SimpleGraph (HasOddHole)

/-! ### Cycle graph automorphisms and odd-hole bridges -/

section CycleSymmetries

/-- Cyclic shift `i ↦ i + s` as an automorphism of `cycleGraph t`. -/
@[expose]
def cycleGraphRotate {t : ℕ} (s : Fin t) : cycleGraph t ≃g cycleGraph t where
  toFun i := i + s
  invFun i := i - s
  left_inv i := by have : NeZero t := s.neZero; exact add_sub_cancel_right i s
  right_inv i := by have : NeZero t := s.neZero; exact sub_add_cancel i s
  map_rel_iff' {i j} := by
    match t with
    | 0 => exact s.elim0
    | 1 => simp [cycleGraph_one_eq_bot]
    | m + 2 =>
      change (cycleGraph (m + 2)).Adj (i + s) (j + s) ↔ (cycleGraph (m + 2)).Adj i j
      simp [cycleGraph_adj, add_sub_add_right_eq_sub]

/-- Evaluation of `cycleGraphRotate`. -/
@[simp]
theorem cycleGraphRotate_apply {t : ℕ} (s i : Fin t) : cycleGraphRotate s i = i + s := rfl

/-- Evaluation of the inverse of `cycleGraphRotate`. -/
@[simp]
theorem cycleGraphRotate_symm_apply {t : ℕ} (s i : Fin t) :
    (cycleGraphRotate s).symm i = i - s := rfl

/-- Reflection `i ↦ -i` as an automorphism of `cycleGraph t`. -/
@[expose]
def cycleGraphReflect {t : ℕ} : cycleGraph t ≃g cycleGraph t where
  toFun i := -i
  invFun i := -i
  left_inv i := by cases t with | zero => exact i.elim0 | succ n => exact neg_neg i
  right_inv i := by cases t with | zero => exact i.elim0 | succ n => exact neg_neg i
  map_rel_iff' {i j} := by
    match t with
    | 0 => exact i.elim0
    | 1 => simp [cycleGraph_one_eq_bot]
    | m + 2 =>
      change (cycleGraph (m + 2)).Adj (-i) (-j) ↔ (cycleGraph (m + 2)).Adj i j
      simp only [cycleGraph_adj, sub_neg_eq_add, neg_add_eq_sub, or_comm]

/-- Evaluation of `cycleGraphReflect`. -/
@[simp]
theorem cycleGraphReflect_apply {t : ℕ} (i : Fin t) : cycleGraphReflect i = -i := rfl

/-- Evaluation of the inverse of `cycleGraphReflect`. -/
@[simp]
theorem cycleGraphReflect_symm_apply {t : ℕ} (i : Fin t) :
    (cycleGraphReflect (t := t)).symm i = -i := rfl

/-- Rotating an induced cycle embedding `cycleGraph t ↪g G` by `s : Fin t`. -/
@[expose]
def embeddingRotate {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : cycleGraph t ↪g G) (s : Fin t) : cycleGraph t ↪g G :=
  f.comp (cycleGraphRotate s).toEmbedding

/-- Evaluation of `embeddingRotate`. -/
@[simp]
theorem embeddingRotate_apply {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : cycleGraph t ↪g G) (s i : Fin t) : embeddingRotate f s i = f (i + s) := rfl

/-- Reflecting an induced cycle embedding `cycleGraph t ↪g G` via `i ↦ -i`. -/
@[expose]
def embeddingReflect {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : cycleGraph t ↪g G) : cycleGraph t ↪g G :=
  f.comp cycleGraphReflect.toEmbedding

/-- Evaluation of `embeddingReflect`. -/
@[simp]
theorem embeddingReflect_apply {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : cycleGraph t ↪g G) (i : Fin t) : embeddingReflect f i = f (-i) := rfl

/-- A simple graph has no odd hole if and only if no odd cycle graph of length at least `5`
embeds into it as an induced subgraph. -/
theorem not_hasOddHole_iff_forall_embedding_false {V : Type*} {G : SimpleGraph V} :
    ¬ HasOddHole G ↔ ∀ t : ℕ, Odd t → 5 ≤ t → (cycleGraph t ↪g G) → False := by
  simp only [PaperLib.SimpleGraph.hasOddHole_iff, not_exists, not_and, not_nonempty_iff,
    isEmpty_iff]

/-- A simple graph has no odd hole whenever no odd cycle graph of length strictly greater than `3`
embeds into it as an induced subgraph. -/
theorem not_hasOddHole_of_three_lt {V : Type*} {G : SimpleGraph V}
    (h : ∀ t : ℕ, Odd t → 3 < t → IsEmpty (cycleGraph t ↪g G)) : ¬ HasOddHole G := by
  rw [not_hasOddHole_iff_forall_embedding_false]
  intro t hodd ht f
  exact (h t hodd (by omega)).false f

/-- A simple graph containing five vertices with the edges of a `5`-cycle and no chords is not
perfect (proved under standard Lean axioms via `PaperLib.SimpleGraph.IsPerfect.isBerge`). -/
theorem not_isPerfect_of_five_cycle {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    ¬ G.IsPerfect := by
  intro hperf
  obtain ⟨f⟩ := (hasInducedCycle_five_iff G).mpr
    ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, hn02, hn03, hn13, hn14, hn24⟩
  exact (PaperLib.SimpleGraph.IsPerfect.isBerge hperf).not_hasOddHole ⟨5, ⟨2, rfl⟩, le_rfl, ⟨f⟩⟩

end CycleSymmetries

/-! ### Cycle embedding adjacency and non-adjacency navigation -/

section DirectEmbedding

variable {V : Type*} {G : SimpleGraph V} {t : ℕ} [NeZero t]

/-- Consecutive vertices `f i` and `f (i + 1)` are adjacent along an induced cycle embedding of
length at least `3`. -/
theorem cycleGraph_adj_add_one (f : cycleGraph t ↪g G) (ht : 3 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i + 1)) :=
  f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one ht i)

/-- Consecutive vertices `f i` and `f (i - 1)` are adjacent along an induced cycle embedding of
length at least `3`. -/
theorem cycleGraph_adj_sub_one (f : cycleGraph t ↪g G) (ht : 3 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i - 1)) := by
  simpa [sub_add_cancel] using (cycleGraph_adj_add_one f ht (i - 1)).symm

/-- For an induced cycle embedding of length `t ≥ 3`, `f 0` and `f 1` are adjacent. -/
theorem cycleGraph_adj_zero_one (f : cycleGraph t ↪g G) (ht : 3 ≤ t) : G.Adj (f 0) (f 1) := by
  simpa using cycleGraph_adj_add_one f ht 0

/-- For an induced cycle embedding of length `t ≥ 3`, `f 0` and `f (-1)` are adjacent. -/
theorem cycleGraph_adj_zero_neg_one (f : cycleGraph t ↪g G) (ht : 3 ≤ t) :
    G.Adj (f 0) (f (-1)) := by
  simpa using cycleGraph_adj_sub_one f ht 0

/-- For an induced cycle embedding of length `t ≥ 3`, `f 1` and `f 2` are adjacent. -/
theorem cycleGraph_adj_one_two (f : cycleGraph t ↪g G) (ht : 3 ≤ t) : G.Adj (f 1) (f 2) := by
  simpa [show (1 : Fin t) + 1 = 2 by open scoped Fin.CommRing in ring] using
    cycleGraph_adj_add_one f ht 1

/-- For an induced cycle embedding of length `t ≥ 3`, `f 2` and `f 3` are adjacent. -/
theorem cycleGraph_adj_two_three (f : cycleGraph t ↪g G) (ht : 3 ≤ t) : G.Adj (f 2) (f 3) := by
  simpa [show (2 : Fin t) + 1 = 3 by open scoped Fin.CommRing in ring] using
    cycleGraph_adj_add_one f ht 2

/-- For an induced cycle embedding of length `t ≥ 3`, `f 3` and `f 4` are adjacent. -/
theorem cycleGraph_adj_three_four (f : cycleGraph t ↪g G) (ht : 3 ≤ t) : G.Adj (f 3) (f 4) := by
  simpa [show (3 : Fin t) + 1 = 4 by open scoped Fin.CommRing in ring] using
    cycleGraph_adj_add_one f ht 3

/-- For an induced cycle embedding of length `t ≥ 3`, `f (-1)` and `f (-2)` are adjacent. -/
theorem cycleGraph_adj_neg_one_neg_two (f : cycleGraph t ↪g G) (ht : 3 ≤ t) :
    G.Adj (f (-1)) (f (-2)) := by
  simpa [show (-1 : Fin t) - 1 = -2 by open scoped Fin.CommRing in ring] using
    cycleGraph_adj_sub_one f ht (-1)

/-- For an induced cycle embedding of length `t ≥ 3`, `f (-2)` and `f (-3)` are adjacent. -/
theorem cycleGraph_adj_neg_two_neg_three (f : cycleGraph t ↪g G) (ht : 3 ≤ t) :
    G.Adj (f (-2)) (f (-3)) := by
  simpa [show (-2 : Fin t) - 1 = -3 by open scoped Fin.CommRing in ring] using
    cycleGraph_adj_sub_one f ht (-2)

open scoped Fin.NatCast in
/-- Vertices at cyclic distance `k` (`2 ≤ k`, `k + 2 ≤ t`) along an induced cycle embedding are
non-adjacent. -/
theorem cycleGraph_not_adj_add_nat (f : cycleGraph t ↪g G) {k : ℕ} (hk2 : 2 ≤ k)
    (hkt : k + 2 ≤ t) (i : Fin t) : ¬ G.Adj (f i) (f (i + (k : Fin t))) := by
  intro hadj
  have hcyc := f.map_adj_iff.mp hadj
  have hk_lt : k < t := by omega
  have hval_k : ((k : Fin t) : ℕ) = k := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hk_lt]
  rcases cycleGraph_adj'.mp hcyc with hsub | hsub
  · have hneg : i - (i + (k : Fin t)) = -(k : Fin t) := by
      open scoped Fin.CommRing in ring
    have hkne : (k : Fin t) ≠ 0 := by
      intro h0
      have hv := congrArg Fin.val h0
      rw [hval_k, Fin.val_zero] at hv
      omega
    rw [hneg, Fin.val_neg, hval_k] at hsub
    simp only [hkne, ↓reduceIte] at hsub
    omega
  · have hpos : i + (k : Fin t) - i = (k : Fin t) := add_sub_cancel_left i (k : Fin t)
    rw [hpos, hval_k] at hsub
    omega

open scoped Fin.NatCast in
/-- Vertices at reverse cyclic distance `k` (`2 ≤ k`, `k + 2 ≤ t`) along an induced cycle
embedding are non-adjacent. -/
theorem cycleGraph_not_adj_sub_nat (f : cycleGraph t ↪g G) {k : ℕ} (hk2 : 2 ≤ k)
    (hkt : k + 2 ≤ t) (i : Fin t) : ¬ G.Adj (f i) (f (i - (k : Fin t))) := by
  intro hadj
  exact cycleGraph_not_adj_add_nat f hk2 hkt (i - (k : Fin t))
    (by simpa [sub_add_cancel] using hadj.symm)

open scoped Fin.NatCast in
/-- Vertices at cyclic offset `k` (`1 ≤ k`, `k + 1 ≤ t`) along an induced cycle embedding are
distinct. -/
theorem cycleGraph_ne_add_nat (f : cycleGraph t ↪g G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkt : k + 1 ≤ t) (i : Fin t) : f i ≠ f (i + (k : Fin t)) := by
  refine f.injective.ne ?_
  intro heq
  have hk0 : (k : Fin t) = 0 := left_eq_add.mp heq
  have hval := congrArg Fin.val hk0
  rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

open scoped Fin.NatCast in
/-- Vertices at reverse cyclic offset `k` (`1 ≤ k`, `k + 1 ≤ t`) along an induced cycle embedding
are distinct. -/
theorem cycleGraph_ne_sub_nat (f : cycleGraph t ↪g G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkt : k + 1 ≤ t) (i : Fin t) : f i ≠ f (i - (k : Fin t)) := by
  intro heq
  exact cycleGraph_ne_add_nat f hk1 hkt (i - (k : Fin t))
    (by simpa [sub_add_cancel] using heq.symm)

/-- For `5 ≤ t`, `f i` and `f (i + 2)` are non-adjacent. -/
theorem cycleGraph_not_adj_add_two (f : cycleGraph t ↪g G) (ht : 5 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i + 2)) := by
  open scoped Fin.NatCast in
  simpa using cycleGraph_not_adj_add_nat f (k := 2) (by omega) (by omega) i

/-- For `5 ≤ t`, `f i` and `f (i + 3)` are non-adjacent. -/
theorem cycleGraph_not_adj_add_three (f : cycleGraph t ↪g G) (ht : 5 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i + 3)) := by
  open scoped Fin.NatCast in
  simpa using cycleGraph_not_adj_add_nat f (k := 3) (by omega) (by omega) i

/-- For `5 ≤ t`, `f i` and `f (i - 2)` are non-adjacent. -/
theorem cycleGraph_not_adj_sub_two (f : cycleGraph t ↪g G) (ht : 5 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i - 2)) := by
  open scoped Fin.NatCast in
  simpa using cycleGraph_not_adj_sub_nat f (k := 2) (by omega) (by omega) i

/-- For `5 ≤ t`, `f i` and `f (i - 3)` are non-adjacent. -/
theorem cycleGraph_not_adj_sub_three (f : cycleGraph t ↪g G) (ht : 5 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i - 3)) := by
  open scoped Fin.NatCast in
  simpa using cycleGraph_not_adj_sub_nat f (k := 3) (by omega) (by omega) i

/-- For `5 ≤ t`, `f (i + 1)` and `f (i - 1)` are non-adjacent. -/
theorem cycleGraph_not_adj_add_one_sub_one (f : cycleGraph t ↪g G) (ht : 5 ≤ t) (i : Fin t) :
    ¬ G.Adj (f (i + 1)) (f (i - 1)) := by
  rw [show i + 1 = (i - 1) + 2 by open scoped Fin.CommRing in ring]
  exact fun h ↦ cycleGraph_not_adj_add_two f ht (i - 1) h.symm

/-- For `5 ≤ t`, `f 0` and `f 2` are non-adjacent. -/
theorem cycleGraph_not_adj_zero_two (f : cycleGraph t ↪g G) (ht : 5 ≤ t) : ¬ G.Adj (f 0) (f 2) := by
  simpa using cycleGraph_not_adj_add_two f ht 0

/-- For `5 ≤ t`, `f 0` and `f 3` are non-adjacent. -/
theorem cycleGraph_not_adj_zero_three (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 0) (f 3) := by
  simpa using cycleGraph_not_adj_add_three f ht 0

/-- For `5 ≤ t`, `f 0` and `f (-2)` are non-adjacent. -/
theorem cycleGraph_not_adj_zero_neg_two (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 0) (f (-2)) := by
  simpa using cycleGraph_not_adj_sub_two f ht 0

/-- For `5 ≤ t`, `f 0` and `f (-3)` are non-adjacent. -/
theorem cycleGraph_not_adj_zero_neg_three (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 0) (f (-3)) := by
  simpa using cycleGraph_not_adj_sub_three f ht 0

/-- For `5 ≤ t`, `f 1` and `f (-1)` are non-adjacent. -/
theorem cycleGraph_not_adj_one_neg_one (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 1) (f (-1)) := by
  simpa using cycleGraph_not_adj_add_one_sub_one f ht 0

/-- For `5 ≤ t`, `f 1` and `f (-2)` are non-adjacent. -/
theorem cycleGraph_not_adj_one_neg_two (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 1) (f (-2)) := by
  intro h
  exact cycleGraph_not_adj_add_three f ht (-2)
    (by simpa [show (-2 : Fin t) + 3 = 1 by open scoped Fin.CommRing in ring] using h.symm)

/-- For `5 ≤ t`, `f 1` and `f 3` are non-adjacent. -/
theorem cycleGraph_not_adj_one_three (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 1) (f 3) := by
  simpa [show (1 : Fin t) + 2 = 3 by open scoped Fin.CommRing in ring] using
    cycleGraph_not_adj_add_two f ht 1

/-- For `5 ≤ t`, `f 1` and `f 4` are non-adjacent. -/
theorem cycleGraph_not_adj_one_four (f : cycleGraph t ↪g G) (ht : 5 ≤ t) : ¬ G.Adj (f 1) (f 4) := by
  simpa [show (1 : Fin t) + 3 = 4 by open scoped Fin.CommRing in ring] using
    cycleGraph_not_adj_add_three f ht 1

/-- For `5 ≤ t`, `f 2` and `f 4` are non-adjacent. -/
theorem cycleGraph_not_adj_two_four (f : cycleGraph t ↪g G) (ht : 5 ≤ t) : ¬ G.Adj (f 2) (f 4) := by
  simpa [show (2 : Fin t) + 2 = 4 by open scoped Fin.CommRing in ring] using
    cycleGraph_not_adj_add_two f ht 2

/-- For `5 ≤ t`, `f 2` and `f (-1)` are non-adjacent. -/
theorem cycleGraph_not_adj_two_neg_one (f : cycleGraph t ↪g G) (ht : 5 ≤ t) :
    ¬ G.Adj (f 2) (f (-1)) := by
  intro h
  exact cycleGraph_not_adj_add_three f ht (-1)
    (by simpa [show (-1 : Fin t) + 3 = 2 by open scoped Fin.CommRing in ring] using h.symm)

/-- For `7 ≤ t`, `f i` and `f (i + 4)` are non-adjacent. -/
theorem cycleGraph_not_adj_add_four (f : cycleGraph t ↪g G) (ht : 7 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i + 4)) := by
  open scoped Fin.NatCast in
  simpa using cycleGraph_not_adj_add_nat f (k := 4) (by omega) (by omega) i

/-- For `7 ≤ t`, `f i` and `f (i - 4)` are non-adjacent. -/
theorem cycleGraph_not_adj_sub_four (f : cycleGraph t ↪g G) (ht : 7 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i - 4)) := by
  open scoped Fin.NatCast in
  simpa using cycleGraph_not_adj_sub_nat f (k := 4) (by omega) (by omega) i

/-- For `7 ≤ t`, `f 0` and `f 4` are non-adjacent. -/
theorem cycleGraph_not_adj_zero_four (f : cycleGraph t ↪g G) (ht : 7 ≤ t) :
    ¬ G.Adj (f 0) (f 4) := by
  simpa using cycleGraph_not_adj_add_four f ht 0

/-- For `7 ≤ t`, `f 3` and `f (-1)` are non-adjacent. -/
theorem cycleGraph_not_adj_three_neg_one (f : cycleGraph t ↪g G) (ht : 7 ≤ t) :
    ¬ G.Adj (f 3) (f (-1)) := by
  intro h
  exact cycleGraph_not_adj_add_four f ht (-1)
    (by simpa [show (-1 : Fin t) + 4 = 3 by open scoped Fin.CommRing in ring] using h.symm)

/-- For `7 ≤ t`, `f 4` and `f (-1)` are non-adjacent. -/
theorem cycleGraph_not_adj_four_neg_one (f : cycleGraph t ↪g G) (ht : 7 ≤ t) :
    ¬ G.Adj (f 4) (f (-1)) := by
  open scoped Fin.NatCast in
  intro h
  exact cycleGraph_not_adj_add_nat f (k := 5) (by omega) (by omega) (-1)
    (by simpa [show (-1 : Fin t) + 5 = 4 by open scoped Fin.CommRing in ring] using h.symm)

end DirectEmbedding

section ComplementEmbedding

variable {V : Type*} {G : SimpleGraph V} {t : ℕ} [NeZero t]

/-- Consecutive vertices `f i` and `f (i + 1)` are non-adjacent in `G` for an induced cycle
embedding into `Gᶜ` of length at least `3`. -/
theorem compl_cycleGraph_not_adj_add_one (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i + 1)) := by
  have h := cycleGraph_adj_add_one f ht i
  rw [compl_adj] at h
  exact h.2

/-- Consecutive vertices `f i` and `f (i - 1)` are non-adjacent in `G` for an induced cycle
embedding into `Gᶜ` of length at least `3`. -/
theorem compl_cycleGraph_not_adj_sub_one (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) (i : Fin t) :
    ¬ G.Adj (f i) (f (i - 1)) := by
  have h := cycleGraph_adj_sub_one f ht i
  rw [compl_adj] at h
  exact h.2

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f 0` and `f 1` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_zero_one (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f 0) (f 1) := by
  simpa using compl_cycleGraph_not_adj_add_one f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f 0` and `f (-1)` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_zero_neg_one (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f 0) (f (-1)) := by
  simpa using compl_cycleGraph_not_adj_sub_one f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f 1` and `f 2` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_one_two (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f 1) (f 2) := by
  simpa [show (1 : Fin t) + 1 = 2 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_not_adj_add_one f ht 1

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f 2` and `f 3` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_two_three (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f 2) (f 3) := by
  simpa [show (2 : Fin t) + 1 = 3 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_not_adj_add_one f ht 2

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f 3` and `f 4` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_three_four (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f 3) (f 4) := by
  simpa [show (3 : Fin t) + 1 = 4 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_not_adj_add_one f ht 3

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f (-1)` and `f (-2)` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_neg_one_neg_two (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f (-1)) (f (-2)) := by
  simpa [show (-1 : Fin t) - 1 = -2 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_not_adj_sub_one f ht (-1)

/-- For `f : cycleGraph t ↪g Gᶜ` and `t ≥ 3`, `f (-2)` and `f (-3)` are non-adjacent in `G`. -/
theorem compl_cycleGraph_not_adj_neg_two_neg_three (f : cycleGraph t ↪g Gᶜ) (ht : 3 ≤ t) :
    ¬ G.Adj (f (-2)) (f (-3)) := by
  simpa [show (-2 : Fin t) - 1 = -3 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_not_adj_sub_one f ht (-2)

private theorem adj_of_not_compl_adj_of_ne {u v : V}
    (hnc : ¬ Gᶜ.Adj u v) (hne : u ≠ v) : G.Adj u v := by
  rw [compl_adj, not_and, not_not] at hnc
  exact hnc hne

open scoped Fin.NatCast in
/-- Vertices at cyclic distance `k` (`2 ≤ k`, `k + 2 ≤ t`) along an induced cycle embedding into
`Gᶜ` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_add_nat (f : cycleGraph t ↪g Gᶜ) {k : ℕ} (hk2 : 2 ≤ k)
    (hkt : k + 2 ≤ t) (i : Fin t) : G.Adj (f i) (f (i + (k : Fin t))) :=
  adj_of_not_compl_adj_of_ne (cycleGraph_not_adj_add_nat f hk2 hkt i)
    (cycleGraph_ne_add_nat f (by omega) (by omega) i)

open scoped Fin.NatCast in
/-- Vertices at reverse cyclic distance `k` (`2 ≤ k`, `k + 2 ≤ t`) along an induced cycle
embedding into `Gᶜ` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_sub_nat (f : cycleGraph t ↪g Gᶜ) {k : ℕ} (hk2 : 2 ≤ k)
    (hkt : k + 2 ≤ t) (i : Fin t) : G.Adj (f i) (f (i - (k : Fin t))) :=
  adj_of_not_compl_adj_of_ne (cycleGraph_not_adj_sub_nat f hk2 hkt i)
    (cycleGraph_ne_sub_nat f (by omega) (by omega) i)

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f i` and `f (i + 2)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_add_two (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i + 2)) := by
  open scoped Fin.NatCast in
  simpa using compl_cycleGraph_adj_add_nat f (k := 2) (by omega) (by omega) i

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f i` and `f (i + 3)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_add_three (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i + 3)) := by
  open scoped Fin.NatCast in
  simpa using compl_cycleGraph_adj_add_nat f (k := 3) (by omega) (by omega) i

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f i` and `f (i - 2)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_sub_two (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i - 2)) := by
  open scoped Fin.NatCast in
  simpa using compl_cycleGraph_adj_sub_nat f (k := 2) (by omega) (by omega) i

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f i` and `f (i - 3)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_sub_three (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i - 3)) := by
  open scoped Fin.NatCast in
  simpa using compl_cycleGraph_adj_sub_nat f (k := 3) (by omega) (by omega) i

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f (i + 1)` and `f (i - 1)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_add_one_sub_one (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) (i : Fin t) :
    G.Adj (f (i + 1)) (f (i - 1)) := by
  rw [show i + 1 = (i - 1) + 2 by open scoped Fin.CommRing in ring]
  exact (compl_cycleGraph_adj_add_two f ht (i - 1)).symm

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 0` and `f 2` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_zero_two (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 0) (f 2) := by
  simpa using compl_cycleGraph_adj_add_two f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 0` and `f 3` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_zero_three (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 0) (f 3) := by
  simpa using compl_cycleGraph_adj_add_three f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 0` and `f (-2)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_zero_neg_two (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 0) (f (-2)) := by
  simpa using compl_cycleGraph_adj_sub_two f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 0` and `f (-3)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_zero_neg_three (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 0) (f (-3)) := by
  simpa using compl_cycleGraph_adj_sub_three f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 1` and `f (-1)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_one_neg_one (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 1) (f (-1)) := by
  simpa using compl_cycleGraph_adj_add_one_sub_one f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 1` and `f (-2)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_one_neg_two (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 1) (f (-2)) := by
  simpa [show (-2 : Fin t) + 3 = 1 by open scoped Fin.CommRing in ring] using
    (compl_cycleGraph_adj_add_three f ht (-2)).symm

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 1` and `f 3` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_one_three (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 1) (f 3) := by
  simpa [show (1 : Fin t) + 2 = 3 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_adj_add_two f ht 1

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 1` and `f 4` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_one_four (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 1) (f 4) := by
  simpa [show (1 : Fin t) + 3 = 4 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_adj_add_three f ht 1

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 2` and `f 4` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_two_four (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 2) (f 4) := by
  simpa [show (2 : Fin t) + 2 = 4 by open scoped Fin.CommRing in ring] using
    compl_cycleGraph_adj_add_two f ht 2

/-- For `f : cycleGraph t ↪g Gᶜ` and `5 ≤ t`, `f 2` and `f (-1)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_two_neg_one (f : cycleGraph t ↪g Gᶜ) (ht : 5 ≤ t) :
    G.Adj (f 2) (f (-1)) := by
  simpa [show (-1 : Fin t) + 3 = 2 by open scoped Fin.CommRing in ring] using
    (compl_cycleGraph_adj_add_three f ht (-1)).symm

/-- For `f : cycleGraph t ↪g Gᶜ` and `7 ≤ t`, `f i` and `f (i + 4)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_add_four (f : cycleGraph t ↪g Gᶜ) (ht : 7 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i + 4)) := by
  open scoped Fin.NatCast in
  simpa using compl_cycleGraph_adj_add_nat f (k := 4) (by omega) (by omega) i

/-- For `f : cycleGraph t ↪g Gᶜ` and `7 ≤ t`, `f i` and `f (i - 4)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_sub_four (f : cycleGraph t ↪g Gᶜ) (ht : 7 ≤ t) (i : Fin t) :
    G.Adj (f i) (f (i - 4)) := by
  open scoped Fin.NatCast in
  simpa using compl_cycleGraph_adj_sub_nat f (k := 4) (by omega) (by omega) i

/-- For `f : cycleGraph t ↪g Gᶜ` and `7 ≤ t`, `f 0` and `f 4` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_zero_four (f : cycleGraph t ↪g Gᶜ) (ht : 7 ≤ t) :
    G.Adj (f 0) (f 4) := by
  simpa using compl_cycleGraph_adj_add_four f ht 0

/-- For `f : cycleGraph t ↪g Gᶜ` and `7 ≤ t`, `f 3` and `f (-1)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_three_neg_one (f : cycleGraph t ↪g Gᶜ) (ht : 7 ≤ t) :
    G.Adj (f 3) (f (-1)) := by
  simpa [show (-1 : Fin t) + 4 = 3 by open scoped Fin.CommRing in ring] using
    (compl_cycleGraph_adj_add_four f ht (-1)).symm

/-- For `f : cycleGraph t ↪g Gᶜ` and `7 ≤ t`, `f 4` and `f (-1)` are adjacent in `G`. -/
theorem compl_cycleGraph_adj_four_neg_one (f : cycleGraph t ↪g Gᶜ) (ht : 7 ≤ t) :
    G.Adj (f 4) (f (-1)) := by
  open scoped Fin.NatCast in
  have h := compl_cycleGraph_adj_add_nat f (k := 5) (by omega) (by omega) (-1)
  simpa [show (-1 : Fin t) + 5 = 4 by open scoped Fin.CommRing in ring] using h.symm

end ComplementEmbedding

/-! ### Prime-power divisor and factorization helpers -/

section GeneralFactorization

/-- For divisors `m₁, m₂` of a nonzero `n`, `n ∣ m₁ * m₂` holds if and only if the exponent sums
at every prime factor of `n` are at least `n.factorization p`. -/
theorem dvd_mul_iff_forall_factorization_le {n m₁ m₂ : ℕ} (hn : n ≠ 0)
    (hm₁ : m₁ ∣ n) (hm₂ : m₂ ∣ n) :
    n ∣ m₁ * m₂ ↔
      ∀ p ∈ n.primeFactors, n.factorization p ≤ m₁.factorization p + m₂.factorization p := by
  have hm₁0 : m₁ ≠ 0 := ne_zero_of_dvd_ne_zero hn hm₁
  have hm₂0 : m₂ ≠ 0 := ne_zero_of_dvd_ne_zero hn hm₂
  rw [← Nat.factorization_le_iff_dvd hn (mul_ne_zero hm₁0 hm₂0), Nat.factorization_mul hm₁0 hm₂0,
    Finsupp.le_def]
  refine ⟨fun h p _ ↦ h p, fun h p ↦ ?_⟩
  by_cases hp : p ∈ n.primeFactors
  · exact h p hp
  · have h0 : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [h0]

/-- Two divisors of a nonzero `n` that agree on the factorization of every prime factor of `n`
are equal. -/
theorem eq_of_dvd_of_forall_factorization_eq {n m₁ m₂ : ℕ} (hn : n ≠ 0)
    (hm₁ : m₁ ∣ n) (hm₂ : m₂ ∣ n)
    (h : ∀ p ∈ n.primeFactors, m₁.factorization p = m₂.factorization p) :
    m₁ = m₂ := by
  have hm₁0 : m₁ ≠ 0 := ne_zero_of_dvd_ne_zero hn hm₁
  have hm₂0 : m₂ ≠ 0 := ne_zero_of_dvd_ne_zero hn hm₂
  refine Nat.eq_of_factorization_eq hm₁0 hm₂0 fun p ↦ ?_
  by_cases hp : p ∈ n.primeFactors
  · exact h p hp
  · have hn0 : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    have hle₁ := (Nat.factorization_le_iff_dvd hm₁0 hn).mpr hm₁ p
    have hle₂ := (Nat.factorization_le_iff_dvd hm₂0 hn).mpr hm₂ p
    omega

/-- A divisor `m` of a nonzero `n` satisfies `1 < m` if and only if some prime factor of `n`
has positive multiplicity in `m`. -/
theorem one_lt_iff_exists_factorization_pos_of_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ∣ n) :
    1 < m ↔ ∃ p ∈ n.primeFactors, 0 < m.factorization p := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hm
  refine ⟨fun hlt ↦ ?_, fun ⟨p, _, hp⟩ ↦ ?_⟩
  · refine ⟨m.minFac,
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hlt.ne', (Nat.minFac_dvd m).trans hm, hn⟩, ?_⟩
    exact (Nat.minFac_prime hlt.ne').factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
  · have hm1 : m ≠ 1 := by
      rintro rfl
      simp at hp
    omega

/-- A divisor `m` of a nonzero `n` satisfies `m < n` if and only if some prime factor of `n` has
strictly smaller multiplicity in `m` than in `n`. -/
theorem lt_iff_exists_factorization_lt_of_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ∣ n) :
    m < n ↔ ∃ p ∈ n.primeFactors, m.factorization p < n.factorization p := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hm
  refine ⟨fun hlt ↦ ?_, fun ⟨p, _, hp⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := Nat.exists_factorization_lt_of_lt hm0 hlt
    refine ⟨p, ?_, hp⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  · have hne : m ≠ n := by
      rintro rfl
      exact lt_irrefl _ hp
    exact lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm) hne

end GeneralFactorization

section FinPrimePowProd

/-- A finite product of powers of primes is nonzero. -/
theorem prod_prime_pow_ne_zero {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (α : Fin k → ℕ) : (∏ i, p i ^ α i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (α i) (hp i).ne_zero

/-- The multiplicity of `p j` in `∏ i, p i ^ α i` for pairwise distinct primes `p i` is `α j`. -/
theorem factorization_prod_prime_pow {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (α : Fin k → ℕ) (j : Fin k) :
    (∏ i, p i ^ α i).factorization (p j) = α j := by
  rw [Nat.factorization_prod_apply (fun i _ ↦ pow_ne_zero (α i) (hp i).ne_zero)]
  simp only [Nat.Prime.factorization_pow (hp _), Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) hij
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Any natural number outside the image of `p` has multiplicity `0` in `∏ i, p i ^ α i`. -/
theorem factorization_prod_prime_pow_eq_zero_of_not_mem {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (α : Fin k → ℕ) {q : ℕ} (hq : ∀ i, q ≠ p i) :
    (∏ i, p i ^ α i).factorization q = 0 := by
  rw [Nat.factorization_prod_apply (fun i _ ↦ pow_ne_zero (α i) (hp i).ne_zero)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [(hp i).factorization_pow, (hq i).symm]

/-- When all exponents are at least `1`, the prime factors of `∏ i, p i ^ α i` are the primes
`p i`. -/
theorem primeFactors_prod_prime_pow {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    {α : Fin k → ℕ} (hα : ∀ i, 1 ≤ α i) :
    (∏ i, p i ^ α i).primeFactors = Finset.univ.image p := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,
    Nat.factorization_prod_apply (fun i _ ↦ pow_ne_zero (α i) (hp i).ne_zero)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hne
    by_contra! hnot
    refine hne (Finset.sum_eq_zero fun i _ ↦ ?_)
    simp [(hp i).factorization_pow, hnot i]
  · rintro ⟨i, rfl⟩
    refine ne_of_gt (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩)
    rw [(hp i).factorization_pow, Finsupp.single_eq_same]
    exact hα i

/-- Each `p j` belongs to the prime factors of `∏ i, p i ^ α i` when `1 ≤ α j`. -/
theorem mem_primeFactors_prod_prime_pow {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    {α : Fin k → ℕ} (hα : ∀ i, 1 ≤ α i) (j : Fin k) :
    p j ∈ (∏ i, p i ^ α i).primeFactors := by
  rw [primeFactors_prod_prime_pow hp hα]
  exact Finset.mem_image_of_mem p (Finset.mem_univ j)

/-- For `k` pairwise distinct primes with positive exponents, `∏ i, p i ^ α i` has exactly `k`
prime factors. -/
theorem card_primeFactors_prod_prime_pow {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {α : Fin k → ℕ} (hα : ∀ i, 1 ≤ α i) :
    (∏ i, p i ^ α i).primeFactors.card = k := by
  rw [primeFactors_prod_prime_pow hp hα, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

/-- Pointwise inequality of exponents implies divisibility of prime-power products. -/
theorem dvd_prod_prime_pow_of_le {k : ℕ} (p : Fin k → ℕ) {e α : Fin k → ℕ}
    (hle : ∀ i, e i ≤ α i) :
    ∏ i, p i ^ e i ∣ ∏ i, p i ^ α i :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow (p i) (hle i)

/-- Divisibility between two products over the same injective family of primes holds if and only
if every exponent on the left is at most the corresponding exponent on the right. -/
theorem prod_prime_pow_dvd_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (e α : Fin k → ℕ) :
    ∏ i, p i ^ e i ∣ ∏ i, p i ^ α i ↔ ∀ i, e i ≤ α i := by
  refine ⟨fun hdvd i ↦ ?_, dvd_prod_prime_pow_of_le p⟩
  have hle := (Nat.factorization_le_iff_dvd (prod_prime_pow_ne_zero hp e)
    (prod_prime_pow_ne_zero hp α)).mpr hdvd (p i)
  rwa [factorization_prod_prime_pow hp hinj e i, factorization_prod_prime_pow hp hinj α i] at hle

/-- Two products over the same injective family of primes are equal if and only if their
exponent tuples agree everywhere. -/
theorem prod_prime_pow_eq_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (e α : Fin k → ℕ) :
    ∏ i, p i ^ e i = ∏ i, p i ^ α i ↔ ∀ i, e i = α i := by
  refine ⟨fun heq i ↦ ?_, fun heq ↦ Finset.prod_congr rfl fun i _ ↦ by rw [heq i]⟩
  exact Nat.le_antisymm
    ((prod_prime_pow_dvd_iff hp hinj e α).mp heq.dvd i)
    ((prod_prime_pow_dvd_iff hp hinj α e).mp heq.symm.dvd i)

/-- If `e i ≤ α i` for every `i` and `e j < α j` for some `j`, then
`∏ i, p i ^ e i < ∏ i, p i ^ α i`. -/
theorem prod_prime_pow_lt_of_le_of_lt {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {e α : Fin k → ℕ} (hle : ∀ i, e i ≤ α i) {j : Fin k}
    (hlt : e j < α j) :
    ∏ i, p i ^ e i < ∏ i, p i ^ α i := by
  refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_prime_pow_ne_zero hp α))
    (dvd_prod_prime_pow_of_le p hle)) ?_
  intro heq
  have hjj := (prod_prime_pow_eq_iff hp hinj e α).mp heq j
  omega

/-- A prime-power product is strictly greater than `1` whenever at least one exponent is
positive. -/
theorem one_lt_prod_prime_pow_of_pos {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    {e : Fin k → ℕ} {j : Fin k} (hj : 0 < e j) :
    1 < ∏ i, p i ^ e i := by
  have hdvd : p j ^ e j ∣ ∏ i, p i ^ e i := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have h1 : 1 < p j ^ e j := one_lt_pow₀ (hp j).one_lt (by omega)
  exact h1.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_prime_pow_ne_zero hp e)) hdvd)

/-- Divisibility of a product of two prime-power products by `∏ i, p i ^ α i` holds if and only
if `α i ≤ e₁ i + e₂ i` for every index `i`. -/
theorem prod_prime_pow_dvd_mul_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (α e₁ e₂ : Fin k → ℕ) :
    (∏ i, p i ^ α i) ∣ (∏ i, p i ^ e₁ i) * (∏ i, p i ^ e₂ i) ↔ ∀ i, α i ≤ e₁ i + e₂ i := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  exact prod_prime_pow_dvd_iff hp hinj α (fun i ↦ e₁ i + e₂ i)

/-- Every divisor of `∏ i, p i ^ α i` is of the form `∏ i, p i ^ e i` with `e i ≤ α i`. -/
theorem exists_exponents_of_dvd_prod_prime_pow {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (α : Fin k → ℕ) {m : ℕ}
    (hm : m ∣ ∏ i, p i ^ α i) :
    ∃ e : Fin k → ℕ, (∀ i, e i ≤ α i) ∧ m = ∏ i, p i ^ e i := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero (prod_prime_pow_ne_zero hp α) hm
  let e : Fin k → ℕ := fun i ↦ m.factorization (p i)
  have hle_all := (Nat.factorization_le_iff_dvd hm0 (prod_prime_pow_ne_zero hp α)).mpr hm
  refine ⟨e, fun i ↦ ?_, ?_⟩
  · simpa [e, factorization_prod_prime_pow hp hinj α i] using hle_all (p i)
  · refine Nat.eq_of_factorization_eq hm0 (prod_prime_pow_ne_zero hp e) fun q ↦ ?_
    by_cases hq : ∃ i, q = p i
    · obtain ⟨i, rfl⟩ := hq
      rw [factorization_prod_prime_pow hp hinj e i]
    · push Not at hq
      have hmq := hle_all q
      rw [factorization_prod_prime_pow_eq_zero_of_not_mem hp α hq] at hmq
      rw [factorization_prod_prime_pow_eq_zero_of_not_mem hp e hq]
      omega

end FinPrimePowProd

section TwoThreeFourPrimes

private lemma fin2_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∀ i : Fin 2, (fun | (0 : Fin 2) => p | 1 => q) i |>.Prime := fun i ↦ by
  fin_cases i <;> assumption

private lemma fin2_inj {p q : ℕ} (hpq : p ≠ q) :
    Function.Injective (fun | (0 : Fin 2) => p | 1 => q) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma fin3_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    ∀ i : Fin 3, (fun | (0 : Fin 3) => p | 1 => q | 2 => r) i |>.Prime := fun i ↦ by
  fin_cases i <;> assumption

private lemma fin3_inj {p q r : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Injective (fun | (0 : Fin 3) => p | 1 => q | 2 => r) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma fin4_prime {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime) :
    ∀ i : Fin 4, (fun | (0 : Fin 4) => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄) i |>.Prime :=
  fun i ↦ by fin_cases i <;> assumption

private lemma fin4_inj {p₁ p₂ p₃ p₄ : ℕ}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    Function.Injective (fun | (0 : Fin 4) => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- Every divisor of `p ^ α * q ^ β` (for distinct primes `p, q`) has the form `p ^ a * q ^ b`
with `a ≤ α` and `b ≤ β`. -/
theorem exists_exponents_of_dvd_prime_pow_mul {p q α β m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hm : m ∣ p ^ α * q ^ β) :
    ∃ a b : ℕ, a ≤ α ∧ b ≤ β ∧ m = p ^ a * q ^ b := by
  have hm' : m ∣ ∏ i : Fin 2, (fun | 0 => p | 1 => q) i ^ (fun | 0 => α | 1 => β) i := by
    simpa [Fin.prod_univ_two] using hm
  obtain ⟨e, he, hmeq⟩ :=
    exists_exponents_of_dvd_prod_prime_pow (fin2_prime hp hq) (fin2_inj hpq) _ hm'
  exact ⟨e 0, e 1, he 0, he 1, by simpa [Fin.prod_univ_two] using hmeq⟩

/-- Divisibility between products of powers of two distinct primes `p, q`. -/
theorem prime_pow_mul_dvd_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a₁ b₁ a₂ b₂ : ℕ) :
    p ^ a₁ * q ^ b₁ ∣ p ^ a₂ * q ^ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  have hiff := prod_prime_pow_dvd_iff (fin2_prime hp hq) (fin2_inj hpq)
    (fun | 0 => a₁ | 1 => b₁) (fun | 0 => a₂ | 1 => b₂)
  simpa [Fin.prod_univ_two, Fin.forall_fin_two] using hiff

/-- Equality between products of powers of two distinct primes `p, q`. -/
theorem prime_pow_mul_eq_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a₁ b₁ a₂ b₂ : ℕ) :
    p ^ a₁ * q ^ b₁ = p ^ a₂ * q ^ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  have hiff := prod_prime_pow_eq_iff (fin2_prime hp hq) (fin2_inj hpq)
    (fun | 0 => a₁ | 1 => b₁) (fun | 0 => a₂ | 1 => b₂)
  simpa [Fin.prod_univ_two, Fin.forall_fin_two] using hiff

/-- Characterization of `p ^ α * q ^ β ∣ (p ^ a₁ * q ^ b₁) * (p ^ a₂ * q ^ b₂)` for distinct
primes `p, q`. -/
theorem prime_pow_mul_dvd_mul_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (α β a₁ b₁ a₂ b₂ : ℕ) :
    p ^ α * q ^ β ∣ (p ^ a₁ * q ^ b₁) * (p ^ a₂ * q ^ b₂) ↔ α ≤ a₁ + a₂ ∧ β ≤ b₁ + b₂ := by
  have hiff := prod_prime_pow_dvd_mul_iff (fin2_prime hp hq) (fin2_inj hpq)
    (fun | 0 => α | 1 => β) (fun | 0 => a₁ | 1 => b₁) (fun | 0 => a₂ | 1 => b₂)
  simpa [Fin.prod_univ_two, Fin.forall_fin_two] using hiff

/-- Every divisor of `p ^ α * q * r` (for pairwise distinct primes `p, q, r`) has the form
`p ^ a * q ^ b * r ^ c` with `a ≤ α`, `b ≤ 1`, and `c ≤ 1`. -/
theorem exists_exponents_of_dvd_prime_pow_mul_prime_mul_prime {p q r α m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hm : m ∣ p ^ α * q * r) :
    ∃ a b c : ℕ, a ≤ α ∧ b ≤ 1 ∧ c ≤ 1 ∧ m = p ^ a * q ^ b * r ^ c := by
  have hm' : m ∣ ∏ i : Fin 3,
      (fun | 0 => p | 1 => q | 2 => r) i ^ (fun | 0 => α | 1 => 1 | 2 => 1) i := by
    simpa [Fin.prod_univ_three] using hm
  obtain ⟨e, he, hmeq⟩ :=
    exists_exponents_of_dvd_prod_prime_pow (fin3_prime hp hq hr) (fin3_inj hpq hpr hqr) _ hm'
  exact ⟨e 0, e 1, e 2, he 0, he 1, he 2, by simpa [Fin.prod_univ_three] using hmeq⟩

/-- Characterization of divisibility of a product by `p ^ α * q ^ β * r ^ γ` for pairwise
distinct primes `p, q, r`. -/
theorem three_prime_pows_dvd_mul_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (α β γ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    p ^ α * q ^ β * r ^ γ ∣ (p ^ a₁ * q ^ b₁ * r ^ c₁) * (p ^ a₂ * q ^ b₂ * r ^ c₂) ↔
      α ≤ a₁ + a₂ ∧ β ≤ b₁ + b₂ ∧ γ ≤ c₁ + c₂ := by
  have hiff := prod_prime_pow_dvd_mul_iff (fin3_prime hp hq hr) (fin3_inj hpq hpr hqr)
    (fun | 0 => α | 1 => β | 2 => γ)
    (fun | 0 => a₁ | 1 => b₁ | 2 => c₁)
    (fun | 0 => a₂ | 1 => b₂ | 2 => c₂)
  simpa [Fin.prod_univ_three, Fin.forall_fin_succ, and_assoc] using hiff

/-- Characterization of `p ^ α * q * r ∣ (p ^ a₁ * q ^ b₁ * r ^ c₁) * (p ^ a₂ * q ^ b₂ * r ^ c₂)`
for pairwise distinct primes `p, q, r`. -/
theorem prime_pow_mul_two_primes_dvd_mul_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (α a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    p ^ α * q * r ∣ (p ^ a₁ * q ^ b₁ * r ^ c₁) * (p ^ a₂ * q ^ b₂ * r ^ c₂) ↔
      α ≤ a₁ + a₂ ∧ 1 ≤ b₁ + b₂ ∧ 1 ≤ c₁ + c₂ := by
  simpa using three_prime_pows_dvd_mul_iff hp hq hr hpq hpr hqr α 1 1 a₁ b₁ c₁ a₂ b₂ c₂

/-- Every divisor of `p₁ * p₂ * p₃ * p₄` (for pairwise distinct primes) has the form
`p₁ ^ b₁ * p₂ ^ b₂ * p₃ ^ b₃ * p₄ ^ b₄` with `b₁, b₂, b₃, b₄ ≤ 1`. -/
theorem exists_exponents_of_dvd_four_primes {p₁ p₂ p₃ p₄ m : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (hm : m ∣ p₁ * p₂ * p₃ * p₄) :
    ∃ b₁ b₂ b₃ b₄ : ℕ,
      b₁ ≤ 1 ∧ b₂ ≤ 1 ∧ b₃ ≤ 1 ∧ b₄ ≤ 1 ∧ m = p₁ ^ b₁ * p₂ ^ b₂ * p₃ ^ b₃ * p₄ ^ b₄ := by
  have hm' : m ∣ ∏ i : Fin 4,
      (fun | 0 => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄) i ^
        (fun | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1) i := by
    simpa [Fin.prod_univ_four, mul_assoc] using hm
  obtain ⟨e, he, hmeq⟩ := exists_exponents_of_dvd_prod_prime_pow
    (fin4_prime h₁ h₂ h₃ h₄) (fin4_inj h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄) _ hm'
  exact ⟨e 0, e 1, e 2, e 3, he 0, he 1, he 2, he 3,
    by simpa [Fin.prod_univ_four, mul_assoc] using hmeq⟩

/-- Characterization of divisibility of a product by `p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄`
for pairwise distinct primes. -/
theorem four_prime_pows_dvd_mul_iff {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (α₁ α₂ α₃ α₄ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ) :
    p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄ ∣
        (p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ * p₄ ^ a₄) *
          (p₁ ^ b₁ * p₂ ^ b₂ * p₃ ^ b₃ * p₄ ^ b₄) ↔
      α₁ ≤ a₁ + b₁ ∧ α₂ ≤ a₂ + b₂ ∧ α₃ ≤ a₃ + b₃ ∧ α₄ ≤ a₄ + b₄ := by
  have hiff := prod_prime_pow_dvd_mul_iff
    (fin4_prime h₁ h₂ h₃ h₄) (fin4_inj h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄)
    (fun | 0 => α₁ | 1 => α₂ | 2 => α₃ | 3 => α₄)
    (fun | 0 => a₁ | 1 => a₂ | 2 => a₃ | 3 => a₄)
    (fun | 0 => b₁ | 1 => b₂ | 2 => b₃ | 3 => b₄)
  simpa [Fin.prod_univ_four, mul_assoc, Fin.forall_fin_succ, and_assoc] using hiff

/-- Characterization of `p₁ * p₂ * p₃ * p₄ ∣ (p₁^a₁ * p₂^a₂ * p₃^a₃ * p₄^a₄) *
(p₁^b₁ * p₂^b₂ * p₃^b₃ * p₄^b₄)` for pairwise distinct primes. -/
theorem four_primes_dvd_mul_iff {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ) :
    p₁ * p₂ * p₃ * p₄ ∣
        (p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ * p₄ ^ a₄) *
          (p₁ ^ b₁ * p₂ ^ b₂ * p₃ ^ b₃ * p₄ ^ b₄) ↔
      1 ≤ a₁ + b₁ ∧ 1 ≤ a₂ + b₂ ∧ 1 ≤ a₃ + b₃ ∧ 1 ≤ a₄ + b₄ := by
  simpa using four_prime_pows_dvd_mul_iff h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
    1 1 1 1 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄

end TwoThreeFourPrimes

end Papers.arxiv_2108_12260
