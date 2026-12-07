module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron M. Adin, Yuval Roichman, "On characters
   of wreath products", arXiv:2107.11899, https://arxiv.org/abs/2107.11899, DOI:
   https://doi.org/10.5070/c62257894. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.RimHookRemoval
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Row-Color Sequences, Permutation Invariance, Transposition Parity, and $r$-Sign

This module formalizes the row-color sequence $a^{(k)}(\lambda)$, its permutation invariance for
partitions with empty $r$-core, the $r$-inversion sign $\mathrm{sign}_r^{(k)}(\lambda)$,
transposition parity, and the $k$-independence of $\mathrm{sign}_r(\lambda)$ from Section 3 of
Adin and Roichman, *On characters of wreath products*.

## Main declarations

- `Papers.arxiv_2107_11899.HasEmptyCore`: predicate asserting that a Young diagram has empty
  $r$-core in the James–Kerber $r$-abacus decomposition.
- `Papers.arxiv_2107_11899.rowColorSeq`, `Papers.arxiv_2107_11899.rowColorSeq_succ`: length-$k$
  row-color sequence $a^{(k)}(\lambda)$ and its $(k + 1)$-row recurrence.
- `Papers.arxiv_2107_11899.listInvCount`, `Papers.arxiv_2107_11899.rInvNum`,
  `Papers.arxiv_2107_11899.rSignK`, `Papers.arxiv_2107_11899.rSign`: $r$-inversion count
  $\mathrm{inv}_r^{(k)}(\lambda)$, padded $r$-sign $\mathrm{sign}_r^{(k)}(\lambda)$, and
  $k$-independent $r$-sign $\mathrm{sign}_r(\lambda)$.
- `Papers.arxiv_2107_11899.cyclicShiftLeft`,
  `Papers.arxiv_2107_11899.even_listInvCount_add_cyclicShiftLeft_iff`,
  `Papers.arxiv_2107_11899.perm_rowColorSeq_of_hasEmptyCore`: cyclic shift inversion parity and
  permutation invariance of $a^{(k)}(\lambda)$ for partitions with empty $r$-core.
- `Papers.arxiv_2107_11899.IsDistinctSwap`, `Papers.arxiv_2107_11899.IsDistinctAdjSwap`,
  `Papers.arxiv_2107_11899.AdjSwapPathLen`, `Papers.arxiv_2107_11899.SwapPathLen`,
  `Papers.arxiv_2107_11899.neg_one_pow_eq_of_adjSwapPathLen`,
  `Papers.arxiv_2107_11899.neg_one_pow_eq_of_swapPathLen_nodup`,
  `Papers.arxiv_2107_11899.counterexample_distinctSwap_parity`: transposition path parity and
  sharpness counterexample.
- `Papers.arxiv_2107_11899.rSignK_succ`, `Papers.arxiv_2107_11899.rSignK_eq_rSign`:
  $k$-independence of $\mathrm{sign}_r^{(k)}(\lambda)$ for $k \ge \lambda'_0$.

## Source correspondence

Source file: `main.tex` (Section 3)

- `\label{def.a_sequence}`: `Papers.arxiv_2107_11899.rowColorSeq`,
  `Papers.arxiv_2107_11899.rowColorSeq_def`, `Papers.arxiv_2107_11899.rowColorSeq_succ`.
- `\label{t:permutation}`: `Papers.arxiv_2107_11899.perm_rowColorSeq_of_hasEmptyCore`.
- `\label{ex:color_sequence}`: `Papers.arxiv_2107_11899.exampleDiag55431`,
  `Papers.arxiv_2107_11899.hasEmptyCore_exampleDiag55431`,
  `Papers.arxiv_2107_11899.rowColorSeq_exampleDiag55431`,
  `Papers.arxiv_2107_11899.rowColorSeq_bot_five`,
  `Papers.arxiv_2107_11899.perm_rowColorSeq_exampleDiag55431`.
- `\label{def.inv_r}`: `Papers.arxiv_2107_11899.listInvCount`,
  `Papers.arxiv_2107_11899.rInvNum`, `Papers.arxiv_2107_11899.rSignK`,
  `Papers.arxiv_2107_11899.rSignK_eq_neg_one_zpow`.
- `\label{t:count_transpositions}`: `Papers.arxiv_2107_11899.IsDistinctSwap`,
  `Papers.arxiv_2107_11899.IsDistinctAdjSwap`,
  `Papers.arxiv_2107_11899.neg_one_pow_eq_of_adjSwapPathLen`,
  `Papers.arxiv_2107_11899.neg_one_pow_eq_of_swapPathLen_nodup`,
  `Papers.arxiv_2107_11899.counterexample_distinctSwap_parity`.
- `\label{t:sign_independent_of_k}`: `Papers.arxiv_2107_11899.rSignK_succ`,
  `Papers.arxiv_2107_11899.rSign`, `Papers.arxiv_2107_11899.rSignK_eq_rSign`.

## Formalization Notes

- Observation (`\label{t:count_transpositions}`, `arXiv:2107.11899v3`, Section 3): the text states
  that $\mathrm{sign}_r^{(k)}(\lambda) = -1$ if and only if some (equivalently, each) sequence of
  transpositions switching distinct values from $a^{(k)}(\lambda)$ to $a^{(k)}(\varnothing)$ has
  odd length. When $a^{(k)}(\lambda)$ has repeated entries ($k > r$), non-adjacent transpositions
  of distinct values can change the inversion count by an even integer: for instance, for $r = 2$,
  $\lambda = (3, 1) \vdash 4$ (which has empty $2$-core), and $k = 3$, one has
  $a^{(3)}(\lambda) = (1, 0, 0)$ and $a^{(3)}(\varnothing) = (0, 1, 0)$ with
  $\mathrm{sign}_2^{(3)}(\lambda) = -1$, yet $(1, 0, 0) \mapsto (0, 0, 1) \mapsto (0, 1, 0)$ has
  length $2$ (even) while $(1, 0, 0) \mapsto (0, 1, 0)$ has length $1$ (odd). The statement holds
  unconditionally for **adjacent** transpositions of distinct values (`IsDistinctAdjSwap`, which
  is all that is needed for `rSignK_succ` and `rSign_eq_neg_one_pow_rowColorDist`) and for
  arbitrary distinct-value transpositions when the word has pairwise distinct entries (`Nodup`).
-/

@[expose] public section

namespace Papers.arxiv_2107_11899

/-! ### Empty $r$-core predicate and row-color sequences -/

/-- A Young diagram `lam` has an **empty $r$-core** ($0 < r$) when the $r$-core component of its
James–Kerber $r$-abacus decomposition `YoungDiagram.pCoreQuotientEquiv` is $\bot$. -/
def HasEmptyCore (r : ℕ) (lam : YoungDiagram) : Prop :=
  ∃ hr : 0 < r, ((lam.pCoreQuotientEquiv r hr).1 : YoungDiagram) = ⊥

/-- Unfolding characterization of `HasEmptyCore`. -/
theorem hasEmptyCore_iff (r : ℕ) (lam : YoungDiagram) :
    HasEmptyCore r lam ↔ ∃ hr : 0 < r, ((lam.pCoreQuotientEquiv r hr).1 : YoungDiagram) = ⊥ :=
  Iff.rfl

/-- For every $0 < r$, the empty Young diagram $\bot$ has an empty $r$-core. -/
theorem hasEmptyCore_bot {r : ℕ} (hr : 0 < r) : HasEmptyCore r ⊥ := by
  refine ⟨hr, ?_⟩
  have heq : (⊥ : YoungDiagram).pCoreQuotientEquiv r hr =
      (⟨⊥, YoungDiagram.isCore_bot r⟩, fun _ : Fin r ↦ ⊥) := by
    rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
    exact ⟨(⊥ : YoungDiagram).pAbacusCharge r hr,
      fun j ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore r hr
        (YoungDiagram.isCore_bot r) j,
      fun j ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore r hr
        (YoungDiagram.isCore_bot r) j⟩
  exact congrArg (fun x ↦ (x.1 : YoungDiagram)) heq

/-- The length-$k$ **row-color sequence** $a^{(k)}(\lambda)$ of a Young diagram `lam` modulo $r$,
whose $i$-th entry ($0 \le i < k$) is $(\lambda_i + (k - 1 - i)) \bmod r$. -/
def rowColorSeq (r k : ℕ) (lam : YoungDiagram) : List ℕ :=
  List.ofFn fun i : Fin k ↦ (lam.rowLen i + (k - 1 - i)) % r

/-- Definitional formula for `rowColorSeq`. -/
theorem rowColorSeq_def (r k : ℕ) (lam : YoungDiagram) :
    rowColorSeq r k lam = List.ofFn fun i : Fin k ↦ (lam.rowLen i + (k - 1 - i)) % r := rfl

/-- The row-color sequence `rowColorSeq r k lam` has length $k$. -/
@[simp, grind =]
theorem length_rowColorSeq (r k : ℕ) (lam : YoungDiagram) :
    (rowColorSeq r k lam).length = k := List.length_ofFn

/-- For $i < k$, the $i$-th entry of `rowColorSeq r k lam` is
$(\lambda_i + (k - 1 - i)) \bmod r$. -/
@[simp, grind =]
theorem getElem_rowColorSeq (r k : ℕ) (lam : YoungDiagram) (i : ℕ)
    (hi : i < (rowColorSeq r k lam).length) :
    (rowColorSeq r k lam)[i] = (lam.rowLen i + (k - 1 - i)) % r := by simp [rowColorSeq]

/-- At $k = 0$, the row-color sequence `rowColorSeq r 0 lam` is empty. -/
@[simp, grind =]
theorem rowColorSeq_zero (r : ℕ) (lam : YoungDiagram) : rowColorSeq r 0 lam = [] := rfl

/-- Appending an extra zero row ($k \mapsto k + 1$, for $\lambda'_0 \le k$ and $0 < r$) shifts
every entry of $a^{(k)}(\lambda)$ by $+1 \pmod r$ and appends $0$. -/
theorem rowColorSeq_succ {r k : ℕ} (_hr : 0 < r) {lam : YoungDiagram} (hk : lam.colLen 0 ≤ k) :
    rowColorSeq r (k + 1) lam = (rowColorSeq r k lam).map (fun x ↦ (x + 1) % r) ++ [0] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_rowColorSeq] at hi₁; rw [getElem_rowColorSeq]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₁) with hik | rfl
  · rw [List.getElem_append_left (by simp [hik]), List.getElem_map, getElem_rowColorSeq]
    have hsub : k + 1 - 1 - i = k - 1 - i + 1 := by omega
    rw [hsub, ← add_assoc, Nat.mod_add_mod]
  · rw [List.getElem_append_right (by simp), YoungDiagram.rowLen_eq_zero_of_colLen_le hk]
    simp [Nat.zero_mod]

/-- The benchmark Young diagram $\lambda = (5, 5, 4, 3, 1) \vdash 18$ with empty $3$-core. -/
def exampleDiag55431 : YoungDiagram := YoungDiagram.ofRowLensFin ![5, 5, 4, 3, 1] (by decide)

@[simp]
private theorem rowLen_exampleDiag55431 (i : ℕ) :
    exampleDiag55431.rowLen i =
      if hi : i < 5 then (![5, 5, 4, 3, 1] : Fin 5 → ℕ) ⟨i, hi⟩ else 0 := by
  by_cases hi : i < 5
  · rw [dite_eq_left hi]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [dite_eq_right hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

/-- First column length $\lambda'_0 = 5$ of the benchmark diagram $\lambda = (5, 5, 4, 3, 1)$. -/
theorem colLen_zero_exampleDiag55431 : exampleDiag55431.colLen 0 = 5 := by
  refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ _) ?_
  exact YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [rowLen_exampleDiag55431]; decide))

/-- The benchmark diagram $\lambda = (5, 5, 4, 3, 1)$ has an empty $3$-core. -/
theorem hasEmptyCore_exampleDiag55431 : HasEmptyCore 3 exampleDiag55431 := by
  refine ⟨by decide, ?_⟩
  let ν₂ : YoungDiagram := YoungDiagram.ofRowLensFin ![2, 2] (by decide)
  have hν₂_row : ∀ i : ℕ, ν₂.rowLen i =
      if hi : i < 2 then (![2, 2] : Fin 2 → ℕ) ⟨i, hi⟩ else 0 := by
    intro i; by_cases hi : i < 2
    · rw [dite_eq_left hi]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · rw [dite_eq_right hi]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  have hpq : exampleDiag55431.pCoreQuotientEquiv 3 (by decide) =
      (⟨⊥, YoungDiagram.isCore_bot 3⟩, ![⊥, YoungDiagram.horizontal 2, ν₂]) := by
    rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
    refine ⟨![0, -1, -1], fun r ↦ ?_, fun r ↦ ?_⟩
    · fin_cases r
      · change exampleDiag55431.abacusRunner 3 0 = (⊥ : YoungDiagram).shiftedBetaSet 0
        ext q
        simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
          rowLen_exampleDiag55431, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hq ↦ ?_⟩
        · rcases i with _ | _ | _ | _ | _ | i
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi; have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega
        · rcases eq_or_ne q 0 with rfl | hq0
          · exact ⟨3, by simp⟩
          · rcases eq_or_ne q (-1) with rfl | hq1
            · exact ⟨4, by simp⟩
            · have hq_le : q ≤ -2 := by omega
              have hnonneg : 0 ≤ -3 * q := by omega
              have htoNat : ((-3 * q).toNat : ℤ) = -3 * q := Int.toNat_of_nonneg hnonneg
              have hge5 : ¬ (-3 * q).toNat < 5 := by omega
              refine ⟨(-3 * q).toNat, ?_⟩
              rw [dite_eq_right hge5, htoNat]; omega
      · change exampleDiag55431.abacusRunner 3 1 = (YoungDiagram.horizontal 2).shiftedBetaSet (-1)
        ext q
        simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
          rowLen_exampleDiag55431, YoungDiagram.mem_shiftedBetaSet_iff]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · rcases i with _ | _ | _ | _ | _ | i
          · simp at hi; omega
          · simp at hi; exact ⟨0, by simp only [YoungDiagram.rowLen_horizontal_zero]; omega⟩
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi
            have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
            have hnonneg : 0 ≤ -q - 1 := by omega
            have htoNat : ((-q - 1).toNat : ℤ) = -q - 1 := Int.toNat_of_nonneg hnonneg
            have hpos : 1 ≤ (-q - 1).toNat := by omega
            obtain ⟨k, hk⟩ : ∃ k, (-q - 1).toNat = k + 1 := ⟨(-q - 1).toNat - 1, by omega⟩
            refine ⟨k + 1, ?_⟩
            simp only [YoungDiagram.rowLen_horizontal_succ]; omega
        · rcases i with _ | i
          · simp only [YoungDiagram.rowLen_horizontal_zero] at hi
            exact ⟨1, by simp; omega⟩
          · simp only [YoungDiagram.rowLen_horizontal_succ] at hi
            refine ⟨3 * i + 5, ?_⟩
            simp only [show ¬ (3 * i + 5 < 5) by omega, ↓reduceDIte]
            push_cast at hi ⊢; omega
      · change exampleDiag55431.abacusRunner 3 2 = ν₂.shiftedBetaSet (-1)
        ext q
        simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
          rowLen_exampleDiag55431, YoungDiagram.mem_shiftedBetaSet_iff, hν₂_row]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · rcases i with _ | _ | _ | _ | _ | i
          · simp at hi; exact ⟨0, by simp; omega⟩
          · simp at hi; omega
          · simp at hi; exact ⟨1, by simp; omega⟩
          · simp at hi; omega
          · simp at hi; omega
          · simp at hi
            have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
            have hnonneg : 0 ≤ -q - 1 := by omega
            have htoNat : ((-q - 1).toNat : ℤ) = -q - 1 := Int.toNat_of_nonneg hnonneg
            have hge2 : ¬ (-q - 1).toNat < 2 := by omega
            refine ⟨(-q - 1).toNat, ?_⟩
            rw [dite_eq_right hge2, htoNat]; omega
        · rcases i with _ | _ | i
          · simp at hi; exact ⟨0, by simp; omega⟩
          · simp at hi; exact ⟨2, by simp; omega⟩
          · rw [dite_eq_right (by omega : ¬ (i + 1 + 1 < 2))] at hi
            refine ⟨3 * i + 7, ?_⟩
            simp only [show ¬ (3 * i + 7 < 5) by omega, ↓reduceDIte]
            push_cast at hi ⊢; omega
    · fin_cases r
      · change (⊥ : YoungDiagram).abacusRunner 3 0 = (⊥ : YoungDiagram).shiftedBetaSet 0
        ext q; simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
          YoungDiagram.rowLen_bot, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hi⟩ ↦ by have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega,
          fun hq ↦ ⟨(-3 * q).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩⟩
      · change (⊥ : YoungDiagram).abacusRunner 3 1 = (⊥ : YoungDiagram).shiftedBetaSet (-1)
        ext q; simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
          YoungDiagram.rowLen_bot, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hi⟩ ↦ by have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega,
          fun hq ↦ ⟨(-3 * q - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩⟩
      · change (⊥ : YoungDiagram).abacusRunner 3 2 = (⊥ : YoungDiagram).shiftedBetaSet (-1)
        ext q; simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
          YoungDiagram.rowLen_bot, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hi⟩ ↦ by have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega,
          fun hq ↦ ⟨(-3 * q - 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩⟩
  exact congrArg (fun x ↦ (x.1 : YoungDiagram)) hpq

/-- Explicit row-color sequence $a^{(5)}(\lambda) = (0, 2, 0, 1, 1)$ for $r = 3$, $k = 5$, and
$\lambda = (5, 5, 4, 3, 1)$. -/
theorem rowColorSeq_exampleDiag55431 :
    rowColorSeq 3 5 exampleDiag55431 = [0, 2, 0, 1, 1] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_rowColorSeq] at hi₁
  rcases i with _ | _ | _ | _ | _ | i <;> simp at hi₁ ⊢; omega

/-- Explicit row-color sequence $a^{(5)}(\varnothing) = (1, 0, 2, 1, 0)$ for $r = 3$ and $k = 5$. -/
theorem rowColorSeq_bot_five :
    rowColorSeq 3 5 ⊥ = [1, 0, 2, 1, 0] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_rowColorSeq] at hi₁
  rcases i with _ | _ | _ | _ | _ | i <;> simp at hi₁ ⊢; omega

/-- For $r = 3$, $k = 5$, and $\lambda = (5, 5, 4, 3, 1)$, $a^{(5)}(\lambda)$ is a permutation of
$a^{(5)}(\varnothing)$. -/
theorem perm_rowColorSeq_exampleDiag55431 :
    (rowColorSeq 3 5 exampleDiag55431).Perm (rowColorSeq 3 5 ⊥) := by
  rw [rowColorSeq_exampleDiag55431, rowColorSeq_bot_five]
  decide

/-! ### Inversions and $r$-sign -/

/-- Number of inversions in a finite sequence $l$ of natural numbers: pairs $(i, j)$ with
$i < j < |l|$ and $l_i > l_j$. -/
def listInvCount (l : List ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin l.length × Fin l.length)).filter
    fun p ↦ p.1 < p.2 ∧ l[p.2] < l[p.1]).card

/-- Definitional formula for `listInvCount`. -/
theorem listInvCount_def (l : List ℕ) :
    listInvCount l =
      ((Finset.univ : Finset (Fin l.length × Fin l.length)).filter
        fun p ↦ p.1 < p.2 ∧ l[p.2] < l[p.1]).card :=
  rfl

/-- The empty list has $0$ inversions. -/
@[simp, grind =]
theorem listInvCount_nil : listInvCount [] = 0 := by
  decide

/-- A singleton list has $0$ inversions. -/
@[simp, grind =]
theorem listInvCount_singleton (a : ℕ) : listInvCount [a] = 0 := by
  simp [listInvCount]

/-- The $k$-row **$r$-inversion number** $\mathrm{inv}_r^{(k)}(\lambda)$ of a Young diagram
`lam`. -/
def rInvNum (r k : ℕ) (lam : YoungDiagram) : ℕ :=
  listInvCount (rowColorSeq r k lam)

/-- Definitional formula for `rInvNum`. -/
theorem rInvNum_def (r k : ℕ) (lam : YoungDiagram) :
    rInvNum r k lam = listInvCount (rowColorSeq r k lam) :=
  rfl

/-- The $k$-row **$r$-sign** $\mathrm{sign}_r^{(k)}(\lambda) \in \{1, -1\}$, defined as $1$ when
$\mathrm{inv}_r^{(k)}(\lambda) + \mathrm{inv}_r^{(k)}(\varnothing)$ is even and $-1$ otherwise. -/
def rSignK (r k : ℕ) (lam : YoungDiagram) : ℤ :=
  if Even (rInvNum r k lam + rInvNum r k ⊥) then 1 else -1

/-- Definitional formula for `rSignK`. -/
theorem rSignK_def (r k : ℕ) (lam : YoungDiagram) :
    rSignK r k lam = if Even (rInvNum r k lam + rInvNum r k ⊥) then 1 else -1 :=
  rfl

/-- Equivalence with the signed unit exponent formula
$\mathrm{sign}_r^{(k)}(\lambda) =
(-1)^{\mathrm{inv}_r^{(k)}(\lambda) - \mathrm{inv}_r^{(k)}(\varnothing)}$. -/
theorem rSignK_eq_neg_one_zpow (r k : ℕ) (lam : YoungDiagram) :
    rSignK r k lam = ↑((-1 : ℤˣ) ^ ((rInvNum r k lam : ℤ) - (rInvNum r k ⊥ : ℤ))) := by
  rw [rSignK_def]
  have hparity : Even (rInvNum r k lam + rInvNum r k ⊥) ↔
      Even ((rInvNum r k lam : ℤ) - (rInvNum r k ⊥ : ℤ)) := by
    rw [← Int.even_natCast, Nat.cast_add]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - (rInvNum r k ⊥ : ℤ), by omega⟩,
      fun ⟨m, hm⟩ ↦ ⟨m + (rInvNum r k ⊥ : ℤ), by omega⟩⟩
  split_ifs with hev
  · rw [Even.neg_one_zpow (hparity.mp hev), Units.val_one]
  · rw [Odd.neg_one_zpow (Int.not_even_iff_odd.mp (mt hparity.mpr hev)), Units.val_neg,
      Units.val_one]

/-- The $k$-row $r$-sign of the empty diagram $\bot$ is $1$. -/
@[simp, grind =]
theorem rSignK_bot (r k : ℕ) : rSignK r k ⊥ = 1 := by
  rw [rSignK_def, ite_eq_left]
  exact Even.add_self _

/-! ### Transposition relations and adjacent-swap inversion parity -/

/-- Two sequences $u$ and $v$ differ by a **transposition of distinct values** when $v$ is
obtained from $u$ by swapping entries at two indices $i < j$ with $u_i \ne u_j$. -/
def IsDistinctSwap (u v : List ℕ) : Prop :=
  ∃ (i j : ℕ) (_ : i < j) (hj : j < u.length),
    u[i] ≠ u[j] ∧ v = (u.set i u[j]).set j u[i]

/-- Two sequences $u$ and $v$ differ by an **adjacent transposition of distinct values** when $v$
is obtained from $u$ by swapping entries at indices $i$ and $i + 1$ with $u_i \ne u_{i + 1}$. -/
def IsDistinctAdjSwap (u v : List ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < u.length),
    u[i] ≠ u[i + 1] ∧ v = (u.set i u[i + 1]).set (i + 1) u[i]

/-- List-splitting characterization of `IsDistinctAdjSwap`. -/
theorem isDistinctAdjSwap_iff_append (u v : List ℕ) :
    IsDistinctAdjSwap u v ↔
      ∃ (l₁ : List ℕ) (a b : ℕ) (l₂ : List ℕ),
        a ≠ b ∧ u = l₁ ++ a :: b :: l₂ ∧ v = l₁ ++ b :: a :: l₂ := by
  constructor
  · rintro ⟨i, hi, hne, rfl⟩
    refine ⟨u.take i, u[i], u[i + 1], u.drop (i + 2), hne, ?_, ?_⟩
    · refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      have hlen : (u.take i).length = i := List.length_take_of_le (by omega)
      rcases lt_or_ge k i with hki | hik
      · rw [List.getElem_append_left (by omega), List.getElem_take]
      · rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [hlen]
        rcases eq_or_ne k i with hki_eq | hki'
        · simp only [hki_eq, Nat.sub_self, List.getElem_cons_zero]
        · rcases eq_or_ne k (i + 1) with hki1_eq | hki1'
          · simp only [hki1_eq, show i + 1 - i = 1 by omega, List.getElem_cons_succ,
              List.getElem_cons_zero]
          · obtain ⟨r, hr⟩ : ∃ r, k - i = r + 2 := ⟨k - i - 2, by omega⟩
            simp only [hr, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
    · refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
      have hlen : (u.take i).length = i := List.length_take_of_le (by omega)
      rcases lt_or_ge k i with hki | hik
      · rw [List.getElem_set_ne (by omega : i + 1 ≠ k), List.getElem_set_ne (by omega : i ≠ k),
          List.getElem_append_left (by omega)]
        simp only [List.getElem_take]
      · rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [hlen]
        rcases eq_or_ne k i with hki_eq | hki'
        · simp only [hki_eq, List.getElem_set_ne (by omega : i + 1 ≠ i), List.getElem_set_self,
            Nat.sub_self, List.getElem_cons_zero]
        · rcases eq_or_ne k (i + 1) with hki1_eq | hki1'
          · simp only [hki1_eq, List.getElem_set_self, show i + 1 - i = 1 by omega,
              List.getElem_cons_succ, List.getElem_cons_zero]
          · rw [List.getElem_set_ne (Ne.symm hki1'), List.getElem_set_ne (Ne.symm hki')]
            obtain ⟨r, hr⟩ : ∃ r, k - i = r + 2 := ⟨k - i - 2, by omega⟩
            simp only [hr, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
  · rintro ⟨l₁, a, b, l₂, hne, rfl, rfl⟩
    refine ⟨l₁.length, by simp, by simp [hne], ?_⟩
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rcases lt_or_ge k l₁.length with hkl | hlk
    · rw [List.getElem_append_left hkl, List.getElem_set_ne (by omega : l₁.length + 1 ≠ k),
        List.getElem_set_ne (by omega : l₁.length ≠ k), List.getElem_append_left hkl]
    · rw [List.getElem_append_right hlk]
      rcases eq_or_ne k l₁.length with hkl_eq | hkl'
      · simp only [hkl_eq, List.getElem_set_ne (by omega : l₁.length + 1 ≠ l₁.length),
          List.getElem_set_self, List.getElem_append,
          dite_eq_right (by omega : ¬ l₁.length + 1 < l₁.length),
          dite_eq_right (by omega : ¬ l₁.length < l₁.length),
          Nat.sub_self, List.getElem_cons_zero,
          show l₁.length + 1 - l₁.length = 1 by omega, List.getElem_cons_succ]
      · rcases eq_or_ne k (l₁.length + 1) with hkl1_eq | hkl1'
        · simp only [hkl1_eq, List.getElem_set_self, List.getElem_append,
            dite_eq_right (by omega : ¬ l₁.length < l₁.length), Nat.sub_self,
            List.getElem_cons_zero, dite_eq_right (by omega : ¬ l₁.length + 1 < l₁.length),
            show l₁.length + 1 - l₁.length = 1 by omega, List.getElem_cons_succ]
        · rw [List.getElem_set_ne (Ne.symm hkl1'), List.getElem_set_ne (Ne.symm hkl'),
            List.getElem_append_right hlk]
          obtain ⟨r, hr⟩ : ∃ r, k - l₁.length = r + 2 := ⟨k - l₁.length - 2, by omega⟩
          simp only [hr, List.getElem_cons_succ]

/-- Symmetry of `IsDistinctAdjSwap`. -/
theorem isDistinctAdjSwap_symm {u v : List ℕ} (h : IsDistinctAdjSwap u v) :
    IsDistinctAdjSwap v u := by
  obtain ⟨l₁, a, b, l₂, hne, rfl, rfl⟩ := (isDistinctAdjSwap_iff_append u v).mp h
  exact (isDistinctAdjSwap_iff_append _ _).mpr ⟨l₁, b, a, l₂, hne.symm, rfl, rfl⟩

/-- Any adjacent swap of distinct values produces a permutation. -/
theorem isDistinctAdjSwap_perm {u v : List ℕ} (h : IsDistinctAdjSwap u v) :
    v.Perm u := by
  obtain ⟨l₁, a, b, l₂, _, rfl, rfl⟩ := (isDistinctAdjSwap_iff_append u v).mp h
  exact (List.Perm.swap a b l₂).append_left l₁

private theorem listInvCount_eq_card_nat (l : List ℕ) :
    listInvCount l =
      ((Finset.range l.length ×ˢ Finset.range l.length).filter
        fun p ↦ p.1 < p.2 ∧ l.getD p.2 0 < l.getD p.1 0).card := by
  rw [listInvCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_range] at hp ⊢
    rw [List.getD_eq_getElem?_getD, getElem?_pos l p.2.1 p.2.2, Option.getD_some,
      List.getD_eq_getElem?_getD, getElem?_pos l p.1.1 p.1.2, Option.getD_some]
    exact ⟨⟨p.1.2, p.2.2⟩, hp.1, hp.2⟩
  · exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      true_and] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hq12, hqval⟩ := hq
    refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ⟨hq12, ?_⟩, rfl⟩
    rw [List.getD_eq_getElem?_getD, getElem?_pos l q.2 hq2, Option.getD_some,
      List.getD_eq_getElem?_getD, getElem?_pos l q.1 hq1, Option.getD_some] at hqval
    exact hqval

private theorem swap_lt_of_ne {i a b : ℕ} (hab : a < b) (hne : ¬ (a = i ∧ b = i + 1)) :
    Equiv.swap i (i + 1) a < Equiv.swap i (i + 1) b := by
  by_cases ha1 : a = i
  · rw [ha1, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by omega) (fun h ↦ hne ⟨ha1, h⟩)]; omega
  · by_cases ha2 : a = i + 1
    · rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; omega
    · by_cases hb1 : b = i
      · rw [hb1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha1 ha2]; omega
      · by_cases hb2 : b = i + 1
        · rw [hb2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 ha2]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]; exact hab

private theorem listInvCount_adjSwap {u : List ℕ} {i : ℕ} (hi : i + 1 < u.length)
    (hne : u[i] ≠ u[i + 1]) :
    let v := (u.set i u[i + 1]).set (i + 1) u[i]
    (u[i] < u[i + 1] → listInvCount v = listInvCount u + 1) ∧
      (u[i + 1] < u[i] → listInvCount u = listInvCount v + 1) := by
  intro v
  have hvlen : v.length = u.length := by simp [v]
  let τ : Equiv.Perm ℕ := Equiv.swap i (i + 1)
  have hτ_lt : ∀ k : ℕ, k < u.length → τ k < u.length := by
    intro k hk; dsimp only [τ]
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left]; omega
    · rcases eq_or_ne k (i + 1) with rfl | hki1
      · rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hki hki1]; exact hk
  have hv_getD : ∀ k : ℕ, k < u.length → v.getD k 0 = u.getD (τ k) 0 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, getElem?_pos v k (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, getElem?_pos u (τ k) (hτ_lt k hk), Option.getD_some]
    rcases eq_or_ne k i with hki_eq | hki
    · simp only [hki_eq, v, τ, Equiv.swap_apply_left,
        List.getElem_set_ne (by omega : i + 1 ≠ i), List.getElem_set_self]
    · rcases eq_or_ne k (i + 1) with hki1_eq | hki1
      · simp only [hki1_eq, v, τ, Equiv.swap_apply_right, List.getElem_set_self]
      · simp only [v, τ, Equiv.swap_apply_of_ne_of_ne hki hki1,
          List.getElem_set_ne (Ne.symm hki1), List.getElem_set_ne (Ne.symm hki)]
  let e : (ℕ × ℕ) ≃ (ℕ × ℕ) := τ.prodCongr τ
  let Sv : Finset (ℕ × ℕ) := (Finset.range v.length ×ˢ Finset.range v.length).filter
    fun p ↦ p.1 < p.2 ∧ v.getD p.2 0 < v.getD p.1 0
  let Su : Finset (ℕ × ℕ) := (Finset.range u.length ×ˢ Finset.range u.length).filter
    fun q ↦ q.1 < q.2 ∧ u.getD q.2 0 < u.getD q.1 0
  have hbij : Set.BijOn e (Sv.erase (i, i + 1) : Set (ℕ × ℕ))
      (Su.erase (i, i + 1) : Set (ℕ × ℕ)) := by
    refine ⟨fun p hp ↦ ?_, fun p₁ _ p₂ _ h ↦ e.injective h, fun q hq ↦ ?_⟩
    · simp only [Sv, Su, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp ⊢
      obtain ⟨hpne, ⟨hp1, hp2⟩, hp12, hpval⟩ := hp
      refine ⟨fun heq ↦ ?_, ⟨hτ_lt p.1 (by omega), hτ_lt p.2 (by omega)⟩,
        swap_lt_of_ne hp12 (fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1 h2)), ?_⟩
      · have hp' := (Equiv.eq_symm_apply e).mpr heq
        simp only [e, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, τ,
          Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at hp'
        have h1 := congrArg Prod.fst hp'; have h2 := congrArg Prod.snd hp'; omega
      · change u.getD (τ p.2) 0 < u.getD (τ p.1) 0
        rw [← hv_getD p.1 (by omega), ← hv_getD p.2 (by omega)]; exact hpval
    · refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Sv, Su, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hq ⊢
      obtain ⟨hqne, ⟨hq1, hq2⟩, hq12, hqval⟩ := hq
      have he1 : (e.symm q).1 = τ q.1 := rfl
      have he2 : (e.symm q).2 = τ q.2 := rfl
      refine ⟨fun heq ↦ ?_, ⟨by have := hτ_lt q.1 hq1; omega, by have := hτ_lt q.2 hq2; omega⟩,
        swap_lt_of_ne hq12 (fun ⟨h1, h2⟩ ↦ hqne (Prod.ext h1 h2)), ?_⟩
      · have hq' := (Equiv.symm_apply_eq e).mp heq
        simp only [e, Equiv.prodCongr_apply, Prod.map_apply, τ, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at hq'
        have h1 := congrArg Prod.fst hq'; have h2 := congrArg Prod.snd hq'; omega
      · rw [he1, he2, hv_getD (τ q.1) (hτ_lt q.1 hq1), hv_getD (τ q.2) (hτ_lt q.2 hq2)]
        simp only [τ, Equiv.swap_apply_self]; exact hqval
  have hcard_erase : (Sv.erase (i, i + 1)).card = (Su.erase (i, i + 1)).card :=
    Finset.card_bij (fun p _ ↦ e p) hbij.1 (fun p₁ hp₁ p₂ hp₂ h ↦ hbij.2.1 hp₁ hp₂ h)
      (fun q hq ↦ by obtain ⟨p, hp, rfl⟩ := hbij.2.2 hq; exact ⟨p, hp, rfl⟩)
  have hvi : v.getD i 0 = u[i + 1] := by
    rw [hv_getD i (by omega), show τ i = i + 1 by simp [τ], List.getD_eq_getElem?_getD,
      getElem?_pos u (i + 1) hi, Option.getD_some]
  have hvi1 : v.getD (i + 1) 0 = u[i] := by
    rw [hv_getD (i + 1) hi, show τ (i + 1) = i by simp [τ], List.getD_eq_getElem?_getD,
      getElem?_pos u i (by omega), Option.getD_some]
  have hui : u.getD i 0 = u[i] := by
    rw [List.getD_eq_getElem?_getD, getElem?_pos u i (by omega), Option.getD_some]
  have hui1 : u.getD (i + 1) 0 = u[i + 1] := by
    rw [List.getD_eq_getElem?_getD, getElem?_pos u (i + 1) hi, Option.getD_some]
  have hpv_iff : (i, i + 1) ∈ Sv ↔ u[i] < u[i + 1] := by
    simp only [Sv, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hvi, hvi1]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨by omega, by omega⟩, Nat.lt_succ_self i, h⟩⟩
  have hpu_iff : (i, i + 1) ∈ Su ↔ u[i + 1] < u[i] := by
    simp only [Su, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hui, hui1]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨by omega, hi⟩, Nat.lt_succ_self i, h⟩⟩
  rw [listInvCount_eq_card_nat v, listInvCount_eq_card_nat u]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hpv : (i, i + 1) ∈ Sv := hpv_iff.mpr hlt
    have hpu : (i, i + 1) ∉ Su := fun h ↦ by have := hpu_iff.mp h; omega
    rw [Finset.erase_eq_of_notMem hpu] at hcard_erase
    have := Finset.card_erase_add_one hpv; dsimp only [Sv, Su] at hcard_erase this; omega
  · have hpv : (i, i + 1) ∉ Sv := fun h ↦ by have := hpv_iff.mp h; omega
    have hpu : (i, i + 1) ∈ Su := hpu_iff.mpr hgt
    rw [Finset.erase_eq_of_notMem hpv] at hcard_erase
    have := Finset.card_erase_add_one hpu; dsimp only [Sv, Su] at hcard_erase this; omega

/-- An adjacent swap of distinct values always changes the parity of `listInvCount`. -/
theorem not_even_listInvCount_add_of_isDistinctAdjSwap {u v : List ℕ}
    (h : IsDistinctAdjSwap u v) : ¬ Even (listInvCount u + listInvCount v) := by
  obtain ⟨i, hi, hne, rfl⟩ := h
  rcases lt_trichotomy u[i] u[i + 1] with hlt | heq | hgt
  · have h1 : listInvCount ((u.set i u[i + 1]).set (i + 1) u[i]) = listInvCount u + 1 :=
      (listInvCount_adjSwap hi hne).1 hlt
    rw [h1]; rintro ⟨k, hk⟩; omega
  · exact False.elim (hne heq)
  · have h2 : listInvCount u = listInvCount ((u.set i u[i + 1]).set (i + 1) u[i]) + 1 :=
      (listInvCount_adjSwap hi hne).2 hgt
    rw [h2]; rintro ⟨k, hk⟩; omega

/-! ### Cyclic shifts and permutation invariance -/

/-- Cyclic left shift of the subsegment $l[i_1 \dots i_2]$ in $l$, moving $l_{i_1}$ rightwards to
index $i_2$ and shifting $l_{i_1 + 1}, \dots, l_{i_2}$ one position to the left. -/
def cyclicShiftLeft (l : List ℕ) (i₁ i₂ : ℕ) : List ℕ :=
  List.ofFn fun i : Fin l.length ↦
    if i₁ ≤ i.1 ∧ i.1 < i₂ then l.getD (i.1 + 1) 0
    else if i.1 = i₂ ∧ i₁ ≤ i₂ then l.getD i₁ 0
    else l[i]

/-- Definitional formula for `cyclicShiftLeft`. -/
theorem cyclicShiftLeft_def (l : List ℕ) (i₁ i₂ : ℕ) :
    cyclicShiftLeft l i₁ i₂ =
      List.ofFn fun i : Fin l.length ↦
        if i₁ ≤ i.1 ∧ i.1 < i₂ then l.getD (i.1 + 1) 0
        else if i.1 = i₂ ∧ i₁ ≤ i₂ then l.getD i₁ 0
        else l[i] := rfl

/-- `cyclicShiftLeft` preserves the length of the list. -/
@[simp, grind =]
theorem length_cyclicShiftLeft (l : List ℕ) (i₁ i₂ : ℕ) :
    (cyclicShiftLeft l i₁ i₂).length = l.length := List.length_ofFn

@[simp]
private theorem getElem_cyclicShiftLeft (l : List ℕ) (i₁ i₂ i : ℕ)
    (hi : i < (cyclicShiftLeft l i₁ i₂).length) :
    (cyclicShiftLeft l i₁ i₂)[i] =
      if i₁ ≤ i ∧ i < i₂ then l.getD (i + 1) 0
      else if i = i₂ ∧ i₁ ≤ i₂ then l.getD i₁ 0
      else l[i]'(length_cyclicShiftLeft l i₁ i₂ ▸ hi) := by simp [cyclicShiftLeft_def]

/-- Shifting a trivial interval $[i_1, i_1]$ leaves $l$ unchanged. -/
@[simp, grind =]
theorem cyclicShiftLeft_self (l : List ℕ) (i₁ : ℕ) : cyclicShiftLeft l i₁ i₁ = l := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_cyclicShiftLeft] at hi₁; rw [getElem_cyclicShiftLeft]
  split_ifs with h1 h2
  · omega
  · obtain ⟨hi_eq, _⟩ := h2; simp only [hi_eq]
    rw [List.getD_eq_getElem?_getD, getElem?_pos l i₁ (hi_eq.symm ▸ hi₁), Option.getD_some]
  · rfl

private theorem cyclicShiftLeft_succ_right (l : List ℕ) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂)
    (hi₂ : i₂ + 1 < l.length) :
    let w := cyclicShiftLeft l i₁ i₂
    have hw : i₂ + 1 < w.length := by rw [length_cyclicShiftLeft]; omega
    cyclicShiftLeft l i₁ (i₂ + 1) = (w.set i₂ w[i₂ + 1]).set (i₂ + 1) w[i₂] := by
  intro w hw
  refine List.ext_getElem (by simp [w]) fun i hi₁ hi₂' ↦ ?_
  rw [length_cyclicShiftLeft] at hi₁
  rw [getElem_cyclicShiftLeft]
  rcases eq_or_ne i (i₂ + 1) with rfl | hne1
  · rw [List.getElem_set_self, ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩]
    simp [w, h12]
  · rw [List.getElem_set_ne (Ne.symm hne1)]
    rcases eq_or_ne i i₂ with hi_eq | hne2
    · simp only [hi_eq]
      rw [List.getElem_set_self, ite_eq_left ⟨h12, Nat.lt_succ_self i₂⟩,
        List.getD_eq_getElem?_getD, getElem?_pos l (i₂ + 1) hi₂, Option.getD_some]
      dsimp only [w]
      rw [getElem_cyclicShiftLeft, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hne2)]
      simp only [w, getElem_cyclicShiftLeft]
      split_ifs <;> omega

private theorem even_succ_iff_of_not_even_add {m A B C : ℕ}
    (hne : ¬ Even (A + C)) (hih : Even m ↔ Even (C + B)) :
    Even (m + 1) ↔ Even (A + B) := by
  rw [Nat.even_add_one, hih]
  rcases Nat.even_or_odd A with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
  rcases Nat.even_or_odd B with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
  rcases Nat.even_or_odd C with ⟨c, hc⟩ | ⟨c, hc⟩
  · exfalso; exact hne ⟨a + c, by omega⟩
  · constructor
    · intro _; exact ⟨a + b, by omega⟩
    · intro _ ⟨k, hk⟩; omega
  · exfalso; exact hne ⟨a + c, by omega⟩
  · constructor
    · intro hnot
      exfalso; apply hnot
      exact ⟨c + b + 1, by omega⟩
    · intro ⟨k, hk⟩; omega
  · constructor
    · intro hnot
      exfalso; apply hnot
      exact ⟨c + b, by omega⟩
    · intro ⟨k, hk⟩; omega
  · exfalso; exact hne ⟨a + c + 1, by omega⟩
  · constructor
    · intro _; exact ⟨a + b + 1, by omega⟩
    · intro _ ⟨k, hk⟩; omega
  · exfalso; exact hne ⟨a + c + 1, by omega⟩

private theorem perm_and_even_listInvCount_cyclicShiftLeft_add (l : List ℕ) (i₁ : ℕ) :
    ∀ d : ℕ, i₁ + d < l.length →
      (cyclicShiftLeft l i₁ (i₁ + d)).Perm l ∧
        (Even (listInvCount l + listInvCount (cyclicShiftLeft l i₁ (i₁ + d))) ↔
          Even ((Finset.Ioc i₁ (i₁ + d)).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0)).card)
  | 0, _ => by
    simp [cyclicShiftLeft_self, Even.add_self]
  | d + 1, hd => by
    obtain ⟨hperm, hpar⟩ := perm_and_even_listInvCount_cyclicShiftLeft_add l i₁ d (by omega)
    let w := cyclicShiftLeft l i₁ (i₁ + d)
    have hw : i₁ + d + 1 < w.length := by rw [length_cyclicShiftLeft]; omega
    have hstep := cyclicShiftLeft_succ_right l (Nat.le_add_right i₁ d)
      (by omega : i₁ + d + 1 < l.length)
    dsimp only at hstep
    have hwi : w[i₁ + d] = l[i₁] := by
      simp [w, List.getD_eq_getElem?_getD, show i₁ < l.length by omega]
    have hwi1 : w[i₁ + d + 1] = l[i₁ + d + 1] := by simp [w]
    have hIoc : (Finset.Ioc i₁ (i₁ + (d + 1))).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0) =
        if h : l.getD (i₁ + d + 1) 0 ≠ l.getD i₁ 0 then
          insert (i₁ + d + 1) ((Finset.Ioc i₁ (i₁ + d)).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0))
        else (Finset.Ioc i₁ (i₁ + d)).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_Ioc]
      split_ifs with hneq
      · rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hj1, hj2⟩, hjne⟩
          rcases Nat.lt_or_eq_of_le hj2 with hlt | hj_eq
          · exact Or.inr ⟨⟨hj1, Nat.lt_succ_iff.mp hlt⟩, hjne⟩
          · exact Or.inl hj_eq
        · rintro (hj_eq | ⟨⟨hj1, hj2⟩, hjne⟩)
          · rw [hj_eq]; exact ⟨⟨by omega, by omega⟩, hneq⟩
          · exact ⟨⟨hj1, by omega⟩, hjne⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hj1, hj2⟩, hjne⟩
          rcases Nat.lt_or_eq_of_le hj2 with hlt | hj_eq
          · exact ⟨⟨hj1, Nat.lt_succ_iff.mp hlt⟩, hjne⟩
          · rw [hj_eq, ← Nat.add_assoc] at hjne; exact False.elim (hneq hjne)
        · rintro ⟨⟨hj1, hj2⟩, hjne⟩
          exact ⟨⟨hj1, by omega⟩, hjne⟩
    have hnotmem : i₁ + d + 1 ∉
        (Finset.Ioc i₁ (i₁ + d)).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0) := by simp
    have hget_eq : l.getD (i₁ + d + 1) 0 = l[i₁ + d + 1] := by
      rw [List.getD_eq_getElem?_getD, getElem?_pos l (i₁ + d + 1) hd, Option.getD_some]
    have hget_i1 : l.getD i₁ 0 = l[i₁] := by
      rw [List.getD_eq_getElem?_getD, getElem?_pos l i₁ (by omega), Option.getD_some]
    by_cases hneq : l[i₁ + d + 1] = l[i₁]
    · have hsame : cyclicShiftLeft l i₁ (i₁ + (d + 1)) = w := by
        rw [show i₁ + (d + 1) = i₁ + d + 1 by omega]
        have hw1 : l[i₁ + d + 1] = w[i₁ + d] := hneq.trans hwi.symm
        have hw2 : l[i₁] = w[i₁ + d + 1] := hneq.symm.trans hwi1.symm
        rw [hstep, hwi, hwi1, hw1, List.set_getElem_self, hw2, List.set_getElem_self]
      rw [hsame, hIoc, dite_eq_right (by rw [hget_eq, hget_i1]; omega)]
      exact ⟨hperm, hpar⟩
    · have hneq' : l.getD (i₁ + d + 1) 0 ≠ l.getD i₁ 0 := by rw [hget_eq, hget_i1]; exact hneq
      have hadj : IsDistinctAdjSwap w (cyclicShiftLeft l i₁ (i₁ + (d + 1))) := by
        refine ⟨i₁ + d, hw, ?_, ?_⟩
        · rw [hwi, hwi1]; exact Ne.symm hneq
        · rw [show i₁ + (d + 1) = i₁ + d + 1 by omega, hstep]
      have hnot_even := not_even_listInvCount_add_of_isDistinctAdjSwap hadj
      rw [hIoc, dite_eq_left hneq', Finset.card_insert_of_notMem hnotmem]
      refine ⟨(isDistinctAdjSwap_perm hadj).trans hperm, ?_⟩
      dsimp only [w] at hnot_even
      have hpar' : Even ((Finset.Ioc i₁ (i₁ + d)).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0)).card ↔
          Even (listInvCount (cyclicShiftLeft l i₁ (i₁ + d)) + listInvCount l) := by
        rw [Nat.add_comm (listInvCount (cyclicShiftLeft l i₁ (i₁ + d))) (listInvCount l)]
        exact hpar.symm
      have hsucc := even_succ_iff_of_not_even_add (by rw [Nat.add_comm]; exact hnot_even) hpar'
      rw [Nat.add_comm (listInvCount (cyclicShiftLeft l i₁ (i₁ + (d + 1)))) (listInvCount l)]
        at hsucc
      exact hsucc.symm

/-- A cyclic left shift `cyclicShiftLeft l i₁ i₂` ($i_1 \le i_2 < |l|$) is a permutation of $l$. -/
theorem perm_cyclicShiftLeft {l : List ℕ} {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ < l.length) :
    (cyclicShiftLeft l i₁ i₂).Perm l := by
  obtain ⟨d, rfl⟩ : ∃ d, i₂ = i₁ + d := ⟨i₂ - i₁, by omega⟩
  exact (perm_and_even_listInvCount_cyclicShiftLeft_add l i₁ d hi₂).1

/-- Exact inversion-parity identity for `cyclicShiftLeft`: the parity of
$\mathrm{inv}(l) + \mathrm{inv}(\mathrm{cyclicShiftLeft}(l, i_1, i_2))$ equals the parity of
$|\{i \in (i_1, i_2] : l_i \ne l_{i_1}\}|$. -/
theorem even_listInvCount_add_cyclicShiftLeft_iff {l : List ℕ} {i₁ i₂ : ℕ}
    (h12 : i₁ ≤ i₂) (hi₂ : i₂ < l.length) :
    Even (listInvCount l + listInvCount (cyclicShiftLeft l i₁ i₂)) ↔
      Even ((Finset.Ioc i₁ i₂).filter (fun i ↦ l.getD i 0 ≠ l.getD i₁ 0)).card := by
  obtain ⟨d, rfl⟩ : ∃ d, i₂ = i₁ + d := ⟨i₂ - i₁, by omega⟩
  exact (perm_and_even_listInvCount_cyclicShiftLeft_add l i₁ d hi₂).2

/-- Peeling a rim hook of size $r$ occupying rows $a \le i \le b$ transforms $a^{(k)}(\lambda)$ by
`cyclicShiftLeft (rowColorSeq r k lam) a b`. -/
theorem rowColorSeq_removeRimHook_eq_cyclicShiftLeft {r k a b : ℕ} (_hr : 0 < r)
    {lam lam' : YoungDiagram} (hrim : lam.IsRimHook lam') (hcard : lam'.card + r = lam.card)
    (hrows : lam.rimHookRows lam' = Finset.Icc a b) (hk : lam.colLen 0 ≤ k) :
    rowColorSeq r k lam' = cyclicShiftLeft (rowColorSeq r k lam) a b := by
  have hab : a ≤ b := hrim.le_of_rimHookRows_eq_Icc hrows
  have hb_col : b < lam.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
  have hbk : b < k := hb_col.trans_le hk
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_rowColorSeq] at hi₁; rw [getElem_rowColorSeq, getElem_cyclicShiftLeft]
  have hβi : lam'.rowLen i + (k - 1 - i) = lam'.betaNumber k i :=
    (YoungDiagram.betaNumber_def _ _ _).symm
  rw [hβi]
  rcases lt_or_ge i a with hia | hai
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), getElem_rowColorSeq,
      YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
        (by rw [hrows, Finset.mem_Icc]; omega), YoungDiagram.betaNumber_def]
  · rcases lt_trichotomy i b with hib | rfl | hbi
    · rw [ite_eq_left ⟨hai, hib⟩, List.getD_eq_getElem?_getD,
        getElem?_pos (rowColorSeq r k lam) (i + 1) (by rw [length_rowColorSeq]; omega),
        Option.getD_some, getElem_rowColorSeq]
      rw [hrim.betaNumber_eq_betaNumber_succ hrows hai hib hbk, YoungDiagram.betaNumber_def]
    · rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hab⟩, List.getD_eq_getElem?_getD,
        getElem?_pos (rowColorSeq r k lam) a (by rw [length_rowColorSeq]; omega),
        Option.getD_some, getElem_rowColorSeq]
      have hadd := hrim.card_add_betaNumber hrows hbk
      have hβeq : lam.betaNumber k a = lam'.betaNumber k i + r := by omega
      rw [← YoungDiagram.betaNumber_def, hβeq, Nat.add_mod_right, YoungDiagram.betaNumber_def]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), getElem_rowColorSeq,
        YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
          (by rw [hrows, Finset.mem_Icc]; omega), YoungDiagram.betaNumber_def]

private theorem shiftedBetaSet_erase_isCorner {ν : YoungDiagram} {c₀ : ℕ × ℕ}
    (hc₀ : ν.IsCorner c₀) (c : ℤ) :
    let q := ν.intBetaNumber c₀.1 + c
    (ν.erase c₀).shiftedBetaSet c = (ν.shiftedBetaSet c \ {q}) ∪ {q - 1} := by
  intro q
  have hrow : ν.rowLen c₀.1 = c₀.2 + 1 := hc₀.rowLen_eq_snd_add_one
  have hbelow : ν.rowLen (c₀.1 + 1) ≤ c₀.2 := by
    have hnot : (c₀.1 + 1, c₀.2) ∉ ν := hc₀.below_notMem
    exact Nat.not_lt.mp fun h ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hq0 : (ν.erase c₀).intBetaNumber c₀.1 + c = q - 1 := by
    simp only [YoungDiagram.intBetaNumber_apply, hc₀.rowLen_erase, ite_true, q]
    omega
  have hq_ne : ∀ i ≠ c₀.1, (ν.erase c₀).intBetaNumber i + c = ν.intBetaNumber i + c := by
    intro i hi
    simp [YoungDiagram.intBetaNumber_apply, hc₀.rowLen_erase, hi.symm]
  have hq1_not : q - 1 ∉ ν.shiftedBetaSet c := by
    rw [YoungDiagram.mem_shiftedBetaSet_iff]
    rintro ⟨i, hi⟩
    rcases Nat.lt_trichotomy i c₀.1 with hlt | rfl | hgt
    · have := ν.strictAnti_intBetaNumber hlt; dsimp only [q] at hi; omega
    · dsimp only [q] at hi; omega
    · have hanti := ν.rowLen_anti (c₀.1 + 1) i (by omega)
      simp only [YoungDiagram.intBetaNumber_apply, q] at hi
      omega
  ext z
  simp only [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i c₀.1 with rfl | hne
    · exact Or.inr hq0
    · rw [hq_ne i hne]
      refine Or.inl ⟨⟨i, rfl⟩, fun heq ↦ hne ?_⟩
      have hinj := ν.strictAnti_intBetaNumber.injective
      dsimp only [q] at heq
      exact hinj (by omega)
  · rintro (⟨⟨i, rfl⟩, hne⟩ | rfl)
    · have hic : i ≠ c₀.1 := fun h ↦ hne (by subst h; rfl)
      exact ⟨i, hq_ne i hic⟩
    · exact ⟨c₀.1, hq0⟩

/-- Every nonempty Young diagram `lam` with empty $r$-core ($0 < r$) admits a rim-hook subdiagram
`lam'` of codimension $r$ that also has empty $r$-core. -/
theorem exists_rimHook_of_hasEmptyCore_ne_bot {r : ℕ} {lam : YoungDiagram}
    (hcore : HasEmptyCore r lam) (hne : lam ≠ ⊥) :
    ∃ lam' : YoungDiagram, lam.IsRimHook lam' ∧ lam'.card + r = lam.card ∧ HasEmptyCore r lam' := by
  obtain ⟨hr, hbot⟩ := hcore
  have hcard_pos : 0 < lam.card := by
    by_contra h0
    have h0' : lam.card = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    rw [YoungDiagram.card, Finset.card_eq_zero] at h0'
    exact hne (YoungDiagram.ext (Finset.ext fun c ↦ by simp [h0']))
  have hsum := YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient r hr lam
  rw [hbot] at hsum
  simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty, zero_add] at hsum
  have hex_j : ∃ j : Fin r, 0 < ((lam.pCoreQuotientEquiv r hr).2 j).card := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin r, ((lam.pCoreQuotientEquiv r hr).2 j).card = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Nat.le_zero.mp (hall j)
    rw [hzero, mul_zero] at hsum
    change lam.card = 0 at hsum
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j
  set ν := (lam.pCoreQuotientEquiv r hr).2 j₀
  obtain ⟨c₀, hc₀⟩ := YoungDiagram.exists_isCorner hj₀
  set c := lam.pAbacusCharge r hr
  have hcharge : ((lam.pCoreQuotientEquiv r hr).1 : YoungDiagram).pAbacusCharge r hr = c := by
    have h := YoungDiagram.pAbacusCharge_pCoreQuotientEquiv_symm r hr (lam.pCoreQuotientEquiv r hr)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  set q : ℤ := ν.intBetaNumber c₀.1 + c j₀
  set νTuple' : Fin r → YoungDiagram :=
    Function.update (lam.pCoreQuotientEquiv r hr).2 j₀ (ν.erase c₀)
  set lam' := (YoungDiagram.pCoreQuotientEquiv r hr).symm ⟨(lam.pCoreQuotientEquiv r hr).1, νTuple'⟩
  have hcore' : HasEmptyCore r lam' := by
    refine ⟨hr, ?_⟩
    dsimp only [lam']
    rw [Equiv.apply_symm_apply]
    exact hbot
  have hrun_eq : ∀ j : Fin r, j ≠ j₀ → lam'.abacusRunner r j.1 = lam.abacusRunner r j.1 := by
    intro j hj
    dsimp only [lam']
    rw [YoungDiagram.abacusRunner_pCoreQuotientEquiv_symm,
      YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv r hr, hcharge]
    simp only [νTuple', Function.update_of_ne hj, c]
  have hrun_j₀ : lam'.abacusRunner r j₀.1 = (lam.abacusRunner r j₀.1 \ {q}) ∪ {q - 1} := by
    dsimp only [lam']
    rw [YoungDiagram.abacusRunner_pCoreQuotientEquiv_symm,
      YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv r hr, hcharge]
    simp only [νTuple', Function.update_self, ν, c, q]
    exact shiftedBetaSet_erase_isCorner hc₀ _
  have hq_mem : q ∈ lam.abacusRunner r j₀.1 := by
    rw [YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv r hr,
      YoungDiagram.mem_shiftedBetaSet_iff]
    exact ⟨c₀.1, rfl⟩
  have hq1_not : q - 1 ∉ lam.abacusRunner r j₀.1 := by
    rw [YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv r hr]
    change q - 1 ∉ ν.shiftedBetaSet (c j₀)
    rw [YoungDiagram.mem_shiftedBetaSet_iff]
    rintro ⟨i, hi⟩
    dsimp only [q] at hi
    rcases Nat.lt_trichotomy i c₀.1 with hlt | rfl | hgt
    · have := ν.strictAnti_intBetaNumber hlt; omega
    · omega
    · have hnot : (c₀.1 + 1, c₀.2) ∉ ν := hc₀.below_notMem
      have hle1 : ν.rowLen (c₀.1 + 1) ≤ c₀.2 :=
        Nat.not_lt.mp fun h ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr h)
      have hanti := ν.rowLen_anti (c₀.1 + 1) i (by omega)
      have hrow : ν.rowLen c₀.1 = c₀.2 + 1 := hc₀.rowLen_eq_snd_add_one
      simp only [YoungDiagram.intBetaNumber_apply] at hi
      omega
  let x : ℤ := (r : ℤ) * q + (j₀.1 : ℤ)
  have hx_mem : x ∈ Set.range lam.intBetaNumber := by
    rw [← YoungDiagram.shiftedBetaSet_zero, ← Abacus.interleaveRunners_abacusRunner hr,
      Abacus.mem_interleaveRunners_iff]
    exact ⟨j₀, q, hq_mem, rfl⟩
  have hxr_not : x - (r : ℤ) ∉ Set.range lam.intBetaNumber := by
    rw [← YoungDiagram.shiftedBetaSet_zero, ← Abacus.interleaveRunners_abacusRunner hr,
      Abacus.mem_interleaveRunners_iff]
    rintro ⟨j, q', hq', heq⟩
    have hj_lt : (j.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j.2
    have hj₀_lt : (j₀.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j₀.2
    have hj_nn : (0 : ℤ) ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
    have hj₀_nn : (0 : ℤ) ≤ (j₀.1 : ℤ) := Int.natCast_nonneg j₀.1
    have heq' : (r : ℤ) * q' + (j.1 : ℤ) = (r : ℤ) * (q - 1) + (j₀.1 : ℤ) := by
      dsimp only [x] at heq; linarith
    have hr_pos : (0 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr hr
    have hq'_eq : q' = q - 1 := by nlinarith
    rw [hq'_eq] at heq'
    have hj_eq : j = j₀ := Fin.ext (by omega)
    rw [hj_eq, hq'_eq] at hq'
    exact hq1_not hq'
  obtain ⟨a, ha⟩ := hx_mem
  have ha_sub : lam.intBetaNumber a - (r : ℤ) ∉ Set.range lam.intBetaNumber := by
    rwa [ha]
  obtain ⟨col, hcell, hhook⟩ := (lam.exists_mem_and_hookLength_eq_iff a hr).mpr ha_sub
  let lam'' := lam.removeRimHook (a, col)
  have hrim : lam.IsRimHook lam'' := YoungDiagram.isRimHook_removeRimHook hcell
  have hcard'' : lam''.card + r = lam.card := by
    rw [← hhook]
    exact YoungDiagram.card_removeRimHook_add_hookLength hcell
  have hrows : lam.rimHookRows lam'' = Finset.Icc a (lam.colLen col - 1) :=
    YoungDiagram.rimHookRows_removeRimHook hcell
  set b := lam.colLen col - 1
  have hab : a ≤ b := hrim.le_of_rimHookRows_eq_Icc hrows
  have hb_col : b < lam.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
  let k := max (lam.colLen 0) (lam''.colLen 0) + 1
  have hbk : b < k := by omega
  have hβ_range :
      Set.range lam''.intBetaNumber = (Set.range lam.intBetaNumber \ {x}) ∪ {x - (r : ℤ)} := by
    ext z
    simp only [Set.mem_range, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_or_ge i a with hia | hai
      · have hβ : lam''.betaNumber (k + i) i = lam.betaNumber (k + i) i :=
          YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
            (by rw [hrows, Finset.mem_Icc]; omega)
        have h1 := lam''.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
        have h2 := lam.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
        have heq_i : lam''.intBetaNumber i = lam.intBetaNumber i := by omega
        rw [heq_i]
        exact Or.inl ⟨⟨i, rfl⟩, fun hxi ↦ by
          have : i = a := lam.strictAnti_intBetaNumber.injective (hxi.trans ha.symm)
          omega⟩
      · rcases lt_trichotomy i b with hib | rfl | hbi
        · have hβ := hrim.betaNumber_eq_betaNumber_succ hrows hai hib (by omega : b < k + i)
          have h1 := lam''.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have h2 := lam.betaNumber_eq_intBetaNumber_add (by omega : i + 1 < k + i)
          have heq_i : lam''.intBetaNumber i = lam.intBetaNumber (i + 1) := by omega
          rw [heq_i]
          exact Or.inl ⟨⟨i + 1, rfl⟩, fun hxi ↦ by
            have : i + 1 = a := lam.strictAnti_intBetaNumber.injective (hxi.trans ha.symm)
            omega⟩
        · have hadd := hrim.card_add_betaNumber hrows hbk
          have h1 := lam''.betaNumber_eq_intBetaNumber_add hbk
          have h2 := lam.betaNumber_eq_intBetaNumber_add (hab.trans_lt hbk)
          exact Or.inr (by omega)
        · have hβ : lam''.betaNumber (k + i) i = lam.betaNumber (k + i) i :=
            YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
              (by rw [hrows, Finset.mem_Icc]; omega)
          have h1 := lam''.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have h2 := lam.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have heq_i : lam''.intBetaNumber i = lam.intBetaNumber i := by omega
          rw [heq_i]
          exact Or.inl ⟨⟨i, rfl⟩, fun hxi ↦ by
            have : i = a := lam.strictAnti_intBetaNumber.injective (hxi.trans ha.symm)
            omega⟩
    · rintro (⟨⟨i, rfl⟩, hne_x⟩ | rfl)
      · have hia_ne : i ≠ a := fun h ↦ hne_x (h ▸ ha)
        rcases lt_or_ge i a with hia | hai
        · refine ⟨i, ?_⟩
          have hβ : lam''.betaNumber (k + i) i = lam.betaNumber (k + i) i :=
            YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
              (by rw [hrows, Finset.mem_Icc]; omega)
          have h1 := lam''.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have h2 := lam.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          omega
        · rcases le_or_gt i b with hib | hbi
          · refine ⟨i - 1, ?_⟩
            have hβ := hrim.betaNumber_eq_betaNumber_succ hrows (by omega : a ≤ i - 1)
              (by omega : i - 1 < b) (by omega : b < k + i)
            have h1 := lam''.betaNumber_eq_intBetaNumber_add (by omega : i - 1 < k + i)
            have h2 := lam.betaNumber_eq_intBetaNumber_add (by omega : i - 1 + 1 < k + i)
            rw [show i - 1 + 1 = i by omega] at hβ h2
            omega
          · refine ⟨i, ?_⟩
            have hβ : lam''.betaNumber (k + i) i = lam.betaNumber (k + i) i :=
              YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
                (by rw [hrows, Finset.mem_Icc]; omega)
            have h1 := lam''.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
            have h2 := lam.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
            omega
      · refine ⟨b, ?_⟩
        have hadd := hrim.card_add_betaNumber hrows hbk
        have h1 := lam''.betaNumber_eq_intBetaNumber_add hbk
        have h2 := lam.betaNumber_eq_intBetaNumber_add (hab.trans_lt hbk)
        omega
  have hβ_lam' :
      Set.range lam'.intBetaNumber = (Set.range lam.intBetaNumber \ {x}) ∪ {x - (r : ℤ)} := by
    rw [← YoungDiagram.shiftedBetaSet_zero, ← Abacus.interleaveRunners_abacusRunner hr,
      ← YoungDiagram.shiftedBetaSet_zero, ← Abacus.interleaveRunners_abacusRunner hr]
    ext z
    simp only [Abacus.mem_interleaveRunners_iff, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, q', hq', rfl⟩
      rcases eq_or_ne j j₀ with hj_eq | hj
      · rw [hj_eq, hrun_j₀] at hq'
        rcases hq' with ⟨hq'_mem, hq'_ne⟩ | rfl
        · refine Or.inl ⟨⟨j, q', hj_eq.symm ▸ hq'_mem, rfl⟩, fun heq ↦ hq'_ne ?_⟩
          have hr_pos : (0 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr hr
          rw [hj_eq] at heq
          dsimp only [x] at heq
          exact mul_left_cancel₀ (ne_of_gt hr_pos) (by linarith)
        · exact Or.inr (by rw [hj_eq]; dsimp only [x]; ring)
      · rw [hrun_eq j hj] at hq'
        refine Or.inl ⟨⟨j, q', hq', rfl⟩, fun heq ↦ hj ?_⟩
        have hj_lt : (j.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j.2
        have hj₀_lt : (j₀.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j₀.2
        have hj_nn : (0 : ℤ) ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
        have hj₀_nn : (0 : ℤ) ≤ (j₀.1 : ℤ) := Int.natCast_nonneg j₀.1
        have hr_pos : (0 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr hr
        dsimp only [x] at heq
        have hq'_eq : q' = q := by nlinarith
        rw [hq'_eq] at heq
        exact Fin.ext (by omega)
    · rintro (⟨⟨j, q', hq', rfl⟩, hne_x⟩ | rfl)
      · refine ⟨j, q', ?_, rfl⟩
        rcases eq_or_ne j j₀ with rfl | hj
        · rw [hrun_j₀]
          exact Or.inl ⟨hq', fun hq_eq ↦ hne_x (by dsimp only [x]; rw [hq_eq])⟩
        · rw [hrun_eq j hj]; exact hq'
      · refine ⟨j₀, q - 1, ?_, by dsimp only [x]; ring⟩
        rw [hrun_j₀]
        exact Or.inr rfl
  have hlam_eq : lam'' = lam' := by
    have hsb : lam''.shiftedBetaSet 0 = lam'.shiftedBetaSet 0 := by
      rw [YoungDiagram.shiftedBetaSet_zero, YoungDiagram.shiftedBetaSet_zero, hβ_range, hβ_lam']
    exact (YoungDiagram.shiftedBetaSet_inj.mp hsb).2
  exact ⟨lam'', hrim, hcard'', hlam_eq ▸ hcore'⟩

private theorem perm_rowColorSeq_of_hasEmptyCore_aux :
    ∀ (n r k : ℕ) (lam : YoungDiagram),
      lam.card = n → HasEmptyCore r lam → lam.colLen 0 ≤ k →
        (rowColorSeq r k lam).Perm (rowColorSeq r k ⊥) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r k lam hcard hcore hk
    by_cases hbot : lam = ⊥
    · subst hbot; exact List.Perm.refl _
    · have hr : 0 < r := hcore.1
      obtain ⟨lam', hrim, hcard', hcore'⟩ := exists_rimHook_of_hasEmptyCore_ne_bot hcore hbot
      obtain ⟨a, b, _, hrows⟩ := hrim.exists_rimHookRows_eq_Icc
      have hb_col : b < lam.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
      have hk' : lam'.colLen 0 ≤ k :=
        (YoungDiagram.colLen_le_of_le hrim.le 0).trans hk
      have hshift := rowColorSeq_removeRimHook_eq_cyclicShiftLeft hr hrim hcard' hrows hk
      have hperm₁ : (rowColorSeq r k lam').Perm (rowColorSeq r k lam) := by
        rw [hshift]
        exact perm_cyclicShiftLeft (hrim.le_of_rimHookRows_eq_Icc hrows)
          (by rw [length_rowColorSeq]; exact hb_col.trans_le hk)
      have hlt : lam'.card < n := by omega
      exact hperm₁.symm.trans (ih lam'.card hlt r k lam' rfl hcore' hk')

/-- If `lam` has an empty $r$-core and $\lambda'_0 \le k$, then $a^{(k)}(\lambda)$ is a
permutation of $a^{(k)}(\varnothing)$. -/
theorem perm_rowColorSeq_of_hasEmptyCore {r k : ℕ} {lam : YoungDiagram}
    (hcore : HasEmptyCore r lam) (hk : lam.colLen 0 ≤ k) :
    (rowColorSeq r k lam).Perm (rowColorSeq r k ⊥) :=
  perm_rowColorSeq_of_hasEmptyCore_aux lam.card r k lam rfl hcore hk

/-! ### Transposition paths and $k$-independence of $\mathrm{sign}_r$ -/

/-- Inductive witness that $u$ reaches $v$ in $m$ adjacent transpositions of distinct values. -/
inductive AdjSwapPathLen : ℕ → List ℕ → List ℕ → Prop
  | refl (u : List ℕ) : AdjSwapPathLen 0 u u
  | step {m : ℕ} {u w v : List ℕ} :
      IsDistinctAdjSwap u w → AdjSwapPathLen m w v → AdjSwapPathLen (m + 1) u v

/-- Inductive witness that $u$ reaches $v$ in $m$ (not necessarily adjacent) transpositions of
distinct values. -/
inductive SwapPathLen : ℕ → List ℕ → List ℕ → Prop
  | refl (u : List ℕ) : SwapPathLen 0 u u
  | step {m : ℕ} {u w v : List ℕ} :
      IsDistinctSwap u w → SwapPathLen m w v → SwapPathLen (m + 1) u v

/-- Existence of an adjacent distinct-value swap path of some length is equivalent to
`Relation.ReflTransGen IsDistinctAdjSwap`. -/
theorem adjSwapPathLen_iff_reflTransGen (u v : List ℕ) :
    (∃ m, AdjSwapPathLen m u v) ↔ Relation.ReflTransGen IsDistinctAdjSwap u v := by
  constructor
  · rintro ⟨m, h⟩
    induction h with
    | refl u => exact Relation.ReflTransGen.refl
    | step hstep _ ih => exact Relation.ReflTransGen.head hstep ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, AdjSwapPathLen.refl v⟩
    | head hstep _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, AdjSwapPathLen.step hstep hm⟩

private theorem adjSwapPathLen_trans {m₁ m₂ : ℕ} {u w v : List ℕ}
    (h₁ : AdjSwapPathLen m₁ u w) (h₂ : AdjSwapPathLen m₂ w v) :
    AdjSwapPathLen (m₁ + m₂) u v := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hstep _ ih =>
    rw [Nat.add_right_comm]
    exact AdjSwapPathLen.step hstep (ih h₂)

private theorem adjSwapPathLen_symm {m : ℕ} {u v : List ℕ} (h : AdjSwapPathLen m u v) :
    AdjSwapPathLen m v u := by
  induction h with
  | refl u => exact AdjSwapPathLen.refl u
  | step hstep _ ih =>
    exact adjSwapPathLen_trans ih (AdjSwapPathLen.step (isDistinctAdjSwap_symm hstep)
      (AdjSwapPathLen.refl _))

/-- Parity identity for adjacent distinct-value transposition paths: any `AdjSwapPathLen m u v`
satisfies $(-1)^m = (-1)^{\mathrm{inv}(u) - \mathrm{inv}(v)}$. -/
theorem neg_one_pow_eq_of_adjSwapPathLen {m : ℕ} {u v : List ℕ} (h : AdjSwapPathLen m u v) :
    (-1 : ℤ) ^ m = ↑((-1 : ℤˣ) ^ ((listInvCount u : ℤ) - (listInvCount v : ℤ))) := by
  have hpar : Even m ↔ Even (listInvCount u + listInvCount v) := by
    induction h with
    | refl u => simp [Even.add_self]
    | step hstep _ ih =>
      exact even_succ_iff_of_not_even_add (not_even_listInvCount_add_of_isDistinctAdjSwap hstep) ih
  have hzpar : Even (listInvCount u + listInvCount v) ↔
      Even ((listInvCount u : ℤ) - (listInvCount v : ℤ)) := by
    rw [← Int.even_natCast, Nat.cast_add]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - (listInvCount v : ℤ), by omega⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + (listInvCount v : ℤ), by omega⟩⟩
  by_cases hev : Even m
  · rw [hev.neg_one_pow, Even.neg_one_zpow (hzpar.mp (hpar.mp hev)), Units.val_one]
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow,
      Odd.neg_one_zpow (Int.not_even_iff_odd.mp (mt (hpar.trans hzpar).mpr hev)),
      Units.val_neg, Units.val_one]

private theorem isDistinctSwap_nodup_props {u v : List ℕ} (hnodup : u.Nodup)
    (hswap : IsDistinctSwap u v) :
    v.Nodup ∧ ¬ Even (listInvCount u + listInvCount v) := by
  obtain ⟨i, j, hij, hj, _, rfl⟩ := hswap
  suffices H : ∀ (d : ℕ) (u : List ℕ) (i j : ℕ) (hij : i < j) (hj : j < u.length),
      j - i = d → u.Nodup →
      let v := (u.set i u[j]).set j u[i]
      v.Nodup ∧ ¬ Even (listInvCount u + listInvCount v) from
    H (j - i) u i j hij hj rfl hnodup
  intro d
  induction d with
  | zero => intro _ i j hij _ hd _; omega
  | succ d ih =>
    intro u i j hij hj hd hnodup
    rcases eq_or_ne j (i + 1) with rfl | hne_succ
    · have hadj : IsDistinctAdjSwap u ((u.set i u[i + 1]).set (i + 1) u[i]) :=
        ⟨i, hj, fun h ↦ by have := hnodup.getElem_inj_iff.mp h; omega, rfl⟩
      exact ⟨(isDistinctAdjSwap_perm hadj).nodup_iff.mpr hnodup,
        not_even_listInvCount_add_of_isDistinctAdjSwap hadj⟩
    · have hi1_lt : i + 1 < u.length := by omega
      have hne01 : u[i] ≠ u[i + 1] := fun h ↦ by
        have := hnodup.getElem_inj_iff.mp h; omega
      let u₁ := (u.set i u[i + 1]).set (i + 1) u[i]
      have hadj₁ : IsDistinctAdjSwap u u₁ := ⟨i, hi1_lt, hne01, rfl⟩
      have hu₁_nodup : u₁.Nodup := (isDistinctAdjSwap_perm hadj₁).nodup_iff.mpr hnodup
      have hpar₁ := not_even_listInvCount_add_of_isDistinctAdjSwap hadj₁
      have hu₁_len : u₁.length = u.length := by simp [u₁]
      obtain ⟨hu₂_nodup, hpar₂⟩ := ih u₁ (i + 1) j (by omega) (by omega) (by omega) hu₁_nodup
      set u₂ := (u₁.set (i + 1) (u₁[j]'(by omega))).set j (u₁[i + 1]'(by omega))
      have hu₂_len : u₂.length = u.length := by simp [u₂, u₁]
      have hne01' : u₂[i]'(by omega) ≠ u₂[i + 1]'(by omega) := fun h ↦ by
        have := hu₂_nodup.getElem_inj_iff.mp h; omega
      let u₃ := (u₂.set i (u₂[i + 1]'(by omega))).set (i + 1) (u₂[i]'(by omega))
      have hadj₃ : IsDistinctAdjSwap u₂ u₃ := ⟨i, by omega, hne01', rfl⟩
      have hu₃_nodup : u₃.Nodup := (isDistinctAdjSwap_perm hadj₃).nodup_iff.mpr hu₂_nodup
      have hpar₃ := not_even_listInvCount_add_of_isDistinctAdjSwap hadj₃
      have hu₃_eq : u₃ = (u.set i u[j]).set j u[i] := by
        refine List.ext_getElem (by simp [u₃, u₂, u₁]) fun k hk₁ hk₂ ↦ ?_
        have hku : k < u.length := by simpa using hk₂
        have hu₁_i : u₁[i]'(by omega) = u[i + 1] := by
          simp [u₁, List.getElem_set_ne (by omega : i + 1 ≠ i)]
        have hu₁_i1 : u₁[i + 1]'(by omega) = u[i] := by simp [u₁]
        have hu₁_j : u₁[j]'(by omega) = u[j] := by
          simp [u₁, List.getElem_set_ne (by omega : i + 1 ≠ j),
            List.getElem_set_ne (by omega : i ≠ j)]
        have hu₂_i : u₂[i]'(by omega) = u[i + 1] := by
          simp [u₂, List.getElem_set_ne (by omega : j ≠ i),
            List.getElem_set_ne (by omega : i + 1 ≠ i), hu₁_i]
        have hu₂_i1 : u₂[i + 1]'(by omega) = u[j] := by
          simp [u₂, List.getElem_set_ne (by omega : j ≠ i + 1), hu₁_j]
        rcases eq_or_ne k i with hki_eq | hki
        · simp only [hki_eq]
          simp [u₃, List.getElem_set_ne (by omega : i + 1 ≠ i),
            List.getElem_set_ne (by omega : j ≠ i), hu₂_i1]
        · rcases eq_or_ne k (i + 1) with hki1_eq | hki1
          · simp only [hki1_eq]
            simp [u₃, List.getElem_set_ne (by omega : j ≠ i + 1),
              List.getElem_set_ne (by omega : i ≠ i + 1), hu₂_i]
          · rcases eq_or_ne k j with hkj_eq | hkj
            · simp only [hkj_eq]
              simp [u₃, List.getElem_set_ne (by omega : i + 1 ≠ j),
                List.getElem_set_ne (by omega : i ≠ j), u₂, hu₁_i1]
            · simp [u₃, u₂, u₁, List.getElem_set_ne (Ne.symm hki1),
                List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hkj)]
      rw [hu₃_eq] at hu₃_nodup hpar₃
      refine ⟨hu₃_nodup, ?_⟩
      have h1' : Even 1 ↔ Even (listInvCount u₁ + listInvCount u) :=
        iff_of_false (by decide) (by rwa [Nat.add_comm])
      have h2' := even_succ_iff_of_not_even_add
        (by rwa [Nat.add_comm] : ¬ Even (listInvCount u₂ + listInvCount u₁)) h1'
      have h3' := even_succ_iff_of_not_even_add
        (by rwa [Nat.add_comm] :
          ¬ Even (listInvCount ((u.set i u[j]).set j u[i]) + listInvCount u₂)) h2'
      intro h
      rw [Nat.add_comm] at h
      exact absurd (h3'.mpr h) (by decide)

/-- Parity identity for distinct-value transposition paths on words with pairwise distinct entries
(`Nodup`): any `SwapPathLen m u v` satisfies $(-1)^m = (-1)^{\mathrm{inv}(u) - \mathrm{inv}(v)}$. -/
theorem neg_one_pow_eq_of_swapPathLen_nodup {m : ℕ} {u v : List ℕ} (hnodup : u.Nodup)
    (h : SwapPathLen m u v) :
    (-1 : ℤ) ^ m = ↑((-1 : ℤˣ) ^ ((listInvCount u : ℤ) - (listInvCount v : ℤ))) := by
  have hpar : Even m ↔ Even (listInvCount u + listInvCount v) := by
    induction h with
    | refl u => simp [Even.add_self]
    | step hstep _ ih =>
      obtain ⟨hwnodup, hne⟩ := isDistinctSwap_nodup_props hnodup hstep
      exact even_succ_iff_of_not_even_add hne (ih hwnodup)
  have hzpar : Even (listInvCount u + listInvCount v) ↔
      Even ((listInvCount u : ℤ) - (listInvCount v : ℤ)) := by
    rw [← Int.even_natCast, Nat.cast_add]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - (listInvCount v : ℤ), by omega⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + (listInvCount v : ℤ), by omega⟩⟩
  by_cases hev : Even m
  · rw [hev.neg_one_pow, Even.neg_one_zpow (hzpar.mp (hpar.mp hev)), Units.val_one]
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow,
      Odd.neg_one_zpow (Int.not_even_iff_odd.mp (mt (hpar.trans hzpar).mpr hev)),
      Units.val_neg, Units.val_one]

/-- Counterexample showing that non-adjacent distinct-value transposition paths do not preserve
parity when repeated letters occur: for $r = 2$, $\lambda = (3, 1) \vdash 4$ (empty $2$-core),
and $k = 3$, $a^{(3)}(\lambda) = (1, 0, 0)$ reaches $a^{(3)}(\varnothing) = (0, 1, 0)$ in both
$1$ step and $2$ steps of `IsDistinctSwap`, while $\mathrm{sign}_2^{(3)}(\lambda) = -1$. -/
theorem counterexample_distinctSwap_parity :
    let lam : YoungDiagram := YoungDiagram.ofRowLensFin ![3, 1] (by decide)
    HasEmptyCore 2 lam ∧
      rowColorSeq 2 3 lam = [1, 0, 0] ∧
      rowColorSeq 2 3 ⊥ = [0, 1, 0] ∧
      rSignK 2 3 lam = -1 ∧
      SwapPathLen 1 (rowColorSeq 2 3 lam) (rowColorSeq 2 3 ⊥) ∧
      SwapPathLen 2 (rowColorSeq 2 3 lam) (rowColorSeq 2 3 ⊥) := by
  intro lam
  have hrow : ∀ i : ℕ, lam.rowLen i =
      if hi : i < 2 then (![3, 1] : Fin 2 → ℕ) ⟨i, hi⟩ else 0 := by
    intro i
    by_cases hi : i < 2
    · rw [dite_eq_left hi]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · rw [dite_eq_right hi]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)
  have hseq1 : rowColorSeq 2 3 lam = [1, 0, 0] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [length_rowColorSeq] at hi₁
    rcases i with _ | _ | _ | i <;> simp [hrow] at hi₁ ⊢; omega
  have hseq0 : rowColorSeq 2 3 ⊥ = [0, 1, 0] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [length_rowColorSeq] at hi₁
    rcases i with _ | _ | _ | i <;> simp at hi₁ ⊢; omega
  have hsign : rSignK 2 3 lam = -1 := by
    rw [rSignK_def, rInvNum_def, rInvNum_def, hseq1, hseq0]
    decide
  have hstep1 : IsDistinctSwap [1, 0, 0] [0, 1, 0] :=
    ⟨0, 1, by decide, by decide, by decide, by decide⟩
  have hstep2a : IsDistinctSwap [1, 0, 0] [0, 0, 1] :=
    ⟨0, 2, by decide, by decide, by decide, by decide⟩
  have hstep2b : IsDistinctSwap [0, 0, 1] [0, 1, 0] :=
    ⟨1, 2, by decide, by decide, by decide, by decide⟩
  have hcore : HasEmptyCore 2 lam := by
    refine ⟨by decide, ?_⟩
    have hpq : lam.pCoreQuotientEquiv 2 (by decide) =
        (⟨⊥, YoungDiagram.isCore_bot 2⟩, ![⊥, YoungDiagram.horizontal 2]) := by
      rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
      refine ⟨![0, -1], fun r ↦ ?_, fun r ↦ ?_⟩
      · fin_cases r
        · change lam.abacusRunner 2 0 = (⊥ : YoungDiagram).shiftedBetaSet 0
          ext q
          simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply, hrow,
            YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
          refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hq ↦ ?_⟩
          · rcases i with _ | _ | i <;> simp at hi
            · omega
            · omega
            · have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega
          · rcases eq_or_ne q 0 with rfl | hq0
            · exact ⟨1, by simp⟩
            · have hq_le : q ≤ -1 := by omega
              have hnonneg : 0 ≤ -2 * q := by omega
              have htoNat : ((-2 * q).toNat : ℤ) = -2 * q := Int.toNat_of_nonneg hnonneg
              have hge2 : ¬ (-2 * q).toNat < 2 := by omega
              refine ⟨(-2 * q).toNat, ?_⟩
              rw [dite_eq_right hge2, htoNat]; omega
        · change lam.abacusRunner 2 1 = (YoungDiagram.horizontal 2).shiftedBetaSet (-1)
          ext q
          simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply, hrow,
            YoungDiagram.mem_shiftedBetaSet_iff]
          refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
          · rcases i with _ | _ | i <;> simp at hi
            · exact ⟨0, by simp only [YoungDiagram.rowLen_horizontal_zero]; omega⟩
            · exact ⟨1, by simp only [YoungDiagram.rowLen_horizontal_succ]; omega⟩
            · exact ⟨i / 2 + 1, by simp only [YoungDiagram.rowLen_horizontal_succ]; omega⟩
          · rcases i with _ | _ | i
            · simp only [YoungDiagram.rowLen_horizontal_zero] at hi
              exact ⟨0, by simp; omega⟩
            · simp only [YoungDiagram.rowLen_horizontal_succ] at hi
              refine ⟨3, ?_⟩
              simp only [show ¬ (3 : ℕ) < 2 by decide, ↓reduceDIte]
              push_cast at hi ⊢; omega
            · simp only [YoungDiagram.rowLen_horizontal_succ] at hi
              refine ⟨2 * i + 5, ?_⟩
              simp only [show ¬ (2 * i + 5 < 2) by omega, ↓reduceDIte]
              push_cast at hi ⊢; omega
      · fin_cases r
        · change (⊥ : YoungDiagram).abacusRunner 2 0 = (⊥ : YoungDiagram).shiftedBetaSet 0
          ext q; simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
            YoungDiagram.rowLen_bot, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
          exact ⟨fun ⟨i, hi⟩ ↦ by have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega,
            fun hq ↦ ⟨(-2 * q).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩⟩
        · change (⊥ : YoungDiagram).abacusRunner 2 1 = (⊥ : YoungDiagram).shiftedBetaSet (-1)
          ext q; simp only [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.intBetaNumber_apply,
            YoungDiagram.rowLen_bot, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
          exact ⟨fun ⟨i, hi⟩ ↦ by have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i; omega,
            fun hq ↦ ⟨(-2 * q - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩⟩
    exact congrArg (fun x ↦ (x.1 : YoungDiagram)) hpq
  rw [hseq1, hseq0]
  exact ⟨hcore, rfl, rfl, hsign,
    SwapPathLen.step hstep1 (SwapPathLen.refl _),
    SwapPathLen.step hstep2a (SwapPathLen.step hstep2b (SwapPathLen.refl _))⟩

private theorem exists_adjSwapPathLen_sorted (u : List ℕ) :
    ∃ (s : List ℕ) (m : ℕ), List.Pairwise (· ≤ ·) s ∧ AdjSwapPathLen m u s := by
  suffices H : ∀ (k : ℕ) (u : List ℕ), listInvCount u = k →
      ∃ (s : List ℕ) (m : ℕ), List.Pairwise (· ≤ ·) s ∧ AdjSwapPathLen m u s from
    H (listInvCount u) u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hk
    by_cases hsorted : List.Pairwise (· ≤ ·) u
    · exact ⟨u, 0, hsorted, AdjSwapPathLen.refl u⟩
    · have hex_adj : ∃ (i : ℕ) (hi : i + 1 < u.length), u[i + 1] < u[i] := by
        by_contra hno
        push Not at hno
        have hne_nil : u ≠ [] := fun h ↦ hsorted (h ▸ List.Pairwise.nil)
        obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 :=
          ⟨u.length - 1, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.mpr hne_nil)).symm⟩
        have hmono : Monotone fun i : Fin (n + 1) ↦ u[i.1]'(by omega) :=
          Fin.monotone_iff_le_succ.mpr fun i ↦ by
            simpa [Fin.val_castSucc, Fin.val_succ] using hno i.1 (by omega)
        apply hsorted
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        exact hmono (a := ⟨i, by omega⟩) (b := ⟨j, by omega⟩) (Fin.mk_le_mk.mpr hij.le)
      obtain ⟨i, hi, hgt⟩ := hex_adj
      let u' := (u.set i u[i + 1]).set (i + 1) u[i]
      have hadj : IsDistinctAdjSwap u u' := ⟨i, hi, by omega, rfl⟩
      have hinv := (listInvCount_adjSwap hi (by omega : u[i] ≠ u[i + 1])).2 hgt
      have hlt_inv : listInvCount u' < k := by dsimp only [u']; omega
      obtain ⟨s, m, hs, hm⟩ := ih (listInvCount u') hlt_inv u' rfl
      exact ⟨s, m + 1, hs, AdjSwapPathLen.step hadj hm⟩

private theorem adjSwapPathLen_perm {m : ℕ} {u v : List ℕ} (h : AdjSwapPathLen m u v) :
    v.Perm u := by
  induction h with
  | refl _ => exact List.Perm.refl _
  | step hstep _ ih => exact ih.trans (isDistinctAdjSwap_perm hstep)

/-- Any two lists that are permutations of each other can be connected by a sequence of adjacent
transpositions of distinct values. -/
theorem exists_adjSwapPathLen_of_perm {u v : List ℕ} (hperm : u.Perm v) :
    ∃ m, AdjSwapPathLen m u v := by
  obtain ⟨s₁, m₁, hs₁, hm₁⟩ := exists_adjSwapPathLen_sorted u
  obtain ⟨s₂, m₂, hs₂, hm₂⟩ := exists_adjSwapPathLen_sorted v
  have hs_perm : s₁.Perm s₂ :=
    (adjSwapPathLen_perm hm₁).trans (hperm.trans (adjSwapPathLen_perm hm₂).symm)
  have hs_eq : s₁ = s₂ :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) hs₁ hs₂ hs_perm
  subst hs_eq; exact ⟨m₁ + m₂, adjSwapPathLen_trans hm₁ (adjSwapPathLen_symm hm₂)⟩

/-- Padding by one zero row ($x \mapsto (x + 1) \bmod r$ and appending $0$) preserves
`AdjSwapPathLen`. -/
theorem adjSwapPathLen_map_add_mod_append_zero {r : ℕ} {u v : List ℕ}
    (hu : ∀ x ∈ u, x < r) {m : ℕ} (h : AdjSwapPathLen m u v) :
    AdjSwapPathLen m (u.map (fun x ↦ (x + 1) % r) ++ [0])
      (v.map (fun x ↦ (x + 1) % r) ++ [0]) := by
  induction h with
  | refl _ => exact AdjSwapPathLen.refl _
  | @step m u w v hstep hrest ih =>
    have hw : ∀ x ∈ w, x < r := fun x hx ↦ hu x ((isDistinctAdjSwap_perm hstep).mem_iff.mp hx)
    obtain ⟨l₁, a, b, l₂, hne, rfl, rfl⟩ := (isDistinctAdjSwap_iff_append u w).mp hstep
    have ha : a < r := hu a (by simp)
    have hb : b < r := hu b (by simp)
    have hne' : (a + 1) % r ≠ (b + 1) % r := by
      intro heq
      rcases lt_or_eq_of_le (show a + 1 ≤ r by omega) with ha1 | ha1 <;>
        rcases lt_or_eq_of_le (show b + 1 ≤ r by omega) with hb1 | hb1
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
      · rw [Nat.mod_eq_of_lt ha1, hb1, Nat.mod_self] at heq; omega
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
      · omega
    have hstep' : IsDistinctAdjSwap
        ((l₁ ++ a :: b :: l₂).map (fun x ↦ (x + 1) % r) ++ [0])
        ((l₁ ++ b :: a :: l₂).map (fun x ↦ (x + 1) % r) ++ [0]) := by
      rw [isDistinctAdjSwap_iff_append]
      refine ⟨l₁.map (fun x ↦ (x + 1) % r), (a + 1) % r, (b + 1) % r,
        l₂.map (fun x ↦ (x + 1) % r) ++ [0], hne', ?_, ?_⟩ <;> simp
    exact AdjSwapPathLen.step hstep' (ih hw)

/-- **Independence of $\mathrm{sign}_r^{(k)}(\lambda)$ from $k \ge \lambda'_0$**: when `lam` has an
empty $r$-core and $\lambda'_0 \le k$, $\mathrm{sign}_r^{(k + 1)}(\lambda) =
\mathrm{sign}_r^{(k)}(\lambda)$. -/
theorem rSignK_succ {r k : ℕ} {lam : YoungDiagram} (hcore : HasEmptyCore r lam)
    (hk : lam.colLen 0 ≤ k) : rSignK r (k + 1) lam = rSignK r k lam := by
  have hr : 0 < r := hcore.1
  obtain ⟨m, hm⟩ := exists_adjSwapPathLen_of_perm (perm_rowColorSeq_of_hasEmptyCore hcore hk)
  have hu : ∀ x ∈ rowColorSeq r k lam, x < r := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [getElem_rowColorSeq]; exact Nat.mod_lt _ hr
  have hm' := adjSwapPathLen_map_add_mod_append_zero hu hm
  rw [← rowColorSeq_succ hr hk, ← rowColorSeq_succ hr (by simp : (⊥ : YoungDiagram).colLen 0 ≤ k)]
    at hm'
  have hs1 := neg_one_pow_eq_of_adjSwapPathLen hm
  have hs2 := neg_one_pow_eq_of_adjSwapPathLen hm'
  rw [rSignK_eq_neg_one_zpow, rSignK_eq_neg_one_zpow, rInvNum_def, rInvNum_def,
    rInvNum_def, rInvNum_def, ← hs1, ← hs2]

/-- The $k$-independent **$r$-sign** $\mathrm{sign}_r(\lambda) :=
\mathrm{sign}_r^{(\lambda'_0)}(\lambda)$ of a Young diagram `lam`. -/
def rSign (r : ℕ) (lam : YoungDiagram) : ℤ := rSignK r (lam.colLen 0) lam

/-- Definitional formula for `rSign`. -/
theorem rSign_def (r : ℕ) (lam : YoungDiagram) : rSign r lam = rSignK r (lam.colLen 0) lam := rfl

/-- For every Young diagram `lam` with empty $r$-core and every $k \ge \lambda'_0$,
$\mathrm{sign}_r^{(k)}(\lambda) = \mathrm{sign}_r(\lambda)$. -/
theorem rSignK_eq_rSign {r k : ℕ} {lam : YoungDiagram} (hcore : HasEmptyCore r lam)
    (hk : lam.colLen 0 ≤ k) : rSignK r k lam = rSign r lam := by
  obtain ⟨d, rfl⟩ : ∃ d, k = lam.colLen 0 + d := ⟨k - lam.colLen 0, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, rSignK_succ hcore (Nat.le_add_right _ _), ih (Nat.le_add_right _ _)]

/-- The $r$-sign of the empty diagram $\bot$ is $1$. -/
@[simp, grind =]
theorem rSign_bot (r : ℕ) : rSign r ⊥ = 1 := by rw [rSign_def, rSignK_bot]

end Papers.arxiv_2107_11899

end
