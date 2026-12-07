module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2107_09149.Defs

import Mathlib.Tactic.NormNum

/-!
# Partition Counts, Interval Averages, Catalan Staircase Intervals, and Growth Constants

This module develops the enumerative specializations (`countPartitionsOfLen`, `countPartitions`,
`shiftedSumIntervals`, `sumIntervals`, `singleVarGenSeries`), interval averages (`avgIntervalCard`,
`avgIntervalCardLe`), the explicit Dyck-word bijection for shifted staircase intervals
`staircaseInterval k m` and `baseStaircaseInterval k`, and the rational asymptotic growth
constants `growthConst k` for $1 \le k \le 7$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».countPartitionsOfLen`, `Papers.«arxiv-2107.09149».countPartitions`,
  `Papers.«arxiv-2107.09149».shiftedSumIntervals`, `Papers.«arxiv-2107.09149».sumIntervals`,
  `Papers.«arxiv-2107.09149».singleVarGenSeries`: partition counts $c_{k, n}$, $c_n$, shifted
  interval sums $C_{k, n}^m$, $C_{k, n}$, single-variable series $Q_k(X_m)$, and substitution
  identities `subst_diagZeroSubst_genSeries` and `subst_shiftedVarSubst_genSeriesPoly`.
- `Papers.«arxiv-2107.09149».avgIntervalCard`, `Papers.«arxiv-2107.09149».avgIntervalCardLe`:
  average lower-ideal cardinalities $A_{k, n}$ and $A_{\le k, n}$.
- `Papers.«arxiv-2107.09149».staircaseDiagram`, `Papers.«arxiv-2107.09149».staircaseInterval`,
  `Papers.«arxiv-2107.09149».baseStaircaseInterval`,
  `Papers.«arxiv-2107.09149».baseStaircaseIntervalEquivDyckWord`,
  `Papers.«arxiv-2107.09149».card_baseStaircaseInterval`,
  `Papers.«arxiv-2107.09149».card_staircaseInterval`: staircase intervals $I_{k, m}$, $I_k$, and
  the explicit Dyck word bijection yielding cardinality `catalan k`.
- `Papers.«arxiv-2107.09149».growthConst`, `Papers.«arxiv-2107.09149».growthConstReal`, and
  `growthConst_one` through `growthConst_seven`: asymptotic growth constant $G_k$ and exact
  evaluations for $1 \le k \le 7$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2 (pp. 2–5, lines 241–318, `\label{S:main_results}`, `\label{TBL:Gk}`,
  `\label{Rem:At_most_k}`): `countPartitionsOfLen`, `countPartitions`, `sumIntervals`,
  `avgIntervalCard`, `avgIntervalCardLe`, `staircaseDiagram`, `baseStaircaseInterval`,
  `baseStaircaseIntervalEquivDyckWord`, `card_baseStaircaseInterval`, `growthConst`,
  `growthConstReal`, `growthConst_one` .. `growthConst_seven`.
- Section 4 (pp. 9–11, lines 634–635, 661–663, 699–702): `shiftedSumIntervals`,
  `singleVarGenSeries`, `staircaseInterval`, `card_staircaseInterval`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries

namespace Papers.arxiv_2107_09149

/-! ### 1. Partition Counts, Shifted Interval Sums & Variable Specializations -/

private theorem colLen_zero_le_card (lam : YoungDiagram) : lam.colLen 0 ≤ lam.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen lam le_rfl]
  calc lam.colLen 0 = ∑ _i ∈ Finset.range (lam.colLen 0), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (lam.colLen 0), lam.rowLen i :=
      Finset.sum_le_sum fun i hi ↦
        (mem_partitionsOfLen_iff_rowLen.mp rfl).1 i (Finset.mem_range.mp hi)

/-- Finite set of partitions `lam` with `lam.colLen 0 = k` and `lam.card + m * lam.rowLen 0 = n`. -/
noncomputable def shiftedPartitionFinset (k m n : ℕ) : Finset YoungDiagram :=
  (Finset.Iic (rectDiagram n n)).filter fun lam ↦
    lam.colLen 0 = k ∧ lam.card + m * lam.rowLen 0 = n

@[simp]
theorem mem_shiftedPartitionFinset_iff {k m n : ℕ} {lam : YoungDiagram} :
    lam ∈ shiftedPartitionFinset k m n ↔
      lam.colLen 0 = k ∧ lam.card + m * lam.rowLen 0 = n := by
  simp only [shiftedPartitionFinset, Finset.mem_filter, Finset.mem_Iic, le_rectDiagram_iff,
    YoungDiagram.fitsInBox_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨(colLen_zero_le_card lam).trans (by omega), ?_⟩, h⟩⟩
  have hrow : lam.rowLen 0 ≤ lam.card := by
    rw [← YoungDiagram.colLen_transpose, ← YoungDiagram.card_transpose]
    exact colLen_zero_le_card lam.transpose
  exact hrow.trans (by omega)

/-- Number $c_{k, n}$ of partitions of rank `n` and length `k`. -/
noncomputable def countPartitionsOfLen (k n : ℕ) : ℕ :=
  Nat.card {lam : YoungDiagram // lam.colLen 0 = k ∧ lam.card = n}

theorem countPartitionsOfLen_def (k n : ℕ) :
    countPartitionsOfLen k n =
      Nat.card {lam : YoungDiagram // lam.colLen 0 = k ∧ lam.card = n} := rfl

theorem countPartitionsOfLen_eq_card_finset (k n : ℕ) :
    countPartitionsOfLen k n = (shiftedPartitionFinset k 0 n).card := by
  rw [countPartitionsOfLen_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun lam ↦ by simp)

/-- Total number $c_n$ of partitions of rank `n`. -/
noncomputable def countPartitions (n : ℕ) : ℕ := Nat.card {lam : YoungDiagram // lam.card = n}

theorem countPartitions_def (n : ℕ) :
    countPartitions n = Nat.card {lam : YoungDiagram // lam.card = n} := rfl

theorem countPartitions_eq_card_partition (n : ℕ) :
    countPartitions n = Fintype.card n.Partition := by
  rw [countPartitions_def, Nat.card_congr YoungDiagram.equivPartition, Nat.card_eq_fintype_card]

@[simp, grind =]
theorem countPartitionsOfLen_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    countPartitionsOfLen k n = 0 := by
  rw [countPartitionsOfLen_eq_card_finset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro lam hlam
  obtain ⟨hk, hn⟩ := mem_shiftedPartitionFinset_iff.mp hlam
  have := colLen_zero_le_card lam; omega

@[simp]
theorem countPartitionsOfLen_zero_left (n : ℕ) :
    countPartitionsOfLen 0 n = if n = 0 then 1 else 0 := by
  rw [countPartitionsOfLen_eq_card_finset]
  split_ifs with hn
  · subst hn
    have heq : shiftedPartitionFinset 0 0 0 = {⊥} := by
      ext lam; simp only [mem_shiftedPartitionFinset_iff, zero_mul, add_zero, Finset.mem_singleton]
      refine ⟨fun ⟨hk, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      have : lam ∈ PartitionsOfLen 0 := hk
      rwa [partitionsOfLen_zero, Set.mem_singleton_iff] at this
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro lam hlam
    obtain ⟨hk, hc⟩ := mem_shiftedPartitionFinset_iff.mp hlam
    have : lam ∈ PartitionsOfLen 0 := hk
    rw [partitionsOfLen_zero, Set.mem_singleton_iff] at this
    subst this; simp only [card_bot_youngDiagram, zero_mul, add_zero] at hc
    exact absurd hc.symm hn

/-- For `1 ≤ k ≤ n`, `countPartitionsOfLen k n > 0` (witnessed by `(n - k + 1, 1, ..., 1)`). -/
theorem countPartitionsOfLen_pos {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    0 < countPartitionsOfLen k n := by
  rw [countPartitionsOfLen_eq_card_finset, Finset.card_pos]
  let f : Fin k → ℕ := fun i ↦ if i.1 = 0 then n - k + 1 else 1
  have hf : Antitone f := fun i j hij ↦ by
    dsimp only [f]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]; omega
    · exfalso; have : i.1 ≤ j.1 := hij; omega
    · simp [hi, hj]
  refine ⟨YoungDiagram.ofRowLensFin f hf, mem_shiftedPartitionFinset_iff.mpr ⟨?_, ?_⟩⟩
  · exact colLen_zero_ofRowLensFin_of_pos hf fun i ↦ by dsimp only [f]; split_ifs <;> omega
  · rw [zero_mul, add_zero, YoungDiagram.card_ofRowLensFin]
    cases k with
    | zero => omega
    | succ k' =>
      rw [Fin.sum_univ_succ]
      have h0 : f 0 = n - (k' + 1) + 1 := ite_eq_left rfl
      have hrest : ∑ i : Fin k', f i.succ = k' := by simp [f]
      rw [h0, hrest]; omega

/-- Shifted sum of interval cardinalities
$C_{k, n}^m = \sum_{\lambda \in \Lambda(k),\, |\lambda| + m\lambda_1 = n} \#[\emptyset, \lambda]$
over rank-shifted partitions of length `k`. -/
noncomputable def shiftedSumIntervals (k m n : ℕ) : ℕ :=
  ∑ lam ∈ shiftedPartitionFinset k m n, (Finset.Icc (⊥ : YoungDiagram) lam).card

theorem shiftedSumIntervals_def (k m n : ℕ) :
    shiftedSumIntervals k m n =
      ∑ lam ∈ shiftedPartitionFinset k m n, (Finset.Icc (⊥ : YoungDiagram) lam).card := rfl

/-- Unshifted sum of interval cardinalities $C_{k, n} = C_{k, n}^0$. -/
noncomputable def sumIntervals (k n : ℕ) : ℕ := shiftedSumIntervals k 0 n

theorem sumIntervals_def (k n : ℕ) : sumIntervals k n = shiftedSumIntervals k 0 n := rfl

@[simp, grind =]
theorem shiftedSumIntervals_zero (k n : ℕ) : shiftedSumIntervals k 0 n = sumIntervals k n := rfl

@[simp]
theorem shiftedSumIntervals_eq_zero_of_lt {k m n : ℕ} (hk : 1 ≤ k) (h : n < k + m) :
    shiftedSumIntervals k m n = 0 := by
  rw [shiftedSumIntervals_def]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  obtain ⟨hlen, hsum⟩ := mem_shiftedPartitionFinset_iff.mp hlam
  have hcard : k ≤ lam.card := hlen ▸ colLen_zero_le_card lam
  have hrow : 1 ≤ lam.rowLen 0 := (mem_partitionsOfLen_iff_rowLen.mp hlen).1 0 (by omega)
  have hm : m ≤ m * lam.rowLen 0 := Nat.le_mul_of_pos_right m hrow
  omega

@[simp, grind =]
theorem sumIntervals_eq_zero_of_lt {k n : ℕ} (h : n < k) : sumIntervals k n = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · rw [sumIntervals_def]; exact shiftedSumIntervals_eq_zero_of_lt hk (by omega)

@[simp]
theorem shiftedSumIntervals_zero_left (m n : ℕ) :
    shiftedSumIntervals 0 m n = if n = 0 then 1 else 0 := by
  rw [shiftedSumIntervals_def]
  split_ifs with hn
  · subst hn
    have heq : shiftedPartitionFinset 0 m 0 = {⊥} := by
      ext lam; simp only [mem_shiftedPartitionFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hk, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      have : lam ∈ PartitionsOfLen 0 := hk
      rwa [partitionsOfLen_zero, Set.mem_singleton_iff] at this
    simp [heq]
  · refine Finset.sum_eq_zero fun lam hlam ↦ ?_
    obtain ⟨hk, hs⟩ := mem_shiftedPartitionFinset_iff.mp hlam
    have : lam ∈ PartitionsOfLen 0 := hk
    rw [partitionsOfLen_zero, Set.mem_singleton_iff] at this
    subst this; simp only [card_bot_youngDiagram, YoungDiagram.rowLen_bot, mul_zero, add_zero] at hs
    exact absurd hs.symm hn

/-- Single-variable formal power series
$Q_k(X_m) = \sum_{n \ge 0} C_{k, n}^m x^n \in R\llbracket X \rrbracket$. -/
noncomputable def singleVarGenSeries (R : Type*) [CommRing R] (k m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (shiftedSumIntervals k m n : R)

theorem singleVarGenSeries_def (R : Type*) [CommRing R] (k m : ℕ) :
    singleVarGenSeries R k m = PowerSeries.mk fun n ↦ (shiftedSumIntervals k m n : R) := rfl

@[simp, grind =]
theorem coeff_singleVarGenSeries (R : Type*) [CommRing R] (k m n : ℕ) :
    PowerSeries.coeff n (singleVarGenSeries R k m) = (shiftedSumIntervals k m n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem singleVarGenSeries_zero_left (R : Type*) [CommRing R] (m : ℕ) :
    singleVarGenSeries R 0 m = 1 := by ext n; simp [PowerSeries.coeff_one]

private theorem constantCoeff_powerSeries_X (R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_def (rfl : (0 : Unit →₀ ℕ) () = 0), PowerSeries.coeff_X]
  simp

/-- Substitution family `(X, ..., X, 0)` sending $x_i \mapsto X$ and $y \mapsto 0$ in `R⟦X⟧`. -/
noncomputable def diagZeroSubst (R : Type*) [CommRing R] (k : ℕ) : Fin (k + 1) → R⟦X⟧ :=
  Fin.lastCases 0 (fun _ ↦ PowerSeries.X)

theorem hasSubst_diagZeroSubst (R : Type*) [CommRing R] (k : ℕ) :
    MvPowerSeries.HasSubst (diagZeroSubst R k) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    cases s using Fin.lastCases with
    | last => simp [diagZeroSubst]
    | cast _ => simp [diagZeroSubst, constantCoeff_powerSeries_X]

/-- Substituting $x_1 = \dots = x_k = X$ and $y = 0$ into `genSeries R k` yields
$\sum_{n=0}^\infty c_{k, n} X^n$. -/
theorem subst_diagZeroSubst_genSeries (R : Type*) [CommRing R] (k : ℕ) :
    MvPowerSeries.subst (diagZeroSubst R k) (genSeries R k) =
      PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : R) := by
  classical
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff,
    MvPowerSeries.coeff_subst (hasSubst_diagZeroSubst R k), countPartitionsOfLen_eq_card_finset]
  have hprod : ∀ d : Fin (k + 1) →₀ ℕ,
      (d.prod fun s m ↦ diagZeroSubst R k s ^ m) =
        if d (Fin.last k) = 0 then (PowerSeries.X : R⟦X⟧) ^ (∑ i : Fin k, d (Fin.castSucc i))
        else 0 := fun d ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
    have hf : ∏ i : Fin k, diagZeroSubst R k (Fin.castSucc i) ^ d (Fin.castSucc i) =
        (PowerSeries.X : R⟦X⟧) ^ (∑ i : Fin k, d (Fin.castSucc i)) := by
      simp [diagZeroSubst, Finset.prod_pow_eq_pow_sum]
    rw [hf]; simp only [diagZeroSubst, Fin.lastCases_last]
    by_cases h0 : d (Fin.last k) = 0
    · simp [h0]
    · simp [h0, zero_pow h0]
  simp_rw [hprod, PowerSeries.coeff_coeToMvPowerSeries]
  let S := shiftedPartitionFinset k 0 n
  rw [finsum_eq_sum_of_support_subset _ (s := S.image fun lam ↦ monomialExp k lam 0)]
  · rw [Finset.sum_image, Finset.card_eq_sum_ones, Nat.cast_sum]
    · refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      obtain ⟨hlen, hcard⟩ := mem_shiftedPartitionFinset_iff.mp hlam
      rw [zero_mul, add_zero] at hcard
      have hsum : ∑ i : Fin k, monomialExp k lam 0 (Fin.castSucc i) = n := by
        simp_rw [monomialExp_castSucc]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.rowLen i) k,
          ← YoungDiagram.card_eq_sum_range_rowLen lam (le_of_eq hlen), hcard]
      rw [coeff_genSeries_monomialExp R hlen 0, coeff_intervalPoly_zero, map_one,
        monomialExp_last, ite_eq_left rfl, PowerSeries.coeff_X_pow, ite_eq_left hsum.symm]
      simp
    · intro x hx y hy hxy
      obtain ⟨hxk, _⟩ := mem_shiftedPartitionFinset_iff.mp hx
      obtain ⟨hyk, _⟩ := mem_shiftedPartitionFinset_iff.mp hy
      rw [← YoungDiagram.ofRowLensFin_rowLen x hxk.le, ← YoungDiagram.ofRowLensFin_rowLen y hyk.le]
      congr 1; funext i
      simpa using congrArg (fun e : Fin (k + 1) →₀ ℕ ↦ e (Fin.castSucc i)) hxy
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    rw [coeff_genSeries] at hd; dsimp only at hd
    by_cases hv : Antitone (fun i : Fin k ↦
        (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ d (Fin.castSucc i)) i) ∧
        ∀ i : Fin k, 1 ≤ (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ d (Fin.castSucc i)) i
    · rw [dite_eq_left hv] at hd
      by_cases hd0 : d (Fin.last k) = 0
      · rw [ite_eq_left hd0, PowerSeries.coeff_X_pow] at hd
        by_cases hsum : n = ∑ i : Fin k, d (Fin.castSucc i)
        · let lam := YoungDiagram.ofRowLensFin
            (fun i : Fin k ↦ (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ d (Fin.castSucc i)) i)
            hv.1
          refine Finset.mem_image.mpr ⟨lam, mem_shiftedPartitionFinset_iff.mpr
            ⟨colLen_zero_ofRowLensFin_of_pos hv.1 hv.2, by
              rw [zero_mul, add_zero, YoungDiagram.card_ofRowLensFin, hsum]; rfl⟩, ?_⟩
          ext s; cases s using Fin.lastCases with
          | last => simp [hd0]
          | cast i => simp [lam]
        · rw [ite_eq_right hsum, smul_zero] at hd; exact absurd rfl hd
      · rw [ite_eq_right hd0, map_zero, smul_zero] at hd; exact absurd rfl hd
    · rw [dite_eq_right hv, zero_smul] at hd; exact absurd rfl hd

/-- Substitution family `(X^{m+1}, X, ..., X)` on `Fin k` for `Q_k(X_m)`. -/
noncomputable def shiftedVarSubst (R : Type*) [CommRing R] (k m : ℕ) : Fin k → R⟦X⟧ :=
  fun i ↦ if i.1 = 0 then (PowerSeries.X : R⟦X⟧) ^ (m + 1) else PowerSeries.X

/-- Definitional unfolding of `shiftedVarSubst`. -/
theorem shiftedVarSubst_def (R : Type*) [CommRing R] (k m : ℕ) (i : Fin k) :
    shiftedVarSubst R k m i =
      if i.1 = 0 then (PowerSeries.X : R⟦X⟧) ^ (m + 1) else PowerSeries.X := rfl

theorem hasSubst_shiftedVarSubst (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries.HasSubst (shiftedVarSubst R k m) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    dsimp only [shiftedVarSubst]; split_ifs
    · rw [map_pow, constantCoeff_powerSeries_X, zero_pow (Nat.succ_ne_zero m)]
    · exact constantCoeff_powerSeries_X R

/-- Evaluating `y ↦ 1` on `genSeriesPoly R k` and substituting `shiftedVarSubst R k m`
recovers `singleVarGenSeries R k m` ($Q_k(X_m)$). -/
theorem subst_shiftedVarSubst_genSeriesPoly (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries.subst (shiftedVarSubst R k m)
        (MvPowerSeries.map (Polynomial.evalRingHom 1) (genSeriesPoly R k)) =
      singleVarGenSeries R k m := by
  classical
  ext n
  rw [coeff_singleVarGenSeries, PowerSeries.coeff,
    MvPowerSeries.coeff_subst (hasSubst_shiftedVarSubst R k m), shiftedSumIntervals_def]
  have hprod : ∀ a : Fin k →₀ ℕ,
      (a.prod fun i e ↦ shiftedVarSubst R k m i ^ e) =
        (PowerSeries.X : R⟦X⟧) ^
          ((∑ i : Fin k, a i) + m * (if hk : 0 < k then a ⟨0, hk⟩ else 0)) := fun a ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, dite_eq_left (Nat.succ_pos k')]
      have h0 : shiftedVarSubst R (k' + 1) m 0 ^ a 0 =
          (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * a 0) := by simp [shiftedVarSubst, pow_mul]
      have hrest : ∏ i : Fin k', shiftedVarSubst R (k' + 1) m i.succ ^ a i.succ =
          (PowerSeries.X : R⟦X⟧) ^ (∑ i : Fin k', a i.succ) := by
        simp [shiftedVarSubst, Finset.prod_pow_eq_pow_sum]
      rw [h0, hrest, ← pow_add]
      have hz : (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) = 0 := rfl
      rw [hz]; congr 1; ring
  simp_rw [hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow,
    MvPowerSeries.coeff_map, Polynomial.coe_evalRingHom]
  let S := shiftedPartitionFinset k m n
  rw [finsum_eq_sum_of_support_subset _ (s := S.image (partExp k))]
  · rw [Finset.sum_image, Nat.cast_sum]
    · refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      obtain ⟨hlen, hsum⟩ := mem_shiftedPartitionFinset_iff.mp hlam
      rw [coeff_genSeriesPoly_partExp R hlen, eval_map_intervalPoly]
      have hexp : (∑ i : Fin k, partExp k lam i) +
          m * (if hk : 0 < k then partExp k lam ⟨0, hk⟩ else 0) = n := by
        have hcard : ∑ i : Fin k, partExp k lam i = lam.card := by
          simp_rw [partExp_apply]
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.rowLen i) k,
            ← YoungDiagram.card_eq_sum_range_rowLen lam hlen.le]
        rw [hcard]
        by_cases hk : 0 < k
        · rw [dite_eq_left hk, partExp_apply]; exact hsum
        · have h0 : lam.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          rw [dite_eq_right hk, mul_zero]; rw [h0, mul_zero] at hsum; exact hsum
      rw [ite_eq_left hexp.symm]; simp
    · intro x hx y hy hxy
      obtain ⟨hxk, _⟩ := mem_shiftedPartitionFinset_iff.mp hx
      obtain ⟨hyk, _⟩ := mem_shiftedPartitionFinset_iff.mp hy
      rw [← YoungDiagram.ofRowLensFin_rowLen x hxk.le, ← YoungDiagram.ofRowLensFin_rowLen y hyk.le]
      congr 1; funext i; exact congrArg (fun a : Fin k →₀ ℕ ↦ a i) hxy
  · intro a ha
    simp only [Function.mem_support, ne_eq, coeff_genSeriesPoly] at ha
    by_cases hv : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i
    · rw [dite_eq_left hv] at ha
      by_cases hexp : n = (∑ i : Fin k, a i) + m * (if hk : 0 < k then a ⟨0, hk⟩ else 0)
      · let lam := YoungDiagram.ofRowLensFin (fun i : Fin k ↦ a i) hv.1
        refine Finset.mem_image.mpr ⟨lam, mem_shiftedPartitionFinset_iff.mpr
          ⟨colLen_zero_ofRowLensFin_of_pos hv.1 hv.2, ?_⟩, ?_⟩
        · rw [YoungDiagram.card_ofRowLensFin, hexp]
          by_cases hk : 0 < k
          · rw [dite_eq_left hk, show lam.rowLen 0 = a ⟨0, hk⟩ from rowLen_ofRowLensFin_nat hk]
          · rw [dite_eq_right hk,
              YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hv.1 (by omega)]
        · ext i; rw [partExp_apply, rowLen_ofRowLensFin_nat i.isLt]
      · rw [ite_eq_right hexp, smul_zero] at ha; exact absurd rfl ha
    · rw [dite_eq_right hv, Polynomial.eval_zero, zero_smul] at ha; exact absurd rfl ha

/-! ### 2. Average Interval Cardinalities $A_{k, n}$ and $A_{\le k, n}$ -/

/-- Average cardinality $A_{k, n} = C_{k, n} / c_{k, n}$ over $\lambda \in \Lambda(k)$ of rank
`n`. -/
noncomputable def avgIntervalCard (k n : ℕ) : ℝ :=
  (sumIntervals k n : ℝ) / (countPartitionsOfLen k n : ℝ)

theorem avgIntervalCard_def (k n : ℕ) :
    avgIntervalCard k n = (sumIntervals k n : ℝ) / (countPartitionsOfLen k n : ℝ) := rfl

/-- Average cardinality $A_{\le k, n} = \frac{\sum_{j=1}^k C_{j, n}}{\sum_{j=1}^k c_{j, n}}$
over $\lambda \in \Lambda(\le k)$ of positive rank `n`. -/
noncomputable def avgIntervalCardLe (k n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 k, (sumIntervals j n : ℝ)) /
    (∑ j ∈ Finset.Icc 1 k, (countPartitionsOfLen j n : ℝ))

theorem avgIntervalCardLe_def (k n : ℕ) :
    avgIntervalCardLe k n =
      (∑ j ∈ Finset.Icc 1 k, (sumIntervals j n : ℝ)) /
        (∑ j ∈ Finset.Icc 1 k, (countPartitionsOfLen j n : ℝ)) := rfl

/-- For `1 ≤ n`, $\sum_{j=1}^k c_{j, n}$ counts partitions in `PartitionsOfLenLe k` of rank `n`. -/
theorem sum_countPartitionsOfLen_Icc_eq_card_lenLe {k n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 k, countPartitionsOfLen j n =
      Nat.card {lam : YoungDiagram // lam ∈ PartitionsOfLenLe k ∧ lam.card = n} := by
  classical
  simp_rw [countPartitionsOfLen_eq_card_finset]
  rw [← Finset.card_biUnion]
  · set U := (Finset.Icc 1 k).biUnion fun j ↦ shiftedPartitionFinset j 0 n
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun lam ↦ ?_)
    simp only [U, Finset.mem_biUnion, Finset.mem_Icc, mem_shiftedPartitionFinset_iff, zero_mul,
      add_zero, mem_partitionsOfLenLe_iff]
    refine ⟨fun ⟨j, ⟨_, hjk⟩, hlen, hc⟩ ↦ ⟨hlen ▸ hjk, hc⟩,
      fun ⟨hle, hc⟩ ↦ ⟨lam.colLen 0, ⟨?_, hle⟩, rfl, hc⟩⟩
    by_contra h0
    have hcol0 : lam.colLen 0 = 0 := by omega
    have hbot : lam ∈ PartitionsOfLen 0 := hcol0
    rw [partitionsOfLen_zero, Set.mem_singleton_iff] at hbot
    subst hbot; rw [card_bot_youngDiagram] at hc; omega
  · intro i _ j _ hij
    simp only [Finset.disjoint_left, mem_shiftedPartitionFinset_iff]
    exact fun _ hxi hxj ↦ hij (hxi.1.symm.trans hxj.1)

/-! ### 3. Shifted Staircase Intervals $I_{k, m}$ & Catalan / Dyck Word Bijection -/

/-- Shifted staircase Young diagram $(m + k, m + k - 1, \dots, m + 1)$ of length `k`. -/
def staircaseDiagram (k m : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin k ↦ m + k - i.1)
    fun ⦃_ _⦄ hij ↦ Nat.sub_le_sub_left hij (m + k)

theorem staircaseDiagram_def (k m : ℕ) :
    staircaseDiagram k m =
      YoungDiagram.ofRowLensFin (fun i : Fin k ↦ m + k - i.1)
        fun ⦃_ _⦄ hij ↦ Nat.sub_le_sub_left hij (m + k) := rfl

@[simp, grind =]
theorem rowLen_staircaseDiagram (k m i : ℕ) :
    (staircaseDiagram k m).rowLen i = if i < k then m + k - i else 0 := by
  rw [staircaseDiagram_def]; split_ifs with hi
  · exact rowLen_ofRowLensFin_nat hi
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

@[simp, grind =]
theorem colLen_zero_staircaseDiagram (k m : ℕ) : (staircaseDiagram k m).colLen 0 = k :=
  colLen_zero_ofRowLensFin_of_pos _ fun i ↦ by have := i.isLt; omega

@[simp, grind =]
theorem staircaseDiagram_zero_left (m : ℕ) : staircaseDiagram 0 m = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

theorem staircaseDiagram_le_rectDiagram (k m : ℕ) :
    staircaseDiagram k m ≤ rectDiagram k (m + k) := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i; simp only [rowLen_staircaseDiagram, rowLen_rectDiagram]; split_ifs <;> omega

/-- Shifted staircase interval $I_{k, m} = [(m + k, \dots, m + 1),\, (m + k)^k]$. -/
noncomputable def staircaseInterval (k m : ℕ) : Finset YoungDiagram :=
  Finset.Icc (staircaseDiagram k m) (rectDiagram k (m + k))

theorem staircaseInterval_def (k m : ℕ) :
    staircaseInterval k m = Finset.Icc (staircaseDiagram k m) (rectDiagram k (m + k)) := rfl

theorem mem_staircaseInterval_iff {k m : ℕ} {lam : YoungDiagram} :
    lam ∈ staircaseInterval k m ↔
      (∀ i < k, m + k - i ≤ lam.rowLen i ∧ lam.rowLen i ≤ m + k) ∧
        ∀ i, k ≤ i → lam.rowLen i = 0 := by
  rw [staircaseInterval_def, Finset.mem_Icc, YoungDiagram.le_iff_forall_rowLen_le,
    YoungDiagram.le_iff_forall_rowLen_le]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun ⟨hbd, hzero⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have h1 := hlo i; have h2 := hhi i
    rw [rowLen_staircaseDiagram, ite_eq_left hi] at h1
    rw [rowLen_rectDiagram, ite_eq_left hi] at h2; exact ⟨h1, h2⟩
  · have h2 := hhi i
    rw [rowLen_rectDiagram, ite_eq_right (Nat.not_lt.mpr hi)] at h2
    exact Nat.eq_zero_of_le_zero h2
  · rw [rowLen_staircaseDiagram]; split_ifs with hi
    · exact (hbd i hi).1
    · exact Nat.zero_le _
  · rw [rowLen_rectDiagram]; split_ifs with hi
    · exact (hbd i hi).2
    · rw [hzero i (Nat.not_lt.mp hi)]

theorem colLen_zero_of_mem_staircaseInterval {k m : ℕ} {lam : YoungDiagram}
    (h : lam ∈ staircaseInterval k m) : lam.colLen 0 = k := by
  obtain ⟨hbd, hzero⟩ := mem_staircaseInterval_iff.mp h
  exact mem_partitionsOfLen_iff_rowLen.mpr ⟨fun i hi ↦ by have := (hbd i hi).1; omega, hzero⟩

theorem rowLen_pos_of_mem_staircaseInterval {k m : ℕ} {lam : YoungDiagram}
    (h : lam ∈ staircaseInterval k m) (i : Fin k) : 1 ≤ lam.rowLen i := by
  have := (mem_staircaseInterval_iff.mp h).1 i.1 i.isLt; have := i.isLt; omega

/-- Base staircase interval $I_k = I_{k, 0} = [(k, k - 1, \dots, 1),\, (k)^k]$. -/
noncomputable def baseStaircaseInterval (k : ℕ) : Finset YoungDiagram := staircaseInterval k 0

theorem baseStaircaseInterval_def (k : ℕ) : baseStaircaseInterval k = staircaseInterval k 0 := rfl

@[simp, grind =]
theorem staircaseInterval_zero_left (m : ℕ) : staircaseInterval 0 m = {⊥} := by
  simp [staircaseInterval_def]

@[simp, grind =]
theorem baseStaircaseInterval_zero : baseStaircaseInterval 0 = {⊥} := by
  simp [baseStaircaseInterval_def]

/-- Helper constructing a `YoungDiagram` from a weakly decreasing `Fin n → ℕ` without `Antitone`
strict-implicit binder transparency issues. -/
def mkDiagram {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i) :
    YoungDiagram :=
  YoungDiagram.ofRowLensFin f fun ⦃i j⦄ h ↦ hf i j h

theorem rowLen_mkDiagram {n : ℕ} {f : Fin n → ℕ}
    {hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i} {i : ℕ} (hi : i < n) :
    (mkDiagram f hf).rowLen i = f ⟨i, hi⟩ :=
  rowLen_ofRowLensFin_nat hi

theorem rowLen_mkDiagram_fin {n : ℕ} {f : Fin n → ℕ}
    {hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i} (i : Fin n) :
    (mkDiagram f hf).rowLen i = f i :=
  rowLen_mkDiagram i.isLt

theorem rowLen_mkDiagram_ge {n : ℕ} {f : Fin n → ℕ}
    {hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i} {i : ℕ} (hi : n ≤ i) :
    (mkDiagram f hf).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Row-shift bijection between `baseStaircaseInterval k` and `staircaseInterval k m`. -/
noncomputable def baseStaircaseEquivStaircaseInterval (k m : ℕ) :
    {lam : YoungDiagram // lam ∈ baseStaircaseInterval k} ≃
      {lam : YoungDiagram // lam ∈ staircaseInterval k m} where
  toFun lam :=
    ⟨mkDiagram (fun i : Fin k ↦ m + lam.1.rowLen i)
      (fun i j hij ↦ Nat.add_le_add_left (lam.1.rowLen_anti i j hij) m), by
      rw [mem_staircaseInterval_iff]
      have hmem := mem_staircaseInterval_iff.mp lam.2
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩
      rw [rowLen_mkDiagram hi]; dsimp only; have := hmem.1 i hi; omega⟩
  invFun μ :=
    ⟨mkDiagram (fun i : Fin k ↦ μ.1.rowLen i - m)
      (fun i j hij ↦ Nat.sub_le_sub_right (μ.1.rowLen_anti i j hij) m), by
      rw [baseStaircaseInterval_def, mem_staircaseInterval_iff]
      have hmem := mem_staircaseInterval_iff.mp μ.2
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩
      rw [rowLen_mkDiagram hi]; dsimp only; have := hmem.1 i hi; omega⟩
  left_inv lam := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    have hmem := mem_staircaseInterval_iff.mp lam.2
    by_cases hi : i < k
    · rw [rowLen_mkDiagram hi]; dsimp only; rw [rowLen_mkDiagram hi]; dsimp only; omega
    · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi), hmem.2 i (Nat.not_lt.mp hi)]
  right_inv μ := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    have hmem := mem_staircaseInterval_iff.mp μ.2
    by_cases hi : i < k
    · rw [rowLen_mkDiagram hi]; dsimp only; rw [rowLen_mkDiagram hi]; dsimp only
      have := (hmem.1 i hi).1; omega
    · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi), hmem.2 i (Nat.not_lt.mp hi)]

/-- First index `j < k` where `lam.rowLen (j + 1) ≤ k - j`, or `k` if none exists. -/
def staircaseTouchIdx (k : ℕ) (lam : YoungDiagram) : ℕ :=
  (List.range k).findIdx fun j ↦ decide (lam.rowLen (j + 1) ≤ k - j)

theorem staircaseTouchIdx_le (k : ℕ) (lam : YoungDiagram) : staircaseTouchIdx k lam ≤ k :=
  List.findIdx_le_length.trans (by simp)

private theorem rowLen_gt_of_lt_touchIdx {k : ℕ} {lam : YoungDiagram}
    {j : ℕ} (hj : j < staircaseTouchIdx k lam) : k + 1 - j ≤ lam.rowLen (j + 1) := by
  have hjk : j < k := lt_of_lt_of_le hj (staircaseTouchIdx_le k lam)
  have hnot := List.not_of_lt_findIdx hj
  simp only [List.getElem_range] at hnot
  have hle : ¬ (lam.rowLen (j + 1) ≤ k - j) := by simpa using hnot
  omega

private theorem rowLen_le_at_touchIdx {k : ℕ} {lam : YoungDiagram}
    (hlt : staircaseTouchIdx k lam < k) :
    lam.rowLen (staircaseTouchIdx k lam + 1) ≤ k - staircaseTouchIdx k lam := by
  have hlt' : List.findIdx (fun j ↦ decide (lam.rowLen (j + 1) ≤ k - j)) (List.range k) <
      (List.range k).length := by simpa [staircaseTouchIdx] using hlt
  have h := List.findIdx_getElem (w := hlt')
  simpa [staircaseTouchIdx] using h

/-- Inside subdiagram of `lam` at semilength `k + 1` in the Catalan decomposition. -/
def staircaseInsideDiag (k : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  let s := staircaseTouchIdx k lam
  mkDiagram (fun i : Fin s ↦ lam.rowLen (i.1 + 1) - (k + 1 - s))
    fun i j hij ↦ Nat.sub_le_sub_right (lam.rowLen_anti (i.1 + 1) (j.1 + 1) (by omega)) _

/-- Outside subdiagram of `lam` at semilength `k + 1` in the Catalan decomposition. -/
def staircaseOutsideDiag (k : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  let s := staircaseTouchIdx k lam
  mkDiagram (fun i : Fin (k - s) ↦ lam.rowLen (s + 1 + i.1))
    fun i j hij ↦ lam.rowLen_anti (s + 1 + i.1) (s + 1 + j.1) (by omega)

private theorem rowLen_staircaseOutsideDiag {k : ℕ} {lam : YoungDiagram} {i : ℕ}
    (hi : i < k - staircaseTouchIdx k lam) :
    (staircaseOutsideDiag k lam).rowLen i = lam.rowLen (staircaseTouchIdx k lam + 1 + i) :=
  rowLen_mkDiagram hi

/-- Computable map sending a Young diagram in `baseStaircaseInterval k` to a `DyckWord` of
semilength `k`. -/
@[no_expose] def staircaseToDyckAux : ℕ → YoungDiagram → DyckWord
  | 0, _ => 0
  | k + 1, lam =>
    have htouch_lt : staircaseTouchIdx k lam < k + 1 :=
      Nat.lt_succ_of_le (staircaseTouchIdx_le k lam)
    have hrem_lt : k - staircaseTouchIdx k lam < k + 1 := by omega
    (staircaseToDyckAux (staircaseTouchIdx k lam) (staircaseInsideDiag k lam)).nest +
      staircaseToDyckAux (k - staircaseTouchIdx k lam) (staircaseOutsideDiag k lam)
termination_by k _ => k

theorem semilength_staircaseToDyckAux (k : ℕ) (lam : YoungDiagram) :
    (staircaseToDyckAux k lam).semilength = k := by
  induction k using Nat.strongRecOn generalizing lam with
  | ind k ih =>
    rcases k with _ | k
    · rw [staircaseToDyckAux]; rfl
    · have hs : staircaseTouchIdx k lam ≤ k := staircaseTouchIdx_le k lam
      rw [staircaseToDyckAux, DyckWord.semilength_add, DyckWord.semilength_nest,
        ih _ (Nat.lt_succ_of_le hs), ih _ (by omega)]
      omega

/-- Row-length tuple joining an inside diagram `μ` of length `s` and an outside diagram `ν` of
length `r` beneath a top row of length `s + r + 1`. -/
def joinStaircaseTuple (s r : ℕ) (μ ν : YoungDiagram) (i : Fin (s + r + 1)) : ℕ :=
  if i.1 = 0 then s + r + 1
  else if i.1 ≤ s then r + 1 + μ.rowLen (i.1 - 1)
  else ν.rowLen (i.1 - 1 - s)

theorem antitone_joinStaircaseTuple {s r : ℕ} {μ ν : YoungDiagram}
    (hμ : μ ∈ baseStaircaseInterval s) (hν : ν ∈ baseStaircaseInterval r) :
    ∀ i j : Fin (s + r + 1), i ≤ j →
      joinStaircaseTuple s r μ ν j ≤ joinStaircaseTuple s r μ ν i := by
  intro i j hij
  have hμb := (mem_staircaseInterval_iff.mp hμ).1
  have hνb := (mem_staircaseInterval_iff.mp hν).1
  have hij_val : i.1 ≤ j.1 := hij
  dsimp only [joinStaircaseTuple]
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0]
    · rw [ite_eq_right hj0]
      by_cases hjs : j.1 ≤ s
      · rw [ite_eq_left hjs]; have := (hμb (j.1 - 1) (by omega)).2; omega
      · rw [ite_eq_right hjs]; have := (hνb (j.1 - 1 - s) (by omega)).2; omega
  · rw [ite_eq_right hi0, ite_eq_right (by omega : j.1 ≠ 0)]
    by_cases his : i.1 ≤ s
    · rw [ite_eq_left his]
      by_cases hjs : j.1 ≤ s
      · rw [ite_eq_left hjs]; exact Nat.add_le_add_left (μ.rowLen_anti _ _ (by omega)) _
      · rw [ite_eq_right hjs]
        have := (hμb (i.1 - 1) (by omega)).1; have := (hνb (j.1 - 1 - s) (by omega)).2; omega
    · rw [ite_eq_right his, ite_eq_right (by omega : ¬ j.1 ≤ s)]
      exact ν.rowLen_anti _ _ (by omega)

/-- Joins elements of `baseStaircaseInterval s` and `baseStaircaseInterval r` into an element of
`baseStaircaseInterval (s + r + 1)`. -/
noncomputable def staircaseJoin {s r : ℕ}
    (μ : {μ : YoungDiagram // μ ∈ baseStaircaseInterval s})
    (ν : {ν : YoungDiagram // ν ∈ baseStaircaseInterval r}) :
    {lam : YoungDiagram // lam ∈ baseStaircaseInterval (s + r + 1)} :=
  ⟨mkDiagram (joinStaircaseTuple s r μ.1 ν.1) (antitone_joinStaircaseTuple μ.2 ν.2), by
    rw [baseStaircaseInterval_def, mem_staircaseInterval_iff]
    have hμb := (mem_staircaseInterval_iff.mp μ.2).1
    have hνb := (mem_staircaseInterval_iff.mp ν.2).1
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩
    rw [rowLen_mkDiagram hi]
    dsimp only [joinStaircaseTuple]
    split_ifs with hi0 his
    · omega
    · have := hμb (i - 1) (by omega); omega
    · have := hνb (i - 1 - s) (by omega); omega⟩

private theorem rowLen_staircaseJoin {s r : ℕ}
    (μ : {μ : YoungDiagram // μ ∈ baseStaircaseInterval s})
    (ν : {ν : YoungDiagram // ν ∈ baseStaircaseInterval r})
    {i : ℕ} (hi : i < s + r + 1) :
    (staircaseJoin μ ν).1.rowLen i = joinStaircaseTuple s r μ.1 ν.1 ⟨i, hi⟩ :=
  rowLen_mkDiagram hi

private theorem rowLen_staircaseJoin_ge {s r : ℕ}
    (μ : {μ : YoungDiagram // μ ∈ baseStaircaseInterval s})
    (ν : {ν : YoungDiagram // ν ∈ baseStaircaseInterval r})
    {i : ℕ} (hi : s + r + 1 ≤ i) :
    (staircaseJoin μ ν).1.rowLen i = 0 :=
  rowLen_mkDiagram_ge hi

/-- Inverse map sending a `DyckWord` of semilength `k` to `baseStaircaseInterval k`. -/
@[no_expose] noncomputable def dyckToStaircase (w : DyckWord) :
    {lam : YoungDiagram // lam ∈ baseStaircaseInterval w.semilength} :=
  if hw : w = 0 then
    ⟨⊥, by have : w.semilength = 0 := by subst hw; rfl
           rw [this]; simp⟩
  else
    have hin_lt := DyckWord.semilength_insidePart_lt hw
    have hout_lt := DyckWord.semilength_outsidePart_lt hw
    have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hw
    let joined := staircaseJoin (dyckToStaircase w.insidePart) (dyckToStaircase w.outsidePart)
    ⟨joined.1, hsum ▸ joined.2⟩
termination_by w.semilength

/-- Plain `YoungDiagram`-valued inverse map `DyckWord → YoungDiagram` for the Catalan bijection. -/
@[no_expose] noncomputable def dyckToDiagram (w : DyckWord) : YoungDiagram :=
  (dyckToStaircase w).1

theorem dyckToDiagram_mem (w : DyckWord) :
    dyckToDiagram w ∈ baseStaircaseInterval w.semilength := (dyckToStaircase w).2

private theorem staircaseTouchIdx_join {s r : ℕ}
    (μ : {μ : YoungDiagram // μ ∈ baseStaircaseInterval s})
    (ν : {ν : YoungDiagram // ν ∈ baseStaircaseInterval r}) :
    staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 = s := by
  have hμb := (mem_staircaseInterval_iff.mp μ.2).1
  have hνb := (mem_staircaseInterval_iff.mp ν.2).1
  have hlt : ∀ j < s, ¬ ((staircaseJoin μ ν).1.rowLen (j + 1) ≤ s + r - j) := fun j hj ↦ by
    rw [rowLen_staircaseJoin μ ν (by omega)]
    dsimp only [joinStaircaseTuple]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have := (hμb j hj).1; rw [Nat.add_sub_cancel]; omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hlt0 : ∀ j < s, ¬ ((staircaseJoin μ ν).1.rowLen (j + 1) ≤ s - j) :=
      fun j hj ↦ by simpa using hlt j hj
    change List.findIdx (fun j ↦ decide ((staircaseJoin μ ν).1.rowLen (j + 1) ≤ s - j))
      (List.range s) = s
    exact (List.findIdx_eq_length.mpr fun j hj ↦ by
      simp [hlt0 j (List.mem_range.mp hj)]).trans List.length_range
  · rw [staircaseTouchIdx, List.findIdx_eq (by simp; omega)]
    refine ⟨?_, fun j hj ↦ by simp [hlt j hj]⟩
    simp only [List.getElem_range, decide_eq_true_eq]
    rw [rowLen_staircaseJoin μ ν (by omega)]
    dsimp only [joinStaircaseTuple]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have := (hνb 0 hr).2; rw [Nat.add_sub_cancel, Nat.sub_self]; omega

theorem staircaseToDyckAux_dyckToDiagram (w : DyckWord) :
    staircaseToDyckAux w.semilength (dyckToDiagram w) = w := by
  by_cases hw : w = 0
  · subst hw; rw [DyckWord.semilength_zero, staircaseToDyckAux]
  · have hin_lt := DyckWord.semilength_insidePart_lt hw
    have hout_lt := DyckWord.semilength_outsidePart_lt hw
    have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hw
    set s := w.insidePart.semilength
    set r := w.outsidePart.semilength
    let μ := dyckToStaircase w.insidePart
    let ν := dyckToStaircase w.outsidePart
    have hd : dyckToDiagram w = (staircaseJoin μ ν).1 := by
      rw [dyckToDiagram, dyckToStaircase, dite_eq_right hw]
    rw [← hsum, hd, staircaseToDyckAux]
    have htouch : staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 = s :=
      staircaseTouchIdx_join μ ν
    have hin : staircaseInsideDiag (s + r) (staircaseJoin μ ν).1 = dyckToDiagram w.insidePart := by
      rw [show dyckToDiagram w.insidePart = μ.1 from rfl]
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      by_cases hi : i < s
      · have hi' : i < staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 := htouch.symm ▸ hi
        rw [staircaseInsideDiag, rowLen_mkDiagram hi']
        dsimp only
        change (staircaseJoin μ ν).1.rowLen (i + 1) - (s + r + 1 - staircaseTouchIdx (s + r) _) =
          μ.1.rowLen i
        rw [htouch, rowLen_staircaseJoin μ ν (by omega)]
        dsimp only [joinStaircaseTuple]
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show s + r + 1 - s = r + 1 by omega, Nat.add_sub_cancel]
        omega
      · have hni' : staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 ≤ i :=
          htouch.symm ▸ Nat.not_lt.mp hi
        rw [staircaseInsideDiag, rowLen_mkDiagram_ge hni',
          (mem_staircaseInterval_iff.mp μ.2).2 i (Nat.not_lt.mp hi)]
    have hout :
        staircaseOutsideDiag (s + r) (staircaseJoin μ ν).1 = dyckToDiagram w.outsidePart := by
      rw [show dyckToDiagram w.outsidePart = ν.1 from rfl]
      have hsub : s + r - staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 = r := by omega
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      by_cases hi : i < r
      · have hi' : i < s + r - staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 := hsub.symm ▸ hi
        rw [staircaseOutsideDiag, rowLen_mkDiagram hi']
        dsimp only
        change (staircaseJoin μ ν).1.rowLen (staircaseTouchIdx (s + r) _ + 1 + i) = ν.1.rowLen i
        rw [htouch, rowLen_staircaseJoin μ ν (by omega)]
        dsimp only [joinStaircaseTuple]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
      · have hni' : s + r - staircaseTouchIdx (s + r) (staircaseJoin μ ν).1 ≤ i :=
          hsub.symm ▸ Nat.not_lt.mp hi
        rw [staircaseOutsideDiag, rowLen_mkDiagram_ge hni',
          (mem_staircaseInterval_iff.mp ν.2).2 i (Nat.not_lt.mp hi)]
    rw [hin, hout, htouch, show s + r - s = r by omega,
      staircaseToDyckAux_dyckToDiagram w.insidePart,
      staircaseToDyckAux_dyckToDiagram w.outsidePart]
    exact DyckWord.nest_insidePart_add_outsidePart hw
termination_by w.semilength

theorem dyckToDiagram_staircaseToDyckAux :
    ∀ (k : ℕ) {lam : YoungDiagram}, lam ∈ baseStaircaseInterval k →
      dyckToDiagram (staircaseToDyckAux k lam) = lam := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro lam hlam
    rcases k with _ | k
    · have h0 : lam = ⊥ := Finset.mem_singleton.mp (baseStaircaseInterval_zero ▸ hlam)
      subst h0; rw [staircaseToDyckAux, dyckToDiagram, dyckToStaircase, dite_eq_left rfl]
    · set s := staircaseTouchIdx k lam
      have hs : s ≤ k := staircaseTouchIdx_le k lam
      have hbd := mem_staircaseInterval_iff.mp hlam
      have hin_mem : staircaseInsideDiag k lam ∈ baseStaircaseInterval s := by
        rw [baseStaircaseInterval_def, mem_staircaseInterval_iff]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩
        rw [staircaseInsideDiag, rowLen_mkDiagram hi]; dsimp only
        have := rowLen_gt_of_lt_touchIdx hi; have := (hbd.1 (i + 1) (by omega)).2; omega
      have hout_mem : staircaseOutsideDiag k lam ∈ baseStaircaseInterval (k - s) := by
        rw [baseStaircaseInterval_def, mem_staircaseInterval_iff]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩
        have hrow := rowLen_staircaseOutsideDiag (k := k) hi
        rw [hrow]
        have htop := rowLen_le_at_touchIdx (k := k) (lam := lam) (by omega)
        have hanti := lam.rowLen_anti (staircaseTouchIdx k lam + 1)
          (staircaseTouchIdx k lam + 1 + i) (Nat.le_add_right _ _)
        have hlo := (hbd.1 (staircaseTouchIdx k lam + 1 + i) (by omega)).1
        change 0 + (k - staircaseTouchIdx k lam) - i ≤
            lam.rowLen (staircaseTouchIdx k lam + 1 + i) ∧
          lam.rowLen (staircaseTouchIdx k lam + 1 + i) ≤ 0 + (k - staircaseTouchIdx k lam)
        omega
      set w₁ := staircaseToDyckAux s (staircaseInsideDiag k lam)
      set w₂ := staircaseToDyckAux (k - s) (staircaseOutsideDiag k lam)
      have hne : w₁.nest + w₂ ≠ 0 := fun h0 ↦ DyckWord.nest_ne_zero (add_eq_zero.mp h0).1
      rw [staircaseToDyckAux, dyckToDiagram, dyckToStaircase, dite_eq_right hne]
      have hin_w : (w₁.nest + w₂).insidePart = w₁ := by
        rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
      have hout_w : (w₁.nest + w₂).outsidePart = w₂ := by
        rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
      have hl1 : (w₁.nest + w₂).insidePart.semilength = s := by
        rw [hin_w]; exact semilength_staircaseToDyckAux s _
      have hl2 : (w₁.nest + w₂).outsidePart.semilength = k - s := by
        rw [hout_w]; exact semilength_staircaseToDyckAux (k - s) _
      have ih1 : (dyckToStaircase (w₁.nest + w₂).insidePart).1 = staircaseInsideDiag k lam := by
        rw [hin_w]; exact ih s (Nat.lt_succ_of_le hs) hin_mem
      have ih2 : (dyckToStaircase (w₁.nest + w₂).outsidePart).1 = staircaseOutsideDiag k lam := by
        rw [hout_w]; exact ih (k - s) (by omega) hout_mem
      dsimp only
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      by_cases hi : i < k + 1
      · have hlt_len : i < (w₁.nest + w₂).insidePart.semilength +
            (w₁.nest + w₂).outsidePart.semilength + 1 := by
          rw [hl1, hl2]; omega
        rw [rowLen_staircaseJoin _ _ hlt_len]
        simp only [joinStaircaseTuple]
        clear hlt_len
        rw [ih1, ih2, hl1, hl2]
        split_ifs with hi0 his
        · subst hi0; have := hbd.1 0 (Nat.succ_pos k); omega
        · have hij : i - 1 < s := by omega
          rw [staircaseInsideDiag, rowLen_mkDiagram hij]; dsimp only
          have hlo := rowLen_gt_of_lt_touchIdx (lam := lam) hij
          rw [show i - 1 + 1 = i by omega] at hlo ⊢; omega
        · have hij : i - 1 - s < k - s := by omega
          rw [rowLen_staircaseOutsideDiag (k := k) hij]
          congr 1; omega
      · have hge_len : (w₁.nest + w₂).insidePart.semilength +
            (w₁.nest + w₂).outsidePart.semilength + 1 ≤ i := by
          rw [hl1, hl2]; omega
        rw [rowLen_staircaseJoin_ge _ _ hge_len, hbd.2 i (Nat.not_lt.mp hi)]

/-- **Explicit Catalan / Dyck word bijection**: partitions in $I_k = [(k, k-1, \dots, 1), (k)^k]$
are in explicit bijection with Dyck words of semilength `k`. -/
@[no_expose] noncomputable def baseStaircaseIntervalEquivDyckWord (k : ℕ) :
    {lam : YoungDiagram // lam ∈ baseStaircaseInterval k} ≃
      {w : DyckWord // w.semilength = k} where
  toFun lam := ⟨staircaseToDyckAux k lam.1, semilength_staircaseToDyckAux k lam.1⟩
  invFun := fun ⟨w₀, hw₀⟩ ↦ ⟨dyckToDiagram w₀, by rw [← hw₀]; exact dyckToDiagram_mem w₀⟩
  left_inv lam := Subtype.ext (by dsimp only; exact dyckToDiagram_staircaseToDyckAux k lam.2)
  right_inv := fun ⟨w₀, hw₀⟩ ↦ Subtype.ext <| by
    change staircaseToDyckAux k (dyckToDiagram w₀) = w₀
    rw [← hw₀]
    exact staircaseToDyckAux_dyckToDiagram w₀

@[simp, grind =]
theorem card_baseStaircaseInterval (k : ℕ) : (baseStaircaseInterval k).card = catalan k := by
  rw [← Fintype.card_coe, Fintype.card_congr (baseStaircaseIntervalEquivDyckWord k),
    DyckWord.card_dyckWord_semilength_eq_catalan]

@[simp, grind =]
theorem card_staircaseInterval (k m : ℕ) : (staircaseInterval k m).card = catalan k := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (baseStaircaseEquivStaircaseInterval k m),
    Fintype.card_coe, card_baseStaircaseInterval]

/-! ### 4. Asymptotic Growth Constant $G_k$ and Table 1 (`k = 1..7`) -/

/-- Rational asymptotic growth constant
$G_k = \frac{(k - 1)!}{(2k - 1)!} \sum_{\lambda \in I_k} \prod_{i=1}^k \lambda_i^{-1}$ in `ℚ`. -/
noncomputable def growthConst (k : ℕ) : ℚ :=
  ((k - 1).factorial : ℚ) / ((2 * k - 1).factorial : ℚ) *
    ∑ lam ∈ baseStaircaseInterval k, ∏ i : Fin k, (lam.rowLen i : ℚ)⁻¹

theorem growthConst_def (k : ℕ) :
    growthConst k =
      ((k - 1).factorial : ℚ) / ((2 * k - 1).factorial : ℚ) *
        ∑ lam ∈ baseStaircaseInterval k, ∏ i : Fin k, (lam.rowLen i : ℚ)⁻¹ := rfl

/-- Real-valued growth constant `growthConstReal k = (growthConst k : ℝ)`. -/
noncomputable def growthConstReal (k : ℕ) : ℝ := (growthConst k : ℝ)

theorem growthConstReal_def (k : ℕ) : growthConstReal k = (growthConst k : ℝ) := rfl

theorem rowLen_cast_pos_of_mem_baseStaircaseInterval {k : ℕ} {lam : YoungDiagram}
    (h : lam ∈ baseStaircaseInterval k) (i : Fin k) : (0 : ℚ) < (lam.rowLen i : ℚ) :=
  Nat.cast_pos.mpr (rowLen_pos_of_mem_staircaseInterval h i)

theorem growthConst_pos (k : ℕ) : 0 < growthConst k := by
  rw [growthConst_def]
  refine mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))) ?_
  have hne : (baseStaircaseInterval k).Nonempty := by
    rw [← Finset.card_pos, card_baseStaircaseInterval, catalan_eq_centralBinom_div]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos k) (Nat.succ_dvd_centralBinom k))
      (Nat.succ_pos k)
  exact Finset.sum_pos (fun lam hlam ↦ Finset.prod_pos fun i _ ↦
    inv_pos.mpr (rowLen_cast_pos_of_mem_baseStaircaseInterval hlam i)) hne

private def staircaseRowSum : ℕ → ℕ → ℚ
  | 0, _ => 1
  | s + 1, ub => ∑ a ∈ Finset.Icc (s + 1) ub, (a : ℚ)⁻¹ * staircaseRowSum s a

private theorem mem_Icc_staircase_rect_iff {s ub : ℕ} {μ : YoungDiagram} :
    μ ∈ Finset.Icc (staircaseDiagram s 0) (rectDiagram s ub) ↔
      (∀ j < s, s - j ≤ μ.rowLen j ∧ μ.rowLen j ≤ ub) ∧ ∀ j, s ≤ j → μ.rowLen j = 0 := by
  rw [Finset.mem_Icc, YoungDiagram.le_iff_forall_rowLen_le, YoungDiagram.le_iff_forall_rowLen_le]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
    fun ⟨hb, hz⟩ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · have h1 := hlo j; have h2 := hhi j
    rw [rowLen_staircaseDiagram, ite_eq_left hj, zero_add] at h1
    rw [rowLen_rectDiagram, ite_eq_left hj] at h2; exact ⟨h1, h2⟩
  · have h2 := hhi j; rw [rowLen_rectDiagram, ite_eq_right (Nat.not_lt.mpr hj)] at h2
    exact Nat.eq_zero_of_le_zero h2
  · rw [rowLen_staircaseDiagram]; split_ifs with hj
    · rw [zero_add]; exact (hb j hj).1
    · exact Nat.zero_le _
  · rw [rowLen_rectDiagram]; split_ifs with hj
    · exact (hb j hj).2
    · rw [hz j (Nat.not_lt.mp hj)]

private theorem staircaseRowSum_eq_sum :
    ∀ (s ub : ℕ), staircaseRowSum s ub =
      ∑ μ ∈ Finset.Icc (staircaseDiagram s 0) (rectDiagram s ub),
        ∏ j : Fin s, (μ.rowLen j : ℚ)⁻¹
  | 0, ub => by simp [staircaseRowSum]
  | s + 1, ub => by
    classical
    simp only [staircaseRowSum]
    simp_rw [staircaseRowSum_eq_sum s, Finset.mul_sum]
    have hsig :
        (∑ a ∈ Finset.Icc (s + 1) ub,
          ∑ ν ∈ Finset.Icc (staircaseDiagram s 0) (rectDiagram s a),
            (a : ℚ)⁻¹ * ∏ j : Fin s, (ν.rowLen j : ℚ)⁻¹) =
        ∑ p ∈ (Finset.Icc (s + 1) ub).sigma
          (fun a ↦ Finset.Icc (staircaseDiagram s 0) (rectDiagram s a)),
          (p.1 : ℚ)⁻¹ * ∏ j : Fin s, (p.2.rowLen j : ℚ)⁻¹ :=
      Finset.sum_sigma' (Finset.Icc (s + 1) ub)
        (fun a ↦ Finset.Icc (staircaseDiagram s 0) (rectDiagram s a))
        (fun a ν ↦ (a : ℚ)⁻¹ * ∏ j : Fin s, (ν.rowLen j : ℚ)⁻¹)
    rw [hsig]
    let S := (Finset.Icc (s + 1) ub).sigma
      fun a ↦ Finset.Icc (staircaseDiagram s 0) (rectDiagram s a)
    have hant : ∀ p ∈ S, ∀ i j : Fin (s + 1), i ≤ j →
        (Fin.cons (α := fun _ ↦ ℕ) p.1 fun r : Fin s ↦ p.2.rowLen r) j ≤
          (Fin.cons (α := fun _ ↦ ℕ) p.1 fun r : Fin s ↦ p.2.rowLen r) i := by
      rintro ⟨a, ν⟩ hp i j hij
      have hν := (mem_Icc_staircase_rect_iff.mp (Finset.mem_sigma.mp hp).2).1
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j' => exact (hν j'.1 j'.isLt).2
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Nat.not_succ_le_zero _)
        | succ j' => exact ν.rowLen_anti _ _ (Fin.succ_le_succ_iff.mp hij)
    refine Finset.sum_nbij'
      (fun p ↦ if hp : p ∈ S then
          mkDiagram (Fin.cons p.1 fun r : Fin s ↦ p.2.rowLen r) (hant p hp) else ⊥)
      (fun μ ↦ ⟨μ.rowLen 0, mkDiagram (fun i : Fin s ↦ μ.rowLen (i.1 + 1))
        fun i j hij ↦ μ.rowLen_anti _ _ (Nat.add_le_add_right hij 1)⟩)
      (fun p hp ↦ ?_) (fun μ hμ ↦ ?_) (fun p hp ↦ ?_) (fun μ hμ ↦ ?_) (fun p hp ↦ ?_)
    · rw [dite_eq_left hp, mem_Icc_staircase_rect_iff]
      obtain ⟨ha, hν⟩ := Finset.mem_sigma.mp hp
      rw [Finset.mem_Icc] at ha
      have hνb := (mem_Icc_staircase_rect_iff.mp hν).1
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ rowLen_mkDiagram_ge hj⟩
      rw [rowLen_mkDiagram hj]
      rcases j with _ | j'
      · simp only [Fin.mk_zero, Fin.cons_zero]; omega
      · have hj' : j' < s := Nat.lt_of_succ_lt_succ hj
        have hcons : (Fin.cons (α := fun _ ↦ ℕ) p.1 (fun r : Fin s ↦ p.2.rowLen r)) ⟨j' + 1, hj⟩ =
            p.2.rowLen j' := by
          simpa using
            Fin.cons_succ (α := fun _ ↦ ℕ) p.1 (fun r : Fin s ↦ p.2.rowLen r) ⟨j', hj'⟩
        rw [hcons]; have := hνb j' hj'; omega
    · have hμb := (mem_Icc_staircase_rect_iff.mp hμ).1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr (hμb 0 (Nat.succ_pos s)),
        mem_Icc_staircase_rect_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ rowLen_mkDiagram_ge hj⟩⟩
      dsimp only; rw [rowLen_mkDiagram hj]; dsimp only
      exact ⟨by have := (hμb (j + 1) (by omega)).1; omega, μ.rowLen_anti 0 (j + 1) (Nat.zero_le _)⟩
    · have hQ : (if hp : p ∈ S then
          mkDiagram (Fin.cons p.1 fun r : Fin s ↦ p.2.rowLen r) (hant p hp) else ⊥) =
          mkDiagram (Fin.cons p.1 fun r : Fin s ↦ p.2.rowLen r) (hant p hp) := dite_eq_left hp
      simp_rw [hQ]
      have hνz := (mem_Icc_staircase_rect_iff.mp (Finset.mem_sigma.mp hp).2).2
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · exact (rowLen_mkDiagram_fin (f := Fin.cons p.1 fun r : Fin s ↦ p.2.rowLen r) 0).trans
          (Fin.cons_zero _ _)
      · refine YoungDiagram.rowLen_injective (funext fun j ↦ ?_)
        by_cases hj : j < s
        · rw [rowLen_mkDiagram hj]
          simpa using (rowLen_mkDiagram (n := s + 1) (Nat.succ_lt_succ hj)).trans
            (Fin.cons_succ p.1 (fun r : Fin s ↦ p.2.rowLen r) ⟨j, hj⟩)
        · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hj), hνz j (Nat.not_lt.mp hj)]
    · dsimp only
      obtain ⟨hμb, hμz⟩ := mem_Icc_staircase_rect_iff.mp hμ
      have hmem : (⟨μ.rowLen 0, mkDiagram (fun i : Fin s ↦ μ.rowLen (i.1 + 1))
          fun i j hij ↦ μ.rowLen_anti _ _ (Nat.add_le_add_right hij 1)⟩ :
          (a : ℕ) × YoungDiagram) ∈ S :=
        Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr (hμb 0 (Nat.succ_pos s)),
          mem_Icc_staircase_rect_iff.mpr ⟨fun j hj ↦ by
            rw [rowLen_mkDiagram hj]; dsimp only
            exact ⟨by have := (hμb (j + 1) (by omega)).1; omega,
              μ.rowLen_anti 0 (j + 1) (Nat.zero_le _)⟩,
            fun j hj ↦ rowLen_mkDiagram_ge hj⟩⟩
      rw [dite_eq_left hmem]
      refine YoungDiagram.rowLen_injective (funext fun j ↦ ?_)
      by_cases hj : j < s + 1
      · rw [rowLen_mkDiagram hj]
        rcases j with _ | j'
        · rfl
        · exact rowLen_mkDiagram (Nat.lt_of_succ_lt_succ hj)
      · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hj), hμz j (Nat.not_lt.mp hj)]
    · rw [dite_eq_left hp, Fin.prod_univ_succ]
      congr 1
      · exact congrArg (fun n : ℕ ↦ (n : ℚ)⁻¹)
          ((rowLen_mkDiagram_fin (f := Fin.cons p.1 fun r : Fin s ↦ p.2.rowLen r) 0).trans
            (Fin.cons_zero _ _)).symm
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact congrArg (fun n : ℕ ↦ (n : ℚ)⁻¹)
          ((rowLen_mkDiagram_fin (f := Fin.cons p.1 fun r : Fin s ↦ p.2.rowLen r) j.succ).trans
            (Fin.cons_succ _ _ _)).symm

private theorem growthConst_eq_staircaseRowSum (k : ℕ) :
    growthConst k =
      ((k - 1).factorial : ℚ) / ((2 * k - 1).factorial : ℚ) * staircaseRowSum k k := by
  rw [growthConst_def, staircaseRowSum_eq_sum k k, baseStaircaseInterval_def,
    staircaseInterval_def, zero_add]

/-- First entry of the growth-constant table: $G_1 = 1$. -/
@[simp]
theorem growthConst_one : growthConst 1 = 1 := by
  rw [growthConst_eq_staircaseRowSum]; norm_num [staircaseRowSum, Nat.factorial]

/-- Second entry of the growth-constant table: $G_2 = \frac{1}{8}$. -/
@[simp]
theorem growthConst_two : growthConst 2 = 1 / 8 := by
  rw [growthConst_eq_staircaseRowSum]
  norm_num [staircaseRowSum, Finset.sum_Icc_succ_top, Nat.factorial]

/-- Third entry of the growth-constant table (and worked example): $G_3 = \frac{49}{6480}$. -/
@[simp]
theorem growthConst_three : growthConst 3 = 49 / 6480 := by
  rw [growthConst_eq_staircaseRowSum]
  norm_num [staircaseRowSum, Finset.sum_Icc_succ_top, Nat.factorial]

/-- Fourth entry of the growth-constant table: $G_4 = \frac{1597}{5806080}$. -/
@[simp]
theorem growthConst_four : growthConst 4 = 1597 / 5806080 := by
  rw [growthConst_eq_staircaseRowSum]
  norm_num [staircaseRowSum, Finset.sum_Icc_succ_top, Nat.factorial]

/-- Fifth entry of the growth-constant table: $G_5 = \frac{104797}{15552000000}$. -/
@[simp]
theorem growthConst_five : growthConst 5 = 104797 / 15552000000 := by
  rw [growthConst_eq_staircaseRowSum]
  norm_num [staircaseRowSum, Finset.sum_Icc_succ_top, Nat.factorial]

/-- Sixth entry of the growth-constant table: $G_6 = \frac{30867157}{258660864000000}$. -/
@[simp]
theorem growthConst_six : growthConst 6 = 30867157 / 258660864000000 := by
  rw [growthConst_eq_staircaseRowSum]
  norm_num [staircaseRowSum, Finset.sum_Icc_succ_top, Nat.factorial]

/-- Seventh entry of the growth-constant table:
$G_7 = \frac{8883026474947}{5538476941949952000000}$. -/
@[simp]
theorem growthConst_seven : growthConst 7 = 8883026474947 / 5538476941949952000000 := by
  rw [growthConst_eq_staircaseRowSum]
  norm_num [staircaseRowSum, Finset.sum_Icc_succ_top, Nat.factorial]

end Papers.arxiv_2107_09149
