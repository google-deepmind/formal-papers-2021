module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Ahmed Elkelesh, Moustafa
   Ebada, Sebastian Cammerer, Stephan ten Brink, "On the Automorphism Group of Polar Codes",
   arXiv:2101.09679 (v1), https://arxiv.org/abs/2101.09679. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Data.Finset.Sort
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Monomial Codes, Synthetic-Channel Partial Order, and Variable Stabilizers

This module formalizes Section II of Geiselhart et al., *On the Automorphism Group of Polar
Codes* (`arXiv:2101.09679v3`):

* Binary index expansion `binToFin` / `finToBin` identifying codeword coordinates `Fin (2 ^ n)`
  with evaluation points `Fin n → ZMod 2`, generator-matrix row indices `rowIndex`, monomial
  evaluations `evalMonomial`, and monomial codes `monomialCode n I` as `TauCeti.LinearCode`
  submodules of `Fin (2 ^ n) → ZMod 2`, together with the Reed–Muller specialization.
* The synthetic-channel reliability partial order `monomialLE` on monomial supports
  `Finset (Fin n)`, its `PartialOrder` instance, and monotone variable-shift lemmas.
* Decreasing monomial sets `IsDecreasingMonomialSet`, minimal generating sets
  `generatedMonomialSet`, and the variable-permutation stabilizer subgroup `monomialStab I`
  with its canonical embedding into `TauCeti.permutationAut (monomialCode n I)`.

## Main declarations

* `Papers.«arxiv-2101.09679».finToBin`, `Papers.«arxiv-2101.09679».binToFin`,
  `Papers.«arxiv-2101.09679».binEquiv`.
* `Papers.«arxiv-2101.09679».rowIndex`, `Papers.«arxiv-2101.09679».supportExponent`,
  `Papers.«arxiv-2101.09679».evalMonomial`, `Papers.«arxiv-2101.09679».monomialCode`.
* `Papers.«arxiv-2101.09679».monomialLE`, `Papers.«arxiv-2101.09679».monomialLE_iff_of_card_eq`,
  `Papers.«arxiv-2101.09679».monomialLE_of_subset`,
  `Papers.«arxiv-2101.09679».monomialLE_erase_union_singleton`.
* `Papers.«arxiv-2101.09679».IsDecreasingMonomialSet`,
  `Papers.«arxiv-2101.09679».generatedMonomialSet`,
  `Papers.«arxiv-2101.09679».isDecreasingMonomialSet_generatedMonomialSet`,
  `Papers.«arxiv-2101.09679».reedMuller_isDecreasingMonomialSet`,
  `Papers.«arxiv-2101.09679».reedMullerGenerator`,
  `Papers.«arxiv-2101.09679».reedMuller_eq_generatedMonomialSet`.
* `Papers.«arxiv-2101.09679».permMonomial`, `Papers.«arxiv-2101.09679».monomialStab`,
  `Papers.«arxiv-2101.09679».coordPermOfVarPerm`,
  `Papers.«arxiv-2101.09679».coordPermOfVarPerm_mem_permutationAut`.

## Source correspondence

* `PolarAutomorphisms.tex` (`\label{sec:prelim}`,
  `\label{eq:monomial}`, `\label{eq:row}`, `\label{eq:polynomial}`, `\label{def:partial_order1}`,
  `\label{def:partial_order2}`, `\label{def:dec_mon_code}`, `\label{eq:stab}`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Submodule

namespace Papers.arxiv_2101_09679

/-! ### 1. Binary index expansion and monomial codes -/

section BinaryExpansion

/-- Extract the binary digit vector `x : Fin n → ZMod 2` of `j : Fin (2 ^ n)`, so that
`j = ∑ i : Fin n, (x i).val * 2 ^ (i : ℕ)`. -/
def finToBin {n : ℕ} (j : Fin (2 ^ n)) : Fin n → ZMod 2 :=
  fun i : Fin n ↦ ((j.val / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2)

/-- Definitional formula for `finToBin`. -/
theorem finToBin_def {n : ℕ} (j : Fin (2 ^ n)) :
    finToBin j = fun i : Fin n ↦ ((j.val / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2) :=
  rfl

/-- Coordinate evaluation of `finToBin`. -/
@[simp, grind =]
theorem finToBin_apply {n : ℕ} (j : Fin (2 ^ n)) (i : Fin n) :
    finToBin j i = ((j.val / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2) :=
  rfl

/-- Weighted binary digit sum `∑ i : Fin n, (x i).val * 2 ^ i` is strictly less than `2 ^ n`. -/
theorem binSum_lt_two_pow : ∀ {n : ℕ} (x : Fin n → ZMod 2),
    (∑ i : Fin n, (x i).val * 2 ^ (i : ℕ)) < 2 ^ n
  | 0, _ => by simp
  | n + 1, x => by
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hih := binSum_lt_two_pow (fun i : Fin n ↦ x i.castSucc)
    have hlast : (x (Fin.last n)).val < 2 := (x (Fin.last n)).val_lt
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (x (Fin.last n)).val * 2 ^ n ≤ 1 * 2 ^ n :=
      Nat.mul_le_mul_right (2 ^ n) (Nat.le_of_lt_succ hlast)
    omega

/-- Pack a binary vector `x : Fin n → ZMod 2` into its integer index `∑ i, (x i).val * 2 ^ i` in
`Fin (2 ^ n)`. -/
def binToFin {n : ℕ} (x : Fin n → ZMod 2) : Fin (2 ^ n) :=
  ⟨∑ i : Fin n, (x i).val * 2 ^ (i : ℕ), binSum_lt_two_pow x⟩

/-- Definitional formula for `binToFin`. -/
theorem binToFin_def {n : ℕ} (x : Fin n → ZMod 2) :
    binToFin x = ⟨∑ i : Fin n, (x i).val * 2 ^ (i : ℕ), binSum_lt_two_pow x⟩ :=
  rfl

/-- Value of `binToFin x` as a natural number. -/
@[simp, grind =]
theorem val_binToFin {n : ℕ} (x : Fin n → ZMod 2) :
    (binToFin x : ℕ) = ∑ i : Fin n, (x i).val * 2 ^ (i : ℕ) :=
  rfl

private lemma binSum_div_two_pow_mod_two : ∀ {n : ℕ} (x : Fin n → ZMod 2) (k : Fin n),
    (∑ i : Fin n, (x i).val * 2 ^ (i : ℕ)) / 2 ^ (k : ℕ) % 2 = (x k).val
  | 0, _, k => k.elim0
  | n + 1, x, k => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp only [Fin.val_last]
      have hlt := binSum_lt_two_pow (fun i : Fin n ↦ x i.castSucc)
      have hdiv : (∑ i : Fin n, (x i.castSucc).val * 2 ^ (i : ℕ) +
          (x (Fin.last n)).val * 2 ^ n) / 2 ^ n = (x (Fin.last n)).val := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (x (Fin.last n)).val_lt]
    · simp only [Fin.val_castSucc]
      have hpow : 2 ^ n = 2 ^ ((k' : ℕ) + 1) * 2 ^ (n - ((k' : ℕ) + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hsplit : (∑ i : Fin n, (x i.castSucc).val * 2 ^ (i : ℕ)) +
          (x (Fin.last n)).val * 2 ^ n =
          (∑ i : Fin n, (x i.castSucc).val * 2 ^ (i : ℕ)) +
            ((x (Fin.last n)).val * 2 ^ (n - ((k' : ℕ) + 1)) * 2) * 2 ^ (k' : ℕ) := by
        rw [hpow, pow_succ]; ring
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
      exact binSum_div_two_pow_mod_two (fun i : Fin n ↦ x i.castSucc) k'

private lemma sum_nat_div_two_pow_mod_two : ∀ {n : ℕ} {m : ℕ}, m < 2 ^ n →
    (∑ i : Fin n, (m / 2 ^ (i : ℕ) % 2) * 2 ^ (i : ℕ)) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp
  | n + 1, m, hm => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hm_lt : m % 2 ^ n < 2 ^ n := Nat.mod_lt m (Nat.two_pow_pos n)
    have hhi : m / 2 ^ n < 2 := by
      have hm' : m < 2 ^ n * 2 := by simpa [pow_succ] using hm
      exact Nat.div_lt_of_lt_mul hm'
    have hih := sum_nat_div_two_pow_mod_two (n := n) (m := m % 2 ^ n) hm_lt
    have hcongr : (∑ i : Fin n, (m / 2 ^ (i : ℕ) % 2) * 2 ^ (i : ℕ)) =
        ∑ i : Fin n, ((m % 2 ^ n) / 2 ^ (i : ℕ) % 2) * 2 ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : 2 ^ n = 2 ^ (i : ℕ) * (2 * 2 ^ (n - ((i : ℕ) + 1))) := by
        have h1 : 2 ^ n = 2 ^ ((i : ℕ) + 1) * 2 ^ (n - ((i : ℕ) + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, pow_succ]; ring
      have hdecomp : m =
          m % 2 ^ n + ((2 ^ (n - ((i : ℕ) + 1)) * (m / 2 ^ n)) * 2) * 2 ^ (i : ℕ) := by
        conv_lhs => rw [← Nat.mod_add_div m (2 ^ n)]
        rw [hpow]
        ring
      have hmod : m % 2 ^ n / 2 ^ (i : ℕ) % 2 = m / 2 ^ (i : ℕ) % 2 := by
        conv_rhs => rw [hdecomp]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
      rw [hmod]
    rw [hcongr, hih, Nat.mod_eq_of_lt hhi, Nat.mod_add_div']

/-- Round-trip `finToBin (binToFin x) = x`. -/
@[simp]
theorem finToBin_binToFin {n : ℕ} (x : Fin n → ZMod 2) :
    finToBin (binToFin x) = x := by
  ext k
  rw [finToBin_apply, val_binToFin, binSum_div_two_pow_mod_two]
  exact ZMod.natCast_zmod_val (x k)

/-- Round-trip `binToFin (finToBin j) = j`. -/
@[simp]
theorem binToFin_finToBin {n : ℕ} (j : Fin (2 ^ n)) :
    binToFin (finToBin j) = j := by
  ext
  rw [val_binToFin]
  have hval : ∀ i : Fin n, (finToBin j i).val = j.val / 2 ^ (i : ℕ) % 2 := fun i ↦ by
    rw [finToBin_apply, ZMod.val_natCast, Nat.mod_mod]
  simp_rw [hval]
  exact sum_nat_div_two_pow_mod_two j.isLt

/-- Canonical bijection `Fin (2 ^ n) ≃ (Fin n → ZMod 2)` identifying codeword coordinate `j` with
its binary expansion `x ∈ 𝔽₂ⁿ`. -/
def binEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) where
  toFun := finToBin
  invFun := binToFin
  left_inv := binToFin_finToBin
  right_inv := finToBin_binToFin

@[simp]
theorem binEquiv_apply {n : ℕ} (j : Fin (2 ^ n)) : binEquiv n j = finToBin j := rfl

@[simp]
theorem binEquiv_symm_apply {n : ℕ} (x : Fin n → ZMod 2) : (binEquiv n).symm x = binToFin x := rfl

end BinaryExpansion

section MonomialCodes

/-- Generator-matrix row index `ℓ = ∑ i ∈ Ω \ ind(f), 2 ^ i` corresponding to monomial support
`S : Finset (Fin n)` (`\label{eq:row}`). -/
def rowIndex {n : ℕ} (S : Finset (Fin n)) : Fin (2 ^ n) :=
  binToFin (fun i ↦ if i ∈ S then 0 else 1)

/-- Definitional formula for `rowIndex`. -/
theorem rowIndex_def {n : ℕ} (S : Finset (Fin n)) :
    rowIndex S = binToFin (fun i ↦ if i ∈ S then 0 else 1) :=
  rfl

/-- Natural-number value of `rowIndex S` as a sum over `univ \ S`. -/
theorem val_rowIndex {n : ℕ} (S : Finset (Fin n)) :
    (rowIndex S : ℕ) = ∑ i ∈ Finset.univ \ S, 2 ^ (i : ℕ) := by
  rw [rowIndex_def, val_binToFin, ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    simp [hi, ZMod.val_one]
  · intro i _ hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]

/-- Binary indicator exponent tuple `i ↦ if i ∈ S then 1 else 0` attached to a squarefree monomial
support `S : Finset (Fin n)`. -/
def supportExponent {n : ℕ} (S : Finset (Fin n)) : Fin n → ℕ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional formula for `supportExponent`. -/
theorem supportExponent_def {n : ℕ} (S : Finset (Fin n)) :
    supportExponent S = fun i ↦ if i ∈ S then 1 else 0 :=
  rfl

@[simp, grind =]
theorem supportExponent_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    supportExponent S i = if i ∈ S then 1 else 0 :=
  rfl

/-- Evaluation codeword `j ↦ ∏ i ∈ S, (finToBin j i)` of the monomial `f = ∏ i ∈ S, x_i` over
`𝔽₂ⁿ` (`\label{eq:monomial}`). -/
def evalMonomial (n : ℕ) (S : Finset (Fin n)) : Fin (2 ^ n) → ZMod 2 :=
  fun j ↦ TauCeti.monomialFun (ZMod 2) (supportExponent S) (finToBin j)

/-- Definitional formula for `evalMonomial`. -/
theorem evalMonomial_def (n : ℕ) (S : Finset (Fin n)) :
    evalMonomial n S = fun j ↦ TauCeti.monomialFun (ZMod 2) (supportExponent S) (finToBin j) :=
  rfl

/-- Explicit product formula `evalMonomial n S j = ∏ i ∈ S, finToBin j i`. -/
@[simp, grind =]
theorem evalMonomial_apply (n : ℕ) (S : Finset (Fin n)) (j : Fin (2 ^ n)) :
    evalMonomial n S j = ∏ i ∈ S, finToBin j i := by
  dsimp only [evalMonomial]
  rw [TauCeti.monomialFun_apply]
  have hprod : (∏ i : Fin n, finToBin j i ^ supportExponent S i) =
      ∏ i : Fin n, if i ∈ S then finToBin j i else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [supportExponent_apply, hi]
  rw [hprod, ← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · intro i _ hi
    simp [hi]

/-- Evaluating `evalMonomial n S` at `binToFin x` yields `∏ i ∈ S, x i`. -/
theorem evalMonomial_binToFin (n : ℕ) (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    evalMonomial n S (binToFin x) = ∏ i ∈ S, x i := by
  rw [evalMonomial_apply, finToBin_binToFin]

/-- The monomial code in `n` variables with information set `I : Finset (Finset (Fin n))`,
defined as the `𝔽₂`-linear span of `{ evalMonomial n S | S ∈ I }` (`\label{eq:polynomial}`). -/
def monomialCode (n : ℕ) (I : Finset (Finset (Fin n))) :
    TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  Submodule.span (ZMod 2) (evalMonomial n '' (I : Set (Finset (Fin n))))

/-- Definitional formula for `monomialCode`. -/
theorem monomialCode_def (n : ℕ) (I : Finset (Finset (Fin n))) :
    monomialCode n I = Submodule.span (ZMod 2) (evalMonomial n '' (I : Set (Finset (Fin n)))) :=
  rfl

/-- Each generator monomial `evalMonomial n S` with `S ∈ I` belongs to `monomialCode n I`. -/
theorem evalMonomial_mem_monomialCode {n : ℕ} {I : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S ∈ I) :
    evalMonomial n S ∈ monomialCode n I :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Reindexing the Reed–Muller code `TauCeti.reedMullerCode (ZMod 2) r n` along `binEquiv n`
yields the monomial code whose information set consists of all subsets of cardinality `≤ r`. -/
theorem reindex_reedMullerCode_eq_monomialCode (r n : ℕ) :
    TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n) (binEquiv n) =
      monomialCode n (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ r) := by
  rw [TauCeti.reindex_def, TauCeti.reedMullerCode_def, monomialCode_def, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    rcases he with ⟨hlt, hsum⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ e i = 1
    have he_eq : e = supportExponent S := by
      ext i
      have hi : e i < 2 := by simpa using hlt i
      simp only [S, supportExponent_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h1 <;> omega
    refine ⟨S, ?_, ?_⟩
    · have hcard : #S = ∑ i : Fin n, e i := by
        rw [he_eq]
        simp [supportExponent_apply]
      have hle_int : (#S : ℤ) ≤ (r : ℤ) := by
        rw [hcard, Nat.cast_sum]
        exact hsum
      exact Int.ofNat_le.mp hle_int
    · ext j
      rw [evalMonomial_def, LinearMap.funLeft_apply, binEquiv_apply, he_eq]
  · rintro ⟨S, hcard, rfl⟩
    refine ⟨TauCeti.monomialFun (ZMod 2) (supportExponent S),
      ⟨supportExponent S, ⟨fun i ↦ ?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [supportExponent_apply, ZMod.card]; split_ifs <;> omega
    · have hsum : ∑ i : Fin n, supportExponent S i = #S := by
        simp [supportExponent_apply]
      rw [← Nat.cast_sum, hsum]
      exact Int.ofNat_le.mpr hcard
    · ext j
      rw [evalMonomial_def, LinearMap.funLeft_apply, binEquiv_apply]

end MonomialCodes

/-! ### 2. Synthetic-channel reliability partial order on monomials -/

section PartialOrder

/-- Equal-degree synthetic-channel reliability comparison (`\label{def:partial_order1}`):
`S` and `T` have the same degree `d` and the sorted variable indices of `S` are componentwise
`≤` those of `T`. -/
def equalDegMonomialLE {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  ∃ h : #S = #T, ∀ j : Fin #S, S.orderEmbOfFin rfl j ≤ T.orderEmbOfFin rfl (j.cast h)

/-- Definitional formula for `equalDegMonomialLE`. -/
theorem equalDegMonomialLE_def {n : ℕ} (S T : Finset (Fin n)) :
    equalDegMonomialLE S T ↔
      ∃ h : #S = #T, ∀ j : Fin #S, S.orderEmbOfFin rfl j ≤ T.orderEmbOfFin rfl (j.cast h) :=
  Iff.rfl

/-- General synthetic-channel reliability partial order `f ≼ g` (`\label{def:partial_order2}`):
there exists a divisor `g* ∣ g` (i.e., `T' ⊆ T`) of the same degree as `f` with `f ≼ g*`. -/
def monomialLE {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  ∃ T' ⊆ T, equalDegMonomialLE S T'

/-- Definitional formula for `monomialLE`. -/
theorem monomialLE_def {n : ℕ} (S T : Finset (Fin n)) :
    monomialLE S T ↔ ∃ T' ⊆ T, equalDegMonomialLE S T' :=
  Iff.rfl

/-- On monomials of equal degree, `monomialLE` coincides with `equalDegMonomialLE`
(`\label{def:partial_order1}`). -/
theorem monomialLE_iff_of_card_eq {n : ℕ} {S T : Finset (Fin n)} (h : #S = #T) :
    monomialLE S T ↔
      ∀ j : Fin #S, S.orderEmbOfFin rfl j ≤ T.orderEmbOfFin rfl (j.cast h) := by
  constructor
  · rintro ⟨T', hT'T, hcard, hle⟩
    have heq : T' = T := Finset.eq_of_subset_of_card_le hT'T (by omega)
    subst heq
    exact hle
  · intro hle
    exact ⟨T, Finset.Subset.refl T, h, hle⟩

/-- `monomialLE` is reflexive. -/
theorem monomialLE_refl {n : ℕ} (S : Finset (Fin n)) : monomialLE S S :=
  ⟨S, Finset.Subset.refl S, rfl, fun _ ↦ le_rfl⟩

/-- `monomialLE` implies `#S ≤ #T`. -/
theorem card_le_of_monomialLE {n : ℕ} {S T : Finset (Fin n)} (h : monomialLE S T) :
    #S ≤ #T := by
  rcases h with ⟨T', hT'T, hcard, _⟩
  exact hcard ▸ Finset.card_le_card hT'T

/-- `monomialLE` is antisymmetric. -/
theorem monomialLE_antisymm {n : ℕ} {S T : Finset (Fin n)}
    (hST : monomialLE S T) (hTS : monomialLE T S) : S = T := by
  have hcard : #S = #T := Nat.le_antisymm (card_le_of_monomialLE hST) (card_le_of_monomialLE hTS)
  have h1 := (monomialLE_iff_of_card_eq hcard).mp hST
  have h2 := (monomialLE_iff_of_card_eq hcard.symm).mp hTS
  have hemb : S.orderEmbOfFin rfl =
      (Fin.castOrderIso hcard).toOrderEmbedding.trans (T.orderEmbOfFin rfl) := by
    ext j
    exact le_antisymm (h1 j) (h2 (j.cast hcard))
  apply Finset.coe_injective
  rw [← Finset.range_orderEmbOfFin S rfl, ← Finset.range_orderEmbOfFin T rfl, hemb]
  ext x
  simp only [Set.mem_range, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
    Function.comp_apply]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j.cast hcard, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j.cast hcard.symm, by simp⟩

private lemma orderEmbOfFin_eq_of_strictMono {n d : ℕ} (U : Finset (Fin n)) (hU : #U = d)
    (g : Fin d ↪o Fin n) (hg : Finset.univ.image g = U) :
    U.orderEmbOfFin hU = g := by
  have hrange : Set.range g = (U : Set (Fin n)) := by
    rw [← hg, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact (Finset.orderEmbOfFin_unique' hU fun j ↦ by
    rw [← Finset.mem_coe, ← hrange]
    exact Set.mem_range_self j).symm

/-- `monomialLE` is transitive. -/
theorem monomialLE_trans {n : ℕ} {S T U : Finset (Fin n)}
    (hST : monomialLE S T) (hTU : monomialLE T U) : monomialLE S U := by
  rcases hST with ⟨T', hT'T, hST', hle1⟩
  rcases hTU with ⟨U', hU'U, hTU', hle2⟩
  let ι : Fin #S ↪o Fin #U' :=
    { toFun := fun j ↦
        ((T.orderIsoOfFin rfl).symm
          ⟨T'.orderEmbOfFin rfl (j.cast hST'),
            hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩).cast hTU'
      inj' := by
        intro a b hab
        have h1 : (T.orderIsoOfFin rfl).symm
            ⟨T'.orderEmbOfFin rfl (a.cast hST'), hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩ =
            (T.orderIsoOfFin rfl).symm
            ⟨T'.orderEmbOfFin rfl (b.cast hST'), hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩ :=
          Fin.cast_injective hTU' hab
        have h2 := (T.orderIsoOfFin rfl).symm.injective h1
        exact Fin.cast_injective hST' ((T'.orderEmbOfFin rfl).injective (Subtype.mk.inj h2))
      map_rel_iff' := by
        intro a b
        change Fin.cast hTU' ((T.orderIsoOfFin rfl).symm
            ⟨T'.orderEmbOfFin rfl (a.cast hST'), hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩) ≤
          Fin.cast hTU' ((T.orderIsoOfFin rfl).symm
            ⟨T'.orderEmbOfFin rfl (b.cast hST'), hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩) ↔
          a ≤ b
        rw [Fin.cast_le_cast, OrderIso.le_iff_le, Subtype.mk_le_mk,
          OrderEmbedding.le_iff_le, Fin.cast_le_cast] }
  let g : Fin #S ↪o Fin n := ι.trans (U'.orderEmbOfFin rfl)
  let U'' : Finset (Fin n) := Finset.univ.image g
  have hU''U' : U'' ⊆ U' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.orderEmbOfFin_mem U' rfl (ι j)
  have hcardU'' : #U'' = #S := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  have hemb : U''.orderEmbOfFin hcardU'' = g := orderEmbOfFin_eq_of_strictMono U'' hcardU'' g rfl
  refine ⟨U'', hU''U'.trans hU'U, hcardU''.symm, fun j ↦ ?_⟩
  have hU''j : U''.orderEmbOfFin rfl (j.cast hcardU''.symm) = g j := by
    have h1 : U''.orderEmbOfFin rfl (j.cast hcardU''.symm) = U''.orderEmbOfFin hcardU'' j := rfl
    rw [h1, hemb]
  rw [hU''j]
  have hT'_eq : T'.orderEmbOfFin rfl (j.cast hST') =
      T.orderEmbOfFin rfl ((T.orderIsoOfFin rfl).symm
        ⟨T'.orderEmbOfFin rfl (j.cast hST'), hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩) := by
    have := congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply
      ⟨T'.orderEmbOfFin rfl (j.cast hST'), hT'T (Finset.orderEmbOfFin_mem T' rfl _)⟩)
    exact this.symm
  exact (hle1 j).trans (hT'_eq ▸ hle2 _)

/-- `PartialOrder` structure on `Finset (Fin n)` induced by the synthetic-channel reliability
order `monomialLE`. -/
@[instance_reducible]
def monomialPartialOrder (n : ℕ) : PartialOrder (Finset (Fin n)) where
  le := monomialLE
  lt a b := monomialLE a b ∧ ¬monomialLE b a
  le_refl := monomialLE_refl
  le_trans _ _ _ := monomialLE_trans
  le_antisymm _ _ := monomialLE_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Subset inclusion implies `monomialLE` (`T ⊆ S → monomialLE T S`). -/
theorem monomialLE_of_subset {n : ℕ} {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    monomialLE T S :=
  ⟨T, hTS, rfl, fun _ ↦ le_rfl⟩

/-- Single-variable reliability comparison: `{i} ≼ {j} ↔ i ≤ j`. -/
theorem monomialLE_singleton_iff {n : ℕ} (i j : Fin n) :
    monomialLE ({i} : Finset (Fin n)) {j} ↔ i ≤ j := by
  have hcard : #({i} : Finset (Fin n)) = #({j} : Finset (Fin n)) := by simp
  rw [monomialLE_iff_of_card_eq hcard]
  have hi0 : ({i} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, Nat.zero_lt_one⟩ = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl _)
  have hj0 : ({j} : Finset (Fin n)).orderEmbOfFin rfl
      ((⟨0, Nat.zero_lt_one⟩ : Fin #({i} : Finset (Fin n))).cast hcard) = j :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl _)
  have hj0' : ({j} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, Nat.zero_lt_one⟩ = j :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl _)
  constructor
  · intro h
    simpa [hi0, hj0] using h ⟨0, Nat.zero_lt_one⟩
  · intro hij k
    fin_cases k
    simpa [hi0, hj0'] using hij

/-- Replacing a variable `i ∈ S` by a smaller variable `i' ≤ i` (with `i' ∉ S.erase i`) yields
a more reliable monomial `(S.erase i ∪ {i'}) ≼ S`. -/
theorem monomialLE_erase_union_singleton {n : ℕ} {S : Finset (Fin n)} {i i' : Fin n}
    (hi : i ∈ S) (hi'S : i' ∉ S.erase i) (hle : i' ≤ i) :
    monomialLE (S.erase i ∪ {i'}) S := by
  let S' := S.erase i ∪ {i'}
  have hcard : #S' = #S := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hi'S),
      Finset.card_singleton, Finset.card_erase_of_mem hi]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)
  rw [monomialLE_iff_of_card_eq hcard]
  let f : S' → S := fun x ↦
    if hx : x.1 = i' then ⟨i, hi⟩
    else ⟨x.1, by
      have hx' := x.2
      simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx'
      rcases hx' with ⟨_, hxS⟩ | hxi
      · exact hxS
      · exact absurd hxi hx⟩
  have hf_le : ∀ x : S', x.1 ≤ (f x).1 := fun x ↦ by
    dsimp [f]
    split_ifs with hx
    · rw [hx]; exact hle
    · exact le_rfl
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : (f x).1 = (f y).1 := congrArg Subtype.val hxy
    dsimp [f] at hval
    split_ifs at hval with hx hy hy
    · exact Subtype.ext (hx.trans hy.symm)
    · exfalso
      have hy' := y.2
      simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, hy, or_false] at hy'
      exact hy'.1 hval.symm
    · exfalso
      have hx' := x.2
      simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, hx, or_false] at hx'
      exact hx'.1 hval
    · exact Subtype.ext hval
  intro k
  let idx : Fin #S' → Fin #S := fun j ↦
    (S.orderIsoOfFin rfl).symm
      (f ⟨S'.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S' rfl j⟩)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    have h1 := (S.orderIsoOfFin rfl).symm.injective hab
    have h2 := hf_inj h1
    exact (S'.orderEmbOfFin rfl).injective (Subtype.mk.inj h2)
  let upper : Finset (Fin #S') := Finset.univ.filter fun j : Fin #S' ↦ k ≤ j
  have hupper_card : #upper = #S' - k.1 := by
    have heq : upper = Finset.Ici k := by ext j; simp [upper]
    rw [heq, Fin.card_Ici]
  let img : Finset (Fin #S) := upper.image idx
  have himg_card : #img = #S' - k.1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, hupper_card]
  have hex : ∃ m ∈ img, m ≤ k.cast hcard := by
    by_contra hall
    push Not at hall
    have hsub : img ⊆ Finset.univ.filter fun m : Fin #S ↦ k.cast hcard < m := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall m hm
    have hlt_card : #(Finset.univ.filter fun m : Fin #S ↦ k.cast hcard < m) < #S' - k.1 := by
      have heq : (Finset.univ.filter fun m : Fin #S ↦ k.cast hcard < m) =
          Finset.Ioi (k.cast hcard) := by
        ext m; simp
      rw [heq, Fin.card_Ioi]
      simp only [Fin.val_cast]
      omega
    have := Finset.card_le_card hsub
    omega
  rcases hex with ⟨m, hm_img, hm_le⟩
  rcases Finset.mem_image.mp hm_img with ⟨j, hj_upper, rfl⟩
  have hkj : k ≤ j := (Finset.mem_filter.mp hj_upper).2
  have hS_idx : S.orderEmbOfFin rfl (idx j) =
      (f ⟨S'.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S' rfl j⟩).1 := by
    have := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply
      (f ⟨S'.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S' rfl j⟩))
    exact this
  calc
    S'.orderEmbOfFin rfl k ≤ S'.orderEmbOfFin rfl j := (S'.orderEmbOfFin rfl).monotone hkj
    _ ≤ (f ⟨S'.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S' rfl j⟩).1 := hf_le _
    _ = S.orderEmbOfFin rfl (idx j) := hS_idx.symm
    _ ≤ S.orderEmbOfFin rfl (k.cast hcard) := (S.orderEmbOfFin rfl).monotone hm_le

end PartialOrder

/-! ### 3. Decreasing monomial codes and permutation stabilizers -/

section DecreasingAndStabilizer

/-- A monomial information set `I : Finset (Finset (Fin n))` defines a *decreasing monomial code*
when it is downward-closed under the synthetic-channel reliability partial order `monomialLE`
(`\label{def:dec_mon_code}`). -/
def IsDecreasingMonomialSet {n : ℕ} (I : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃g⦄, g ∈ I → ∀ ⦃f⦄, monomialLE f g → f ∈ I

/-- Definitional formula for `IsDecreasingMonomialSet`. -/
theorem isDecreasingMonomialSet_def {n : ℕ} (I : Finset (Finset (Fin n))) :
    IsDecreasingMonomialSet I ↔ ∀ ⦃g⦄, g ∈ I → ∀ ⦃f⦄, monomialLE f g → f ∈ I :=
  Iff.rfl

/-- The decreasing monomial set generated by a minimal information set `I_min` of generator
monomials: `I = ⋃ g ∈ I_min, { f | f ≼ g }`. -/
noncomputable def generatedMonomialSet {n : ℕ} (I_min : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun f : Finset (Fin n) ↦ ∃ g ∈ I_min, monomialLE f g

/-- Membership characterization for `generatedMonomialSet`. -/
@[simp, grind =]
theorem mem_generatedMonomialSet {n : ℕ} {I_min : Finset (Finset (Fin n))}
    {f : Finset (Fin n)} :
    f ∈ generatedMonomialSet I_min ↔ ∃ g ∈ I_min, monomialLE f g := by
  classical
  simp [generatedMonomialSet]

/-- Every `generatedMonomialSet I_min` is a decreasing monomial set. -/
theorem isDecreasingMonomialSet_generatedMonomialSet {n : ℕ}
    (I_min : Finset (Finset (Fin n))) :
    IsDecreasingMonomialSet (generatedMonomialSet I_min) := by
  intro g hg f hfg
  rcases mem_generatedMonomialSet.mp hg with ⟨u, hu, hgu⟩
  exact mem_generatedMonomialSet.mpr ⟨u, hu, monomialLE_trans hfg hgu⟩

/-- The Reed–Muller information set `{ S : Finset (Fin n) | #S ≤ r }` is decreasing. -/
theorem reedMuller_isDecreasingMonomialSet (r n : ℕ) :
    IsDecreasingMonomialSet (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ r) := by
  intro g hg f hfg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact (card_le_of_monomialLE hfg).trans hg

/-- The minimal generator `G = {x_{n-r}, ..., x_{n-1}}` of the Reed–Muller code `RM(r, n)`
(`Section II-C`, `I_min = {x_{n-r} ⋯ x_{n-1}}`). -/
def reedMullerGenerator (r n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n - r ≤ i.val

/-- Cardinality of `reedMullerGenerator r n` equals `r` whenever `r ≤ n`. -/
theorem card_reedMullerGenerator {r n : ℕ} (hr : r ≤ n) :
    #(reedMullerGenerator r n) = r := by
  have himg :
      (Finset.univ : Finset (Fin r)).image
        (fun j : Fin r ↦ (⟨n - r + j.val, by omega⟩ : Fin n)) = reedMullerGenerator r n := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, reedMullerGenerator, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      dsimp
      omega
    · intro hi
      refine ⟨⟨i.val - (n - r), by omega⟩, Fin.ext (by dsimp; omega)⟩
  rw [← himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval := congrArg Fin.val hab
    dsimp at hval
    exact Fin.ext (by omega)

/-- Specialization of Reed–Muller codes (`Section II-C`, for `r ≤ n`): the `r`-th order
Reed–Muller information set `{ S : Finset (Fin n) | #S ≤ r }` equals
`generatedMonomialSet {reedMullerGenerator r n}`. -/
theorem reedMuller_eq_generatedMonomialSet {r n : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ r) =
      generatedMonomialSet {reedMullerGenerator r n} := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_generatedMonomialSet,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · intro hSr
    let d := #S
    have hd : d ≤ n := hSr.trans hr
    let T' := reedMullerGenerator d n
    have hT'sub : T' ⊆ reedMullerGenerator r n := by
      intro i hi
      simp only [T', reedMullerGenerator, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hcardT' : #T' = d := card_reedMullerGenerator hd
    let g : Fin d ↪o Fin n :=
      { toFun := fun j ↦ ⟨n - d + j.val, by omega⟩
        inj' := fun a b hab ↦ Fin.ext (by
          have := congrArg Fin.val hab
          dsimp at this
          omega)
        map_rel_iff' := by
          intro a b
          change n - d + a.val ≤ n - d + b.val ↔ a.val ≤ b.val
          omega }
    have hg_img : Finset.univ.image g = T' := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, T', reedMullerGenerator,
        Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        change n - d ≤ n - d + j.val
        omega
      · intro hi
        exact ⟨⟨i.val - (n - d), by omega⟩, Fin.ext (by
          change n - d + (i.val - (n - d)) = i.val
          omega)⟩
    have hemb : T'.orderEmbOfFin hcardT' = g := orderEmbOfFin_eq_of_strictMono T' hcardT' g hg_img
    refine ⟨T', hT'sub, hcardT'.symm, fun j ↦ ?_⟩
    have hT'j : T'.orderEmbOfFin rfl (j.cast hcardT'.symm) = g j := by
      have h1 : T'.orderEmbOfFin rfl (j.cast hcardT'.symm) = T'.orderEmbOfFin hcardT' j := rfl
      rw [h1, hemb]
    rw [hT'j]
    have hsub_ici : (Finset.Ici j).image (S.orderEmbOfFin rfl) ⊆
        Finset.Ici (S.orderEmbOfFin rfl j) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact Finset.mem_Ici.mpr ((S.orderEmbOfFin rfl).monotone (Finset.mem_Ici.mp hk))
    have hcard_le := Finset.card_le_card hsub_ici
    rw [Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective,
      Fin.card_Ici, Fin.card_Ici] at hcard_le
    have hS_lt : (S.orderEmbOfFin rfl j).val < n := (S.orderEmbOfFin rfl j).isLt
    change (S.orderEmbOfFin rfl j).val ≤ n - d + j.val
    omega
  · intro hle
    exact (card_le_of_monomialLE hle).trans (by rw [card_reedMullerGenerator hr])

/-- Action of a variable permutation `π : Equiv.Perm (Fin n)` on a monomial support `S`, sending
`∏ i ∈ S, x_i` to `∏ i ∈ S, x_{π(i)}` (`\label{eq:stab}`). -/
def permMonomial {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.image π

/-- Definitional formula for `permMonomial`. -/
theorem permMonomial_def {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permMonomial π S = S.image π :=
  rfl

@[simp]
theorem permMonomial_one {n : ℕ} (S : Finset (Fin n)) :
    permMonomial (1 : Equiv.Perm (Fin n)) S = S := by
  simp [permMonomial]

@[simp]
theorem permMonomial_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permMonomial (π₁ * π₂) S = permMonomial π₁ (permMonomial π₂ S) := by
  ext i
  simp [permMonomial]

@[simp]
theorem permMonomial_inv_permMonomial {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permMonomial π⁻¹ (permMonomial π S) = S := by
  rw [← permMonomial_mul, inv_mul_cancel, permMonomial_one]

@[simp]
theorem permMonomial_permMonomial_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permMonomial π (permMonomial π⁻¹ S) = S := by
  rw [← permMonomial_mul, mul_inv_cancel, permMonomial_one]

/-- The variable-permutation stabilizer `Stab(I)` of a monomial information set `I`: the subgroup
of `Equiv.Perm (Fin n)` mapping every `S ∈ I` to `permMonomial π S ∈ I` (`\label{eq:stab}`). -/
def monomialStab {n : ℕ} (I : Finset (Finset (Fin n))) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | ∀ S ∈ I, permMonomial π S ∈ I}
  one_mem' := fun S hS ↦ by simpa using hS
  mul_mem' := fun {π₁ π₂} h₁ h₂ S hS ↦ by
    rw [permMonomial_mul]
    exact h₁ _ (h₂ S hS)
  inv_mem' := by
    intro π hπ
    have hinj : Function.Injective (permMonomial π) := fun A B hAB ↦ by
      have := congrArg (permMonomial π⁻¹) hAB
      simpa using this
    have himg : I.image (permMonomial π) = I := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        exact hπ S hS
      · rw [Finset.card_image_of_injective _ hinj]
    intro S hS
    have hS' : S ∈ I.image (permMonomial π) := himg.symm ▸ hS
    rcases Finset.mem_image.mp hS' with ⟨T, hT, rfl⟩
    simpa using hT

/-- Membership characterization for `monomialStab I`. -/
@[simp, grind =]
theorem mem_monomialStab_iff {n : ℕ} {I : Finset (Finset (Fin n))} {π : Equiv.Perm (Fin n)} :
    π ∈ monomialStab I ↔ ∀ S ∈ I, permMonomial π S ∈ I :=
  Iff.rfl

/-- Coordinate permutation on `Fin (2 ^ n)` induced by a variable permutation `π` via
`binEquiv n` (corresponding to `x' = P_π x`). -/
def coordPermOfVarPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 ^ n)) :=
  (binEquiv n).trans ((Equiv.arrowCongr π (Equiv.refl (ZMod 2))).trans (binEquiv n).symm)

/-- Action of `coordPermOfVarPerm π` on `binToFin x`. -/
@[simp]
theorem coordPermOfVarPerm_binToFin {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    coordPermOfVarPerm π (binToFin x) = binToFin (x ∘ π.symm) := by
  ext
  simp [coordPermOfVarPerm]

/-- `coordPermOfVarPerm` is a group homomorphism
`Equiv.Perm (Fin n) →* Equiv.Perm (Fin (2 ^ n))`. -/
def coordPermOfVarPermHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (2 ^ n)) where
  toFun := coordPermOfVarPerm
  map_one' := by
    ext j
    obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
    simp [Equiv.Perm.one_def]
  map_mul' π₁ π₂ := by
    ext j
    obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
    simp [Equiv.Perm.mul_def, Function.comp_assoc]

/-- Evaluating `evalMonomial n S` after coordinate relabelling by `(coordPermOfVarPerm π).symm`
equals `evalMonomial n (permMonomial π S)`. -/
theorem evalMonomial_comp_coordPermOfVarPerm_symm {n : ℕ} (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    evalMonomial n S ∘ (coordPermOfVarPerm π).symm = evalMonomial n (permMonomial π S) := by
  ext j
  obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
  have hsymm : (coordPermOfVarPerm π).symm (binToFin x) = binToFin (x ∘ π) := by
    have hinv : coordPermOfVarPerm π⁻¹ (binToFin x) =
        (coordPermOfVarPerm π).symm (binToFin x) :=
      DFunLike.congr_fun (map_inv (coordPermOfVarPermHom n) π) (binToFin x)
    rw [← hinv, coordPermOfVarPerm_binToFin]
    congr 1
  rw [Function.comp_apply, binEquiv_symm_apply, hsymm, evalMonomial_binToFin,
    evalMonomial_binToFin, permMonomial_def,
    Finset.prod_image (fun a _ b _ hab ↦ π.injective hab)]
  rfl

/-- Every variable permutation `π ∈ monomialStab I` induces a linear-code permutation
automorphism in `TauCeti.permutationAut (monomialCode n I)`. -/
theorem coordPermOfVarPerm_mem_permutationAut {n : ℕ} {I : Finset (Finset (Fin n))}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ monomialStab I) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (coordPermOfVarPerm π).symm ∈
      TauCeti.permutationAut (monomialCode n I) := by
  rw [TauCeti.mem_permutationAut]
  refine ⟨TauCeti.funCongrLeft_mem_permutationGroup _, ?_⟩
  rw [monomialCode_def, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Finset.mem_coe, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    refine ⟨permMonomial π S, mem_monomialStab_iff.mp hπ S hS, ?_⟩
    exact (evalMonomial_comp_coordPermOfVarPerm_symm π S).symm
  · rintro ⟨S, hS, rfl⟩
    have hS' : permMonomial π⁻¹ S ∈ I := mem_monomialStab_iff.mp (inv_mem hπ) S hS
    refine ⟨evalMonomial n (permMonomial π⁻¹ S), ⟨permMonomial π⁻¹ S, hS', rfl⟩, ?_⟩
    have h1 := evalMonomial_comp_coordPermOfVarPerm_symm π (permMonomial π⁻¹ S)
    rw [permMonomial_permMonomial_inv] at h1
    exact h1

end DecreasingAndStabilizer

end Papers.arxiv_2101_09679
