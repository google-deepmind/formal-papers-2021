module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Sittinger, Vickie Chen, "The Density
   of Tuples Restricted by Relatively r-Prime Conditions", arXiv:2106.14061,
   https://arxiv.org/abs/2106.14061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian D. Sittinger and Vickie V. Chen,
"The Density of Tuples Restricted by Relatively r-Prime Conditions", arXiv:2106.14061 (v2),
https://arxiv.org/abs/2106.14061. Original paper copyright (c) 2021 Brian D. Sittinger and
Vickie V. Chen, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2106_14061.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Base-`q` Polynomial Enumeration, Cylinder Boxes, and Function Field Natural Density

This module formalizes the base-`q` enumeration `Φ` of `Fq[X]`, the division-algorithm modular
bijection, cylinder boxes `ℳ_N`, and upper/lower/natural density over `Fq[X]` from Section 3 of
Brian D. Sittinger and Vickie V. Chen, *The Density of Tuples Restricted by Relatively `r`-Prime
Conditions* (`arXiv:2106.14061v2`).

## Main declarations

- `Papers.arxiv_2106_14061.exists_zero_preserving_field_enum`,
  `Papers.arxiv_2106_14061.polyEnum`,
  `Papers.arxiv_2106_14061.polyEnumEquiv`,
  `Papers.arxiv_2106_14061.polySeqPhi`,
  `Papers.arxiv_2106_14061.polyEnum_mem_degreeLT_iff`,
  `Papers.arxiv_2106_14061.natCard_pow_natDegree_polyEnum_le`,
  `Papers.arxiv_2106_14061.polyEnum_add_pow_mul`,
  `Papers.arxiv_2106_14061.polyModMonicQuotientEquiv`
- `Papers.arxiv_2106_14061.polyTupleBox`,
  `Papers.arxiv_2106_14061.card_polyTupleBox`,
  `Papers.arxiv_2106_14061.polyBoxRatio`,
  `Papers.arxiv_2106_14061.polyUpperDensity`,
  `Papers.arxiv_2106_14061.polyLowerDensity`,
  `Papers.arxiv_2106_14061.HasPolyDensity`,
  `Papers.arxiv_2106_14061.hasPolyDensity_compl`

## Source correspondence

- `main.tex` (`arXiv:2106.14061v2`), Section 3:
  - Base-`q` enumeration `Φ` and sequence `f_j` (`main.tex` lines 305–311):
    `exists_zero_preserving_field_enum`, `polyEnum`, `polyEnumEquiv`, `polySeqPhi`.
  - Cylinder boxes `ℳ_N` and densities (`main.tex` lines 313–319): `polyTupleBox`,
    `polyBoxRatio`, `polyUpperDensity`, `polyLowerDensity`, `HasPolyDensity`.
  - Division-algorithm modular bijection (`main.tex` lines 353–356): `polyEnum_add_pow_mul`,
    `polyModMonicQuotientEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14061

open Finset Filter Polynomial
open scoped Topology

/-! ### 1. Base-`q` enumeration of `Fq[X]` -/

section BaseQEnum

/-- Every finite field `Fq` admits a zero-preserving enumeration `e : Fin (Nat.card Fq) ≃ Fq` with
`e 0 = 0`. -/
theorem exists_zero_preserving_field_enum (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ e : Fin (Nat.card Fq) ≃ Fq, e 0 = 0 := by
  have : Fintype Fq := Fintype.ofFinite Fq
  let e₀ : Fin (Nat.card Fq) ≃ Fq :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  let e : Fin (Nat.card Fq) ≃ Fq := (Equiv.swap 0 (e₀.symm 0)).trans e₀
  exact ⟨e, by simp [e]⟩

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- The `n`-th polynomial `f_n(x)` over `Fq` obtained from the base-`q` digits of `n` via a
zero-preserving indexing `e : Fin (Nat.card Fq) ≃ Fq`. -/
noncomputable def polyEnum (e : Fin (Nat.card Fq) ≃ Fq) (n : ℕ) : Fq[X] :=
  ∑ i : Fin (Nat.digits (Nat.card Fq) n).length,
    C (e ⟨(Nat.digits (Nat.card Fq) n)[i.1],
      Nat.digits_lt_base Finite.one_lt_card (List.getElem_mem i.isLt)⟩) * X ^ (i : ℕ)

/-- Definitional unfolding of `polyEnum`. -/
lemma polyEnum_def (e : Fin (Nat.card Fq) ≃ Fq) (n : ℕ) :
    polyEnum e n = ∑ i : Fin (Nat.digits (Nat.card Fq) n).length,
      C (e ⟨(Nat.digits (Nat.card Fq) n)[i.1],
        Nat.digits_lt_base Finite.one_lt_card (List.getElem_mem i.isLt)⟩) * X ^ (i : ℕ) := by
  unfold polyEnum; rfl

/-- At `n = 0`, `polyEnum e 0 = 0`. -/
@[simp, grind =]
lemma polyEnum_zero (e : Fin (Nat.card Fq) ≃ Fq) : polyEnum e 0 = 0 := by
  simp [polyEnum_def]

/-- Coefficient formula for `polyEnum e n`: when `e 0 = 0`, the `k`-th coefficient of
`polyEnum e n` equals `e` evaluated on the `k`-th base-`q` digit `(n / q ^ k) % q`. -/
theorem coeff_polyEnum {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) (n k : ℕ) :
    (polyEnum e n).coeff k =
      e ⟨(n / Nat.card Fq ^ k) % Nat.card Fq, Nat.mod_lt _ Nat.card_pos⟩ := by
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  have hq2 : 2 ≤ Nat.card Fq := hq1
  rw [polyEnum_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < (Nat.digits (Nat.card Fq) n).length
  · have hsum : (∑ i : Fin (Nat.digits (Nat.card Fq) n).length,
        if k = (i : ℕ) then e ⟨(Nat.digits (Nat.card Fq) n)[i.1],
          Nat.digits_lt_base hq1 (List.getElem_mem i.isLt)⟩ else 0) =
        e ⟨(Nat.digits (Nat.card Fq) n)[k],
          Nat.digits_lt_base hq1 (List.getElem_mem hk)⟩ := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        have hne : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]
    congr 1; apply Fin.ext; dsimp only
    have hdrop : n / Nat.card Fq ^ k =
        Nat.ofDigits (Nat.card Fq) ((Nat.digits (Nat.card Fq) n).drop k) :=
      Nat.self_div_pow_eq_ofDigits_drop k n hq2
    have hcons : (Nat.digits (Nat.card Fq) n).drop k =
        (Nat.digits (Nat.card Fq) n)[k] :: (Nat.digits (Nat.card Fq) n).drop (k + 1) :=
      List.drop_eq_getElem_cons hk
    have hdlt : (Nat.digits (Nat.card Fq) n)[k] < Nat.card Fq :=
      Nat.digits_lt_base hq1 (List.getElem_mem hk)
    rw [hdrop, hcons, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdlt]
  · have hsum : (∑ i : Fin (Nat.digits (Nat.card Fq) n).length,
        if k = (i : ℕ) then e ⟨(Nat.digits (Nat.card Fq) n)[i.1],
          Nat.digits_lt_base hq1 (List.getElem_mem i.isLt)⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : k ≠ (i : ℕ) := by omega
      simp [hne]
    rw [hsum]
    have hlen : (Nat.digits (Nat.card Fq) n).length ≤ k := le_of_not_gt hk
    have hn_lt : n < Nat.card Fq ^ k := (Nat.digits_length_le_iff hq1 n).mp hlen
    have hzero : (n / Nat.card Fq ^ k) % Nat.card Fq = 0 := by
      rw [Nat.div_eq_of_lt hn_lt, Nat.zero_mod]
    have hfin : (⟨(n / Nat.card Fq ^ k) % Nat.card Fq, Nat.mod_lt _ Nat.card_pos⟩ :
        Fin (Nat.card Fq)) = 0 := Fin.ext hzero
    rw [hfin, he]

private noncomputable def polyEnumInv (e : Fin (Nat.card Fq) ≃ Fq) (f : Fq[X]) : ℕ :=
  Nat.ofDigits (Nat.card Fq) ((List.range (f.natDegree + 1)).map fun i ↦ (e.symm (f.coeff i)).1)

private lemma polyEnum_polyEnumInv {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) (f : Fq[X]) :
    polyEnum e (polyEnumInv e f) = f := by
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  let L : List ℕ := (List.range (f.natDegree + 1)).map fun i ↦ (e.symm (f.coeff i)).1
  by_cases hf : f = 0
  · subst hf
    have he0 : e.symm 0 = 0 := e.symm_apply_eq.mpr he.symm
    have hL : L = [0] := by simp [L, he0]
    have hinv : polyEnumInv e (0 : Fq[X]) = 0 := by
      unfold polyEnumInv; change Nat.ofDigits (Nat.card Fq) L = 0; rw [hL]; rfl
    rw [hinv, polyEnum_zero]
  · have hw1 : ∀ l ∈ L, l < Nat.card Fq := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      exact (e.symm (f.coeff i)).isLt
    have hw2 : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
      intro h hlast
      have hL_len : L.length = f.natDegree + 1 := by simp [L]
      have hidx : L[f.natDegree]'(by simp [L]) = L.getLast h := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hcoeff0 : (e.symm (f.coeff f.natDegree)).1 = 0 := by
        simpa [L, hidx] using hlast
      have hes : e.symm (f.coeff f.natDegree) = 0 := Fin.ext hcoeff0
      have hfc0 : f.coeff f.natDegree = 0 := by
        calc f.coeff f.natDegree = e (e.symm (f.coeff f.natDegree)) := (e.apply_symm_apply _).symm
          _ = e 0 := by rw [hes]
          _ = 0 := he
      exact leadingCoeff_ne_zero.mpr hf hfc0
    have hdig : Nat.digits (Nat.card Fq) (polyEnumInv e f) = L := by
      unfold polyEnumInv
      exact Nat.digits_ofDigits (Nat.card Fq) hq1 L hw1 hw2
    ext k
    rw [polyEnum_def, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hk : k ≤ f.natDegree
    · have hklen : k < (Nat.digits (Nat.card Fq) (polyEnumInv e f)).length := by
        rw [hdig]; simp [L]; omega
      rw [Finset.sum_eq_single ⟨k, hklen⟩]
      · simp only [↓reduceIte]
        have helem : (Nat.digits (Nat.card Fq) (polyEnumInv e f))[k] =
            (e.symm (f.coeff k)).1 := by
          simp [hdig, L]
        have hfin : (⟨(Nat.digits (Nat.card Fq) (polyEnumInv e f))[k],
            Nat.digits_lt_base hq1 (List.getElem_mem hklen)⟩ : Fin (Nat.card Fq)) =
            e.symm (f.coeff k) :=
          Fin.ext helem
        rw [hfin, e.apply_symm_apply]
      · intro i _ hi
        have hne : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hlt : f.natDegree < k := lt_of_not_ge hk
      have hsum0 : (∑ i : Fin (Nat.digits (Nat.card Fq) (polyEnumInv e f)).length,
          if k = (i : ℕ) then e ⟨(Nat.digits (Nat.card Fq) (polyEnumInv e f))[i.1],
            Nat.digits_lt_base hq1 (List.getElem_mem i.isLt)⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hlen : (Nat.digits (Nat.card Fq) (polyEnumInv e f)).length = f.natDegree + 1 := by
          rw [hdig]; simp [L]
        have hne : k ≠ (i : ℕ) := by omega
        simp [hne]
      rw [hsum0, coeff_eq_zero_of_natDegree_lt hlt]

private lemma polyEnumInv_polyEnum {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) (n : ℕ) :
    polyEnumInv e (polyEnum e n) = n := by
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  by_cases hn : n = 0
  · subst hn
    have he0 : e.symm 0 = 0 := e.symm_apply_eq.mpr he.symm
    simp [polyEnumInv, he0]
  · have hLne : Nat.digits (Nat.card Fq) n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hLpos : 0 < (Nat.digits (Nat.card Fq) n).length := List.length_pos_iff.mpr hLne
    let m := (Nat.digits (Nat.card Fq) n).length - 1
    have hm1 : m + 1 = (Nat.digits (Nat.card Fq) n).length := Nat.sub_add_cancel hLpos
    have hm_lt : m < (Nat.digits (Nat.card Fq) n).length := by omega
    have hcoeff_m : (polyEnum e n).coeff m ≠ 0 := by
      rw [polyEnum_def, finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
      · simp only [↓reduceIte]
        have hlast : (Nat.digits (Nat.card Fq) n)[m] ≠ 0 := by
          have hnz := Nat.getLast_digit_ne_zero (Nat.card Fq) hn
          rwa [List.getLast_eq_getElem] at hnz
        intro hzero
        have hfin : (⟨(Nat.digits (Nat.card Fq) n)[m],
            Nat.digits_lt_base hq1 (List.getElem_mem hm_lt)⟩ : Fin (Nat.card Fq)) = 0 :=
          e.injective (hzero.trans he.symm)
        exact hlast (congrArg Fin.val hfin)
      · intro i _ hi
        have hne : m ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hcoeff_gt : ∀ k : ℕ, m < k → (polyEnum e n).coeff k = 0 := by
      intro k hk
      rw [polyEnum_def, finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul_X_pow]
      have hne : k ≠ (i : ℕ) := by omega
      simp [hne]
    have hdeg : (polyEnum e n).natDegree = m := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero hcoeff_m)
      rw [natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_gt
    have hlist : (List.range ((polyEnum e n).natDegree + 1)).map
        (fun i ↦ (e.symm ((polyEnum e n).coeff i)).1) = Nat.digits (Nat.card Fq) n := by
      refine List.ext_getElem (by simp [hdeg, hm1]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [polyEnum_def, finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨i, hi2⟩]
      · simp
      · intro j _ hj
        have hne : i ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [polyEnumInv, hlist]
    exact Nat.ofDigits_digits (Nat.card Fq) n

/-- The base-`q` bijection `ℕ ≃ Fq[X]` induced by any zero-preserving indexing
`e : Fin (Nat.card Fq) ≃ Fq`. -/
noncomputable def polyEnumEquiv (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) : ℕ ≃ Fq[X] where
  toFun := polyEnum e
  invFun := polyEnumInv e
  left_inv := polyEnumInv_polyEnum he
  right_inv := polyEnum_polyEnumInv he

/-- Applying `polyEnumEquiv e he` evaluates to `polyEnum e`. -/
@[simp, grind =]
lemma polyEnumEquiv_apply (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) (n : ℕ) :
    polyEnumEquiv e he n = polyEnum e n := by
  unfold polyEnumEquiv; rfl

/-- Injectivity of `polyEnum e` whenever `e 0 = 0`. -/
theorem polyEnum_injective {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) :
    Function.Injective (polyEnum e) :=
  (polyEnumEquiv e he).injective

private noncomputable def finsuppEquivPoly : (ℕ →₀ Fq) ≃ Fq[X] where
  toFun a := ∑ i ∈ a.support, C (a i) * X ^ i
  invFun p := ⟨p.support, p.coeff, fun _ ↦ mem_support_iff⟩
  left_inv a := by
    ext k
    simp only [Finsupp.coe_mk, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k ∈ a.support
    · rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi.symm]) (fun h ↦ (h hk).elim)]
      simp
    · rw [Finset.sum_eq_zero (fun i hi ↦ by simp [show k ≠ i by exact fun h ↦ hk (h ▸ hi)])]
      exact (Finsupp.notMem_support_iff.mp hk).symm
  right_inv p := by
    ext k
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finsupp.coe_mk]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi.symm]) (fun h ↦ (h hk).elim)]
      simp
    · rw [Finset.sum_eq_zero (fun i hi ↦ by simp [show k ≠ i by exact fun h ↦ hk (h ▸ hi)])]
      exact (notMem_support_iff.mp hk).symm

/-- Explicit bijection `Φ : (ℕ →₀ Fq) ≃ ℕ` matching `Φ(a_{d_0}, a_{d_1}, ...) = ∑ d_i q^i`. -/
noncomputable def polySeqPhi (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) : (ℕ →₀ Fq) ≃ ℕ :=
  (finsuppEquivPoly (Fq := Fq)).trans (polyEnumEquiv e he).symm

private lemma ofDigits_map_range (q d : ℕ) (g : ℕ → ℕ) :
    Nat.ofDigits q ((List.range d).map g) = ∑ i ∈ Finset.range d, g i * q ^ i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_map, List.length_range, ih, Finset.sum_range_succ,
      mul_comm]

/-- Formula for `polySeqPhi e he a` as the finite base-`q` sum `∑ i ∈ a.support, d_i q^i`. -/
theorem polySeqPhi_apply {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) (a : ℕ →₀ Fq) :
    polySeqPhi e he a = a.sum fun i c ↦ (e.symm c).1 * Nat.card Fq ^ i := by
  let p := finsuppEquivPoly (Fq := Fq) a
  have hcoeff : ∀ k : ℕ, p.coeff k = a k := fun k ↦ by simp [finsuppEquivPoly, p]
  have hval : polySeqPhi e he a = polyEnumInv e p := rfl
  rw [hval, polyEnumInv, ofDigits_map_range]
  simp_rw [hcoeff]
  have he0 : e.symm 0 = 0 := e.symm_apply_eq.mpr he.symm
  have hsub : a.support ⊆ Finset.range (p.natDegree + 1) := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_natDegree_of_ne_zero ?_
    rw [hcoeff]
    exact Finsupp.mem_support_iff.mp hi
  rw [Finsupp.sum, ← Finset.sum_subset hsub]
  intro i _ hnot
  have ha0 : a i = 0 := Finsupp.notMem_support_iff.mp hnot
  simp [ha0, he0]

/-- Degree characterization of `polyEnum e`: `polyEnum e n ∈ degreeLT Fq d ↔ n < Nat.card Fq ^ d`.
-/
theorem polyEnum_mem_degreeLT_iff {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) (d n : ℕ) :
    polyEnum e n ∈ Polynomial.degreeLT Fq d ↔ n < Nat.card Fq ^ d := by
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  constructor
  · intro hcoeff
    by_contra! hge
    have hlen : d < (Nat.digits (Nat.card Fq) n).length :=
      (Nat.lt_digits_length_iff hq1 n).mpr hge
    have hn : n ≠ 0 := by intro h0; subst h0; simp at hlen
    let m := (Nat.digits (Nat.card Fq) n).length - 1
    have hm_ge : d ≤ m := by omega
    have hm_lt : m < (Nat.digits (Nat.card Fq) n).length := by omega
    have hlast : (Nat.digits (Nat.card Fq) n)[m] ≠ 0 := by
      have hnz := Nat.getLast_digit_ne_zero (Nat.card Fq) hn
      rwa [List.getLast_eq_getElem] at hnz
    have hc := hcoeff m hm_ge
    rw [polyEnum_def, finsetSum_coeff] at hc
    simp_rw [coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single ⟨m, hm_lt⟩] at hc
    · simp only [↓reduceIte] at hc
      have hfin : (⟨(Nat.digits (Nat.card Fq) n)[m],
          Nat.digits_lt_base hq1 (List.getElem_mem hm_lt)⟩ : Fin (Nat.card Fq)) = 0 :=
        e.injective (hc.trans he.symm)
      exact hlast (congrArg Fin.val hfin)
    · intro i _ hi
      have hne : m ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro hn k hk
    have hlen : (Nat.digits (Nat.card Fq) n).length ≤ d :=
      (Nat.digits_length_le_iff hq1 n).mpr hn
    rw [polyEnum_def, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_C_mul_X_pow]
    have hne : k ≠ (i : ℕ) := by omega
    simp [hne]

/-- For nonzero `n`, `Nat.card Fq ^ (polyEnum e n).natDegree ≤ n`. -/
theorem natCard_pow_natDegree_polyEnum_le {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0)
    {n : ℕ} (hn : n ≠ 0) :
    Nat.card Fq ^ (polyEnum e n).natDegree ≤ n := by
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  have hqpos : 0 < Nat.card Fq := Nat.card_pos
  have hf0 : polyEnum e n ≠ 0 := fun h0 ↦
    hn (polyEnum_injective he (h0.trans (polyEnum_zero e).symm))
  have hmem : polyEnum e n ∈ Polynomial.degreeLT Fq ((polyEnum e n).natDegree + 1) := by
    rw [mem_degreeLT, degree_eq_natDegree hf0]; exact_mod_cast Nat.lt_succ_self _
  have hnlt : n < Nat.card Fq ^ ((polyEnum e n).natDegree + 1) :=
    (polyEnum_mem_degreeLT_iff he _ _).mp hmem
  have hlen : (Nat.digits (Nat.card Fq) n).length ≤ (polyEnum e n).natDegree + 1 :=
    (Nat.digits_length_le_iff hq1 n).mpr hnlt
  have hpow : Nat.card Fq ^ ((polyEnum e n).natDegree + 1) ≤ Nat.card Fq * n := by
    have hnot : ¬ n < Nat.card Fq ^ (polyEnum e n).natDegree := by
      intro hlt
      have hdeg := mem_degreeLT.mp ((polyEnum_mem_degreeLT_iff he _ _).mpr hlt)
      rw [degree_eq_natDegree hf0, Nat.cast_lt] at hdeg
      exact lt_irrefl _ hdeg
    have hle_deg : (polyEnum e n).natDegree + 1 ≤ (Nat.digits (Nat.card Fq) n).length := by
      have := (Nat.lt_digits_length_iff hq1 n).mpr (not_lt.mp hnot)
      omega
    have heq_len : (Nat.digits (Nat.card Fq) n).length = (polyEnum e n).natDegree + 1 :=
      le_antisymm hlen hle_deg
    simpa [heq_len] using Nat.base_pow_length_digits_le (Nat.card Fq) n hq1 hn
  rw [pow_succ'] at hpow
  exact Nat.le_of_mul_le_mul_left hpow hqpos

/-- Base-`q` division-algorithm identity: for `t < Nat.card Fq ^ d`,
`polyEnum e (t + Nat.card Fq ^ d * s) = polyEnum e t + polyEnum e s * X ^ d`. -/
theorem polyEnum_add_pow_mul {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0) {d s t : ℕ}
    (ht : t < Nat.card Fq ^ d) :
    polyEnum e (t + Nat.card Fq ^ d * s) = polyEnum e t + polyEnum e s * X ^ d := by
  have hqpos : 0 < Nat.card Fq := Nat.card_pos
  have hdeg_t : polyEnum e t ∈ Polynomial.degreeLT Fq d :=
    (polyEnum_mem_degreeLT_iff he d t).mpr ht
  ext k
  rw [coeff_add, coeff_mul_X_pow']
  split_ifs with hdk
  · have ht_coeff : (polyEnum e t).coeff k = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hdeg_t) k hdk
    rw [ht_coeff, zero_add, coeff_polyEnum he, coeff_polyEnum he]
    congr 1; apply Fin.ext; dsimp only
    have hqk : Nat.card Fq ^ k = Nat.card Fq ^ d * Nat.card Fq ^ (k - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hdk]
    rw [hqk, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos hqpos d),
      Nat.div_eq_of_lt ht, zero_add]
  · have hkd : k < d := lt_of_not_ge hdk
    have hqd : Nat.card Fq ^ d = Nat.card Fq ^ k * Nat.card Fq ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkd.le]
    have hsub1 : 1 ≤ d - k := Nat.sub_pos_of_lt hkd
    have hdiv : (t + Nat.card Fq ^ d * s) / Nat.card Fq ^ k =
        t / Nat.card Fq ^ k + Nat.card Fq * (Nat.card Fq ^ (d - k - 1) * s) := by
      rw [hqd, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hqpos k), ← mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hsub1]
    rw [add_zero, coeff_polyEnum he, coeff_polyEnum he]
    congr 1; apply Fin.ext; dsimp only
    rw [hdiv, Nat.add_mul_mod_self_left]

private noncomputable def degreeLTQuotientEquiv {F : Fq[X]} (hF : F.Monic) :
    Polynomial.degreeLT Fq F.natDegree ≃ (Fq[X] ⧸ Ideal.span {F}) := by
  refine Equiv.ofBijective (fun g ↦ Ideal.Quotient.mk (Ideal.span {F}) g.1) ⟨?_, ?_⟩
  · intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    apply Subtype.ext; by_contra hne
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    have hlt : (g₁ - g₂).degree < F.degree := by
      rw [degree_eq_natDegree hF.ne_zero]
      exact (degree_sub_le g₁ g₂).trans_lt (max_lt (mem_degreeLT.mp hg₁) (mem_degreeLT.mp hg₂))
    exact not_lt_of_ge (degree_le_of_dvd heq (sub_ne_zero.mpr hne)) hlt
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨⟨p %ₘ F, mem_degreeLT.mpr ?_⟩, ?_⟩
    · rw [← degree_eq_natDegree hF.ne_zero]; exact degree_modByMonic_lt p hF
    · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-(p /ₘ F), by
        have h := modByMonic_add_div p F
        calc p %ₘ F - p = (p %ₘ F + F * (p /ₘ F)) - p - F * (p /ₘ F) := by ring
          _ = F * -(p /ₘ F) := by rw [h]; ring⟩

/-- For any monic `F : Fq[X]` and fixed `s : ℕ`, reducing `polyEnum e (t + q ^ deg F * s)` modulo
`F` gives a bijection `Fin (Nat.card Fq ^ F.natDegree) ≃ (Fq[X] ⧸ Ideal.span {F})`. -/
noncomputable def polyModMonicQuotientEquiv {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0)
    {F : Fq[X]} (hF : F.Monic) (s : ℕ) :
    Fin (Nat.card Fq ^ F.natDegree) ≃ (Fq[X] ⧸ Ideal.span {F}) :=
  let eDeg : Fin (Nat.card Fq ^ F.natDegree) ≃ Polynomial.degreeLT Fq F.natDegree :=
    { toFun := fun t ↦ ⟨polyEnum e t.1, (polyEnum_mem_degreeLT_iff he _ _).mpr t.2⟩
      invFun := fun g ↦ ⟨(polyEnumEquiv e he).symm g.1, by
        have hg := g.2
        rw [← (polyEnumEquiv e he).apply_symm_apply g.1, polyEnumEquiv_apply] at hg
        exact (polyEnum_mem_degreeLT_iff he F.natDegree _).mp hg⟩
      left_inv := fun t ↦ Fin.ext ((polyEnumEquiv e he).left_inv t.1)
      right_inv := fun g ↦ Subtype.ext ((polyEnumEquiv e he).right_inv g.1) }
  let c : Fq[X] ⧸ Ideal.span {F} :=
    Ideal.Quotient.mk (Ideal.span {F}) (polyEnum e s * X ^ F.natDegree)
  let addC : (Fq[X] ⧸ Ideal.span {F}) ≃ (Fq[X] ⧸ Ideal.span {F}) :=
    { toFun := (· + c)
      invFun := (· - c)
      left_inv := fun x ↦ add_sub_cancel_right x c
      right_inv := fun x ↦ sub_add_cancel x c }
  (eDeg.trans (degreeLTQuotientEquiv hF)).trans addC

@[simp, grind =]
lemma polyModMonicQuotientEquiv_apply {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0)
    {F : Fq[X]} (hF : F.Monic) (s : ℕ) (t : Fin (Nat.card Fq ^ F.natDegree)) :
    polyModMonicQuotientEquiv he hF s t =
      Ideal.Quotient.mk (Ideal.span {F})
        (polyEnum e (t.1 + Nat.card Fq ^ F.natDegree * s)) := by
  unfold polyModMonicQuotientEquiv
  change Ideal.Quotient.mk (Ideal.span {F}) (polyEnum e t.1) +
      Ideal.Quotient.mk (Ideal.span {F}) (polyEnum e s * X ^ F.natDegree) = _
  rw [polyEnum_add_pow_mul he t.2, map_add]

end BaseQEnum

/-! ### 2. Cylinder boxes `ℳ_N`, upper/lower density, and natural density -/

section DensityDefs

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- The finite cylinder box `ℳ_N ⊆ (V → Fq[X])` of tuples whose entries lie in
`{polyEnum e 0, ..., polyEnum e N}`. -/
noncomputable def polyTupleBox (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V] (N : ℕ) :
    Finset (V → Fq[X]) :=
  @Fintype.piFinset V (Classical.decEq V) _ _ fun _ : V ↦
    @Finset.image ℕ Fq[X] (Classical.decEq Fq[X]) (polyEnum e) (Finset.Iic N)

/-- Definitional unfolding of `polyTupleBox`. -/
lemma polyTupleBox_def (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V] (N : ℕ) :
    polyTupleBox e V N =
      @Fintype.piFinset V (Classical.decEq V) _ _ fun _ : V ↦
        @Finset.image ℕ Fq[X] (Classical.decEq Fq[X]) (polyEnum e) (Finset.Iic N) := by
  unfold polyTupleBox; rfl

/-- Membership characterization of `polyTupleBox e V N`. -/
@[simp, grind =]
lemma mem_polyTupleBox_iff {e : Fin (Nat.card Fq) ≃ Fq} {V : Type*} [Fintype V] {N : ℕ}
    {z : V → Fq[X]} :
    z ∈ polyTupleBox e V N ↔ ∀ v : V, ∃ n ≤ N, polyEnum e n = z v := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq Fq[X] := Classical.decEq Fq[X]
  rw [polyTupleBox_def, Fintype.mem_piFinset]
  simp only [Finset.mem_image, Finset.mem_Iic]

/-- Exact cardinality `#(polyTupleBox e V N) = (N + 1) ^ Fintype.card V`. -/
theorem card_polyTupleBox {e : Fin (Nat.card Fq) ≃ Fq} (he : e 0 = 0)
    (V : Type*) [Fintype V] (N : ℕ) :
    (polyTupleBox e V N).card = (N + 1) ^ Fintype.card V := by
  have heq : {z : V → Fq[X] // z ∈ polyTupleBox e V N} ≃ (V → Fin (N + 1)) :=
    { toFun := fun z v ↦
        ⟨(polyEnumEquiv e he).symm (z.1 v), Nat.lt_succ_iff.mpr <| by
          obtain ⟨n, hn, hzn⟩ := mem_polyTupleBox_iff.mp z.2 v
          rw [← hzn, ← polyEnumEquiv_apply e he, Equiv.symm_apply_apply]; exact hn⟩
      invFun := fun g ↦ ⟨fun v ↦ polyEnum e (g v).1, mem_polyTupleBox_iff.mpr fun v ↦
        ⟨(g v).1, Nat.lt_succ_iff.mp (g v).2, rfl⟩⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun v ↦
        (polyEnumEquiv e he).apply_symm_apply (z.1 v)
      right_inv := fun g ↦ funext fun v ↦
        Fin.ext ((polyEnumEquiv e he).symm_apply_apply (g v).1) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq, Nat.card_fun,
    Nat.card_fin, Nat.card_eq_fintype_card]

/-- Monotonicity of `polyTupleBox e V N` in `N`. -/
theorem polyTupleBox_mono (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V] {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) :
    polyTupleBox e V N₁ ⊆ polyTupleBox e V N₂ := by
  intro z hz
  rw [mem_polyTupleBox_iff] at hz ⊢
  intro v; obtain ⟨n, hn, hzn⟩ := hz v; exact ⟨n, hn.trans hN, hzn⟩

/-- The finite box ratio `(T ∩ polyTupleBox e V N).ncard / (polyTupleBox e V N).card`. -/
noncomputable def polyBoxRatio (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) (N : ℕ) : ℝ :=
  ((T ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) / ((polyTupleBox e V N).card : ℝ)

/-- Definitional unfolding of `polyBoxRatio`. -/
lemma polyBoxRatio_def (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) (N : ℕ) :
    polyBoxRatio e V T N =
      ((T ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
        ((polyTupleBox e V N).card : ℝ) := by
  unfold polyBoxRatio; rfl

/-- For every `N`, `polyTupleBox e V N` contains at least the zero tuple `fun _ ↦ 0`. -/
lemma polyTupleBox_card_pos (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (N : ℕ) : 0 < (polyTupleBox e V N).card :=
  Finset.card_pos.mpr
    ⟨fun _ ↦ 0, mem_polyTupleBox_iff.mpr fun _ ↦ ⟨0, Nat.zero_le _, polyEnum_zero e⟩⟩

/-- Nonnegativity of `polyBoxRatio`. -/
lemma polyBoxRatio_nonneg (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) (N : ℕ) : 0 ≤ polyBoxRatio e V T N := by
  rw [polyBoxRatio_def]; positivity

/-- Upper bound `polyBoxRatio ≤ 1`. -/
lemma polyBoxRatio_le_one (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) (N : ℕ) : polyBoxRatio e V T N ≤ 1 := by
  rw [polyBoxRatio_def, div_le_one (by exact_mod_cast polyTupleBox_card_pos e V N)]
  exact_mod_cast (Set.ncard_inter_le_ncard_right T _ (Finset.finite_toSet _)).trans_eq
    (Set.ncard_coe_finset _)

/-- Eventual upper boundedness of `polyBoxRatio e V T`. -/
lemma polyBoxRatio_isBounded_le (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) : atTop.IsBoundedUnder (· ≤ ·) (polyBoxRatio e V T) :=
  Filter.isBoundedUnder_of ⟨1, polyBoxRatio_le_one e V T⟩

/-- Eventual lower boundedness of `polyBoxRatio e V T`. -/
lemma polyBoxRatio_isBounded_ge (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) : atTop.IsBoundedUnder (· ≥ ·) (polyBoxRatio e V T) :=
  Filter.isBoundedUnder_of ⟨0, polyBoxRatio_nonneg e V T⟩

/-- The upper natural density `limsup_{N → ∞} polyBoxRatio e V T N` of `T ⊆ (V → Fq[X])`. -/
noncomputable def polyUpperDensity (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) : ℝ :=
  Filter.limsup (polyBoxRatio e V T) Filter.atTop

/-- Definitional unfolding of `polyUpperDensity`. -/
lemma polyUpperDensity_def (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) :
    polyUpperDensity e V T = Filter.limsup (polyBoxRatio e V T) Filter.atTop := by
  unfold polyUpperDensity; rfl

/-- The lower natural density `liminf_{N → ∞} polyBoxRatio e V T N` of `T ⊆ (V → Fq[X])`. -/
noncomputable def polyLowerDensity (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) : ℝ :=
  Filter.liminf (polyBoxRatio e V T) Filter.atTop

/-- Definitional unfolding of `polyLowerDensity`. -/
lemma polyLowerDensity_def (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) :
    polyLowerDensity e V T = Filter.liminf (polyBoxRatio e V T) Filter.atTop := by
  unfold polyLowerDensity; rfl

/-- A subset `T ⊆ (V → Fq[X])` has natural density `D` with respect to `e` if
`polyBoxRatio e V T N → D` as `N → ∞`. -/
def HasPolyDensity (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V] (T : Set (V → Fq[X]))
    (D : ℝ) : Prop :=
  Filter.Tendsto (polyBoxRatio e V T) Filter.atTop (nhds D)

/-- Definitional unfolding of `HasPolyDensity`. -/
lemma hasPolyDensity_def (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) (D : ℝ) :
    HasPolyDensity e V T D = Filter.Tendsto (polyBoxRatio e V T) Filter.atTop (nhds D) := by
  unfold HasPolyDensity; rfl

/-- Limit characterization of `HasPolyDensity`. -/
@[simp, grind =]
lemma hasPolyDensity_iff {e : Fin (Nat.card Fq) ≃ Fq} {V : Type*} [Fintype V]
    {T : Set (V → Fq[X])} {D : ℝ} :
    HasPolyDensity e V T D ↔ Filter.Tendsto (polyBoxRatio e V T) Filter.atTop (nhds D) := Iff.rfl

/-- If `HasPolyDensity e V T D`, then `polyUpperDensity e V T = D`. -/
theorem HasPolyDensity.polyUpperDensity_eq {e : Fin (Nat.card Fq) ≃ Fq} {V : Type*} [Fintype V]
    {T : Set (V → Fq[X])} {D : ℝ} (h : HasPolyDensity e V T D) :
    polyUpperDensity e V T = D :=
  (hasPolyDensity_iff.mp h).limsup_eq

/-- If `HasPolyDensity e V T D`, then `polyLowerDensity e V T = D`. -/
theorem HasPolyDensity.polyLowerDensity_eq {e : Fin (Nat.card Fq) ≃ Fq} {V : Type*} [Fintype V]
    {T : Set (V → Fq[X])} {D : ℝ} (h : HasPolyDensity e V T D) :
    polyLowerDensity e V T = D :=
  (hasPolyDensity_iff.mp h).liminf_eq

/-- Equivalence between `HasPolyDensity e V T D` and
`polyUpperDensity = D ∧ polyLowerDensity = D`. -/
theorem hasPolyDensity_iff_upper_and_lower {e : Fin (Nat.card Fq) ≃ Fq}
    {V : Type*} [Fintype V] {T : Set (V → Fq[X])} {D : ℝ} :
    HasPolyDensity e V T D ↔ polyUpperDensity e V T = D ∧ polyLowerDensity e V T = D :=
  ⟨fun h ↦ ⟨h.polyUpperDensity_eq, h.polyLowerDensity_eq⟩,
    fun ⟨hup, hlo⟩ ↦ _root_.tendsto_of_liminf_eq_limsup hlo hup
      (polyBoxRatio_isBounded_le e V T) (polyBoxRatio_isBounded_ge e V T)⟩

/-- Nonnegativity of `polyUpperDensity`. -/
lemma polyUpperDensity_nonneg (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) : 0 ≤ polyUpperDensity e V T := by
  rw [polyUpperDensity_def]
  exact Filter.le_limsup_of_frequently_le
    (Eventually.of_forall (polyBoxRatio_nonneg e V T)).frequently
    (polyBoxRatio_isBounded_le e V T)

/-- Nonnegativity of `polyLowerDensity`. -/
lemma polyLowerDensity_nonneg (e : Fin (Nat.card Fq) ≃ Fq) (V : Type*) [Fintype V]
    (T : Set (V → Fq[X])) : 0 ≤ polyLowerDensity e V T := by
  rw [polyLowerDensity_def]
  exact Filter.le_liminf_of_le (polyBoxRatio_isBounded_le e V T).isCobounded_flip
    (Eventually.of_forall (polyBoxRatio_nonneg e V T))

/-- Monotonicity of `polyUpperDensity` under set inclusion. -/
lemma polyUpperDensity_mono {e : Fin (Nat.card Fq) ≃ Fq} {V : Type*} [Fintype V]
    {T₁ T₂ : Set (V → Fq[X])} (hsub : T₁ ⊆ T₂) :
    polyUpperDensity e V T₁ ≤ polyUpperDensity e V T₂ := by
  refine Filter.limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)
    (polyBoxRatio_isBounded_ge e V T₁).isCobounded_flip (polyBoxRatio_isBounded_le e V T₂)
  rw [polyBoxRatio_def, polyBoxRatio_def]
  have hle : (T₁ ∩ (polyTupleBox e V N : Set _)).ncard ≤
      (T₂ ∩ (polyTupleBox e V N : Set _)).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub)
      ((Finset.finite_toSet _).inter_of_right _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- Complement density identity: `HasPolyDensity e V T D → HasPolyDensity e V Tᶜ (1 - D)`. -/
theorem hasPolyDensity_compl {e : Fin (Nat.card Fq) ≃ Fq} {V : Type*} [Fintype V]
    {T : Set (V → Fq[X])} {D : ℝ} (h : HasPolyDensity e V T D) :
    HasPolyDensity e V Tᶜ (1 - D) := by
  rw [hasPolyDensity_iff] at h ⊢
  refine (h.const_sub 1).congr (fun N ↦ ?_)
  have hdisj : Disjoint (T ∩ (polyTupleBox e V N : Set _)) (Tᶜ ∩ (polyTupleBox e V N : Set _)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1 h₁.1
  have hunion : (T ∩ (polyTupleBox e V N : Set _)) ∪ (Tᶜ ∩ (polyTupleBox e V N : Set _)) =
      (polyTupleBox e V N : Set _) := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe]
    tauto
  have hsum : (T ∩ (polyTupleBox e V N : Set _)).ncard +
      (Tᶜ ∩ (polyTupleBox e V N : Set _)).ncard = (polyTupleBox e V N).card := by
    rw [← Set.ncard_union_eq hdisj ((Finset.finite_toSet _).inter_of_right _)
      ((Finset.finite_toSet _).inter_of_right _), hunion, Set.ncard_coe_finset]
  have hcard_pos : ((polyTupleBox e V N).card : ℝ) ≠ 0 :=
    by exact_mod_cast (polyTupleBox_card_pos e V N).ne'
  rw [polyBoxRatio_def, polyBoxRatio_def]
  have hcast : ((T ∩ (polyTupleBox e V N : Set _)).ncard : ℝ) +
      ((Tᶜ ∩ (polyTupleBox e V N : Set _)).ncard : ℝ) = ((polyTupleBox e V N).card : ℝ) :=
    by exact_mod_cast hsum
  field_simp [hcard_pos]; linarith

end DensityDefs

end Papers.arxiv_2106_14061

end
