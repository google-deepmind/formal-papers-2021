module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization; shared prerequisite from arXiv:2408.02328
   imported by arxiv:2112.12620) from: Ernie Croot, Vsevolod F. Lev, Péter Pál Pach, "Past and
   future of the cap set problem", arXiv:2408.02328, https://arxiv.org/abs/2408.02328v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.FieldTheory.Finite.Basic

/-!
# General Odd-Prime Ellenberg–Gijswijt Theorem and Sharp `p = 3` Cap-Set Bounds

This module establishes the general odd-prime Ellenberg–Gijswijt upper bound for `ThreeAPFree`
subsets of `Fin n → ZMod p`, together with the multinomial characterization and sharp `2.7552^n`
cap-set bound for `p = 3` and polynomial/subexponential corollaries:

1. **Multinomial Characterization and Sharp `p = 3` Cap-Set Bound**:
   - `egMonomialCount p n` counts `α : Fin n → Fin p` with total degree at most `(p - 1) * n / 3`,
     agreeing with `capSetMonomialCount n` at `p = 3` (`egMonomialCount_three_eq`).
   - `capSetMonomialCount_eq_sum_multinomial` fibers `capSetMonomialCount n` by coordinate-value
     counts `(a, b, c)` into the explicit sum of multinomial coefficients `n! / (a! * b! * c!)`
     over `a + b + c = n` and `b + 2 * c ≤ 2 * n / 3`, yielding
     `Finset.IsCapSet.card_le_three_mul_sum_multinomial`.
   - Applying the general rational Chernoff bound (`egMonomialCount_pow_three_le_of_rat`) at
     `q = 16 / 27 : ℚ` yields `(capSetMonomialCount n : ℚ) ^ 3 ≤ (2845178713 / 136048896 : ℚ) ^ n`
     (`capSetMonomialCount_pow_three_le_sharp`), `(capSetMonomialCount n : ℝ) ≤ (2.7552 : ℝ) ^ n`
     (`capSetMonomialCount_le_pow_27552`), and the `3 * (2.7552 : ℝ) ^ n` cap-set and `3`-AP-free
     bounds in `Fin n → ZMod 3`.
2. **General Odd-Prime Ellenberg–Gijswijt Theorem (`p ≥ 3`)**:
   - Expanding `T x y z = ∏ i, (1 - (x i + y i - 2 * z i) ^ (p - 1))` via
     `MvPolynomial (Fin 3) (ZMod p)` and `Fintype.prod_sum` partitions monomials into three slices
     of individual total degree at most `(p - 1) * n / 3`, proving
     `HasSliceRankLe (egTensor S) (3 * egMonomialCount p n)` (`hasSliceRankLe_egTensor`).
   - Combining `ZMod.pow_card_sub_one_eq_one` and `HasSliceRankLe.diag_card_le` yields
     `Finset.card_le_three_mul_egMonomialCount_of_threeAPFree`.
   - A uniform alternating-binomial lower bound for `(1 - h) ^ p` at `h = 1 / (2 * p : ℚ)` gives a
     uniform rational Chernoff bound (`egMonomialCount_pow_three_le`), from which we deduce
     `Finset.exists_delta_card_le_of_threeAPFree_zmod` (`≤ 3 * (p - δ) ^ n`) and
     `Finset.exists_exp_lt_one_card_le_of_threeAPFree_zmod` (`≤ 3 * p ^ (c_p * n)` with
     `0 < c_p < 1`).
3. **Corollaries and `ZMod 5` Witnesses**:
   - `Finset.exists_bateman_katz_bound_zmod3` (polynomial `C * 3^n / n^(1 + ε)` decay in
     `Fin n → ZMod 3`) and `Finset.exists_kelley_meka_bound_zmod` (`C * 2^(-κ * n^(1/9)) * p^n`
     decay in `Fin n → ZMod p`) deduced directly from Ellenberg–Gijswijt.
   - Positive and negative `ThreeAPFree` witnesses on `Fin 2 → ZMod 5` and explicit small
     monomial counts.

## Main declarations

* `egMonomialCount`, `egMonomialCount_def`, `egMonomialCount_zero_right`,
  `egMonomialCount_three_eq`, `egMonomialCount_pow_three_le_of_rat`: general monomial count and
  rational Chernoff bound.
* `capSetMonomialCount_eq_sum_multinomial`, `Finset.IsCapSet.card_le_three_mul_sum_multinomial`:
  multinomial sum characterization for `p = 3`.
* `capSetMonomialCount_pow_three_le_sharp`, `capSetMonomialCount_le_pow_27552`,
  `Finset.IsCapSet.card_le_three_mul_pow_27552`,
  `Finset.card_le_three_mul_pow_27552_of_threeAPFree`,
  `Finset.isCapSet_iff_threeAPFree_set`: sharp `2.7552^n` cap-set and `3`-AP-free bounds.
* `egTensor`, `egTensor_def`, `egTensor_apply`, `hasSliceRankLe_egTensor`,
  `Finset.card_le_three_mul_egMonomialCount_of_threeAPFree`: general odd-prime Ellenberg–Gijswijt
  slice-rank and cardinality bound.
* `egMonomialCount_pow_three_le`, `Finset.exists_delta_card_le_of_threeAPFree_zmod`,
  `Finset.exists_exp_lt_one_card_le_of_threeAPFree_zmod`: uniform Chernoff and exponential-saving
  bounds for prime `p ≥ 3`.
* `Finset.exists_bateman_katz_bound_zmod3`, `Finset.exists_kelley_meka_bound_zmod`: Bateman–Katz
  and Kelley–Meka type finite-field bounds.
* `egMonomialCount_five_one`, `Finset.threeAPFree_finTwo_zmod5_unitSquare`,
  `Finset.not_threeAPFree_finTwo_zmod5_line`: concrete `ZMod 5` witnesses.

## Source correspondence

* J. S. Ellenberg and D. Gijswijt, *On large subsets of $\mathbb{F}_q^n$ with no three-term
  arithmetic progression*, Ann. of Math. **185** (2017), 339–343
  (`Finset.card_le_three_mul_egMonomialCount_of_threeAPFree`,
  `Finset.exists_exp_lt_one_card_le_of_threeAPFree_zmod`, `capSetMonomialCount_le_pow_27552`).
* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound* (2016)
  (`hasSliceRankLe_egTensor`).
* E. Croot, V. F. Lev, and P. P. Pach, *Past and future of the cap set problem*, arXiv:2408.02328
  (`Finset.IsCapSet.card_le_three_mul_sum_multinomial`, `Finset.exists_bateman_katz_bound_zmod3`,
  `Finset.exists_kelley_meka_bound_zmod`).
-/

@[expose] public section

/-! ### 1. Monomial Counts, Multinomial Characterization, and Sharp `p = 3` Bound -/

section MonomialCount

/-- Number of multi-indices `α : Fin n → Fin p` whose coordinate sum is at most
`(p - 1) * n / 3`. -/
def egMonomialCount (p n : ℕ) : ℕ :=
  (Finset.univ.filter fun α : Fin n → Fin p ↦ (∑ i : Fin n, (α i : ℕ)) ≤ (p - 1) * n / 3).card

/-- Definitional unfolding of `egMonomialCount`. -/
theorem egMonomialCount_def (p n : ℕ) :
    egMonomialCount p n =
      (Finset.univ.filter fun α : Fin n → Fin p ↦
        (∑ i : Fin n, (α i : ℕ)) ≤ (p - 1) * n / 3).card :=
  rfl

@[simp]
theorem egMonomialCount_zero_right (p : ℕ) : egMonomialCount p 0 = 1 := by
  rw [egMonomialCount_def]
  have hfilt : (Finset.univ.filter fun α : Fin 0 → Fin p ↦
      (∑ i : Fin 0, (α i : ℕ)) ≤ (p - 1) * 0 / 3) = Finset.univ := by
    ext α
    simp
  rw [hfilt]
  simp

@[simp]
theorem egMonomialCount_three_eq (n : ℕ) : egMonomialCount 3 n = capSetMonomialCount n := by
  rw [egMonomialCount_def, capSetMonomialCount_def]

/-- Concrete evaluation of `egMonomialCount` at `p = 5`, `n = 1`. -/
theorem egMonomialCount_five_one : egMonomialCount 5 1 = 2 := by
  decide

private lemma card_filter_counts_eq_multinomial (n a b c : ℕ) (hsum : a + b + c = n) :
    (Finset.univ.filter fun α : Fin n → Fin 3 ↦
      ((Finset.univ.filter fun i ↦ α i = 0).card,
       (Finset.univ.filter fun i ↦ α i = 1).card,
       (Finset.univ.filter fun i ↦ α i = 2).card) = (a, b, c)).card =
      n.factorial / (a.factorial * b.factorial * c.factorial) := by
  classical
  let S := Finset.univ.filter fun α : Fin n → Fin 3 ↦
    ((Finset.univ.filter fun i ↦ α i = 0).card,
     (Finset.univ.filter fun i ↦ α i = 1).card,
     (Finset.univ.filter fun i ↦ α i = 2).card) = (a, b, c)
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  let Q : Finset (Fin n) → Finset (Finset (Fin n)) :=
    fun A₀ ↦ (Finset.univ \ A₀).powersetCard b
  let SPQ := P.sigma Q
  have hbij : S.card = SPQ.card := by
    refine Finset.card_bij
      (fun α _ ↦ ⟨Finset.univ.filter (fun i ↦ α i = 0), Finset.univ.filter (fun i ↦ α i = 1)⟩)
      ?_ ?_ ?_
    · intro α hα
      have hc := (Finset.mem_filter.mp hα).2
      have h0 : (Finset.univ.filter fun i ↦ α i = 0).card = a := congrArg Prod.fst hc
      have h1 : (Finset.univ.filter fun i ↦ α i = 1).card = b :=
        congrArg (fun t ↦ t.2.1) hc
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h0⟩, ?_⟩
      refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, h1⟩
      rw [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h0i ↦ by
        have h1i := (Finset.mem_filter.mp hi).2
        rw [h0i.2] at h1i
        exact absurd h1i (by decide)⟩
    · intro α _ β _ heq
      have hpair : Finset.univ.filter (fun i ↦ α i = 0) = Finset.univ.filter (fun i ↦ β i = 0) ∧
          Finset.univ.filter (fun i ↦ α i = 1) = Finset.univ.filter (fun i ↦ β i = 1) := by
        simpa using heq
      rcases hpair with ⟨h0, h1⟩
      have h02 : ∀ u : Fin 3, u ≠ 0 → u ≠ 1 → u = 2 := by decide
      funext i
      have hi0 : α i = 0 ↔ β i = 0 := by
        simpa [Finset.mem_filter] using congrArg (fun s : Finset (Fin n) ↦ i ∈ s) h0
      have hi1 : α i = 1 ↔ β i = 1 := by
        simpa [Finset.mem_filter] using congrArg (fun s : Finset (Fin n) ↦ i ∈ s) h1
      by_cases h0i : α i = 0
      · exact h0i.trans (hi0.mp h0i).symm
      · by_cases h1i : α i = 1
        · exact h1i.trans (hi1.mp h1i).symm
        · exact (h02 (α i) h0i h1i).trans
            (h02 (β i) (mt hi0.mpr h0i) (mt hi1.mpr h1i)).symm
    · rintro ⟨A₀, A₁⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨hA₀, hA₁⟩
      rcases Finset.mem_powersetCard.mp hA₀ with ⟨_, hA₀c⟩
      rcases Finset.mem_powersetCard.mp hA₁ with ⟨hA₁sub, hA₁c⟩
      have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
        (Finset.mem_sdiff.mp (hA₁sub hi1)).2 hi0
      let α : Fin n → Fin 3 := fun i ↦ if i ∈ A₀ then 0 else if i ∈ A₁ then 1 else 2
      have hf0 : Finset.univ.filter (fun i ↦ α i = 0) = A₀ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, α]
        split_ifs <;> simp_all
      have hf1 : Finset.univ.filter (fun i ↦ α i = 1) = A₁ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, α]
        split_ifs with hi0 hi1 <;> simp_all [Finset.disjoint_left.mp hdisj]
      have hf2 : Finset.univ.filter (fun i ↦ α i = 2) = Finset.univ \ (A₀ ∪ A₁) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
          true_and, α]
        split_ifs <;> simp_all
      have hA₂c : (Finset.univ \ (A₀ ∪ A₁)).card = c := by
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A₀ ∪ A₁))
        rw [Finset.card_union_of_disjoint hdisj, hA₀c, hA₁c, Finset.card_univ,
          Fintype.card_fin] at hcs
        omega
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf0, hf1, hf2, hA₀c, hA₁c, hA₂c]⟩,
        by simp [hf0, hf1]⟩
  have hSPQ : SPQ.card = n.choose a * (b + c).choose b := by
    rw [Finset.card_sigma]
    have hinner : ∀ A₀ ∈ P, (Q A₀).card = (b + c).choose b := fun A₀ hA₀ ↦ by
      have hsdiff : (Finset.univ \ A₀).card = b + c := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₀)
        rw [(Finset.mem_powersetCard.mp hA₀).2, Finset.card_univ, Fintype.card_fin] at h
        omega
      rw [Finset.card_powersetCard, hsdiff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul : (a.factorial * b.factorial * c.factorial) * (n.choose a * (b + c).choose b) =
      n.factorial := by
    have hbc : (b + c).choose b * b.factorial * c.factorial = (b + c).factorial := by
      rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial b c
    have habc : n.choose a * a.factorial * (b + c).factorial = n.factorial := by
      rw [← hsum, add_assoc, Nat.choose_symm_add]
      exact Nat.add_choose_mul_factorial_mul_factorial a (b + c)
    calc (a.factorial * b.factorial * c.factorial) * (n.choose a * (b + c).choose b)
        = n.choose a * a.factorial * ((b + c).choose b * b.factorial * c.factorial) := by ring
      _ = n.choose a * a.factorial * (b + c).factorial := by rw [hbc]
      _ = n.factorial := habc
  have hpos : 0 < a.factorial * b.factorial * c.factorial := by positivity
  rw [hbij, hSPQ]
  have hmult : Nat.multinomial Finset.univ ![a, b, c] =
      n.factorial / (a.factorial * b.factorial * c.factorial) := by
    rw [Nat.multinomial_univ_three, hsum]
  exact (Nat.eq_div_of_mul_eq_right hpos.ne' hmul).trans (hmult ▸ rfl)

/-- Multinomial characterization of `capSetMonomialCount n`: `capSetMonomialCount n` equals the
sum of `n! / (a! * b! * c!)` over `a, b, c ∈ Finset.range (n + 1)` with `a + b + c = n` and
`b + 2 * c ≤ 2 * n / 3`. -/
theorem capSetMonomialCount_eq_sum_multinomial (n : ℕ) :
    capSetMonomialCount n =
      ∑ t ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 + 2 * t.2.2 ≤ 2 * n / 3),
        n.factorial / (t.1.factorial * t.2.1.factorial * t.2.2.factorial) := by
  classical
  rw [capSetMonomialCount_def]
  let Mlow : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun α : Fin n → Fin 3 ↦ (∑ i : Fin n, (α i : ℕ)) ≤ 2 * n / 3
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun t ↦ t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 + 2 * t.2.2 ≤ 2 * n / 3
  let counts : (Fin n → Fin 3) → ℕ × ℕ × ℕ := fun α ↦
    ((Finset.univ.filter fun i ↦ α i = 0).card,
     (Finset.univ.filter fun i ↦ α i = 1).card,
     (Finset.univ.filter fun i ↦ α i = 2).card)
  have hsum_deg : ∀ α : Fin n → Fin 3,
      (counts α).1 + (counts α).2.1 + (counts α).2.2 = n ∧
        ∑ i : Fin n, (α i : ℕ) = (counts α).2.1 + 2 * (counts α).2.2 := by
    intro α
    have hsplit : (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun i ↦ α i = 0) ∪
          (Finset.univ.filter (fun i ↦ α i = 1) ∪ Finset.univ.filter (fun i ↦ α i = 2)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have htri : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
      exact htri (α i)
    have hd1 : Disjoint (Finset.univ.filter fun i ↦ α i = 0)
        (Finset.univ.filter (fun i ↦ α i = 1) ∪ Finset.univ.filter (fun i ↦ α i = 2)) :=
      Finset.disjoint_left.mpr fun i hi0 hi12 ↦ by
        have h0 := (Finset.mem_filter.mp hi0).2
        rcases Finset.mem_union.mp hi12 with hi1 | hi2
        · exact absurd (h0.symm.trans (Finset.mem_filter.mp hi1).2) (by decide)
        · exact absurd (h0.symm.trans (Finset.mem_filter.mp hi2).2) (by decide)
    have hd2 : Disjoint (Finset.univ.filter fun i ↦ α i = 1)
        (Finset.univ.filter fun i ↦ α i = 2) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        absurd ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2) (by decide)
    refine ⟨?_, ?_⟩
    · have hcard := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_univ, Fintype.card_fin] at hcard
      linarith
    · conv_lhs => rw [hsplit]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have s0 : ∑ i ∈ Finset.univ.filter (fun i ↦ α i = 0), (α i : ℕ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp only [(Finset.mem_filter.mp hi).2, Fin.val_zero]
      have s1 : ∑ i ∈ Finset.univ.filter (fun i ↦ α i = 1), (α i : ℕ) = (counts α).2.1 := by
        have h : ∀ i ∈ Finset.univ.filter (fun i ↦ α i = 1), (α i : ℕ) = 1 :=
          fun i hi ↦ by simp only [(Finset.mem_filter.mp hi).2, Fin.val_one]
        rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]
      have s2 : ∑ i ∈ Finset.univ.filter (fun i ↦ α i = 2), (α i : ℕ) = 2 * (counts α).2.2 := by
        have h : ∀ i ∈ Finset.univ.filter (fun i ↦ α i = 2), (α i : ℕ) = 2 :=
          fun i hi ↦ by simp only [(Finset.mem_filter.mp hi).2, Fin.val_two]
        rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [s0, s1, s2, zero_add]
  have hmaps : ∀ α ∈ Mlow, counts α ∈ T := fun α hα ↦ by
    rcases hsum_deg α with ⟨hsum, hdeg⟩
    have hle : ∑ i : Fin n, (α i : ℕ) ≤ 2 * n / 3 := (Finset.mem_filter.mp hα).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩⟩, hsum, ?_⟩
    omega
  change Mlow.card = ∑ t ∈ T, n.factorial / (t.1.factorial * t.2.1.factorial * t.2.2.factorial)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases (Finset.mem_filter.mp ht).2 with ⟨ht_sum, ht_deg⟩
  have hfilt : Mlow.filter (fun α ↦ counts α = t) =
      Finset.univ.filter (fun α : Fin n → Fin 3 ↦ counts α = t) := by
    ext α
    simp only [Mlow, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      rw [(hsum_deg α).2, h]
      exact ht_deg
  rw [hfilt]
  exact card_filter_counts_eq_multinomial n t.1 t.2.1 t.2.2 ht_sum

/-- Multinomial upper bound on any cap set `A ⊆ Fin n → ZMod 3`. -/
theorem Finset.IsCapSet.card_le_three_mul_sum_multinomial {n : ℕ}
    {A : Finset (Fin n → ZMod 3)} (hA : A.IsCapSet) :
    A.card ≤
      3 * ∑ t ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 + 2 * t.2.2 ≤ 2 * n / 3),
        n.factorial / (t.1.factorial * t.2.1.factorial * t.2.2.factorial) :=
  hA.card_le_three_mul_capSetMonomialCount.trans_eq
    (congrArg (3 * ·) (capSetMonomialCount_eq_sum_multinomial n))

/-- A finite subset `A ⊆ Fin n → ZMod 3` is a cap set if and only if `ThreeAPFree (A : Set _)`. -/
theorem Finset.isCapSet_iff_threeAPFree_set {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    A.IsCapSet ↔ ThreeAPFree (A : Set (Fin n → ZMod 3)) := by
  rw [Finset.isCapSet_iff_threeAPFree]
  simp only [ThreeAPFree, Finset.mem_coe, two_nsmul]
  constructor
  · intro h a ha b hb c hc habc
    exact (h a ha b hb c hc habc).1
  · intro h a ha b hb c hc habc
    have hab : a = b := h ha hb hc habc
    refine ⟨hab, ?_⟩
    rw [hab] at habc
    exact (add_left_cancel habc).symm

/-- General rational Chernoff upper bound for `egMonomialCount p n` at any parameter `q ∈ (0, 1]`:
`(egMonomialCount p n : ℚ) ^ 3 ≤ ((∑ a : Fin p, q ^ (a : ℕ)) ^ 3 / q ^ (p - 1)) ^ n`. -/
theorem egMonomialCount_pow_three_le_of_rat (p n : ℕ) {q : ℚ} (hq_pos : 0 < q) (hq_le : q ≤ 1) :
    (egMonomialCount p n : ℚ) ^ 3 ≤
      ((∑ a : Fin p, q ^ (a : ℕ)) ^ 3 / q ^ (p - 1)) ^ n := by
  let Mlow : Finset (Fin n → Fin p) :=
    Finset.univ.filter fun α : Fin n → Fin p ↦ (∑ i : Fin n, (α i : ℕ)) ≤ (p - 1) * n / 3
  have hsum_all : ∑ α : Fin n → Fin p, q ^ (∑ i : Fin n, (α i : ℕ)) =
      (∑ a : Fin p, q ^ (a : ℕ)) ^ n := by
    have h1 : ∀ α : Fin n → Fin p,
        q ^ (∑ i : Fin n, (α i : ℕ)) = ∏ i : Fin n, q ^ (α i : ℕ) :=
      fun α ↦ (Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (α i : ℕ)) q).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin p) ↦ q ^ (a : ℕ))]
    simp [Finset.prod_const]
  have hsum_low : (egMonomialCount p n : ℚ) ^ 3 * q ^ ((p - 1) * n) ≤
      ((∑ a : Fin p, q ^ (a : ℕ)) ^ n) ^ 3 := by
    have hmul : (egMonomialCount p n : ℚ) ^ 3 * q ^ ((p - 1) * n) =
        ∑ _α ∈ Mlow, ∑ _β ∈ Mlow, ∑ _γ ∈ Mlow, q ^ ((p - 1) * n) := by
      simp [Mlow, egMonomialCount_def, pow_three, mul_assoc]
    rw [hmul, ← hsum_all]
    have hrhs : (∑ α : Fin n → Fin p, q ^ (∑ i : Fin n, (α i : ℕ))) ^ 3 =
        ∑ α : Fin n → Fin p, ∑ β : Fin n → Fin p, ∑ γ : Fin n → Fin p,
          q ^ (∑ i : Fin n, (α i : ℕ)) * q ^ (∑ i : Fin n, (β i : ℕ)) *
            q ^ (∑ i : Fin n, (γ i : ℕ)) := by
      simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hrhs]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun α hα ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun β hβ ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
        (fun _ _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hα_le := (Finset.mem_filter.mp hα).2
    have hβ_le := (Finset.mem_filter.mp hβ).2
    have hγ_le := (Finset.mem_filter.mp hγ).2
    have htot : (∑ i : Fin n, (α i : ℕ)) + (∑ i : Fin n, (β i : ℕ)) +
        (∑ i : Fin n, (γ i : ℕ)) ≤ (p - 1) * n := by omega
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hq_pos.le hq_le htot
  have hden_pos : (0 : ℚ) < (q ^ (p - 1)) ^ n := by positivity
  rw [div_pow, le_div_iff₀ hden_pos]
  have hden_eq : (q ^ (p - 1)) ^ n = q ^ ((p - 1) * n) := (pow_mul q (p - 1) n).symm
  have hnum_eq : ((∑ a : Fin p, q ^ (a : ℕ)) ^ 3) ^ n = ((∑ a : Fin p, q ^ (a : ℕ)) ^ n) ^ 3 := by
    rw [← pow_mul, mul_comm 3 n, pow_mul]
  rw [hden_eq, hnum_eq]
  exact hsum_low

/-- Sharp rational exponential bound for `p = 3` at Chernoff parameter `q = 16 / 27 : ℚ`. -/
theorem capSetMonomialCount_pow_three_le_sharp (n : ℕ) :
    (capSetMonomialCount n : ℚ) ^ 3 ≤ (2845178713 / 136048896 : ℚ) ^ n := by
  have h := egMonomialCount_pow_three_le_of_rat 3 n (q := 16 / 27) (by norm_num) (by norm_num)
  rw [egMonomialCount_three_eq] at h
  have hbase : (∑ a : Fin 3, (16 / 27 : ℚ) ^ (a : ℕ)) ^ 3 / (16 / 27 : ℚ) ^ (3 - 1) =
      2845178713 / 136048896 := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  rwa [hbase] at h

/-- Sharp real cap-set monomial count bound `(capSetMonomialCount n : ℝ) ≤ (2.7552 : ℝ) ^ n`. -/
theorem capSetMonomialCount_le_pow_27552 (n : ℕ) :
    (capSetMonomialCount n : ℝ) ≤ (2.7552 : ℝ) ^ n := by
  have hrat : (capSetMonomialCount n : ℝ) ^ 3 ≤ (2845178713 / 136048896 : ℝ) ^ n := by
    have h : (((capSetMonomialCount n : ℚ) ^ 3 : ℚ) : ℝ) ≤
        (((2845178713 / 136048896 : ℚ) ^ n : ℚ) : ℝ) :=
      Rat.cast_le.mpr (capSetMonomialCount_pow_three_le_sharp n)
    simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using h
  have hcmp : (2845178713 / 136048896 : ℝ) < (2.7552 : ℝ) ^ 3 := by norm_num
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
  calc (capSetMonomialCount n : ℝ) ^ 3
      ≤ (2845178713 / 136048896 : ℝ) ^ n := hrat
    _ ≤ ((2.7552 : ℝ) ^ 3) ^ n := pow_le_pow_left₀ (by positivity) hcmp.le n
    _ = ((2.7552 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm 3 n, pow_mul]

/-- Sharp `2.7552^n` cap-set bound: every cap set `A ⊆ Fin n → ZMod 3` satisfies
`(A.card : ℝ) ≤ 3 * (2.7552 : ℝ) ^ n`. -/
theorem Finset.IsCapSet.card_le_three_mul_pow_27552 {n : ℕ}
    {A : Finset (Fin n → ZMod 3)} (hA : A.IsCapSet) :
    (A.card : ℝ) ≤ 3 * (2.7552 : ℝ) ^ n := by
  have h1 : (A.card : ℝ) ≤ 3 * (capSetMonomialCount n : ℝ) := by
    exact_mod_cast hA.card_le_three_mul_capSetMonomialCount
  exact h1.trans (mul_le_mul_of_nonneg_left (capSetMonomialCount_le_pow_27552 n) (by norm_num))

/-- Sharp `2.7552^n` bound for `ThreeAPFree` subsets `A ⊆ Fin n → ZMod 3`. -/
theorem Finset.card_le_three_mul_pow_27552_of_threeAPFree {n : ℕ}
    {A : Finset (Fin n → ZMod 3)} (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * (2.7552 : ℝ) ^ n :=
  ((Finset.isCapSet_iff_threeAPFree_set A).mpr hA).card_le_three_mul_pow_27552

end MonomialCount

/-! ### 2. General Odd-Prime Ellenberg–Gijswijt Theorem and Uniform Chernoff Bound -/

section EllenbergGijswijtGeneral

/-- The Ellenberg–Gijswijt three-tensor `∏ i, (1 - (x i + y i - 2 * z i) ^ (p - 1))` on
`S ⊆ Fin n → ZMod p`. -/
def egTensor {p n : ℕ} (S : Finset (Fin n → ZMod p))
    (x y z : {v : Fin n → ZMod p // v ∈ S}) : ZMod p :=
  ∏ i : Fin n, ((1 : ZMod p) - (x.1 i + y.1 i - 2 * z.1 i) ^ (p - 1))

/-- Definitional unfolding of `egTensor`. -/
theorem egTensor_def {p n : ℕ} (S : Finset (Fin n → ZMod p))
    (x y z : {v : Fin n → ZMod p // v ∈ S}) :
    egTensor S x y z = ∏ i : Fin n, ((1 : ZMod p) - (x.1 i + y.1 i - 2 * z.1 i) ^ (p - 1)) :=
  rfl

@[simp, grind =]
theorem egTensor_apply {p n : ℕ} (S : Finset (Fin n → ZMod p))
    (x y z : {v : Fin n → ZMod p // v ∈ S}) :
    egTensor S x y z = ∏ i : Fin n, ((1 : ZMod p) - (x.1 i + y.1 i - 2 * z.1 i) ^ (p - 1)) :=
  rfl

/-- Slice-rank upper bound for `egTensor S` over `ZMod p` (`p ≥ 3` prime):
`HasSliceRankLe (egTensor S) (3 * egMonomialCount p n)`. -/
theorem hasSliceRankLe_egTensor {p n : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (S : Finset (Fin n → ZMod p)) :
    HasSliceRankLe (egTensor S) (3 * egMonomialCount p n) := by
  classical
  let P : MvPolynomial (Fin 3) (ZMod p) :=
    1 - (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C 2 * MvPolynomial.X 2) ^ (p - 1)
  have hP_deg : P.totalDegree ≤ p - 1 := by
    have h1 : (1 : MvPolynomial (Fin 3) (ZMod p)).totalDegree ≤ p - 1 := by simp
    have hlin : (MvPolynomial.X 0 + MvPolynomial.X 1 -
        MvPolynomial.C 2 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (ZMod p)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (MvPolynomial.totalDegree_X (0 : Fin 3)).le
            (MvPolynomial.totalDegree_X (1 : Fin 3)).le)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_X (2 : Fin 3)).le
    have hpow : ((MvPolynomial.X 0 + MvPolynomial.X 1 -
        MvPolynomial.C 2 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) (ZMod p)) ^ (p - 1)).totalDegree ≤ p - 1 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (p - 1) hlin)
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 hpow)
  have hd_sum : ∀ d ∈ P.support, d 0 + d 1 + d 2 ≤ p - 1 := fun d hd ↦ by
    have htd := (MvPolynomial.le_totalDegree hd).trans hP_deg
    have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    rwa [← hsum]
  have heval : ∀ a b c : ZMod p,
      (1 : ZMod p) - (a + b - 2 * c) ^ (p - 1) =
        ∑ d ∈ P.support, P.coeff d * (a ^ d 0 * b ^ d 1 * c ^ d 2) := fun a b c ↦ by
    have hev : MvPolynomial.eval ![a, b, c] P = (1 : ZMod p) - (a + b - 2 * c) ^ (p - 1) := by
      simp [P]
    rw [← hev, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fin.prod_univ_three]
    simp [mul_assoc]
  let I := {v : Fin n → ZMod p // v ∈ S}
  let D := {d : Fin 3 →₀ ℕ // d ∈ P.support}
  let proj₁ : (Fin n → D) → Fin n → Fin p :=
    fun φ i ↦ ⟨(φ i).1 0, by have := hd_sum (φ i).1 (φ i).2; omega⟩
  let proj₂ : (Fin n → D) → Fin n → Fin p :=
    fun φ i ↦ ⟨(φ i).1 1, by have := hd_sum (φ i).1 (φ i).2; omega⟩
  let proj₃ : (Fin n → D) → Fin n → Fin p :=
    fun φ i ↦ ⟨(φ i).1 2, by have := hd_sum (φ i).1 (φ i).2; omega⟩
  let degSum : (Fin n → Fin p) → ℕ := fun α ↦ ∑ i : Fin n, (α i : ℕ)
  let Ω : Finset (Fin n → D) := Finset.univ
  let Ω₁ := Ω.filter fun φ ↦ degSum (proj₁ φ) ≤ (p - 1) * n / 3
  let Ω₂ := Ω.filter fun φ ↦
    ¬ (degSum (proj₁ φ) ≤ (p - 1) * n / 3) ∧ degSum (proj₂ φ) ≤ (p - 1) * n / 3
  let Ω₃ := Ω.filter fun φ ↦
    ¬ (degSum (proj₁ φ) ≤ (p - 1) * n / 3) ∧ ¬ (degSum (proj₂ φ) ≤ (p - 1) * n / 3)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, degSum (proj₃ φ) ≤ (p - 1) * n / 3 := fun φ hφ ↦ by
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot : degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ) ≤ (p - 1) * n := by
      simp only [degSum, proj₁, proj₂, proj₃, ← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun i _ ↦ hd_sum (φ i).1 (φ i).2).trans_eq (by simp [mul_comm])
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ; simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : degSum (proj₁ φ) ≤ (p - 1) * n / 3 <;>
      by_cases h2 : degSum (proj₂ φ) ≤ (p - 1) * n / 3 <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let Mlow : Finset (Fin n → Fin p) := Finset.univ.filter fun α ↦ degSum α ≤ (p - 1) * n / 3
  let eM : Fin (egMonomialCount p n) ≃ {α // α ∈ Mlow} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let mon : (Fin n → Fin p) → I → ZMod p := fun α u ↦ ∏ i : Fin n, (u.1 i) ^ (α i : ℕ)
  let cProd : (Fin n → D) → ZMod p := fun φ ↦ ∏ i : Fin n, P.coeff (φ i).1
  have hfiber : ∀ (Tset : Finset (Fin n → D)) (q : (Fin n → D) → Fin n → Fin p)
      (hq : ∀ φ ∈ Tset, q φ ∈ Mlow) (u : I) (r : (Fin n → D) → ZMod p),
      ∑ φ ∈ Tset, mon (q φ) u * r φ =
        ∑ a : Fin (egMonomialCount p n),
          mon (eM a).1 u * ∑ φ ∈ Tset.filter (fun φ ↦ q φ = (eM a).1), r φ := by
    intro Tset q hq u r
    rw [← Finset.sum_fiberwise_of_maps_to hq, ← Finset.sum_coe_sort Mlow, ← Equiv.sum_comp eM]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  rw [hasSliceRankLe_def]
  refine ⟨egMonomialCount p n, egMonomialCount p n, egMonomialCount p n, by omega,
    (fun a x ↦ mon (eM a).1 x),
    (fun a y z ↦ ∑ φ ∈ Ω₁.filter (fun φ ↦ proj₁ φ = (eM a).1),
      cProd φ * mon (proj₂ φ) y * mon (proj₃ φ) z),
    (fun b y ↦ mon (eM b).1 y),
    (fun b x z ↦ ∑ φ ∈ Ω₂.filter (fun φ ↦ proj₂ φ = (eM b).1),
      cProd φ * mon (proj₁ φ) x * mon (proj₃ φ) z),
    (fun c z ↦ mon (eM c).1 z),
    (fun c x y ↦ ∑ φ ∈ Ω₃.filter (fun φ ↦ proj₃ φ = (eM c).1),
      cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y), ?_⟩
  intro x y z
  dsimp only
  have hT_expand : egTensor S x y z =
      ∑ φ ∈ Ω, cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y * mon (proj₃ φ) z := by
    rw [egTensor_def]
    simp_rw [heval, ← Finset.sum_coe_sort P.support]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp only [cProd, mon, proj₁, proj₂, proj₃, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hT_expand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
  congr 1
  · congr 1
    · rw [Finset.sum_congr rfl (g := fun φ ↦
          mon (proj₁ φ) x * (cProd φ * mon (proj₂ φ) y * mon (proj₃ φ) z)) fun _ _ ↦ by ring]
      exact hfiber Ω₁ proj₁
        (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩) x _
    · rw [Finset.sum_congr rfl (g := fun φ ↦
          mon (proj₂ φ) y * (cProd φ * mon (proj₁ φ) x * mon (proj₃ φ) z)) fun _ _ ↦ by ring]
      exact hfiber Ω₂ proj₂
        (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.2⟩) y _
  · rw [Finset.sum_congr rfl (g := fun φ ↦
        mon (proj₃ φ) z * (cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y)) fun _ _ ↦ by ring]
    exact hfiber Ω₃ proj₃
      (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ₃_deg φ hφ⟩) z _

/-- **General Odd-Prime Ellenberg–Gijswijt Theorem**: for every prime `p ≥ 3`, every `ThreeAPFree`
subset `S ⊆ Fin n → ZMod p` satisfies `S.card ≤ 3 * egMonomialCount p n`. -/
theorem Finset.card_le_three_mul_egMonomialCount_of_threeAPFree {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) {S : Finset (Fin n → ZMod p)} (hS : ThreeAPFree (S : Set (Fin n → ZMod p))) :
    S.card ≤ 3 * egMonomialCount p n := by
  let I := {v : Fin n → ZMod p // v ∈ S}
  have hdiag : ∀ x : I, egTensor S x x x ≠ 0 := fun x ↦ by
    have hprod : egTensor S x x x = 1 := by
      rw [egTensor_apply]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have h0 : x.1 i + x.1 i - 2 * x.1 i = 0 := by ring
      rw [h0, zero_pow (by omega : p - 1 ≠ 0), sub_zero]
    rw [hprod]
    exact one_ne_zero
  have hoff : ∀ x y z : I, egTensor S x y z ≠ 0 → x = y ∧ y = z := fun x y z hne ↦ by
    have hlin : x.1 + y.1 = z.1 + z.1 := by
      ext i
      simp only [Pi.add_apply]
      have hi : (1 : ZMod p) - (x.1 i + y.1 i - 2 * z.1 i) ^ (p - 1) ≠ 0 := fun hzero ↦
        hne (by rw [egTensor_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hzero)
      have h0 : x.1 i + y.1 i - 2 * z.1 i = 0 := by
        by_contra hnz
        rw [ZMod.pow_card_sub_one_eq_one hnz, sub_self] at hi
        exact hi rfl
      calc x.1 i + y.1 i = (x.1 i + y.1 i - 2 * z.1 i) + 2 * z.1 i := by ring
        _ = 0 + 2 * z.1 i := by rw [h0]
        _ = z.1 i + z.1 i := by ring
    have hxz : x.1 = z.1 := hS x.2 z.2 y.2 hlin
    have hzy : z.1 = y.1 := hS.eq_right x.2 z.2 y.2 hlin
    exact ⟨Subtype.ext (hxz.trans hzy), Subtype.ext hzy.symm⟩
  simpa only [I, Fintype.card_coe] using
    (hasSliceRankLe_egTensor hp3 S).diag_card_le hdiag hoff

private lemma alternating_sum_nonneg (t : ℕ → ℚ) (ht_nonneg : ∀ k, 0 ≤ t k)
    (ht_anti : ∀ k, t (k + 1) ≤ t k) :
    ∀ m a : ℕ, 0 ≤ ∑ j ∈ Finset.range m, (-1 : ℚ) ^ j * t (a + j)
  | 0, _ => by simp
  | 1, a => by simpa using ht_nonneg a
  | m + 2, a => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have ih := alternating_sum_nonneg t ht_nonneg ht_anti m (a + 2)
    have hpair : 0 ≤ t a - t (a + 1) := sub_nonneg.mpr (ht_anti a)
    have hs : ∑ j ∈ Finset.range m, (-1 : ℚ) ^ (j + 1 + 1) * t (a + (j + 1 + 1)) =
        ∑ j ∈ Finset.range m, (-1 : ℚ) ^ j * t (a + 2 + j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : ℚ) ^ (j + 1 + 1) = (-1 : ℚ) ^ j := by
        rw [pow_add, pow_add]; norm_num
      rw [hpow, show a + (j + 1 + 1) = a + 2 + j by omega]
    rw [hs]
    simp only [zero_add, add_zero, pow_zero, one_mul, pow_one, neg_one_mul]
    linarith

private lemma one_sub_pow_ge_trunc {p : ℕ} (hp3 : 3 ≤ p) :
    (1 - 1 / (2 * (p : ℚ))) ^ p ≥
      1 - (p : ℚ) * (1 / (2 * (p : ℚ))) +
        (p.choose 2 : ℚ) * (1 / (2 * (p : ℚ))) ^ 2 -
        (p.choose 3 : ℚ) * (1 / (2 * (p : ℚ))) ^ 3 := by
  let h : ℚ := 1 / (2 * (p : ℚ))
  let t : ℕ → ℚ := fun k ↦ (p.choose k : ℚ) * h ^ k
  have hp_pos : (0 : ℚ) < p := by positivity
  have hh_pos : 0 < h := by positivity
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦ by positivity
  have ht_anti : ∀ k, t (k + 1) ≤ t k := fun k ↦ by
    have hk1_pos : (0 : ℚ) < (k + 1 : ℕ) := by positivity
    have hmul : ((k + 1 : ℕ) : ℚ) * t (k + 1) ≤ ((k + 1 : ℕ) : ℚ) * t k := by
      have hch : (p.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (p.choose k : ℚ) * ((p - k : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_succ_right_eq p k
      have hpk : ((p - k : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast Nat.sub_le p k
      calc ((k + 1 : ℕ) : ℚ) * t (k + 1)
          = (p.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) * h ^ (k + 1) := by
            simp only [t]; ring
        _ = (p.choose k : ℚ) * ((p - k : ℕ) : ℚ) * (h ^ k * h) := by
            rw [hch, pow_succ]
        _ ≤ (p.choose k : ℚ) * (p : ℚ) * (h ^ k * h) := by gcongr
        _ = ((p : ℚ) * h) * t k := by simp only [t]; ring
        _ = (1 / 2 : ℚ) * t k := by
            have hph : (p : ℚ) * h = 1 / 2 := by simp only [h]; field_simp
            rw [hph]
        _ ≤ ((k + 1 : ℕ) : ℚ) * t k := by
            have hk1 : (1 / 2 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
              have : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
              linarith
            exact mul_le_mul_of_nonneg_right hk1 (ht_nonneg k)
    exact le_of_mul_le_mul_left hmul hk1_pos
  have hbin : (1 - h) ^ p = ∑ k ∈ Finset.range (p + 1), (-1 : ℚ) ^ k * t k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow_neg : (-h) ^ k = (-1 : ℚ) ^ k * h ^ k := by rw [← mul_pow]; norm_num
    rw [hpow_neg, one_pow, mul_one]
    simp only [t]
    ring
  have hsplit : ∑ k ∈ Finset.range (p + 1), (-1 : ℚ) ^ k * t k =
      (1 - (p : ℚ) * h + (p.choose 2 : ℚ) * h ^ 2 - (p.choose 3 : ℚ) * h ^ 3) +
        ∑ j ∈ Finset.range (p - 3), (-1 : ℚ) ^ j * t (4 + j) := by
    have h4 : 4 ≤ p + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ h4]
    have hhead : ∑ k ∈ Finset.range 4, (-1 : ℚ) ^ k * t k =
        1 - (p : ℚ) * h + (p.choose 2 : ℚ) * h ^ 2 - (p.choose 3 : ℚ) * h ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t,
        Nat.choose_zero_right, Nat.choose_one_right]
      ring
    have htail : ∑ k ∈ Finset.Ico 4 (p + 1), (-1 : ℚ) ^ k * t k =
        ∑ j ∈ Finset.range (p - 3), (-1 : ℚ) ^ j * t (4 + j) := by
      have hsub : p + 1 - 4 = p - 3 := by omega
      rw [Finset.sum_Ico_eq_sum_range, hsub]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : ℚ) ^ (4 + j) = (-1 : ℚ) ^ j := by
        rw [pow_add]; norm_num
      rw [hpow]
    rw [hhead, htail]
  have htail_nonneg := alternating_sum_nonneg t ht_nonneg ht_anti (p - 3) 4
  change _ ≤ (1 - h) ^ p
  rw [hbin, hsplit]
  linarith

private lemma eg_chernoff_ratio_lt {p : ℕ} (hp3 : 3 ≤ p) :
    let x : ℚ := (2 * (p : ℚ) - 1) / (2 * (p : ℚ))
    ((∑ j ∈ Finset.range p, x ^ j) / (p : ℚ)) ^ 3 ≤
        (1 - 5 * ((p : ℚ) - 1) / (24 * (p : ℚ))) ^ 3 ∧
      (1 - 5 * ((p : ℚ) - 1) / (24 * (p : ℚ))) ^ 3 < 1 - ((p : ℚ) - 1) / (2 * (p : ℚ)) ∧
      1 - ((p : ℚ) - 1) / (2 * (p : ℚ)) ≤ x ^ (p - 1) := by
  intro x
  let h : ℚ := 1 / (2 * (p : ℚ))
  have hp_pos : (0 : ℚ) < p := by positivity
  have hx_eq : x = 1 - h := by simp only [x, h]; field_simp
  have htrunc := one_sub_pow_ge_trunc hp3
  have hc2 : (p.choose 2 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
    have hnat : 2 * p.choose 2 = p * (p - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
    have hq : (2 : ℚ) * (p.choose 2 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) := by
      have hp1 : 1 ≤ p := by omega
      have hcast : ((2 * p.choose 2 : ℕ) : ℚ) = ((p * (p - 1) : ℕ) : ℚ) := by rw [hnat]
      simpa [Nat.cast_sub hp1] using hcast
    linarith
  have hc3 : (p.choose 3 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) - 2) / 6 := by
    have h1 : (p.choose 3 : ℚ) * 3 = (p.choose 2 : ℚ) * ((p - 2 : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq p 2
    have hp2 : 2 ≤ p := by omega
    rw [Nat.cast_sub hp2, hc2] at h1
    linarith
  have hpoly_ge : 1 - (p : ℚ) * h + (p.choose 2 : ℚ) * h ^ 2 - (p.choose 3 : ℚ) * h ^ 3 ≥
      1 / 2 + 5 * ((p : ℚ) - 1) / (48 * (p : ℚ)) := by
    rw [hc2, hc3]
    have hdiff : (1 - (p : ℚ) * h + (p : ℚ) * ((p : ℚ) - 1) / 2 * h ^ 2 -
        (p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) - 2) / 6 * h ^ 3) -
        (1 / 2 + 5 * ((p : ℚ) - 1) / (48 * (p : ℚ))) =
        ((p : ℚ) - 1) / (24 * (p : ℚ) ^ 2) := by
      simp only [h]
      field_simp
      ring
    have hp1_nonneg : (0 : ℚ) ≤ (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      linarith
    have hdiff_nonneg : 0 ≤ ((p : ℚ) - 1) / (24 * (p : ℚ) ^ 2) := by positivity
    linarith
  have hxp : 1 / 2 + 5 * ((p : ℚ) - 1) / (48 * (p : ℚ)) ≤ x ^ p := by
    rw [hx_eq]
    exact hpoly_ge.trans htrunc
  have hgeom : (∑ j ∈ Finset.range p, x ^ j) / (p : ℚ) = 2 * (1 - x ^ p) := by
    have h1x : 1 - x = h := by rw [hx_eq]; ring
    have hgs := geom_sum_mul_neg x p
    rw [h1x] at hgs
    have hmul : (∑ j ∈ Finset.range p, x ^ j) = 2 * (p : ℚ) * (1 - x ^ p) := by
      have hh_ne : h ≠ 0 := by positivity
      calc ∑ j ∈ Finset.range p, x ^ j
          = ((∑ j ∈ Finset.range p, x ^ j) * h) / h := (mul_div_cancel_right₀ _ hh_ne).symm
        _ = (1 - x ^ p) / h := by rw [hgs]
        _ = 2 * (p : ℚ) * (1 - x ^ p) := by simp only [h]; field_simp
    rw [hmul]
    field_simp
  have hbase_le : (∑ j ∈ Finset.range p, x ^ j) / (p : ℚ) ≤
      1 - 5 * ((p : ℚ) - 1) / (24 * (p : ℚ)) := by
    rw [hgeom]
    have h2 : 2 * (5 * ((p : ℚ) - 1) / (48 * (p : ℚ))) =
        5 * ((p : ℚ) - 1) / (24 * (p : ℚ)) := by ring
    linarith
  have hp_ge3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h2p1_pos : (0 : ℚ) < 2 * (p : ℚ) - 1 := by linarith
  have hbase_nonneg : 0 ≤ (∑ j ∈ Finset.range p, x ^ j) / (p : ℚ) := by
    have hx_nonneg : 0 ≤ x := by simp only [x]; positivity
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx_nonneg _) hp_pos.le
  refine ⟨pow_le_pow_left₀ hbase_nonneg hbase_le 3, ?_, ?_⟩
  · have hnum_pos : 0 < ((p : ℚ) - 1) / (p : ℚ) := by positivity
    have hquad_pos : 0 < (53 : ℚ) + 1550 / (p : ℚ) + 125 / (p : ℚ) ^ 2 := by positivity
    have hgap : (1 - ((p : ℚ) - 1) / (2 * (p : ℚ))) -
        (1 - 5 * ((p : ℚ) - 1) / (24 * (p : ℚ))) ^ 3 =
        (((p : ℚ) - 1) / (p : ℚ)) * ((53 : ℚ) + 1550 / (p : ℚ) + 125 / (p : ℚ) ^ 2) / 13824 := by
      field_simp
      ring
    linarith [div_pos (mul_pos hnum_pos hquad_pos) (by norm_num : (0 : ℚ) < 13824)]
  · have hbern : 1 + ((p - 1 : ℕ) : ℚ) * (-h) ≤ (1 + (-h)) ^ (p - 1) := by
      have hh_le : (-2 : ℚ) ≤ -h := by
        have hpos : h ≤ 1 := by
          simp only [h]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      exact one_add_mul_le_pow hh_le (p - 1)
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1, Nat.cast_one] at hbern
    have hsub : 1 + ((p : ℚ) - 1) * (-h) = 1 - ((p : ℚ) - 1) / (2 * (p : ℚ)) := by
      simp only [h]; ring
    rw [hx_eq, sub_eq_add_neg (1 : ℚ) h]
    linarith

/-- Uniform rational Chernoff bound for `egMonomialCount p n` at `x = (2 * p - 1) / (2 * p) : ℚ`. -/
theorem egMonomialCount_pow_three_le (p n : ℕ) (hp3 : 3 ≤ p) :
    let x : ℚ := (2 * (p : ℚ) - 1) / (2 * (p : ℚ))
    (egMonomialCount p n : ℚ) ^ 3 ≤ ((∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1)) ^ n := by
  intro x
  have hp_pos : (0 : ℚ) < p := by positivity
  have hp_ge3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have h2p1_pos : (0 : ℚ) < 2 * (p : ℚ) - 1 := by linarith
  have hx_pos : 0 < x := by simp only [x]; positivity
  have hx_le : x ≤ 1 := by
    simp only [x]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have h := egMonomialCount_pow_three_le_of_rat p n hx_pos hx_le
  rwa [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j) p] at h

private lemma exists_eg_growth_base_lt_p {p : ℕ} (hp3 : 3 ≤ p) :
    ∃ γ : ℝ, 1 < γ ∧ γ < (p : ℝ) ∧ ∀ n : ℕ, (egMonomialCount p n : ℝ) ≤ γ ^ n := by
  let x : ℚ := (2 * (p : ℚ) - 1) / (2 * (p : ℚ))
  let Bq : ℚ := (∑ j ∈ Finset.range p, x ^ j) ^ 3 / x ^ (p - 1)
  have hp_ge3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have h2p1_pos : (0 : ℚ) < 2 * (p : ℚ) - 1 := by linarith
  have hx_pos : 0 < x := by simp only [x]; positivity
  have hx_lt_one : x < 1 := by simp only [x]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hsum_gt_one : 1 < ∑ j ∈ Finset.range p, x ^ j := by
    have hp2 : 2 ≤ p := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hp2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have htail : 0 ≤ ∑ j ∈ Finset.Ico 2 p, x ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx_pos.le _
    linarith
  have hxp_lt_one : x ^ (p - 1) < 1 := pow_lt_one₀ hx_pos.le hx_lt_one (by omega)
  have hBq_gt_one : 1 < Bq := (one_lt_div (pow_pos hx_pos _)).mpr <|
    hxp_lt_one.trans (by simpa using pow_lt_pow_left₀ hsum_gt_one (by norm_num) (by decide : 3 ≠ 0))
  have hratio := eg_chernoff_ratio_lt hp3
  have hBq_lt_p3 : Bq < (p : ℚ) ^ 3 := by
    have h1 : ((∑ j ∈ Finset.range p, x ^ j) / (p : ℚ)) ^ 3 < x ^ (p - 1) :=
      hratio.1.trans_lt (hratio.2.1.trans_le hratio.2.2)
    rw [div_pow, div_lt_iff₀ (by positivity)] at h1
    exact (div_lt_iff₀ (pow_pos hx_pos _)).mpr (by simpa [mul_comm] using h1)
  let Br : ℝ := (Bq : ℝ)
  have hBr_gt_one : 1 < Br := by simpa [Br] using Rat.cast_lt (K := ℝ).mpr hBq_gt_one
  have hBr_lt_p3 : Br < (p : ℝ) ^ 3 := by simpa [Br] using Rat.cast_lt (K := ℝ).mpr hBq_lt_p3
  let γ : ℝ := Br ^ (1 / 3 : ℝ)
  have hBr_pos : 0 < Br := by positivity
  have hγ_pow : γ ^ 3 = Br := by
    dsimp only [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hBr_pos.le]; norm_num
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [one_pow, hγ_pow]; exact hBr_gt_one),
    lt_of_pow_lt_pow_left₀ 3 (by positivity) (hγ_pow.symm ▸ hBr_lt_p3), fun n ↦ ?_⟩
  have hrat : (egMonomialCount p n : ℝ) ^ 3 ≤ Br ^ n := by
    have h := Rat.cast_le (K := ℝ).mpr (egMonomialCount_pow_three_le p n hp3)
    simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, Br, Bq, x] using h
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
  calc (egMonomialCount p n : ℝ) ^ 3
      ≤ Br ^ n := hrat
    _ = (γ ^ 3) ^ n := by rw [hγ_pow]
    _ = (γ ^ n) ^ 3 := by rw [← pow_mul, mul_comm 3 n, pow_mul]

/-- **Ellenberg–Gijswijt Exponential-Saving Theorem in `Fin n → ZMod p`**: for every prime `p ≥ 3`,
there exists `δ ∈ (0, p)` such that every `ThreeAPFree` subset `S ⊆ Fin n → ZMod p` satisfies
`(S.card : ℝ) ≤ 3 * ((p : ℝ) - δ) ^ n`. -/
theorem Finset.exists_delta_card_le_of_threeAPFree_zmod (p : ℕ) [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ n : ℕ, ∀ S : Finset (Fin n → ZMod p),
      ThreeAPFree (S : Set (Fin n → ZMod p)) → (S.card : ℝ) ≤ 3 * ((p : ℝ) - δ) ^ n := by
  obtain ⟨γ, hγ_gt_one, hγ_lt_p, hmono_le⟩ := exists_eg_growth_base_lt_p hp3
  refine ⟨(p : ℝ) - γ, by linarith, by linarith, fun n S hS ↦ ?_⟩
  have hcard_le : (S.card : ℝ) ≤ 3 * (egMonomialCount p n : ℝ) := by
    exact_mod_cast Finset.card_le_three_mul_egMonomialCount_of_threeAPFree hp3 hS
  rw [show (p : ℝ) - ((p : ℝ) - γ) = γ by ring]
  exact hcard_le.trans (mul_le_mul_of_nonneg_left (hmono_le n) (by norm_num))

/-- **Ellenberg–Gijswijt Theorem (`p^{c_p n}` form)**: for every prime `p ≥ 3`, there exists
`c_p ∈ (0, 1)` such that every `ThreeAPFree` subset `S ⊆ Fin n → ZMod p` satisfies
`(S.card : ℝ) ≤ 3 * (p : ℝ) ^ (c_p * n)`. -/
theorem Finset.exists_exp_lt_one_card_le_of_threeAPFree_zmod (p : ℕ) [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) :
    ∃ c_p : ℝ, 0 < c_p ∧ c_p < 1 ∧ ∀ n : ℕ, ∀ S : Finset (Fin n → ZMod p),
      ThreeAPFree (S : Set (Fin n → ZMod p)) → (S.card : ℝ) ≤ 3 * (p : ℝ) ^ (c_p * n) := by
  obtain ⟨γ, hγ_gt_one, hγ_lt_p, hmono_le⟩ := exists_eg_growth_base_lt_p hp3
  have hp_gt_one : (1 : ℝ) < (p : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (by exact_mod_cast hp3)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt_one
  let c_p : ℝ := Real.log γ / Real.log (p : ℝ)
  refine ⟨c_p, div_pos (Real.log_pos hγ_gt_one) hlogp_pos,
    (div_lt_one hlogp_pos).mpr (Real.log_lt_log (by positivity) hγ_lt_p), fun n S hS ↦ ?_⟩
  have hcard_le : (S.card : ℝ) ≤ 3 * (egMonomialCount p n : ℝ) := by
    exact_mod_cast Finset.card_le_three_mul_egMonomialCount_of_threeAPFree hp3 hS
  have hγ_rpow : γ ^ n = (p : ℝ) ^ (c_p * n) := by
    rw [← Real.rpow_natCast γ n, Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos (by positivity)]
    congr 1; simp only [c_p]; field_simp
  rw [← hγ_rpow]
  exact hcard_le.trans (mul_le_mul_of_nonneg_left (hmono_le n) (by norm_num))

end EllenbergGijswijtGeneral

/-! ### 3. Bateman–Katz and Kelley–Meka Corollaries and `ZMod 5` Witnesses -/

section CorollariesAndWitnesses

/-- **Bateman–Katz Bound in `Fin n → ZMod 3`**: deduced directly from the `2.7552^n`
Ellenberg–Gijswijt bound. -/
theorem Finset.exists_bateman_katz_bound_zmod3 :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ A : Finset (Fin n → ZMod 3), ThreeAPFree (A : Set (Fin n → ZMod 3)) →
        (A.card : ℝ) ≤ C * (3 : ℝ) ^ n / (n : ℝ) ^ (1 + ε) := by
  refine ⟨1, by norm_num, 1728, by norm_num, fun n hn A hA ↦ ?_⟩
  have hEG := Finset.card_le_three_mul_pow_27552_of_threeAPFree hA
  have hpow_ge : (n : ℝ) ^ 2 / 576 ≤ (13 / 12 : ℝ) ^ n := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · have h13 : (13 / 12 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / 12 : ℝ) ^ k := by
        rw [show (13 / 12 : ℝ) = 1 / 12 + 1 by norm_num, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
      have hterm : (n.choose 2 : ℝ) * (1 / 12 : ℝ) ^ 2 ≤
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 / 12 : ℝ) ^ k :=
        Finset.single_le_sum (f := fun k ↦ (n.choose k : ℝ) * (1 / 12 : ℝ) ^ k)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      have hchoose2 : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
        have hnat : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hq : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          simpa [Nat.cast_sub hn] using (show ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ)
            from congrArg Nat.cast hnat)
        have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith
      rw [h13]; linarith
  have hratio : (2.7552 : ℝ) ^ n ≤ 576 * (3 : ℝ) ^ n / (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    have hmul : (n : ℝ) ^ 2 * (12 / 13 : ℝ) ^ n ≤ 576 := by
      rw [show (12 / 13 : ℝ) ^ n = ((13 / 12 : ℝ) ^ n)⁻¹ by rw [← inv_pow]; norm_num,
        ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h27552 : (2.7552 : ℝ) ≤ (12 / 13 : ℝ) * 3 := by norm_num
    calc (2.7552 : ℝ) ^ n * (n : ℝ) ^ 2
        ≤ ((12 / 13 : ℝ) * 3) ^ n * (n : ℝ) ^ 2 := by gcongr
      _ = ((n : ℝ) ^ 2 * (12 / 13 : ℝ) ^ n) * (3 : ℝ) ^ n := by rw [mul_pow]; ring
      _ ≤ 576 * (3 : ℝ) ^ n := by gcongr
  rw [show (n : ℝ) ^ ((1 : ℝ) + 1) = (n : ℝ) ^ (2 : ℕ) by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  calc (A.card : ℝ)
      ≤ 3 * (2.7552 : ℝ) ^ n := hEG
    _ ≤ 3 * (576 * (3 : ℝ) ^ n / (n : ℝ) ^ 2) := by gcongr
    _ = 1728 * (3 : ℝ) ^ n / (n : ℝ) ^ 2 := by ring

/-- **Kelley–Meka Bound in `Fin n → ZMod p`**: for every prime `p ≥ 3`, there exist `κ > 0` and
`C > 0` such that every `ThreeAPFree` subset `A ⊆ Fin n → ZMod p` satisfies
`(A.card : ℝ) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ) ^ (1 / 9 : ℝ)) * (p : ℝ) ^ n`. -/
theorem Finset.exists_kelley_meka_bound_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
      ∀ A : Finset (Fin n → ZMod p), ThreeAPFree (A : Set (Fin n → ZMod p)) →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ) ^ (1 / 9 : ℝ)) * (p : ℝ) ^ n := by
  obtain ⟨δ, hδ_pos, hδ_lt, hbound⟩ := Finset.exists_delta_card_le_of_threeAPFree_zmod p hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let θ : ℝ := ((p : ℝ) - δ) / (p : ℝ)
  have hθ_pos : 0 < θ := div_pos (by linarith) hp_pos
  have hθ_lt_one : θ < 1 := (div_lt_one hp_pos).mpr (by linarith)
  let κ : ℝ := -Real.log θ / Real.log 2
  have hκ_pos : 0 < κ := div_pos (neg_pos.mpr (Real.log_neg hθ_pos hθ_lt_one))
    (Real.log_pos (by norm_num))
  refine ⟨κ, hκ_pos, 3, by norm_num, fun n A hA ↦ ?_⟩
  have hn_rpow_le : (n : ℝ) ^ (1 / 9 : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      calc (n : ℝ) ^ (1 / 9 : ℝ)
          ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
  have h2_le : (2 : ℝ) ^ (-κ * (n : ℝ)) ≤ (2 : ℝ) ^ (-κ * (n : ℝ) ^ (1 / 9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hθ_eq : θ ^ n = (2 : ℝ) ^ (-κ * (n : ℝ)) := by
    rw [← Real.rpow_natCast θ n, Real.rpow_def_of_pos hθ_pos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; simp only [κ]; field_simp
  have hp_sub : ((p : ℝ) - δ) ^ n = θ ^ n * (p : ℝ) ^ n := by simp only [θ, div_pow]; field_simp
  calc (A.card : ℝ)
      ≤ 3 * ((p : ℝ) - δ) ^ n := hbound n A hA
    _ = 3 * (2 : ℝ) ^ (-κ * (n : ℝ)) * (p : ℝ) ^ n := by rw [hp_sub, hθ_eq]; ring
    _ ≤ 3 * (2 : ℝ) ^ (-κ * (n : ℝ) ^ (1 / 9 : ℝ)) * (p : ℝ) ^ n := by gcongr

/-- Positive `ThreeAPFree` witness in `Fin 2 → ZMod 5`: the four-point unit square
`{![0, 0], ![0, 1], ![1, 0], ![1, 1]}` is `ThreeAPFree` of cardinality `4`. -/
theorem Finset.threeAPFree_finTwo_zmod5_unitSquare :
    ThreeAPFree (({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 5)) :
      Set (Fin 2 → ZMod 5)) ∧
      ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 5)).card = 4 := by
  have hmem : ∀ v : Fin 2 → ZMod 5,
      v ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 5)) →
        (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hcoord : ∀ a b c : ZMod 5,
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) → a + c = b + b → a = b := by
    decide
  refine ⟨?_, by decide⟩
  · intro x hx y hy z hz hxyz
    have hx' := hmem x hx
    have hy' := hmem y hy
    have hz' := hmem z hz
    have h0 := hcoord (x 0) (y 0) (z 0) hx'.1 hy'.1 hz'.1 (congrFun hxyz 0)
    have h1 := hcoord (x 1) (y 1) (z 1) hx'.2 hy'.2 hz'.2 (congrFun hxyz 1)
    ext i; fin_cases i <;> [exact h0; exact h1]

/-- Negative `ThreeAPFree` witness in `Fin 2 → ZMod 5`: the line `{![0, 0], ![0, 1], ![0, 2]}`
contains a nontrivial three-term arithmetic progression. -/
theorem Finset.not_threeAPFree_finTwo_zmod5_line :
    ¬ ThreeAPFree (({![0, 0], ![0, 1], ![0, 2]} : Finset (Fin 2 → ZMod 5)) :
      Set (Fin 2 → ZMod 5)) := by
  intro h
  have hsum : (![0, 0] : Fin 2 → ZMod 5) + ![0, 2] = ![0, 1] + ![0, 1] := by
    ext i; fin_cases i <;> decide
  have h01 : (![0, 0] : Fin 2 → ZMod 5) = ![0, 1] :=
    h (by simp) (by simp) (by simp) hsum
  exact absurd (congrFun h01 1) (by decide)

end CorollariesAndWitnesses
