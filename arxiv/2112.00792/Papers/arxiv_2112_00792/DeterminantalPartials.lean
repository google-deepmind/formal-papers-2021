module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import Papers.arxiv_2112_00792.BidetPartials
public import Papers.arxiv_2112_00792.PartialDerivatives

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Partial Derivatives in Determinantal Ideals

This module formalizes the main dimension lower bounds of Section 5 of Andrews and Forbes
(arXiv:2112.00792):

* `Papers.arxiv_2112_00792.bidet_partial_dim` (`prop:bideterminant partial dimension`):
  `dim(∂_{<∞}((S|T))) ≥ (2r).choose r` for any nonzero bideterminant of width `r`, and
  `dim(∂_{\le d}((S|T))) ≥ ∑_{i=0}^d (r.choose i)^2` when `CharZero F`.
* `Papers.arxiv_2112_00792.det_partial_dim_eq`: exact identity
  `dim(∂_{<∞}(det_r)) = (2r).choose r`.
* `Papers.arxiv_2112_00792.determinantalIdeal_partial_dim_lb` (`thm:pd lb`):
  for every nonzero `f ∈ I_r`, `dim(∂_{<∞}(f)) ≥ (2r).choose r = dim(∂_{<∞}(det_r))`, and in
  characteristic zero `dim(∂_{\le d}(f)) ≥ ∑_{i=0}^d (r.choose i)^2`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries LaurentPolynomial

section DeterminantalPartials

variable {F : Type*} [Field F]

/-! ### Multihomogeneity of bideterminants and Proposition `prop:bideterminant partial dimension` -/

/-- Every `rowMinor F a b` is bihomogeneous with row/column degree indicators of `a` and `b`. -/
theorem rowMinor_isBihomogeneous {n m : ℕ} (a : List (Fin n)) (b : List (Fin m)) :
    IsBihomogeneous
      (fun i : Fin n => (a.filter (· == i)).length)
      (fun j : Fin m => (b.filter (· == j)).length)
      (rowMinor F a b) := by
  classical
  intro e he
  simp only [rowMinor_def] at he
  split_ifs at he with hlen
  · rw [Matrix.det_apply] at he
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he) with ⟨τ, _, hτ⟩
    have hprod : (∏ u : Fin a.length,
        (MvPolynomial.X (a[τ u], b[u.cast hlen]) : MvPolynomial (Fin n × Fin m) F)) =
        MvPolynomial.monomial
          (∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1) 1 := by
      have hgen : ∀ s : Finset (Fin a.length),
          (∏ u ∈ s, (MvPolynomial.X (a[τ u], b[u.cast hlen]) : MvPolynomial (Fin n × Fin m) F)) =
          MvPolynomial.monomial
            (∑ u ∈ s, Finsupp.single (a[τ u], b[u.cast hlen]) 1) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert u s hu ih =>
          rw [Finset.prod_insert hu, Finset.sum_insert hu, ih]
          change MvPolynomial.monomial (Finsupp.single (a[τ u], b[u.cast hlen]) 1) (1 : F) *
            MvPolynomial.monomial _ 1 = _
          rw [MvPolynomial.monomial_mul_monomial, one_mul]
      exact hgen Finset.univ
    have hsmul : Equiv.Perm.sign τ • (∏ u : Fin a.length,
        (MvPolynomial.X (a[τ u], b[u.cast hlen]) : MvPolynomial (Fin n × Fin m) F)) =
        MvPolynomial.monomial (∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1)
          ((Equiv.Perm.sign τ : ℤ) : F) := by
      rw [hprod, Units.smul_def, zsmul_eq_mul,
        ← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
        MvPolynomial.C_mul_monomial, mul_one]
    simp only [Matrix.of_apply] at hτ
    rw [hsmul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hτ
    have he_eq : e = ∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1 := by
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte, ne_eq, not_true_eq_false] at hτ
    have hlist_count : ∀ {k : ℕ} (l : List (Fin k)) (x : Fin k),
        (∑ u : Fin l.length, if l[u] = x then 1 else 0) = (l.filter (· == x)).length := by
      intro k l x
      induction l with
      | nil => simp
      | cons h t ih =>
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        change (if h = x then 1 else 0) + (∑ u : Fin t.length, if t[u] = x then 1 else 0) =
          (List.filter (· == x) (h :: t)).length
        rw [ih, List.filter_cons]
        by_cases hh : h = x
        · subst hh; simp [add_comm]
        · simp [hh, beq_false_of_ne hh]
    have hsum_apply : ∀ (s : Finset (Fin a.length)) (g : Fin a.length → (Fin n × Fin m) →₀ ℕ)
        (k : Fin n × Fin m), (∑ u ∈ s, g u) k = ∑ u ∈ s, g u k := by
      intro s g k
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, Finsupp.add_apply, ih]
    constructor
    · funext i
      rw [he_eq]
      change ∑ j : Fin m, (∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1) (i, j) = _
      simp_rw [hsum_apply, Finsupp.single_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ u : Fin a.length,
          (∑ j : Fin m, if (a[τ u], b[u.cast hlen]) = (i, j) then 1 else 0) =
            if a[τ u] = i then 1 else 0 := fun u => by
        rw [Finset.sum_eq_single (b[u.cast hlen])]
        · simp
        · intro j _ hjb
          have hne : (a[τ u], b[u.cast hlen]) ≠ (i, j) := fun h => hjb (Prod.mk.inj h).2.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [Equiv.sum_comp τ (fun u : Fin a.length => if a[u] = i then 1 else 0)]
      exact hlist_count a i
    · funext j
      rw [he_eq]
      change ∑ i : Fin n, (∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1) (i, j) = _
      simp_rw [hsum_apply, Finsupp.single_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ u : Fin a.length,
          (∑ i : Fin n, if (a[τ u], b[u.cast hlen]) = (i, j) then 1 else 0) =
            if b[u.cast hlen] = j then 1 else 0 := fun u => by
        rw [Finset.sum_eq_single (a[τ u])]
        · simp
        · intro i _ hia
          have hne : (a[τ u], b[u.cast hlen]) ≠ (i, j) := fun h => hia (Prod.mk.inj h).1.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [← Equiv.sum_comp (finCongr hlen).symm
        (fun u : Fin a.length => if b[u.cast hlen] = j then 1 else 0)]
      simpa using hlist_count b j
  · simp at he

/-- Every bideterminant `(S|T)` is bihomogeneous. -/
theorem bidet_isBihomogeneous {n m : ℕ} (S : List (List (Fin n))) (T : List (List (Fin m))) :
    ∃ (rowDeg : Fin n → ℕ) (colDeg : Fin m → ℕ),
      IsBihomogeneous rowDeg colDeg (bidet F S T) := by
  induction S generalizing T with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun e he => ?_⟩
    simp only [bidet_def, List.zipWith_nil_left, List.prod_nil,
      MvPolynomial.support_one, Finset.mem_singleton] at he
    subst he
    exact ⟨funext fun _ => by simp [rowMultideg_def], funext fun _ => by simp [colMultideg_def]⟩
  | cons a S ih =>
    cases T with
    | nil =>
      refine ⟨fun _ => 0, fun _ => 0, fun e he => ?_⟩
      simp only [bidet_def, List.zipWith_nil_right, List.prod_nil,
        MvPolynomial.support_one, Finset.mem_singleton] at he
      subst he
      exact ⟨funext fun _ => by simp [rowMultideg_def], funext fun _ => by simp [colMultideg_def]⟩
    | cons b T =>
      rcases ih T with ⟨r₂, c₂, h₂⟩
      rw [bidet_cons]
      exact ⟨_, _, isBihomogeneous_mul (rowMinor_isBihomogeneous a b) h₂⟩

/-- Combinatorial identity: the number of equal-size pairs of subsets of two `r`-element sets
with size `≤ d` is `∑_{i=0}^d (r.choose i)^2`, and for `d = r` equals `(2 * r).choose r`. -/
private theorem card_equal_subset_pairs {α β : Type*}
    (A : Finset α) (B : Finset β) (r d : ℕ) (hA : A.card = r) (hB : B.card = r) :
    ((A.powerset ×ˢ B.powerset).filter (fun p => p.1.card = p.2.card ∧ p.1.card ≤ d)).card =
      ∑ i ∈ Finset.range (min d r + 1), r.choose i ^ 2 := by
  classical
  let S := (A.powerset ×ˢ B.powerset).filter (fun p => p.1.card = p.2.card ∧ p.1.card ≤ d)
  have hpart : S = (Finset.range (min d r + 1)).biUnion
      (fun i => A.powersetCard i ×ˢ B.powersetCard i) := by
    ext ⟨R, C⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hR, hC⟩, hEq, hle⟩
      have hRr : R.card ≤ r := (Finset.card_le_card hR).trans hA.le
      exact ⟨R.card, by omega, ⟨hR, rfl⟩, ⟨hC, hEq.symm⟩⟩
    · rintro ⟨i, hi, ⟨hR, hRi⟩, ⟨hC, hCi⟩⟩
      exact ⟨⟨hR, hC⟩, hRi.trans hCi.symm, by omega⟩
  change S.card = _
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hA, hB, sq]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨R, C⟩ h1 h2
    rw [Finset.mem_product, Finset.mem_powersetCard] at h1 h2
    exact hij (h1.1.2.symm.trans h2.1.2)

private theorem sum_choose_sq_eq (r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), r.choose i ^ 2 = (2 * r).choose r := by
  have hv := Nat.add_choose_eq r r r
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r.choose i * r.choose j) r] at hv
  rw [show 2 * r = r + r by omega, hv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.choose_symm hle, sq]

/-- **Proposition `prop:bideterminant partial dimension`** (general field):
for any nonzero bideterminant `(S|T)` of width `r` (first row length `r`),
`dim(∂_{<∞}((S|T))) ≥ (2 * r).choose r`. -/
theorem bidet_partial_dim {n m r : ℕ}
    {r₀ : List (Fin n)} {S : List (List (Fin n))}
    {c₀ : List (Fin m)} {T : List (List (Fin m))}
    (hne : bidet F (r₀ :: S) (c₀ :: T) ≠ 0) (hr : r₀.length = r) :
    (2 * r).choose r ≤ Module.finrank F (partialDerivSpace (bidet F (r₀ :: S) (c₀ :: T))) := by
  classical
  have := finiteDimensional_partialDerivSpace (bidet F (r₀ :: S) (c₀ :: T))
  have hr_ne : rowMinor F r₀ c₀ ≠ 0 := left_ne_zero_of_mul (bidet_cons (R := F) r₀ S c₀ T ▸ hne)
  rcases (rowMinor_ne_zero_iff (F := F)).1 hr_ne with ⟨hlen, hr_nd, hc_nd⟩
  let A : Finset (Fin n) := r₀.toFinset
  let B : Finset (Fin m) := c₀.toFinset
  have hA : A.card = r := by rw [List.toFinset_card_of_nodup hr_nd, hr]
  have hB : B.card = r := by rw [List.toFinset_card_of_nodup hc_nd, ← hlen, hr]
  let I := (A.powerset ×ˢ B.powerset).filter (fun p => p.1.card = p.2.card ∧ p.1.card ≤ r)
  have hI_card : I.card = (2 * r).choose r := by
    rw [card_equal_subset_pairs A B r r hA hB, min_self, sum_choose_sq_eq]
  rcases bidet_isBihomogeneous (F := F) (r₀ :: S) (c₀ :: T) with ⟨rowDeg₀, colDeg₀, hbi₀⟩
  have ha_ex : ∀ p : I, ∃ a : (Fin n × Fin m) →₀ ℕ,
      MvPolynomial.hasseDeriv a (bidet F (r₀ :: S) (c₀ :: T)) ≠ 0 ∧
      (∀ x ∈ a.support, x.1 ∈ p.1.1 ∧ x.2 ∈ p.1.2) ∧
      (∀ i ∈ p.1.1, ∃ j ∈ p.1.2, 1 ≤ a (i, j)) ∧
      (∀ j ∈ p.1.2, ∃ i ∈ p.1.1, 1 ≤ a (i, j)) := fun p => by
    have hp := Finset.mem_filter.1 p.2
    have hRsub : ∀ x ∈ p.1.1.toList, x ∈ r₀ := fun x hx =>
      List.mem_toFinset.1 (Finset.mem_powerset.1 (Finset.mem_product.1 hp.1).1
        (Finset.mem_toList.1 hx))
    have hCsub : ∀ y ∈ p.1.2.toList, y ∈ c₀ := fun y hy =>
      List.mem_toFinset.1 (Finset.mem_powerset.1 (Finset.mem_product.1 hp.1).2
        (Finset.mem_toList.1 hy))
    have hlen_RC : p.1.1.toList.length = p.1.2.toList.length := by
      simp [hp.2.1]
    obtain ⟨a, h1, h2, h3, h4⟩ := bidet_nonzero_partials (F := F) hne
      (Finset.nodup_toList _) (Finset.nodup_toList _) hlen_RC hRsub hCsub
    exact ⟨a, h1, fun x hx => by simpa [Finset.mem_toList] using h2 x hx,
      fun i hi => by simpa [Finset.mem_toList] using h3 i (Finset.mem_toList.2 hi),
      fun j hj => by simpa [Finset.mem_toList] using h4 j (Finset.mem_toList.2 hj)⟩
  choose a ha_ne ha_supp ha_R ha_C using ha_ex
  let v : I → MvPolynomial (Fin n × Fin m) F :=
    fun p => MvPolynomial.hasseDeriv (a p) (bidet F (r₀ :: S) (c₀ :: T))
  let rowDeg : I → Fin n → ℕ := fun p i => rowDeg₀ i - rowMultideg (a p) i
  let colDeg : I → Fin m → ℕ := fun p j => colDeg₀ j - colMultideg (a p) j
  have hv_bi : ∀ p : I, IsBihomogeneous (rowDeg p) (colDeg p) (v p) :=
    fun p => (hasseDeriv_bihomogeneous hbi₀ (a p)).1
  have hle_row : ∀ (p : I) (i : Fin n), ∑ j : Fin m, a p (i, j) ≤ rowDeg₀ i :=
    fun p i => ((hasseDeriv_bihomogeneous hbi₀ (a p)).2 (ha_ne p)).1 i
  have hle_col : ∀ (p : I) (j : Fin m), ∑ i : Fin n, a p (i, j) ≤ colDeg₀ j :=
    fun p j => ((hasseDeriv_bihomogeneous hbi₀ (a p)).2 (ha_ne p)).2 j
  have hinj : Function.Injective (fun p : I => (rowDeg p, colDeg p)) := by
    intro p₁ p₂ heq
    rcases Prod.mk.inj heq with ⟨hr_eq, hc_eq⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      have h1 := congrFun hr_eq i
      dsimp only [rowDeg, rowMultideg_def] at h1
      have hsum_eq : ∑ j : Fin m, a p₁ (i, j) = ∑ j : Fin m, a p₂ (i, j) := by
        have := hle_row p₁ i; have := hle_row p₂ i; omega
      have hiff : ∀ p : I, i ∈ p.1.1 ↔ 0 < ∑ j : Fin m, a p (i, j) := fun p => by
        constructor
        · intro hi
          rcases ha_R p i hi with ⟨j, _, hj⟩
          exact lt_of_lt_of_le (by omega)
            (Finset.single_le_sum (f := fun j => a p (i, j)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j))
        · intro hpos
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          exact (ha_supp p (i, j) (Finsupp.mem_support_iff.2 hj)).1
      rw [hiff p₁, hiff p₂, hsum_eq]
    · ext j
      have h1 := congrFun hc_eq j
      dsimp only [colDeg, colMultideg_def] at h1
      have hsum_eq : ∑ i : Fin n, a p₁ (i, j) = ∑ i : Fin n, a p₂ (i, j) := by
        have := hle_col p₁ j; have := hle_col p₂ j; omega
      have hiff : ∀ p : I, j ∈ p.1.2 ↔ 0 < ∑ i : Fin n, a p (i, j) := fun p => by
        constructor
        · intro hj
          rcases ha_C p j hj with ⟨i, _, hi⟩
          exact lt_of_lt_of_le (by omega)
            (Finset.single_le_sum (f := fun i => a p (i, j)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i))
        · intro hpos
          obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          exact (ha_supp p (i, j) (Finsupp.mem_support_iff.2 hi)).2
      rw [hiff p₁, hiff p₂, hsum_eq]
  have hv_ind : LinearIndependent F v :=
    linearIndependent_of_bihomogeneous rowDeg colDeg v hv_bi ha_ne hinj
  let vSub : I → partialDerivSpace (bidet F (r₀ :: S) (c₀ :: T)) :=
    fun p => ⟨v p, Submodule.subset_span ⟨a p, rfl⟩⟩
  have hvSub_ind : LinearIndependent F vSub := by
    rw [Fintype.linearIndependent_iff] at hv_ind ⊢
    intro c hc
    have hval := congrArg (Submodule.subtype _) hc
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, vSub] at hval
    exact hv_ind c hval
  have hle := hvSub_ind.fintype_card_le_finrank
  rw [Fintype.card_coe, hI_card] at hle
  exact hle

/-- **Proposition `prop:bideterminant partial dimension`** (characteristic zero, bounded order):
`dim(∂_{\le d}((S|T))) ≥ ∑_{i=0}^d (r.choose i)^2`. -/
theorem bidet_partial_dim_le_charZero [CharZero F] {n m r : ℕ}
    {r₀ : List (Fin n)} {S : List (List (Fin n))}
    {c₀ : List (Fin m)} {T : List (List (Fin m))}
    (hne : bidet F (r₀ :: S) (c₀ :: T) ≠ 0) (hr : r₀.length = r) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), r.choose i ^ 2 ≤
      Module.finrank F (partialDerivSpaceLe d (bidet F (r₀ :: S) (c₀ :: T))) := by
  classical
  have := finiteDimensional_partialDerivSpaceLe d (bidet F (r₀ :: S) (c₀ :: T))
  have hr_ne : rowMinor F r₀ c₀ ≠ 0 := left_ne_zero_of_mul (bidet_cons (R := F) r₀ S c₀ T ▸ hne)
  rcases (rowMinor_ne_zero_iff (F := F)).1 hr_ne with ⟨hlen, hr_nd, hc_nd⟩
  let A : Finset (Fin n) := r₀.toFinset
  let B : Finset (Fin m) := c₀.toFinset
  have hA : A.card = r := by rw [List.toFinset_card_of_nodup hr_nd, hr]
  have hB : B.card = r := by rw [List.toFinset_card_of_nodup hc_nd, ← hlen, hr]
  let I := (A.powerset ×ˢ B.powerset).filter (fun p => p.1.card = p.2.card ∧ p.1.card ≤ d)
  have hI_card : I.card = ∑ i ∈ Finset.range (d + 1), r.choose i ^ 2 := by
    rw [card_equal_subset_pairs A B r d hA hB]
    by_cases hle : d ≤ r
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle)]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ d + 1))]
      intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rcases bidet_isBihomogeneous (F := F) (r₀ :: S) (c₀ :: T) with ⟨rowDeg₀, colDeg₀, hbi₀⟩
  have ha_ex : ∀ p : I, ∃ a : (Fin n × Fin m) →₀ ℕ,
      MvPolynomial.hasseDeriv a (bidet F (r₀ :: S) (c₀ :: T)) ≠ 0 ∧
      a.sum (fun _ k => k) ≤ d ∧
      (∀ x ∈ a.support, x.1 ∈ p.1.1 ∧ x.2 ∈ p.1.2) ∧
      (∀ i ∈ p.1.1, ∃ j ∈ p.1.2, 1 ≤ a (i, j)) ∧
      (∀ j ∈ p.1.2, ∃ i ∈ p.1.1, 1 ≤ a (i, j)) := fun p => by
    have hp := Finset.mem_filter.1 p.2
    have hRsub : ∀ x ∈ p.1.1.toList, x ∈ r₀ := fun x hx =>
      List.mem_toFinset.1 (Finset.mem_powerset.1 (Finset.mem_product.1 hp.1).1
        (Finset.mem_toList.1 hx))
    have hCsub : ∀ y ∈ p.1.2.toList, y ∈ c₀ := fun y hy =>
      List.mem_toFinset.1 (Finset.mem_powerset.1 (Finset.mem_product.1 hp.1).2
        (Finset.mem_toList.1 hy))
    have hlen_RC : p.1.1.toList.length = p.1.2.toList.length := by simp [hp.2.1]
    obtain ⟨a, h1, hdeg, h2, h3, h4⟩ := bidet_nonzero_partials_charZero (F := F) hne
      (Finset.nodup_toList _) (Finset.nodup_toList _) hlen_RC hRsub hCsub
    refine ⟨a, h1, ?_, fun x hx => by simpa [Finset.mem_toList] using h2 x hx,
      fun i hi => by simpa [Finset.mem_toList] using h3 i (Finset.mem_toList.2 hi),
      fun j hj => by simpa [Finset.mem_toList] using h4 j (Finset.mem_toList.2 hj)⟩
    rw [hdeg, Finset.length_toList]; exact hp.2.2
  choose a ha_ne ha_deg ha_supp ha_R ha_C using ha_ex
  let v : I → MvPolynomial (Fin n × Fin m) F :=
    fun p => MvPolynomial.hasseDeriv (a p) (bidet F (r₀ :: S) (c₀ :: T))
  let rowDeg : I → Fin n → ℕ := fun p i => rowDeg₀ i - rowMultideg (a p) i
  let colDeg : I → Fin m → ℕ := fun p j => colDeg₀ j - colMultideg (a p) j
  have hv_bi : ∀ p : I, IsBihomogeneous (rowDeg p) (colDeg p) (v p) :=
    fun p => (hasseDeriv_bihomogeneous hbi₀ (a p)).1
  have hle_row : ∀ (p : I) (i : Fin n), ∑ j : Fin m, a p (i, j) ≤ rowDeg₀ i :=
    fun p i => ((hasseDeriv_bihomogeneous hbi₀ (a p)).2 (ha_ne p)).1 i
  have hle_col : ∀ (p : I) (j : Fin m), ∑ i : Fin n, a p (i, j) ≤ colDeg₀ j :=
    fun p j => ((hasseDeriv_bihomogeneous hbi₀ (a p)).2 (ha_ne p)).2 j
  have hinj : Function.Injective (fun p : I => (rowDeg p, colDeg p)) := by
    intro p₁ p₂ heq
    rcases Prod.mk.inj heq with ⟨hr_eq, hc_eq⟩
    apply Subtype.ext; apply Prod.ext
    · ext i
      have h1 := congrFun hr_eq i; dsimp only [rowDeg, rowMultideg_def] at h1
      have hsum_eq : ∑ j : Fin m, a p₁ (i, j) = ∑ j : Fin m, a p₂ (i, j) := by
        have := hle_row p₁ i; have := hle_row p₂ i; omega
      have hiff : ∀ p : I, i ∈ p.1.1 ↔ 0 < ∑ j : Fin m, a p (i, j) := fun p => by
        constructor
        · intro hi; rcases ha_R p i hi with ⟨j, _, hj⟩
          exact lt_of_lt_of_le (by omega)
            (Finset.single_le_sum (f := fun j => a p (i, j)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j))
        · intro hpos
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          exact (ha_supp p (i, j) (Finsupp.mem_support_iff.2 hj)).1
      rw [hiff p₁, hiff p₂, hsum_eq]
    · ext j
      have h1 := congrFun hc_eq j; dsimp only [colDeg, colMultideg_def] at h1
      have hsum_eq : ∑ i : Fin n, a p₁ (i, j) = ∑ i : Fin n, a p₂ (i, j) := by
        have := hle_col p₁ j; have := hle_col p₂ j; omega
      have hiff : ∀ p : I, j ∈ p.1.2 ↔ 0 < ∑ i : Fin n, a p (i, j) := fun p => by
        constructor
        · intro hj; rcases ha_C p j hj with ⟨i, _, hi⟩
          exact lt_of_lt_of_le (by omega)
            (Finset.single_le_sum (f := fun i => a p (i, j)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i))
        · intro hpos
          obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          exact (ha_supp p (i, j) (Finsupp.mem_support_iff.2 hi)).2
      rw [hiff p₁, hiff p₂, hsum_eq]
  have hv_ind : LinearIndependent F v :=
    linearIndependent_of_bihomogeneous rowDeg colDeg v hv_bi ha_ne hinj
  let vSub : I → partialDerivSpaceLe d (bidet F (r₀ :: S) (c₀ :: T)) :=
    fun p => ⟨v p, Submodule.subset_span ⟨a p, ha_deg p, rfl⟩⟩
  have hvSub_ind : LinearIndependent F vSub := by
    rw [Fintype.linearIndependent_iff] at hv_ind ⊢
    intro c hc
    have hval := congrArg (Submodule.subtype _) hc
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, vSub] at hval
    exact hv_ind c hval
  have hle := hvSub_ind.fintype_card_le_finrank
  rw [Fintype.card_coe, hI_card] at hle
  exact hle

/-! ### Exact partial derivative dimension of `det_r` and Theorem `thm:pd lb` -/

/-- Variable relabeling by an equivalence `e : σ ≃ τ` preserves `dim(∂_{<∞}(f))`. -/
theorem finrank_partialDerivSpace_rename_equiv {σ τ : Type*} [Finite σ] [Finite τ]
    (e : σ ≃ τ) (f : MvPolynomial σ F) :
    Module.finrank F (partialDerivSpace (MvPolynomial.rename e f)) =
      Module.finrank F (partialDerivSpace f) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : Fintype τ := Fintype.ofFinite τ
  have := finiteDimensional_partialDerivSpace f
  have := finiteDimensional_partialDerivSpace (MvPolynomial.rename e f)
  have hcomm : ∀ a : τ →₀ ℕ, MvPolynomial.hasseDeriv a (MvPolynomial.rename e f) =
      MvPolynomial.rename e (MvPolynomial.hasseDeriv (a.comapDomain e e.injective.injOn) f) := by
    intro a
    ext m
    have hm : m = Finsupp.mapDomain e (m.comapDomain e e.injective.injOn) := by
      ext y; rw [Finsupp.mapDomain_equiv_apply]; simp
    have ha : a = Finsupp.mapDomain e (a.comapDomain e e.injective.injOn) := by
      ext y; rw [Finsupp.mapDomain_equiv_apply]; simp
    have hma : m + a = Finsupp.mapDomain e
        (m.comapDomain e e.injective.injOn + a.comapDomain e e.injective.injOn) := by
      rw [Finsupp.mapDomain_add, ← hm, ← ha]
    rw [MvPolynomial.hasseDeriv_coeff, hma,
      MvPolynomial.coeff_rename_mapDomain e e.injective]
    conv_rhs =>
      rw [hm, MvPolynomial.coeff_rename_mapDomain e e.injective, MvPolynomial.hasseDeriv_coeff]
    congr 2
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_equiv e.symm ?_ ?_
    · intro y
      simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, Equiv.apply_symm_apply]
    · intro y _
      simp only [Finsupp.comapDomain_apply, Equiv.apply_symm_apply]
  have hmap : partialDerivSpace (MvPolynomial.rename e f) =
      (partialDerivSpace f).map (MvPolynomial.rename (R := F) e).toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro p ⟨a, rfl⟩
      exact ⟨MvPolynomial.hasseDeriv (a.comapDomain e e.injective.injOn) f,
        Submodule.subset_span ⟨_, rfl⟩, (hcomm a).symm⟩
    · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
      rintro p ⟨a, rfl⟩
      have hca : (Finsupp.mapDomain e a).comapDomain e e.injective.injOn = a := by
        ext x; simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_equiv_apply]
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change MvPolynomial.rename e (MvPolynomial.hasseDeriv a f) ∈ _
      rw [← hca, ← hcomm (Finsupp.mapDomain e a)]
      exact Submodule.subset_span ⟨_, rfl⟩
  rw [hmap]
  exact LinearEquiv.finrank_map_eq
    (MvPolynomial.renameEquiv F e).toLinearEquiv (partialDerivSpace f)

/-- Every Hasse derivative of `rowMinor F a b` (with `a.Nodup`, `b.Nodup`, `a.length = b.length`)
is either `0` or `± rowMinor F a' b'` for subsets `a' ⊆ a`, `b' ⊆ b` of equal size. -/
private theorem hasseDeriv_rowMinor_mem_span_minors {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) (hlen : a.length = b.length)
    (ha : a.Nodup) (hb : b.Nodup) (d : (Fin n × Fin m) →₀ ℕ) :
    MvPolynomial.hasseDeriv d (rowMinor F a b) ∈
      Submodule.span F
        { p | ∃ (R : Finset (Fin n)) (C : Finset (Fin m)),
          R ⊆ a.toFinset ∧ C ⊆ b.toFinset ∧ R.card = C.card ∧
          p = rowMinor F (R.sort (· ≤ ·)) (C.sort (· ≤ ·)) } := by
  classical
  -- Induction on `d.sum (fun _ k => k)`.
  generalize hk : d.sum (fun _ k => k) = k
  induction k generalizing d a b with
  | zero =>
    have hd0 : d = 0 := by
      ext x
      have hle : d x ≤ d.sum (fun _ v => v) := by
        by_cases hx : x ∈ d.support
        · exact Finset.single_le_sum (f := fun y => d y) (fun _ _ => Nat.zero_le _) hx
        · simp [Finsupp.notMem_support_iff.1 hx]
      rw [hk] at hle
      simpa using hle
    subst hd0
    rw [MvPolynomial.hasseDeriv_zero, LinearMap.id_apply]
    rcases rowMinor_mergeSort_left (R := F) a b ha with ⟨ε₁, hε₁⟩
    rcases rowMinor_mergeSort_right (R := F) (a.mergeSort (· ≤ ·)) b hb with ⟨ε₂, hε₂⟩
    rw [hε₁, hε₂, ← mul_assoc]
    have ha_sort : a.mergeSort (· ≤ ·) = a.toFinset.sort (· ≤ ·) := by
      have hperm : (a.mergeSort (· ≤ ·)).Perm (a.toFinset.sort (· ≤ ·)) := by
        rw [List.perm_ext_iff_of_nodup ((List.mergeSort_perm a (· ≤ ·)).nodup_iff.2 ha)
          (Finset.sort_nodup _ _)]
        intro x
        simp [List.mem_mergeSort, Finset.mem_sort]
      exact hperm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) a)
        (Finset.pairwise_sort _ _)
    have hb_sort : b.mergeSort (· ≤ ·) = b.toFinset.sort (· ≤ ·) := by
      have hperm : (b.mergeSort (· ≤ ·)).Perm (b.toFinset.sort (· ≤ ·)) := by
        rw [List.perm_ext_iff_of_nodup ((List.mergeSort_perm b (· ≤ ·)).nodup_iff.2 hb)
          (Finset.sort_nodup _ _)]
        intro x
        simp [List.mem_mergeSort, Finset.mem_sort]
      exact hperm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) b)
        (Finset.pairwise_sort _ _)
    rw [ha_sort, hb_sort]
    have hsm : ((ε₁ : ℤ) : MvPolynomial (Fin n × Fin m) F) * (ε₂ : ℤ) *
        rowMinor F (a.toFinset.sort (· ≤ ·)) (b.toFinset.sort (· ≤ ·)) =
        (((ε₁ : ℤ) * (ε₂ : ℤ) : ℤ) : F) •
          rowMinor F (a.toFinset.sort (· ≤ ·)) (b.toFinset.sort (· ≤ ·)) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; simp [mul_assoc]
    rw [hsm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨a.toFinset, b.toFinset, Finset.Subset.rfl, Finset.Subset.rfl, ?_, rfl⟩)
    rw [List.toFinset_card_of_nodup ha, List.toFinset_card_of_nodup hb, hlen]
  | succ k ih =>
    have hne : d.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [Finsupp.sum, hempty, Finset.sum_empty] at hk
      omega
    obtain ⟨⟨i, j⟩, hij⟩ := hne
    have hd_pos : 1 ≤ d (i, j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hij)
    by_cases hgt : 2 ≤ d (i, j)
    · have hdeg_le : (rowMinor F a b).degreeOf (i, j) ≤ 1 := by
        by_cases hmem : i ∈ a ∧ j ∈ b
        · rw [(rowMinor_hasseDeriv_single_mem (F := F) hlen ha hb hmem.1 hmem.2).1]
        · rw [rowMinor_degreeOf_eq_zero hmem]; omega
      rw [MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt
        (by omega : (rowMinor F a b).degreeOf (i, j) < d (i, j))]
      exact Submodule.zero_mem _
    · have hd1 : d (i, j) = 1 := by omega
      let d' := d.erase (i, j)
      have hd_eq : d' + Finsupp.single (i, j) 1 = d := by
        ext x
        by_cases hx : x = (i, j)
        · subst hx; simp [d', hd1]
        · simp [d', Finsupp.erase_ne hx, Finsupp.single_eq_of_ne hx]
      have hcomp := LinearMap.congr_fun
        (MvPolynomial.hasseDeriv_comp (R := F) d' (Finsupp.single (i, j) 1)) (rowMinor F a b)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hd_eq] at hcomp
      have hbin : (d'.prod fun x v => (v + (Finsupp.single (i, j) 1) x).choose v) = 1 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_one fun x hx => ?_
        have hne_ij : x ≠ (i, j) := by
          intro hEq; subst hEq; simp [d'] at hx
        simp [Finsupp.single_eq_of_ne hne_ij]
      rw [hbin, one_smul] at hcomp
      rw [← hcomp]
      by_cases hmem : i ∈ a ∧ j ∈ b
      · obtain ⟨_, ε, hε⟩ := rowMinor_hasseDeriv_single_mem (F := F) hlen ha hb hmem.1 hmem.2
        rw [hε, ← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
          ← MvPolynomial.smul_eq_C_mul, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hlen' : (a.erase i).length = (b.erase j).length := by
          rw [List.length_erase_of_mem hmem.1, List.length_erase_of_mem hmem.2, hlen]
        have hd'_sum : d'.sum (fun _ v => v) = k := by
          have hadd : (d' + Finsupp.single (i, j) 1).sum (fun _ v => v) =
              d'.sum (fun _ v => v) + (Finsupp.single (i, j) 1).sum (fun _ v => v) :=
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hd_eq, hk, Finsupp.sum_single_index rfl] at hadd
          omega
        have hih := ih (a.erase i) (b.erase j) hlen' (ha.erase i) (hb.erase j) d' hd'_sum
        refine Submodule.span_mono ?_ hih
        rintro p ⟨R, C, hR, hC, hcard, rfl⟩
        refine ⟨R, C, hR.trans (fun x hx => List.mem_toFinset.2 (List.mem_of_mem_erase
          (List.mem_toFinset.1 hx))),
          hC.trans (fun y hy => List.mem_toFinset.2 (List.mem_of_mem_erase
          (List.mem_toFinset.1 hy))), hcard, rfl⟩
      · have hdeg0 : (rowMinor F a b).degreeOf (i, j) = 0 := rowMinor_degreeOf_eq_zero hmem
        have hzero : MvPolynomial.hasseDeriv (Finsupp.single (i, j) 1) (rowMinor F a b) = 0 :=
          MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := (i, j)) (by rw [hdeg0]; simp)
        rw [hzero, map_zero]
        exact Submodule.zero_mem _

/-- Exact partial derivative dimension of the `r × r` determinant:
`dim(∂_{<∞}(det_r)) = (2 * r).choose r`. -/
theorem det_partial_dim_eq (r : ℕ) :
    Module.finrank F (partialDerivSpace (genericMatrix F r).det) = (2 * r).choose r := by
  classical
  let e : Fin r × Fin r ≃ Fin (r * r) := finProdFinEquiv
  have hdet_eq : (genericMatrix F r).det =
      MvPolynomial.rename e (rowMinor F (List.finRange r) (List.finRange r)) := by
    have hrm : rowMinor F (List.finRange r) (List.finRange r) =
        (Matrix.of fun i j : Fin r =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin r × Fin r) F)).det := by
      rw [rowMinor_def]
      have hlen : (List.finRange r).length = (List.finRange r).length := rfl
      rw [dite_eq_left_of_eq_true (eq_true hlen)]
      let c : Fin (List.finRange r).length ≃ Fin r := finCongr (List.length_finRange)
      rw [← Matrix.det_submatrix_equiv_self c]
      congr 1; ext i j
      simp [c]
    rw [hrm]
    change (genericMatrix F r).det = (MvPolynomial.rename e).toRingHom _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp [genericMatrix, e]
  rw [hdet_eq, finrank_partialDerivSpace_rename_equiv e]
  apply le_antisymm
  · -- Upper bound: spanned by equal-size minors.
    have := finiteDimensional_partialDerivSpace (rowMinor F (List.finRange r) (List.finRange r))
    let I := ((Finset.univ : Finset (Fin r)).powerset ×ˢ
      (Finset.univ : Finset (Fin r)).powerset).filter
        (fun p => p.1.card = p.2.card ∧ p.1.card ≤ r)
    have hI_card : I.card = (2 * r).choose r := by
      rw [card_equal_subset_pairs Finset.univ Finset.univ r r
        (by simp) (by simp), min_self, sum_choose_sq_eq]
    let gen : (Finset (Fin r) × Finset (Fin r)) → MvPolynomial (Fin r × Fin r) F :=
      fun p => rowMinor F (p.1.sort (· ≤ ·)) (p.2.sort (· ≤ ·))
    let Sgen : Finset (MvPolynomial (Fin r × Fin r) F) := I.image gen
    have hle : partialDerivSpace (rowMinor F (List.finRange r) (List.finRange r)) ≤
        Submodule.span F (Sgen : Set (MvPolynomial (Fin r × Fin r) F)) := by
      refine Submodule.span_le.2 ?_
      rintro p ⟨d, rfl⟩
      have hmem := hasseDeriv_rowMinor_mem_span_minors (F := F)
        (List.finRange r) (List.finRange r) rfl (List.nodup_finRange r) (List.nodup_finRange r) d
      refine Submodule.span_mono ?_ hmem
      rintro q ⟨R, C, _, _, hcard, rfl⟩
      have hmemI : (R, C) ∈ I := by
        simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        exact ⟨⟨Finset.subset_univ _, Finset.subset_univ _⟩, hcard,
          (Finset.card_le_univ R).trans (by simp)⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(R, C), hmemI, rfl⟩)
    have := Module.Finite.span_of_finite F Sgen.finite_toSet
    refine (Submodule.finrank_mono hle).trans ?_
    refine (finrank_span_le_card (Sgen : Set (MvPolynomial (Fin r × Fin r) F))).trans ?_
    rw [show (Sgen : Set (MvPolynomial (Fin r × Fin r) F)).toFinset = Sgen by ext x; simp]
    exact Finset.card_image_le.trans hI_card.le
  · -- Lower bound: `rowMinor` is a 1-row bideterminant of width `r`.
    have hbid : rowMinor F (List.finRange r) (List.finRange r) =
        bidet F [List.finRange r] [List.finRange r] := by
      simp [bidet_def]
    rw [hbid]
    have hne : bidet F [List.finRange r] [List.finRange r] ≠ 0 := by
      rw [← hbid]
      exact rowMinor_ne_zero rfl (List.nodup_finRange r) (List.nodup_finRange r)
    exact bidet_partial_dim (F := F) hne List.length_finRange

/-- Helper: `evalMatLaurent L R_mat` followed by `T ↦ X` in `F⸨X⸩` equals `linSubst` by the
invertible Kronecker matrix `(L_ev ⊗ R_evᵀ)`. -/
private theorem evalMatLaurent_toLaurentSeries_eq_linSubst {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) F[T;T⁻¹]) (R_mat : Matrix (Fin m) (Fin m) F[T;T⁻¹])
    (hL : IsUnit L.det) (hR : IsUnit R_mat.det) :
    ∃ (Kmat : Matrix (Fin n × Fin m) (Fin n × Fin m) F⸨X⸩),
      IsUnit Kmat.det ∧
      ∀ (f : MvPolynomial (Fin n × Fin m) F) (q : ℤ) (g₀ : MvPolynomial (Fin n × Fin m) F),
        (∀ t : ℤ, t ≤ q → (evalMatLaurent L R_mat f).coeff t = if t = q then g₀ else 0) →
        Approximates
          (MvPolynomial.C (HahnSeries.single (-q) (1 : F)) *
            linSubst Kmat (MvPolynomial.map HahnSeries.C f)) g₀ := by
  classical
  let emb : F[T;T⁻¹] →+* F⸨X⸩ := LaurentPolynomial.toLaurentSeries
  let L' : Matrix (Fin n) (Fin n) F⸨X⸩ := emb.mapMatrix L
  let R' : Matrix (Fin m) (Fin m) F⸨X⸩ := emb.mapMatrix R_mat
  have hL' : IsUnit L'.det := by
    have : L'.det = emb L.det := (RingHom.map_det emb L).symm
    rw [this]; exact hL.map emb
  have hR' : IsUnit R'.det := by
    have : R'.det = emb R_mat.det := (RingHom.map_det emb R_mat).symm
    rw [this]; exact hR.map emb
  let Kmat : Matrix (Fin n × Fin m) (Fin n × Fin m) F⸨X⸩ :=
    Matrix.of fun ij ab => L' ij.1 ab.1 * R' ab.2 ij.2
  let Kinv : Matrix (Fin n × Fin m) (Fin n × Fin m) F⸨X⸩ :=
    Matrix.of fun ab kl => L'⁻¹ ab.1 kl.1 * R'⁻¹ kl.2 ab.2
  have hKinv : Kmat * Kinv = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hfact : (∑ a : Fin n, ∑ b : Fin m, Kmat (i, j) (a, b) * Kinv (a, b) (k, l)) =
        (∑ a : Fin n, L' i a * L'⁻¹ a k) * (∑ b : Fin m, R'⁻¹ l b * R' b j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Kmat, Kinv, Matrix.of_apply]; ring
    rw [hfact, ← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_nonsing_inv L' hL',
      Matrix.nonsing_inv_mul R' hR']
    simp only [Matrix.one_apply, Prod.ext_iff]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, eq_comm]
  have hK_unit : IsUnit Kmat.det := by
    have hdet : Kmat.det * Kinv.det = 1 := by rw [← Matrix.det_mul, hKinv, Matrix.det_one]
    exact isUnit_iff_exists_inv.2 ⟨Kinv.det, hdet⟩
  refine ⟨Kmat, hK_unit, fun f q g₀ happrox => ?_⟩
  let ψ : (MvPolynomial (Fin n × Fin m) F)[T;T⁻¹] →+* MvPolynomial (Fin n × Fin m) F⸨X⸩ :=
    AddMonoidAlgebra.liftNCRingHom
      (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))
      { toFun := fun z : Multiplicative ℤ =>
          MvPolynomial.C (HahnSeries.single (Multiplicative.toAdd z) (1 : F))
        map_one' := by
          rw [toAdd_one, ← HahnSeries.C_apply, map_one, map_one]
        map_mul' := fun a b => by
          simp only [toAdd_mul, ← map_mul, HahnSeries.single_mul_single, one_mul] }
      (fun _ _ => Commute.all _ _)
  have hψ_C : ∀ p : MvPolynomial (Fin n × Fin m) F,
      ψ (LaurentPolynomial.C p) = MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) p := fun p => by
    dsimp only [ψ]
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (0 : ℤ) p) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp
  have hψ_scalar : ∀ (p : F[T;T⁻¹]),
      ψ (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (σ := Fin n × Fin m)) p) =
        MvPolynomial.C (emb p) := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | C_mul_T z c =>
      have hCT : LaurentPolynomial.C c * LaurentPolynomial.T z =
          AddMonoidAlgebra.single z c := by
        change AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single z 1 = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      have hs1 : AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (σ := Fin n × Fin m))
          (LaurentPolynomial.C c * LaurentPolynomial.T z) =
          AddMonoidAlgebra.single z (MvPolynomial.C c) := by
        rw [hCT, AddMonoidAlgebra.mapRingHom_single]
      have hemb_CT : emb (LaurentPolynomial.C c * LaurentPolynomial.T z) =
          HahnSeries.single z c := by
        ext t
        rw [hCT]
        change (LaurentPolynomial.toLaurentSeries (AddMonoidAlgebra.single z c)).coeff t = _
        rw [LaurentPolynomial.coeff_toLaurentSeries, HahnSeries.coeff_single]
        change (Finsupp.single z c) t = _
        by_cases ht : t = z
        · subst ht; simp
        · rw [Finsupp.single_eq_of_ne ht]; simp [ht]
      rw [hs1, hemb_CT]
      dsimp only [ψ]
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.map_C, ← map_mul,
        HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add]
      rfl
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  have hψ_eval : linSubst Kmat (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) =
      ψ (evalMatLaurent L R_mat f) := by
    have hhom : (linSubst Kmat).toRingHom.comp (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)) =
        ψ.comp (evalMatLaurent L R_mat) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, linSubst_def, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          evalMatLaurent_def, MvPolynomial.eval₂Hom_C, hψ_C]
      · rintro ⟨i, j⟩
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, linSubst_def, MvPolynomial.aeval_X, Fintype.sum_prod_type,
          Kmat, Matrix.of_apply, evalMatLaurent_def, MvPolynomial.eval₂Hom_X', map_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul ψ, hψ_C, hψ_scalar, MvPolynomial.map_X, map_mul emb]
        simp only [L', R', RingHom.mapMatrix_apply, Matrix.map_apply, map_mul]
        ring
    exact congrArg (fun φ => φ f) hhom
  rw [hψ_eval]
  have hψ_as_sum : ∀ s : (MvPolynomial (Fin n × Fin m) F)[T;T⁻¹],
      ψ s = ∑ j ∈ s.coeff.support, MvPolynomial.C (HahnSeries.single j (1 : F)) *
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (s.coeff j) := fun s => by
    change (s.coeff.sum fun j a =>
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) a *
          MvPolynomial.C (HahnSeries.single j (1 : F))) = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hψ_as_sum]
  intro e t ht
  simp only [Finset.mul_sum]
  have hterm : ∀ j : ℤ,
      ((MvPolynomial.C (HahnSeries.single (-q) (1 : F)) *
          (MvPolynomial.C (HahnSeries.single j (1 : F)) *
            MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
              ((evalMatLaurent L R_mat f).coeff j))).coeff e).coeff t =
        if t = j - q then ((evalMatLaurent L R_mat f).coeff j).coeff e else 0 := fun j => by
    rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, HahnSeries.C_apply,
      HahnSeries.single_mul_single, one_mul, add_zero, show -q + j = j - q by omega]
    by_cases h : t = j - q
    · subst h; simp
    · simp [h, HahnSeries.coeff_single_of_ne h]
  rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum]
  simp_rw [hterm]
  by_cases hmem : q + t ∈ (evalMatLaurent L R_mat f).coeff.support
  · rw [Finset.sum_eq_single (q + t)]
    · have hsub : q + t - q = t := by omega
      rw [hsub]
      simp only [↓reduceIte]
      rw [happrox (q + t) (by omega)]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hne : q + t ≠ q := by omega
        simp [ht0, hne]
    · intro j _ hjne
      have : t ≠ j - q := by omega
      simp [this]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have hc0 : (evalMatLaurent L R_mat f).coeff (q + t) = 0 :=
        Finsupp.notMem_support_iff.1 hmem
      have h1 := happrox (q + t) (by omega)
      rw [hc0] at h1
      by_cases ht0 : t = 0
      · subst ht0
        simp only [add_zero, ↓reduceIte] at h1 ⊢
        rw [← h1]
        simp
      · simp [ht0]
    · intro j hj
      have : t ≠ j - q := fun h => hmem (by rw [show q + t = j by omega]; exact hj)
      simp [this]

/-- Helper: any canonical bideterminant `bidet F (canonTab n σ) (canonTab m σ)` with row lengths
`≤ min n m` is nonzero. -/
private theorem canonBidet_ne_zero {n m : ℕ} {σ : List ℕ}
    (hle_min : ∀ x ∈ σ, x ≤ min n m) :
    bidet F (canonTab n σ) (canonTab m σ) ≠ 0 := by
  intro h0
  have hd := congrArg (diagEval F n m (min n m)) h0
  rw [map_zero, diagEval_canonBidet (min_le_left n m) (min_le_right n m) hle_min] at hd
  have hcoeff := congrArg
    (fun w : MvPolynomial (Fin (min n m)) F => w.coeff (conjVec (min n m) σ)) hd
  simp at hcoeff

/-- **Theorem `thm:pd lb`** (general field):
for every nonzero `f ∈ determinantalIdeal F n m r`,
`dim(∂_{<∞}(f)) ≥ (2 * r).choose r = dim(∂_{<∞}(det_r))`. -/
theorem determinantalIdeal_partial_dim_lb {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0) :
    (2 * r).choose r ≤ Module.finrank F (partialDerivSpace f) ∧
      (2 * r).choose r = Module.finrank F (partialDerivSpace (genericMatrix F r).det) := by
  refine ⟨?_, (det_partial_dim_eq r).symm⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, Nat.choose_self]
    have := finiteDimensional_partialDerivSpace f
    have hmem : f ∈ partialDerivSpace f :=
      Submodule.subset_span ⟨0, by simp⟩
    have hnt : Nontrivial (partialDerivSpace f) := ⟨⟨⟨f, hmem⟩, 0, fun h =>
      hf_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  · obtain ⟨L, R_mat, q, α, σ, hL, hR, hα, _hpart, hle_min, hr_le, happrox⟩ :=
      reduction_to_single_bideterminant hf_mem hf_ne
    cases σ with
    | nil => simp at hr_le; omega
    | cons s₀ σ' =>
      have hs₀ : r ≤ s₀ := by simpa using hr_le
      have hhead : ∃ (r₀ : List (Fin n)) (S' : List (List (Fin n)))
          (c₀ : List (Fin m)) (T' : List (List (Fin m))),
          canonTab n (s₀ :: σ') = r₀ :: S' ∧ canonTab m (s₀ :: σ') = c₀ :: T' ∧
          r₀.length = s₀ := by
        refine ⟨(canonTab n (s₀ :: σ')).head (by simp [canonTab_def]),
          (canonTab n (s₀ :: σ')).tail,
          (canonTab m (s₀ :: σ')).head (by simp [canonTab_def]),
          (canonTab m (s₀ :: σ')).tail, ?_, ?_, ?_⟩
        · exact (List.cons_head_tail _).symm
        · exact (List.cons_head_tail _).symm
        · have hs₀_le : s₀ ≤ n := (hle_min s₀ (List.mem_cons_self ..)).trans (min_le_left n m)
          simp [canonTab_def, hs₀_le]
      rcases hhead with ⟨r₀, S', c₀, T', hSn, hTm, hr₀_len⟩
      have hbid_ne : bidet F (canonTab n (s₀ :: σ')) (canonTab m (s₀ :: σ')) ≠ 0 :=
        canonBidet_ne_zero hle_min
      have hstep1 : (2 * r).choose r ≤ (2 * s₀).choose s₀ := by
        have hmono : ∀ a b : ℕ, a ≤ b → (2 * a).choose a ≤ (2 * b).choose b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | @step k _ ih =>
            refine ih.trans ?_
            rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.choose_succ_succ,
              Nat.choose_succ_succ]
            omega
        exact hmono r s₀ hs₀
      have hstep2 : (2 * s₀).choose s₀ ≤
          Module.finrank F (partialDerivSpace (MvPolynomial.C α *
            bidet F (canonTab n (s₀ :: σ')) (canonTab m (s₀ :: σ')))) := by
        rw [partialDerivSpace_C_mul hα, hSn, hTm]
        exact bidet_partial_dim (F := F) (hSn ▸ hTm ▸ hbid_ne) hr₀_len
      obtain ⟨Kmat, hK_unit, hK_app⟩ :=
        evalMatLaurent_toLaurentSeries_eq_linSubst (F := F) L R_mat hL hR
      have happ := hK_app f q
        (MvPolynomial.C α * bidet F (canonTab n (s₀ :: σ')) (canonTab m (s₀ :: σ'))) happrox
      have hstep3 := finrank_partialDerivSpace_le_of_approximates happ
      have hsq_ne : (HahnSeries.single (-q) (1 : F) : F⸨X⸩) ≠ 0 := by
        intro h0
        have := congrArg (fun s : F⸨X⸩ => s.coeff (-q)) h0
        simp at this
      rw [partialDerivSpace_C_mul hsq_ne,
        finrank_partialDerivSpace_linearTransform_eq hK_unit] at hstep3
      have hstep4 : Module.finrank F⸨X⸩
          (partialDerivSpace (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f)) ≤
          Module.finrank F (partialDerivSpace f) := by
        let d := max f.totalDegree (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f).totalDegree
        rw [← partialDerivSpaceLe_eq_partialDerivSpace (le_max_right _ _),
          ← partialDerivSpaceLe_eq_partialDerivSpace (le_max_left _ _)]
        exact finrank_partialDerivSpaceLe_map_C_le d f
      exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- **Theorem `thm:pd lb`** (characteristic zero, bounded order):
for every nonzero `f ∈ determinantalIdeal F n m r` and every `d : ℕ`,
`dim(∂_{\le d}(f)) ≥ ∑_{i=0}^d (r.choose i)^2`. -/
theorem determinantalIdeal_partial_dim_le_lb_charZero [CharZero F] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), r.choose i ^ 2 ≤
      Module.finrank F (partialDerivSpaceLe d f) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hsum1 : ∑ i ∈ Finset.range (d + 1), (0 : ℕ).choose i ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        cases i with
        | zero => exact absurd rfl hi0
        | succ k => simp
      · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos d)) h
    rw [hsum1]
    have := finiteDimensional_partialDerivSpaceLe d f
    have hmem : f ∈ partialDerivSpaceLe d f :=
      Submodule.subset_span ⟨0, by simp, by simp⟩
    have hnt : Nontrivial (partialDerivSpaceLe d f) := ⟨⟨⟨f, hmem⟩, 0, fun h =>
      hf_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  · obtain ⟨L, R_mat, q, α, σ, hL, hR, hα, _hpart, hle_min, hr_le, happrox⟩ :=
      reduction_to_single_bideterminant hf_mem hf_ne
    cases σ with
    | nil => simp at hr_le; omega
    | cons s₀ σ' =>
      have hs₀ : r ≤ s₀ := by simpa using hr_le
      have hhead : ∃ (r₀ : List (Fin n)) (S' : List (List (Fin n)))
          (c₀ : List (Fin m)) (T' : List (List (Fin m))),
          canonTab n (s₀ :: σ') = r₀ :: S' ∧ canonTab m (s₀ :: σ') = c₀ :: T' ∧
          r₀.length = s₀ := by
        refine ⟨(canonTab n (s₀ :: σ')).head (by simp [canonTab_def]),
          (canonTab n (s₀ :: σ')).tail,
          (canonTab m (s₀ :: σ')).head (by simp [canonTab_def]),
          (canonTab m (s₀ :: σ')).tail, ?_, ?_, ?_⟩
        · exact (List.cons_head_tail _).symm
        · exact (List.cons_head_tail _).symm
        · have hs₀_le : s₀ ≤ n := (hle_min s₀ (List.mem_cons_self ..)).trans (min_le_left n m)
          simp [canonTab_def, hs₀_le]
      rcases hhead with ⟨r₀, S', c₀, T', hSn, hTm, hr₀_len⟩
      have hbid_ne : bidet F (canonTab n (s₀ :: σ')) (canonTab m (s₀ :: σ')) ≠ 0 :=
        canonBidet_ne_zero hle_min
      have hstep1 : ∑ i ∈ Finset.range (d + 1), r.choose i ^ 2 ≤
          ∑ i ∈ Finset.range (d + 1), s₀.choose i ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (Nat.choose_le_choose i hs₀) 2
      have hstep2 : ∑ i ∈ Finset.range (d + 1), s₀.choose i ^ 2 ≤
          Module.finrank F (partialDerivSpaceLe d (MvPolynomial.C α *
            bidet F (canonTab n (s₀ :: σ')) (canonTab m (s₀ :: σ')))) := by
        rw [partialDerivSpaceLe_C_mul hα, hSn, hTm]
        exact bidet_partial_dim_le_charZero (F := F) (hSn ▸ hTm ▸ hbid_ne) hr₀_len d
      obtain ⟨Kmat, hK_unit, hK_app⟩ :=
        evalMatLaurent_toLaurentSeries_eq_linSubst (F := F) L R_mat hL hR
      have happ := hK_app f q
        (MvPolynomial.C α * bidet F (canonTab n (s₀ :: σ')) (canonTab m (s₀ :: σ'))) happrox
      have hstep3 := finrank_partialDerivSpaceLe_le_of_approximates (d := d) happ
      have hsq_ne : (HahnSeries.single (-q) (1 : F) : F⸨X⸩) ≠ 0 := by
        intro h0
        have := congrArg (fun s : F⸨X⸩ => s.coeff (-q)) h0
        simp at this
      rw [partialDerivSpaceLe_C_mul hsq_ne,
        finrank_partialDerivSpaceLe_linearTransform_eq hK_unit] at hstep3
      have hstep4 := finrank_partialDerivSpaceLe_map_C_le d f
      exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

end DeterminantalPartials

end Papers.arxiv_2112_00792
