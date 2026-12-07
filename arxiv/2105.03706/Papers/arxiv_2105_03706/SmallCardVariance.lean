module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2105_03706.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2105_03706.GaussianCdf

/-!
# Disjoint-Multiset Variance Bounds and Small-Variance $B_k[1]$ Upper Bound

This module establishes the disjoint-multiset pair variance upper bound and its combination with
the discrete uniformization (bathtub) lower bound when `intVariance A / n^2 < π / 24` and
`k^(5/3) ≤ |A|` for $B_k[1]$ subsets `A ⊆ {1, ..., n}` (`arXiv:2105.03706v2`, Section 2):

1. **Permutation-symmetry covariance identity and second-moment upper bound**:
   `sum_disjointMultisetPairs_diff_sub_sq_le` bounds
   `∑ M ∈ disjointMultisetPairs A p q, (disjointMultisetPairDiff M - (p - q) * intMean A)^2`
   by `|D| * (k + 8 * k^2 / |A|) * intVariance A` whenever `p + q = k` and `2 * k ≤ |A|`, via
   `Equiv.swap`-invariance of the coordinate-difference covariance matrix on `↥A` and a one-step
   counting inequality `(A.card - q) * |D_{r-1, q}| ≤ r * |D_{r, q}|`.
2. **Small-variance upper bound in the mid-cardinality regime**:
   `card_pow_le_normal_upper_bound_one_of_mid_delta_lt` combines
   `mul_div_twelve_le_sum_sq_sub_of_fiber_le`, `injOn_disjointMultisetPairDiff`, and
   `sum_disjointMultisetPairs_diff_sub_sq_le` to derive the normal-approximation upper bound for
   `10^12 ≤ k`, `k^(5/3) ≤ |A|`, and `intVariance A / n^2 < π / 24`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_03706.sum_disjointMultisetPairs_diff_sub_sq_le`
* `Papers.arxiv_2105_03706.card_pow_le_normal_upper_bound_one_of_mid_delta_lt`

## Source correspondence

* Section 2 (Theorem 2.3, Theorem 1.6 in `main.tex`, lines 178–199,
  283–285): `sum_disjointMultisetPairs_diff_sub_sq_le` and
  `card_pow_le_normal_upper_bound_one_of_mid_delta_lt`.
-/

public section

namespace Papers.arxiv_2105_03706

open scoped BigOperators

/-! ### 1. Multiset-Counting Identities and Permutation-Symmetry Covariance Expansion -/

private lemma multiset_sum_map_real {α : Type*} [Fintype α] [DecidableEq α]
    (s : Multiset α) (f : α → ℝ) : (s.map f).sum = ∑ a : α, (s.count a : ℝ) * f a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hcnt : ∀ a : α, ((Multiset.count a (x ::ₘ s) : ℕ) : ℝ) * f a =
        ((s.count a : ℝ) * f a) + (if a = x then f a else 0) := fun a ↦ by
      rw [Multiset.count_cons]; by_cases h : a = x
      · simp [h]; ring
      · simp [h]
    simp_rw [hcnt, Finset.sum_add_distrib]; simp [add_comm]

private lemma sum_multiset_count_coe {α : Type*} [Fintype α] [DecidableEq α]
    (s : Multiset α) : ∑ a : α, s.count a = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have hcnt : ∀ a : α, Multiset.count a (x ::ₘ s) = s.count a + (if a = x then 1 else 0) :=
      fun a ↦ by rw [Multiset.count_cons]
    simp_rw [hcnt, Finset.sum_add_distrib, ih, Multiset.card_cons, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private lemma sum_coe_sub_intMean_eq_zero {A : Finset ℤ} (hA : A.Nonempty) :
    ∑ a : ↥A, ((a : ℝ) - intMean A) = 0 := by
  have hsum : ∑ a : ↥A, (a : ℝ) = ∑ a ∈ A, (a : ℝ) := by
    simpa using (Finset.sum_coe_sort A (fun x : ℤ ↦ (x : ℝ)))
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, intMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_pos.ne'), sub_self]

private lemma sum_coe_sub_intMean_sq (A : Finset ℤ) :
    ∑ a : ↥A, ((a : ℝ) - intMean A) ^ 2 = (A.card : ℝ) * intVariance A := by
  have hsum : ∑ a : ↥A, ((a : ℝ) - intMean A) ^ 2 = ∑ a ∈ A, ((a : ℝ) - intMean A) ^ 2 := by
    simpa using (Finset.sum_coe_sort A (fun x : ℤ ↦ ((x : ℝ) - intMean A) ^ 2))
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [hsum, intVariance_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_pos.ne')]

private lemma disjointMultisetPairDiff_sub_eq_sum {p q : ℕ} {A : Finset ℤ}
    (M : Sym ↥A p × Sym ↥A q) :
    (disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A =
      ∑ a : ↥A, (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) *
        ((a : ℝ) - intMean A) := by
  classical
  have hdiff : (disjointMultisetPairDiff M : ℝ) =
      ((M.1 : Multiset ↥A).map (fun a : ↥A ↦ (a : ℝ))).sum -
        ((M.2 : Multiset ↥A).map (fun a : ↥A ↦ (a : ℝ))).sum := by
    rw [disjointMultisetPairDiff_def]; push_cast; simp [Multiset.map_map]
  have hp : (p : ℝ) = ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) := by
    exact_mod_cast ((sum_multiset_count_coe (M.1 : Multiset ↥A)).trans Sym.card_coe).symm
  have hq : (q : ℝ) = ∑ a : ↥A, ((M.2 : Multiset ↥A).count a : ℝ) := by
    exact_mod_cast ((sum_multiset_count_coe (M.2 : Multiset ↥A)).trans Sym.card_coe).symm
  rw [hdiff, multiset_sum_map_real, multiset_sum_map_real, hp, hq, sub_mul, Finset.sum_mul,
    Finset.sum_mul]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private noncomputable def pairDiffCov (A : Finset ℤ) (p q : ℕ) (a b : ↥A) : ℝ :=
  ∑ M ∈ disjointMultisetPairs A p q,
    (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) *
      (((M.1 : Multiset ↥A).count b : ℝ) - ((M.2 : Multiset ↥A).count b : ℝ))

private lemma multiset_count_map_perm {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : Multiset α) (c : α) : (s.map σ).count (σ c) = s.count c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih => rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]; simp

private lemma pairDiffCov_perm (A : Finset ℤ) (p q : ℕ) (σ : Equiv.Perm ↥A) (a b : ↥A) :
    pairDiffCov A p q (σ a) (σ b) = pairDiffCov A p q a b := by
  classical
  let φ : Sym ↥A p × Sym ↥A q ≃ Sym ↥A p × Sym ↥A q :=
    { toFun := fun M ↦ (Sym.map σ M.1, Sym.map σ M.2)
      invFun := fun M ↦ (Sym.map σ.symm M.1, Sym.map σ.symm M.2)
      left_inv := fun M ↦ Prod.ext
        (by dsimp; rw [Sym.map_map]; simp) (by dsimp; rw [Sym.map_map]; simp)
      right_inv := fun M ↦ Prod.ext
        (by dsimp; rw [Sym.map_map]; simp) (by dsimp; rw [Sym.map_map]; simp) }
  have hmem : ∀ M, M ∈ disjointMultisetPairs A p q ↔ φ M ∈ disjointMultisetPairs A p q := by
    intro M
    simp only [mem_disjointMultisetPairs, Finset.disjoint_left, Multiset.mem_toFinset, Sym.mem_coe]
    constructor
    · rintro hdisj y hy1 hy2
      obtain ⟨x₁, hx1, rfl⟩ := Sym.mem_map.mp hy1
      obtain ⟨x₂, hx2, hx2eq⟩ := Sym.mem_map.mp hy2
      exact hdisj hx1 (σ.injective hx2eq ▸ hx2)
    · exact fun hdisj x hx1 hx2 ↦
        hdisj (Sym.mem_map.mpr ⟨x, hx1, rfl⟩) (Sym.mem_map.mpr ⟨x, hx2, rfl⟩)
  have hφ1 (M : Sym ↥A p × Sym ↥A q) : (φ M).1 = Sym.map σ M.1 := rfl
  have hφ2 (M : Sym ↥A p × Sym ↥A q) : (φ M).2 = Sym.map σ M.2 := rfl
  have hc1 : ∀ r (S : Sym ↥A r) (c : ↥A),
      ((Sym.map σ S : Sym ↥A r) : Multiset ↥A).count (σ c) = (S : Multiset ↥A).count c :=
    fun r S c ↦ by rw [Sym.coe_map, multiset_count_map_perm]
  dsimp only [pairDiffCov]; symm
  refine Finset.sum_bij (fun M _ ↦ φ M) (fun M hM ↦ (hmem M).mp hM)
    (fun M₁ _ M₂ _ h ↦ φ.injective h)
    (fun M hM ↦ ⟨φ.symm M, (hmem (φ.symm M)).mpr (by simpa using hM), φ.apply_symm_apply M⟩)
    (fun M _ ↦ by rw [hφ1, hφ2, hc1, hc1, hc1, hc1])

private lemma pairDiffCov_diag (A : Finset ℤ) (p q : ℕ) (a b : ↥A) :
    pairDiffCov A p q a a = pairDiffCov A p q b b := by
  simpa using (pairDiffCov_perm A p q (Equiv.swap a b) a a).symm

private lemma pairDiffCov_off (A : Finset ℤ) (p q : ℕ) {a₁ b₁ a₂ b₂ : ↥A}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) : pairDiffCov A p q a₁ b₁ = pairDiffCov A p q a₂ b₂ := by
  let τ : Equiv.Perm ↥A := Equiv.swap a₁ a₂
  let σ : Equiv.Perm ↥A := τ.trans (Equiv.swap (τ b₁) b₂)
  have hτ_ne : τ b₁ ≠ a₂ := by simpa [τ] using τ.injective.ne h₁.symm
  have hσa : σ a₁ = a₂ := by
    dsimp only [σ, τ]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτ_ne.symm h₂
  have hσb : σ b₁ = b₂ := by dsimp only [σ]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have h := pairDiffCov_perm A p q σ a₁ b₁; rw [hσa, hσb] at h; exact h.symm

private lemma sum_disjointMultisetPairs_diff_sub_sq_eq {p q : ℕ} {A : Finset ℤ}
    (hA2 : 2 ≤ A.card) :
    ((A.card : ℝ) - 1) * ∑ M ∈ disjointMultisetPairs A p q,
        ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2 =
      ((A.card : ℝ) * ∑ M ∈ disjointMultisetPairs A p q, ∑ a : ↥A,
            (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) ^ 2 -
          ((disjointMultisetPairs A p q).card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2) *
        intVariance A := by
  classical
  set D := disjointMultisetPairs A p q
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_univ : 1 < (Finset.univ : Finset ↥A).card := by
    rw [Finset.card_univ, Fintype.card_coe]; exact hA2
  obtain ⟨a₀, b₀, _, _, hab⟩ := Finset.one_lt_card_iff.mp hcard_univ
  let cDiag := pairDiffCov A p q a₀ a₀
  let cOff := pairDiffCov A p q a₀ b₀
  have hcov_eq : ∀ a b : ↥A,
      pairDiffCov A p q a b = cOff + if a = b then cDiag - cOff else 0 := fun a b ↦ by
    by_cases heq : a = b
    · subst heq; simp [cDiag, pairDiffCov_diag A p q a a₀]
    · simp [heq, cOff, pairDiffCov_off A p q heq hab]
  let w : Sym ↥A p × Sym ↥A q → ↥A → ℝ := fun M a ↦
    ((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)
  let x : ↥A → ℝ := fun a ↦ (a : ℝ) - intMean A
  have hvar_expand :
      ∑ M ∈ D, ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2 =
        (cDiag - cOff) * ((A.card : ℝ) * intVariance A) := by
    calc ∑ M ∈ D, ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2
        = ∑ M ∈ D, (∑ a : ↥A, w M a * x a) ^ 2 :=
          Finset.sum_congr rfl fun M _ ↦ by rw [disjointMultisetPairDiff_sub_eq_sum]
      _ = ∑ a : ↥A, ∑ b : ↥A, pairDiffCov A p q a b * (x a * x b) := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only [pairDiffCov, D]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun M _ ↦ by ring
      _ = ∑ a : ↥A, ∑ b : ↥A,
            (cOff * (x a * x b) + (if a = b then (cDiag - cOff) * x a ^ 2 else 0)) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [hcov_eq a b]; by_cases heq : a = b
            · simp [heq]; ring
            · simp [heq]
      _ = cOff * ((∑ a : ↥A, x a) * (∑ b : ↥A, x b)) + (cDiag - cOff) * ∑ a : ↥A, x a ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (cDiag - cOff) * ((A.card : ℝ) * intVariance A) := by
          rw [sum_coe_sub_intMean_eq_zero hAne, sum_coe_sub_intMean_sq]; ring
  have hm_diag : (A.card : ℝ) * cDiag = ∑ M ∈ D, ∑ a : ↥A, w M a ^ 2 := by
    calc (A.card : ℝ) * cDiag = ∑ a : ↥A, pairDiffCov A p q a a := by
          dsimp only [cDiag]
          simp_rw [fun a ↦ pairDiffCov_diag A p q a a₀, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]
      _ = ∑ M ∈ D, ∑ a : ↥A, w M a ^ 2 := by
          dsimp only [pairDiffCov, D]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hcov_total : (A.card : ℝ) * cDiag + (A.card : ℝ) * ((A.card : ℝ) - 1) * cOff =
      (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 := by
    have hlhs : ∑ a : ↥A, ∑ b : ↥A, pairDiffCov A p q a b =
        (A.card : ℝ) * cDiag + (A.card : ℝ) * ((A.card : ℝ) - 1) * cOff := by
      simp_rw [hcov_eq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    have hw_sum : ∀ M : Sym ↥A p × Sym ↥A q, ∑ a : ↥A, w M a = (p : ℝ) - (q : ℝ) := fun M ↦ by
      have hp : ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) = (p : ℝ) := by
        exact_mod_cast (sum_multiset_count_coe (M.1 : Multiset ↥A)).trans Sym.card_coe
      have hq : ∑ a : ↥A, ((M.2 : Multiset ↥A).count a : ℝ) = (q : ℝ) := by
        exact_mod_cast (sum_multiset_count_coe (M.2 : Multiset ↥A)).trans Sym.card_coe
      dsimp only [w]; rw [Finset.sum_sub_distrib, hp, hq]
    have hrhs : ∑ a : ↥A, ∑ b : ↥A, pairDiffCov A p q a b =
        (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 := by
      calc ∑ a : ↥A, ∑ b : ↥A, pairDiffCov A p q a b
          = ∑ a : ↥A, ∑ M ∈ D, ∑ b : ↥A, w M a * w M b :=
            Finset.sum_congr rfl fun a _ ↦ by dsimp only [pairDiffCov, D]; exact Finset.sum_comm
        _ = ∑ M ∈ D, ∑ a : ↥A, ∑ b : ↥A, w M a * w M b := Finset.sum_comm
        _ = ∑ M ∈ D, (∑ a : ↥A, w M a) ^ 2 := Finset.sum_congr rfl fun M _ ↦ by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
        _ = (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 := by
            simp_rw [hw_sum, Finset.sum_const, nsmul_eq_mul]
    rw [← hlhs, hrhs]
  rw [hvar_expand, show ((A.card : ℝ) - 1) * ((cDiag - cOff) * ((A.card : ℝ) * intVariance A)) =
      (((A.card : ℝ) - 1) * ((cDiag - cOff) * (A.card : ℝ))) * intVariance A by ring,
    show ((A.card : ℝ) - 1) * ((cDiag - cOff) * (A.card : ℝ)) =
      (A.card : ℝ) * ((A.card : ℝ) * cDiag) - (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 by
        rw [← hcov_total]; ring,
    hm_diag]

/-! ### 2. Second-Moment Bound on Coordinate Multiplicities -/

private lemma card_disjointMultisetPairs_sub_one_mul_le {A : Finset ℤ} {r q : ℕ} (hr : 1 ≤ r) :
    (A.card - q) * (disjointMultisetPairs A (r - 1) q).card ≤
      r * (disjointMultisetPairs A r q).card := by
  classical
  let S : Finset (Σ _ : Sym ↥A (r - 1) × Sym ↥A q, ↥A) :=
    (disjointMultisetPairs A (r - 1) q).sigma fun M' ↦ Finset.univ \ (M'.2 : Multiset ↥A).toFinset
  have hS_lo : (A.card - q) * (disjointMultisetPairs A (r - 1) q).card ≤ S.card := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun M' _ ↦ ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
    have hq_le : (M'.2 : Multiset ↥A).toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans (by rw [Sym.card_coe])
    omega
  let f : (Σ _ : Sym ↥A (r - 1) × Sym ↥A q, ↥A) → Sym ↥A r × Sym ↥A q := fun x ↦
    (⟨x.2 ::ₘ (x.1.1 : Multiset ↥A), by rw [Multiset.card_cons, Sym.card_coe]; omega⟩, x.1.2)
  have hf_mem : ∀ x ∈ S, f x ∈ disjointMultisetPairs A r q := by
    rintro ⟨⟨M₁', M₂⟩, y⟩ hx
    obtain ⟨hM', hy⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hy
    rw [mem_disjointMultisetPairs, Finset.disjoint_left] at hM' ⊢
    intro a ha ha2
    rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp ha) with rfl | ha1
    · exact hy.2 (Multiset.mem_toFinset.mp ha2)
    · exact hM' (Multiset.mem_toFinset.mpr ha1) ha2
  have hS_hi : S.card ≤ r * (disjointMultisetPairs A r q).card := by
    rw [Finset.card_eq_sum_card_fiberwise hf_mem, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    calc (S.filter fun x ↦ f x = M).card
        ≤ (M.1 : Multiset ↥A).toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x ↦ x.2) (fun x hx ↦ ?_)
            (fun x₁ h1 x₂ h2 hy ↦ ?_)
          · obtain ⟨⟨M₁', _⟩, y⟩ := x
            have hM1 : y ::ₘ (M₁' : Multiset ↥A) = (M.1 : Multiset ↥A) :=
              congrArg Sym.toMultiset (Prod.ext_iff.mp (Finset.mem_filter.mp hx).2).1
            rw [Finset.mem_coe, Multiset.mem_toFinset, ← hM1]; exact Multiset.mem_cons_self y _
          · obtain ⟨⟨M₁₁, M₁₂⟩, y₁⟩ := x₁; obtain ⟨⟨M₂₁, M₂₂⟩, y₂⟩ := x₂
            dsimp only at hy; subst hy
            have heq1 := (Finset.mem_filter.mp h1).2; have heq2 := (Finset.mem_filter.mp h2).2
            have h2eq : M₁₂ = M₂₂ := (Prod.ext_iff.mp heq1).2.trans (Prod.ext_iff.mp heq2).2.symm
            have h1m : y₁ ::ₘ (M₁₁ : Multiset ↥A) = y₁ ::ₘ (M₂₁ : Multiset ↥A) :=
              (congrArg Sym.toMultiset (Prod.ext_iff.mp heq1).1).trans
                (congrArg Sym.toMultiset (Prod.ext_iff.mp heq2).1).symm
            have h1eq : M₁₁ = M₂₁ := Sym.ext ((Multiset.cons_inj_right y₁).mp h1m)
            subst h1eq h2eq; rfl
      _ ≤ (M.1 : Multiset ↥A).card := Multiset.toFinset_card_le _
      _ = r := Sym.card_coe
  exact hS_lo.trans hS_hi

private lemma card_disjointMultisetPairs_sub_mul_pow_le {A : Finset ℤ} {p q i : ℕ}
    (hi : i + 2 ≤ p) :
    (A.card - q) ^ (i + 2) * (disjointMultisetPairs A (p - (i + 2)) q).card ≤
      p * (p - 1) * p ^ i * (disjointMultisetPairs A p q).card := by
  induction i with
  | zero =>
    have h1 := card_disjointMultisetPairs_sub_one_mul_le (A := A) (r := p - 1) (q := q) (by omega)
    have h2 := card_disjointMultisetPairs_sub_one_mul_le (A := A) (r := p) (q := q) (by omega)
    rw [show p - 1 - 1 = p - 2 by omega] at h1
    calc (A.card - q) ^ (0 + 2) * (disjointMultisetPairs A (p - (0 + 2)) q).card
        = (A.card - q) * ((A.card - q) * (disjointMultisetPairs A (p - 2) q).card) := by ring
      _ ≤ (p - 1) * ((A.card - q) * (disjointMultisetPairs A (p - 1) q).card) :=
          (Nat.mul_le_mul_left (A.card - q) h1).trans_eq (by ring)
      _ ≤ p * (p - 1) * p ^ 0 * (disjointMultisetPairs A p q).card :=
          (Nat.mul_le_mul_left (p - 1) h2).trans_eq (by ring)
  | succ i ih =>
    have hstep := card_disjointMultisetPairs_sub_one_mul_le (A := A)
      (r := p - (i + 2)) (q := q) (by omega)
    rw [show p - (i + 2) - 1 = p - (i + 1 + 2) by omega] at hstep
    have hstep' := hstep.trans (Nat.mul_le_mul_right _ (Nat.sub_le p (i + 2)))
    calc (A.card - q) ^ (i + 1 + 2) * (disjointMultisetPairs A (p - (i + 1 + 2)) q).card
        = (A.card - q) ^ (i + 2) *
            ((A.card - q) * (disjointMultisetPairs A (p - (i + 1 + 2)) q).card) := by ring
      _ ≤ p * ((A.card - q) ^ (i + 2) * (disjointMultisetPairs A (p - (i + 2)) q).card) :=
          (Nat.mul_le_mul_left ((A.card - q) ^ (i + 2)) hstep').trans_eq (by ring)
      _ ≤ p * (p * (p - 1) * p ^ i * (disjointMultisetPairs A p q).card) :=
          Nat.mul_le_mul_left _ (ih (by omega))
      _ = p * (p - 1) * p ^ (i + 1) * (disjointMultisetPairs A p q).card := by ring

private lemma nat_sq_eq_add_sum_Icc (u p : ℕ) (hu : u ≤ p) :
    (u : ℝ) ^ 2 = (u : ℝ) +
      ∑ j ∈ Finset.Icc 2 p, 2 * ((j : ℝ) - 1) * (if j ≤ u then (1 : ℝ) else 0) := by
  induction u with
  | zero => simp
  | @succ u ih =>
    have hstep : ∀ j ∈ Finset.Icc 2 p,
        2 * ((j : ℝ) - 1) * (if j ≤ u + 1 then (1 : ℝ) else 0) =
          2 * ((j : ℝ) - 1) * (if j ≤ u then (1 : ℝ) else 0) +
            (if j = u + 1 then 2 * ((j : ℝ) - 1) else 0) := fun j _ ↦ by
      by_cases hju : j ≤ u
      · simp [hju, show j ≤ u + 1 by omega, show j ≠ u + 1 by omega]
      · by_cases hjeq : j = u + 1
        · subst hjeq; simp
        · simp [hju, show ¬ j ≤ u + 1 by omega, hjeq]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsplit : ∑ j ∈ Finset.Icc 2 p, (if j = u + 1 then 2 * ((j : ℝ) - 1) else 0) =
        2 * (u : ℝ) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · have h0 : ∀ j ∈ Finset.Icc 2 p, (if j = 1 then 2 * ((j : ℝ) - 1) else 0) = 0 :=
          fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show j ≠ 1 by omega]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]; simp
      · have hmem : u + 1 ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨by omega, hu⟩
        rw [Finset.sum_ite_eq' (Finset.Icc 2 p) (u + 1) (fun j ↦ 2 * ((j : ℝ) - 1)),
          ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
        push_cast; ring
    have ih' := ih (by omega); push_cast at ih' ⊢; linarith

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α]
    {s : Multiset α} {a : α} {j : ℕ} (hj : j ≤ s.count a) : Multiset.replicate j a ≤ s := by
  rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
  split_ifs with hx
  · subst hx; exact hj
  · exact Nat.zero_le _

private lemma card_filter_count_ge_le {A : Finset ℤ} {p q j : ℕ} :
    ((disjointMultisetPairs A p q ×ˢ (Finset.univ : Finset ↥A)).filter fun Ma ↦
        j ≤ (Ma.1.1 : Multiset ↥A).count Ma.2).card ≤
      (disjointMultisetPairs A (p - j) q).card * A.card := by
  classical
  let F := (disjointMultisetPairs A p q ×ˢ (Finset.univ : Finset ↥A)).filter fun Ma ↦
    j ≤ (Ma.1.1 : Multiset ↥A).count Ma.2
  rw [← Finset.card_attach (s := F), show (disjointMultisetPairs A (p - j) q).card * A.card =
      (disjointMultisetPairs A (p - j) q ×ˢ (Finset.univ : Finset ↥A)).card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]]
  let g : ↥F → (Sym ↥A (p - j) × Sym ↥A q) × ↥A := fun Ma ↦
    ((⟨(Ma.1.1.1 : Multiset ↥A) - Multiset.replicate j Ma.1.2, by
        rw [Multiset.card_sub (replicate_le_of_le_count (Finset.mem_filter.mp Ma.2).2),
          Sym.card_coe, Multiset.card_replicate]⟩, Ma.1.1.2), Ma.1.2)
  refine Finset.card_le_card_of_injOn g (fun Ma _ ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_)
  · obtain ⟨⟨⟨M₁, M₂⟩, a⟩, hMa⟩ := Ma
    have hM := (Finset.mem_product.mp (Finset.mem_filter.mp hMa).1).1
    rw [Finset.mem_coe, Finset.mem_product]; refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_disjointMultisetPairs, Finset.disjoint_left] at hM ⊢
    exact fun x hx1 hx2 ↦ hM (Multiset.mem_toFinset.mpr
      (Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_toFinset.mp hx1))) hx2
  · obtain ⟨⟨⟨M₁₁, M₁₂⟩, a₁⟩, h1⟩ := x₁; obtain ⟨⟨⟨M₂₁, M₂₂⟩, a₂⟩, h2⟩ := x₂
    have ha : a₁ = a₂ := (Prod.ext_iff.mp heq).2; subst ha
    have hM2 : M₁₂ = M₂₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).2
    have hM1_sub : (M₁₁ : Multiset ↥A) - Multiset.replicate j a₁ =
        (M₂₁ : Multiset ↥A) - Multiset.replicate j a₁ :=
      congrArg Sym.toMultiset (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).1
    have hM1_eq : (M₁₁ : Multiset ↥A) = (M₂₁ : Multiset ↥A) := by
      calc (M₁₁ : Multiset ↥A)
          = ((M₁₁ : Multiset ↥A) - Multiset.replicate j a₁) + Multiset.replicate j a₁ :=
            (tsub_add_cancel_of_le (replicate_le_of_le_count (Finset.mem_filter.mp h1).2)).symm
        _ = ((M₂₁ : Multiset ↥A) - Multiset.replicate j a₁) + Multiset.replicate j a₁ :=
            by rw [hM1_sub]
        _ = (M₂₁ : Multiset ↥A) :=
            tsub_add_cancel_of_le (replicate_le_of_le_count (Finset.mem_filter.mp h2).2)
    exact Subtype.ext (Prod.ext (Prod.ext (Sym.ext hM1_eq) hM2) rfl)

private lemma sum_Icc_two_mul_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (p : ℕ) :
    ∑ j ∈ Finset.Icc 2 p, 2 * ((j : ℝ) - 1) * x ^ (j - 2) ≤ 2 / (1 - x) ^ 2 := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hsum_N (N : ℕ) : ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * x ^ i ≤ 1 / (1 - x) ^ 2 := by
    have hid : (1 - x) ^ 2 * ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * x ^ i =
        1 - ((N : ℝ) + 1) * x ^ N + (N : ℝ) * x ^ (N + 1) := by
      induction N with
      | zero => simp
      | @succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    have hrem : 0 ≤ x ^ N * ((N : ℝ) * (1 - x) + 1) :=
      mul_nonneg (pow_nonneg hx0 N)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg N) h1x_pos.le) zero_le_one)
    have hfac : ((N : ℝ) + 1) * x ^ N - (N : ℝ) * x ^ (N + 1) =
        x ^ N * ((N : ℝ) * (1 - x) + 1) := by ring
    rw [le_div_iff₀ (sq_pos_of_pos h1x_pos), mul_comm]; linarith
  change ∑ j ∈ Finset.Ico 2 (p + 1), 2 * ((j : ℝ) - 1) * x ^ (j - 2) ≤ 2 / (1 - x) ^ 2
  rw [Finset.sum_Ico_eq_sum_range]
  have hrew : ∀ i : ℕ, 2 * (((2 + i : ℕ) : ℝ) - 1) * x ^ (2 + i - 2) =
      2 * (((i : ℝ) + 1) * x ^ i) := fun i ↦ by
    rw [show 2 + i - 2 = i by omega]; push_cast; ring
  simp_rw [hrew, ← Finset.mul_sum]
  calc 2 * ∑ i ∈ Finset.range (p + 1 - 2), ((i : ℝ) + 1) * x ^ i
      ≤ 2 * (1 / (1 - x) ^ 2) := by gcongr; exact hsum_N _
    _ = 2 / (1 - x) ^ 2 := by ring

private lemma sum_disjointMultisetPairs_count_fst_sq_le {k p q : ℕ} (hk : 1 ≤ k)
    (hpq : p + q = k) {A : Finset ℤ} (hA : 2 * k ≤ A.card) :
    ∑ M ∈ disjointMultisetPairs A p q, ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) ^ 2 ≤
      ((disjointMultisetPairs A p q).card : ℝ) *
        ((p : ℝ) + 8 * ((p : ℝ) ^ 2 - (p : ℝ)) / (A.card : ℝ)) := by
  classical
  set D := disjointMultisetPairs A p q
  have hsq_expand :
      ∑ M ∈ D, ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) ^ 2 = (D.card : ℝ) * (p : ℝ) +
          ∑ j ∈ Finset.Icc 2 p, 2 * ((j : ℝ) - 1) *
            (((D ×ˢ (Finset.univ : Finset ↥A)).filter fun Ma ↦
              j ≤ (Ma.1.1 : Multiset ↥A).count Ma.2).card : ℝ) := by
    have hterm : ∀ M : Sym ↥A p × Sym ↥A q, ∀ a : ↥A,
        ((M.1 : Multiset ↥A).count a : ℝ) ^ 2 = ((M.1 : Multiset ↥A).count a : ℝ) +
          ∑ j ∈ Finset.Icc 2 p, 2 * ((j : ℝ) - 1) *
            (if j ≤ (M.1 : Multiset ↥A).count a then (1 : ℝ) else 0) := fun M a ↦
      nat_sq_eq_add_sum_Icc _ p ((Multiset.count_le_card a _).trans_eq Sym.card_coe)
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    · have hp_M : ∀ M : Sym ↥A p × Sym ↥A q,
          ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) = (p : ℝ) := fun M ↦ by
        exact_mod_cast (sum_multiset_count_coe (M.1 : Multiset ↥A)).trans Sym.card_coe
      simp_rw [hp_M, Finset.sum_const, nsmul_eq_mul]
    · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ↥A)) (t := Finset.Icc 2 p),
        Finset.sum_comm (s := D) (t := Finset.Icc 2 p)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [← Finset.mul_sum]; congr 1
      rw [← Finset.sum_product', Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  by_cases hp2 : p < 2
  · have hIcc : Finset.Icc 2 p = ∅ := Finset.Icc_eq_empty (by omega)
    have hp_eq : (p : ℝ) ^ 2 - (p : ℝ) = 0 := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> norm_num
    rw [hsq_expand, hIcc, Finset.sum_empty, hp_eq]; simp
  · have hp_ge2 : 2 ≤ p := by omega
    have hm_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    have hmq_pos : (0 : ℝ) < (A.card : ℝ) - (q : ℝ) := by
      have : (q : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ A.card)
      linarith
    have hmk_ge : (A.card : ℝ) / 2 ≤ (A.card : ℝ) - (k : ℝ) := by
      have : (2 * k : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
      linarith
    have hmk_pos : 0 < (A.card : ℝ) - (k : ℝ) := by linarith
    set x : ℝ := (p : ℝ) / ((A.card : ℝ) - (q : ℝ))
    have hx_lt1 : x < 1 := by
      rw [div_lt_one hmq_pos]
      have : (p : ℝ) + (q : ℝ) = (k : ℝ) := by exact_mod_cast hpq
      linarith
    have h1x_eq : 1 - x = ((A.card : ℝ) - (k : ℝ)) / ((A.card : ℝ) - (q : ℝ)) := by
      have hk_eq : (p : ℝ) + (q : ℝ) = (k : ℝ) := by exact_mod_cast hpq
      dsimp only [x]; field_simp [hmq_pos.ne']; linarith
    have hpp : 0 ≤ (p : ℝ) ^ 2 - (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      linarith [show (p : ℝ) ≤ (p : ℝ) ^ 2 from by
        calc (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
          _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (p : ℝ) ^ 2 := (sq _).symm]
    have hterm_le : ∀ j ∈ Finset.Icc 2 p,
        2 * ((j : ℝ) - 1) * (((D ×ˢ (Finset.univ : Finset ↥A)).filter fun Ma ↦
            j ≤ (Ma.1.1 : Multiset ↥A).count Ma.2).card : ℝ) ≤
          (D.card : ℝ) * (A.card : ℝ) * (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) *
            (2 * ((j : ℝ) - 1) * x ^ (j - 2)) := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have hj_le : (((D ×ˢ (Finset.univ : Finset ↥A)).filter fun Ma ↦
          j ≤ (Ma.1.1 : Multiset ↥A).count Ma.2).card : ℝ) ≤
          ((disjointMultisetPairs A (p - j) q).card : ℝ) * (A.card : ℝ) := by
        exact_mod_cast card_filter_count_ge_le (A := A) (p := p) (q := q) (j := j)
      have hpow_le := card_disjointMultisetPairs_sub_mul_pow_le (A := A) (p := p) (q := q)
        (i := j - 2) (by omega)
      rw [show j - 2 + 2 = j by omega] at hpow_le
      have hpow_real : ((A.card : ℝ) - (q : ℝ)) ^ j *
            ((disjointMultisetPairs A (p - j) q).card : ℝ) ≤
          ((p : ℝ) ^ 2 - (p : ℝ)) * (p : ℝ) ^ (j - 2) * (D.card : ℝ) := by
        have hnat : (((A.card - q) ^ j * (disjointMultisetPairs A (p - j) q).card : ℕ) : ℝ) ≤
            ((p * (p - 1) * p ^ (j - 2) * D.card : ℕ) : ℝ) := by exact_mod_cast hpow_le
        push_cast [Nat.cast_sub (by omega : q ≤ A.card), Nat.cast_sub (by omega : 1 ≤ p)] at hnat
        exact hnat.trans_eq (by ring)
      have hD_sub_le : ((disjointMultisetPairs A (p - j) q).card : ℝ) ≤
          (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) * x ^ (j - 2) *
            (D.card : ℝ) := by
        refine ((le_div_iff₀' (pow_pos hmq_pos j)).mpr hpow_real).trans_eq ?_
        rw [show ((A.card : ℝ) - (q : ℝ)) ^ j = ((A.card : ℝ) - (q : ℝ)) ^ 2 *
            ((A.card : ℝ) - (q : ℝ)) ^ (j - 2) by rw [← pow_add, show 2 + (j - 2) = j by omega]]
        dsimp only [x]; rw [div_pow]; field_simp [hmq_pos.ne']
      have h2j_nn : 0 ≤ 2 * ((j : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        linarith
      calc 2 * ((j : ℝ) - 1) * (((D ×ˢ (Finset.univ : Finset ↥A)).filter fun Ma ↦
            j ≤ (Ma.1.1 : Multiset ↥A).count Ma.2).card : ℝ)
          ≤ 2 * ((j : ℝ) - 1) *
              (((disjointMultisetPairs A (p - j) q).card : ℝ) * (A.card : ℝ)) := by gcongr
        _ ≤ 2 * ((j : ℝ) - 1) * ((((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2 *
              x ^ (j - 2) * (D.card : ℝ)) * (A.card : ℝ)) := by gcongr
        _ = (D.card : ℝ) * (A.card : ℝ) *
              (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) *
              (2 * ((j : ℝ) - 1) * x ^ (j - 2)) := by ring
    have hfinal : (A.card : ℝ) * (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) *
          (2 / (1 - x) ^ 2) ≤ 8 * ((p : ℝ) ^ 2 - (p : ℝ)) / (A.card : ℝ) := by
      have hden_eq : ((A.card : ℝ) - (q : ℝ)) ^ 2 * (1 - x) ^ 2 = ((A.card : ℝ) - (k : ℝ)) ^ 2 := by
        rw [← mul_pow, h1x_eq, mul_div_cancel₀ _ hmq_pos.ne']
      rw [show (A.card : ℝ) * (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) *
            (2 / (1 - x) ^ 2) = 2 * (A.card : ℝ) * ((p : ℝ) ^ 2 - (p : ℝ)) /
            ((A.card : ℝ) - (k : ℝ)) ^ 2 by rw [mul_assoc, div_mul_div_comm, hden_eq]; ring,
        div_le_div_iff₀ (sq_pos_of_pos hmk_pos) hm_pos]
      have hsq_ge : ((A.card : ℝ) / 2) ^ 2 ≤ ((A.card : ℝ) - (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmk_ge 2
      rw [show 2 * (A.card : ℝ) * ((p : ℝ) ^ 2 - (p : ℝ)) * (A.card : ℝ) =
          8 * ((p : ℝ) ^ 2 - (p : ℝ)) * ((A.card : ℝ) / 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    have hcoeff_nn : 0 ≤ (D.card : ℝ) * (A.card : ℝ) *
        (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) := by positivity
    calc ∑ M ∈ D, ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) ^ 2
        ≤ (D.card : ℝ) * (p : ℝ) + (D.card : ℝ) * (A.card : ℝ) *
            (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) *
            ∑ j ∈ Finset.Icc 2 p, 2 * ((j : ℝ) - 1) * x ^ (j - 2) := by
          rw [hsq_expand, Finset.mul_sum]; exact add_le_add_right (Finset.sum_le_sum hterm_le) _
      _ ≤ (D.card : ℝ) * ((p : ℝ) + (A.card : ℝ) *
            (((p : ℝ) ^ 2 - (p : ℝ)) / ((A.card : ℝ) - (q : ℝ)) ^ 2) * (2 / (1 - x) ^ 2)) := by
          have hsum := mul_le_mul_of_nonneg_left
            (sum_Icc_two_mul_pow_le x (by positivity) hx_lt1 p) hcoeff_nn
          rw [mul_add]; exact (add_le_add_right hsum _).trans_eq (by ring)
      _ ≤ (D.card : ℝ) * ((p : ℝ) + 8 * ((p : ℝ) ^ 2 - (p : ℝ)) / (A.card : ℝ)) := by gcongr

private lemma sum_disjointMultisetPairs_count_snd_sq_le {k p q : ℕ} (hk : 1 ≤ k)
    (hpq : p + q = k) {A : Finset ℤ} (hA : 2 * k ≤ A.card) :
    ∑ M ∈ disjointMultisetPairs A p q, ∑ a : ↥A, ((M.2 : Multiset ↥A).count a : ℝ) ^ 2 ≤
      ((disjointMultisetPairs A p q).card : ℝ) *
        ((q : ℝ) + 8 * ((q : ℝ) ^ 2 - (q : ℝ)) / (A.card : ℝ)) := by
  have hmem : ∀ M : Sym ↥A p × Sym ↥A q,
      M ∈ disjointMultisetPairs A p q ↔ M.swap ∈ disjointMultisetPairs A q p := fun M ↦ by
    simp only [mem_disjointMultisetPairs, Prod.fst_swap, Prod.snd_swap, disjoint_comm]
  have hcard : (disjointMultisetPairs A p q).card = (disjointMultisetPairs A q p).card :=
    Finset.card_bij (fun M _ ↦ M.swap) (fun M hM ↦ (hmem M).mp hM)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun M hM ↦ ⟨M.swap, (hmem M.swap).mpr (by simpa using hM), Prod.swap_swap M⟩)
  have hsum :
      ∑ M ∈ disjointMultisetPairs A p q, ∑ a : ↥A, ((M.2 : Multiset ↥A).count a : ℝ) ^ 2 =
        ∑ M ∈ disjointMultisetPairs A q p, ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) ^ 2 :=
    Finset.sum_bij (fun M _ ↦ M.swap) (fun M hM ↦ (hmem M).mp hM)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun M hM ↦ ⟨M.swap, (hmem M.swap).mpr (by simpa using hM), Prod.swap_swap M⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, hcard]; exact sum_disjointMultisetPairs_count_fst_sq_le hk (by omega : q + p = k) hA

private lemma smallCardVariance_coef_le {p q k m : ℝ} (hpq : p + q = k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 < m) (h2k : 2 * k ≤ m) :
    m * (k + 8 * (p ^ 2 + q ^ 2 - k) / m) - (p - q) ^ 2 ≤ (m - 1) * (k + 8 * k ^ 2 / m) := by
  have h8k : 8 * k ^ 2 / m ≤ 4 * k := by
    rw [div_le_iff₀ hm]
    calc 8 * k ^ 2 = 4 * k * (2 * k) := by ring
      _ ≤ 4 * k * m := mul_le_mul_of_nonneg_left h2k (by linarith)
  have h1 : m * (k + 8 * (p ^ 2 + q ^ 2 - k) / m) = m * k + 8 * (p ^ 2 + q ^ 2 - k) := by
    field_simp [hm.ne']
  have h2 : (m - 1) * (k + 8 * k ^ 2 / m) = m * k - k + 8 * k ^ 2 - 8 * k ^ 2 / m := by
    field_simp [hm.ne']; ring
  have hdiff : (m * k - k + 8 * k ^ 2 - 8 * k ^ 2 / m) -
      (m * k + 8 * (p ^ 2 + q ^ 2 - k) - (p - q) ^ 2) =
      (7 * k - 8 * k ^ 2 / m) + 16 * (p * q) + (p - q) ^ 2 := by rw [← hpq]; ring
  have hpq_nn : 0 ≤ 16 * (p * q) := by positivity
  have hsq : 0 ≤ (p - q) ^ 2 := sq_nonneg _
  linarith

/-- **Disjoint-multiset variance upper bound**: if `p + q = k` and `2 * k ≤ A.card`, then the
sum of squared centered differences over `disjointMultisetPairs A p q` is at most
`|disjointMultisetPairs A p q| * (k + 8 * k^2 / |A|) * intVariance A`. -/
theorem sum_disjointMultisetPairs_diff_sub_sq_le {k p q : ℕ} (hpq : p + q = k) {A : Finset ℤ}
    (hA : 2 * k ≤ A.card) :
    ∑ M ∈ disjointMultisetPairs A p q,
        ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2 ≤
      ((disjointMultisetPairs A p q).card : ℝ) *
        ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A := by
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    have hzero : ∀ M : Sym ↥A 0 × Sym ↥A 0, disjointMultisetPairDiff M = 0 := fun M ↦ by
      rw [disjointMultisetPairDiff_def]
      simp [Multiset.card_eq_zero.mp (Sym.card_coe (s := M.1)),
        Multiset.card_eq_zero.mp (Sym.card_coe (s := M.2))]
    simp [hzero]
  · set D := disjointMultisetPairs A p q
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hA2 : 2 ≤ A.card := by omega
    have hm_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    have hm1_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
      linarith
    have hsq_le :
        ∑ M ∈ D, ∑ a : ↥A,
            (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) ^ 2 ≤
          (D.card : ℝ) * ((k : ℝ) + 8 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 - (k : ℝ)) / (A.card : ℝ)) := by
      have hterm : ∑ M ∈ D, ∑ a : ↥A,
              (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) ^ 2 ≤
            (∑ M ∈ D, ∑ a : ↥A, ((M.1 : Multiset ↥A).count a : ℝ) ^ 2) +
              (∑ M ∈ D, ∑ a : ↥A, ((M.2 : Multiset ↥A).count a : ℝ) ^ 2) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun M _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
        have huv : 0 ≤ ((M.1 : Multiset ↥A).count a : ℝ) * ((M.2 : Multiset ↥A).count a : ℝ) :=
          by positivity
        linarith [show (((M.1 : Multiset ↥A).count a : ℝ) -
            ((M.2 : Multiset ↥A).count a : ℝ)) ^ 2 =
          ((M.1 : Multiset ↥A).count a : ℝ) ^ 2 + ((M.2 : Multiset ↥A).count a : ℝ) ^ 2 -
            2 * (((M.1 : Multiset ↥A).count a : ℝ) * ((M.2 : Multiset ↥A).count a : ℝ)) by ring]
      have h1 := sum_disjointMultisetPairs_count_fst_sq_le hk hpq hA
      have h2 := sum_disjointMultisetPairs_count_snd_sq_le hk hpq hA
      have hk_eq : (p : ℝ) + (q : ℝ) = (k : ℝ) := by exact_mod_cast hpq
      exact hterm.trans ((add_le_add h1 h2).trans_eq (by rw [← hk_eq]; ring))
    have hcoef_le := smallCardVariance_coef_le (by exact_mod_cast hpq : (p : ℝ) + (q : ℝ) = (k : ℝ))
      (Nat.cast_nonneg p) (Nat.cast_nonneg q) hm_pos
      (by exact_mod_cast hA : 2 * (k : ℝ) ≤ (A.card : ℝ))
    have hvar_nn : 0 ≤ intVariance A := intVariance_nonneg A
    have hD_nn : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
    have hmul_le :
        ((A.card : ℝ) - 1) *
            ∑ M ∈ D, ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2 ≤
          ((A.card : ℝ) - 1) *
            ((D.card : ℝ) * ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A) := by
      rw [sum_disjointMultisetPairs_diff_sub_sq_eq hA2]
      calc ((A.card : ℝ) * ∑ M ∈ D, ∑ a : ↥A,
                (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) ^ 2 -
              (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2) * intVariance A
          ≤ ((D.card : ℝ) * ((A.card : ℝ) *
                ((k : ℝ) + 8 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 - (k : ℝ)) / (A.card : ℝ)) -
                ((p : ℝ) - (q : ℝ)) ^ 2)) * intVariance A := by
            refine mul_le_mul_of_nonneg_right ?_ hvar_nn
            calc (A.card : ℝ) * ∑ M ∈ D, ∑ a : ↥A,
                    (((M.1 : Multiset ↥A).count a : ℝ) - ((M.2 : Multiset ↥A).count a : ℝ)) ^ 2 -
                  (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2
                ≤ (A.card : ℝ) * ((D.card : ℝ) * ((k : ℝ) +
                      8 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 - (k : ℝ)) / (A.card : ℝ))) -
                    (D.card : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 :=
                  sub_le_sub_right (mul_le_mul_of_nonneg_left hsq_le hm_pos.le) _
              _ = (D.card : ℝ) * ((A.card : ℝ) *
                    ((k : ℝ) + 8 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 - (k : ℝ)) / (A.card : ℝ)) -
                    ((p : ℝ) - (q : ℝ)) ^ 2) := by ring
        _ ≤ ((D.card : ℝ) *
              (((A.card : ℝ) - 1) * ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)))) *
              intVariance A := by gcongr
        _ = ((A.card : ℝ) - 1) *
              ((D.card : ℝ) * ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A) := by
            ring
    exact le_of_mul_le_mul_left hmul_le hm1_pos

/-! ### 3. Bathtub Upper Bound in the Mid-Cardinality Small-Variance Regime -/

/-- **Mid-cardinality small-variance $B_k[1]$ upper bound**: for `10^12 ≤ k`, `1 ≤ n`, and any
$B_k[1]$ set `A ⊆ {1, ..., n}` with `k^(5/3) ≤ |A|`, `intVariance A / n^2 < π / 24`, and
disjoint-pair lower bound `|D| ≥ (1 - k^(-1/3)) * |A|^k / (⌈k/2⌉! ⌊k/2⌋!)`,
`|A|^k ≤ ⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + 25 k^(-1/3)) * n`. -/
theorem card_pow_le_normal_upper_bound_one_of_mid_delta_lt {k n : ℕ} (hk : 10 ^ 12 ≤ k)
    (hn : 1 ≤ n) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1)
    (hD_lb : (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        ((A.card : ℝ) ^ k / ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ)) ≤
      ((disjointMultisetPairs A ((k + 1) / 2) (k / 2)).card : ℝ))
    (hm_lo : (k : ℝ) ^ (5 / 3 : ℝ) ≤ (A.card : ℝ))
    (hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + 25 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  set p : ℕ := (k + 1) / 2
  set q : ℕ := k / 2
  have hpq : p + q = k := ceil_half_add_floor_half k
  set D := disjointMultisetPairs A p q
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 8 ≤ k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set ε : ℝ := (k : ℝ) ^ (-(1 / 3 : ℝ))
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 1 / 2 := by
    have h2_le : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) (by linarith : (2 : ℝ) ^ 3 ≤ (k : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hl : ((2 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hl] at h
    rw [show ε = ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ from Real.rpow_neg hk_pos.le (1 / 3)]
    simpa using inv_anti₀ (by norm_num) h2_le
  have hk23_eq : (k : ℝ) * ε = (k : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [ε]; nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; norm_num
  have h2k_le_A : 2 * k ≤ A.card := by
    have hk23_ge : (2 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hk8 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hl : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h53 : (k : ℝ) ^ (5 / 3 : ℝ) = (k : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; norm_num
    exact_mod_cast (show ((2 * k : ℕ) : ℝ) ≤ (A.card : ℝ) from by
      calc ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
        _ ≤ (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hk23_ge hk_pos.le
        _ = (k : ℝ) ^ (5 / 3 : ℝ) := by rw [h53, mul_comm]
        _ ≤ (A.card : ℝ) := hm_lo)
  set fac : ℝ := ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ)
  have hfac_pos : 0 < fac := by positivity
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    exact lt_of_lt_of_le (by positivity) hD_lb
  have hfiber : ∀ c : ℤ, (D.filter fun M ↦ disjointMultisetPairDiff M = c).card ≤ 1 := fun c ↦
    Finset.card_le_one.mpr fun M₁ hM₁ M₂ hM₂ ↦ injOn_disjointMultisetPairDiff hpq hSidon
      (Finset.mem_filter.mp hM₁).1 (Finset.mem_filter.mp hM₂).1
      ((Finset.mem_filter.mp hM₁).2.trans (Finset.mem_filter.mp hM₂).2.symm)
  have hbath := mul_div_twelve_le_sum_sq_sub_of_fiber_le D disjointMultisetPairDiff
    (by norm_num) hfiber (((p : ℝ) - (q : ℝ)) * intMean A)
  have hvar := sum_disjointMultisetPairs_diff_sub_sq_le hpq h2k_le_A
  have hsq_le : ((D.card : ℝ) ^ 2 - 1) / 12 ≤
      ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A := by
    refine le_of_mul_le_mul_left ?_ hD_pos
    calc (D.card : ℝ) * (((D.card : ℝ) ^ 2 - 1) / 12)
        = (D.card : ℝ) * (((D.card : ℝ) / ((1 : ℕ) : ℝ)) ^ 2 - 1) / 12 := by norm_num; ring
      _ ≤ ∑ M ∈ D, ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2 :=
          hbath
      _ ≤ (D.card : ℝ) * ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A := hvar
      _ = (D.card : ℝ) * (((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A) := by ring
  have hk2_div_le : (k : ℝ) ^ 2 / (A.card : ℝ) ≤ (k : ℝ) * ε := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (k : ℝ) ^ 2) (by positivity) hm_lo
    rw [show (k : ℝ) ^ 2 / (k : ℝ) ^ (5 / 3 : ℝ) = (k : ℝ) ^ (1 / 3 : ℝ) by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos]; norm_num] at h1
    rw [hk23_eq]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
  have hvar_lt : intVariance A < (Real.pi / 24) * (n : ℝ) ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mp hδ
  have h12_le : (D.card : ℝ) ^ 2 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) + 1 := by
    have hmul_le : (k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ) ≤ (k : ℝ) + 8 * (k : ℝ) * ε := by
      rw [mul_div_assoc]; linarith
    have ha : ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A ≤
        ((k : ℝ) + 8 * (k : ℝ) * ε) * ((Real.pi / 24) * (n : ℝ) ^ 2) :=
      mul_le_mul hmul_le hvar_lt.le (intVariance_nonneg A) (by positivity)
    have h12 : ((D.card : ℝ) ^ 2 - 1) / 12 ≤
        ((k : ℝ) + 8 * (k : ℝ) * ε) * ((Real.pi / 24) * (n : ℝ) ^ 2) := hsq_le.trans ha
    have heq : 12 * (((k : ℝ) + 8 * (k : ℝ) * ε) * ((Real.pi / 24) * (n : ℝ) ^ 2)) =
        (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) := by ring
    linarith
  have h1_le_err : 1 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * ε := by
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hA ha)
      exact_mod_cast ha1.trans han
    have hn2 : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have hk23 : 1 ≤ (k : ℝ) * ε := by rw [hk23_eq]; exact Real.one_le_rpow hk1 (by norm_num)
    calc (1 : ℝ) ≤ (Real.pi / 2) * (n : ℝ) ^ 2 * ((k : ℝ) * ε) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpi hn2) hk23
      _ = (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * ε := by ring
  have hD_le : (D.card : ℝ) ≤ √(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h9 : (1 + 9 * ε) ≤ (1 + 5 * ε) ^ 2 := by
      have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith [show (1 + 5 * ε) ^ 2 = 1 + 10 * ε + 25 * ε ^ 2 by ring]
    have hpi_nn : 0 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 := by positivity
    calc (D.card : ℝ) ^ 2
        ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) + 1 := h12_le
      _ ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) +
            (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * ε := add_le_add_right h1_le_err _
      _ = (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 9 * ε) := by ring
      _ ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 5 * ε) ^ 2 :=
          mul_le_mul_of_nonneg_left h9 hpi_nn
      _ = (√(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hAk_le : (A.card : ℝ) ^ k ≤
      fac * √(Real.pi * (k : ℝ) / 2) * ((1 + 5 * ε) / (1 - ε)) * (n : ℝ) := by
    have h1 : (1 - ε) * ((A.card : ℝ) ^ k / fac) ≤
        √(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) := hD_lb.trans hD_le
    have h2 : (A.card : ℝ) ^ k / fac ≤
        √(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) / (1 - ε) :=
      (le_div_iff₀' h1ε_pos).mpr h1
    calc (A.card : ℝ) ^ k = ((A.card : ℝ) ^ k / fac) * fac := (div_mul_cancel₀ _ hfac_pos.ne').symm
      _ ≤ (√(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) / (1 - ε)) * fac :=
          mul_le_mul_of_nonneg_right h2 hfac_pos.le
      _ = fac * √(Real.pi * (k : ℝ) / 2) * ((1 + 5 * ε) / (1 - ε)) * (n : ℝ) := by ring
  have hratio : (1 + 5 * ε) / (1 - ε) ≤ 1 + 25 * ε := by
    rw [div_le_iff₀ h1ε_pos]
    have h25 : (1 + 25 * ε) * (1 - ε) = 1 + 5 * ε + ε * (19 - 25 * ε) := by ring
    have h20 : 0 ≤ ε * (19 - 25 * ε) := mul_nonneg hε_nn (by linarith)
    linarith
  have hfac_eq : fac = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) := by
    rw [ceil_half_natCast, floor_half_natCast]; dsimp only [fac]; push_cast; rfl
  calc (A.card : ℝ) ^ k
      ≤ fac * √(Real.pi * (k : ℝ) / 2) * ((1 + 5 * ε) / (1 - ε)) * (n : ℝ) := hAk_le
    _ ≤ fac * √(Real.pi * (k : ℝ) / 2) * (1 + 25 * ε) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hn_pos.le
    _ = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) * (1 + 25 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
        rw [hfac_eq]

/-- **Lower-mid-cardinality small-variance $B_k[1]$ upper bound**: for `10^12 ≤ k`, `1 ≤ n`, and
any $B_k[1]$ set `A ⊆ {1, ..., n}` with `k^(4/3) ≤ |A|`, `intVariance A / n^2 < π / 24`, and
disjoint-pair lower bound `|D| ≥ (1 - 150 * k^(-1/3)) * |A|^k / (⌈k/2⌉! ⌊k/2⌋!)`,
`|A|^k ≤ ⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + 200 k^(-1/3)) * n`. -/
theorem card_pow_le_normal_upper_bound_one_of_rpow_four_thirds_delta_lt {k n : ℕ}
    (hk : 10 ^ 12 ≤ k) (hn : 1 ≤ n) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1)
    (hD_lb : (1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        ((A.card : ℝ) ^ k / ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ)) ≤
      ((disjointMultisetPairs A ((k + 1) / 2) (k / 2)).card : ℝ))
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) ≤ (A.card : ℝ))
    (hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + 200 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  set p : ℕ := (k + 1) / 2
  set q : ℕ := k / 2
  have hpq : p + q = k := ceil_half_add_floor_half k
  set D := disjointMultisetPairs A p q
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk12 : ((10 ^ 4 : ℝ) ^ 3) ≤ (k : ℝ) := by
    have : ((10 ^ 12 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    norm_num at this ⊢; exact this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set ε : ℝ := (k : ℝ) ^ (-(1 / 3 : ℝ))
  have hε_nn : 0 ≤ ε := by positivity
  have hk13_ge : (10 ^ 4 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hk12 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hl : (((10 ^ 4 : ℝ) ^ 3) : ℝ) ^ (1 / 3 : ℝ) = 10 ^ 4 := by
      rw [← Real.rpow_natCast (10 ^ 4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [hl] at h
  have hε_le : ε ≤ 1 / 10000 := by
    rw [show ε = ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ from Real.rpow_neg hk_pos.le (1 / 3)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 10 ^ 4) hk13_ge
    norm_num at hinv ⊢; exact hinv
  have hk23_eq : (k : ℝ) * ε = (k : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [ε]; nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; norm_num
  have h2k_le_A : 2 * k ≤ A.card := by
    have hk13_ge2 : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by linarith
    have h43 : (k : ℝ) ^ (4 / 3 : ℝ) = (k : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; norm_num
    exact_mod_cast (show ((2 * k : ℕ) : ℝ) ≤ (A.card : ℝ) from by
      calc ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
        _ ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hk13_ge2 hk_pos.le
        _ = (k : ℝ) ^ (4 / 3 : ℝ) := by rw [h43, mul_comm]
        _ ≤ (A.card : ℝ) := hm_lo)
  set fac : ℝ := ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ)
  have hfac_pos : 0 < fac := by positivity
  have h1_150ε_pos : 0 < 1 - 150 * ε := by linarith
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    exact lt_of_lt_of_le (by positivity) hD_lb
  have hfiber : ∀ c : ℤ, (D.filter fun M ↦ disjointMultisetPairDiff M = c).card ≤ 1 := fun c ↦
    Finset.card_le_one.mpr fun M₁ hM₁ M₂ hM₂ ↦ injOn_disjointMultisetPairDiff hpq hSidon
      (Finset.mem_filter.mp hM₁).1 (Finset.mem_filter.mp hM₂).1
      ((Finset.mem_filter.mp hM₁).2.trans (Finset.mem_filter.mp hM₂).2.symm)
  have hbath := mul_div_twelve_le_sum_sq_sub_of_fiber_le D disjointMultisetPairDiff
    (by norm_num) hfiber (((p : ℝ) - (q : ℝ)) * intMean A)
  have hvar := sum_disjointMultisetPairs_diff_sub_sq_le hpq h2k_le_A
  have hsq_le : ((D.card : ℝ) ^ 2 - 1) / 12 ≤
      ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A := by
    refine le_of_mul_le_mul_left ?_ hD_pos
    calc (D.card : ℝ) * (((D.card : ℝ) ^ 2 - 1) / 12)
        = (D.card : ℝ) * (((D.card : ℝ) / ((1 : ℕ) : ℝ)) ^ 2 - 1) / 12 := by norm_num; ring
      _ ≤ ∑ M ∈ D, ((disjointMultisetPairDiff M : ℝ) - ((p : ℝ) - (q : ℝ)) * intMean A) ^ 2 :=
          hbath
      _ ≤ (D.card : ℝ) * ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A := hvar
      _ = (D.card : ℝ) * (((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A) := by ring
  have hk2_div_le : (k : ℝ) ^ 2 / (A.card : ℝ) ≤ (k : ℝ) * ε := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (k : ℝ) ^ 2) (by positivity) hm_lo
    rw [show (k : ℝ) ^ 2 / (k : ℝ) ^ (4 / 3 : ℝ) = (k : ℝ) ^ (2 / 3 : ℝ) by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos]; norm_num] at h1
    rwa [hk23_eq]
  have hvar_lt : intVariance A < (Real.pi / 24) * (n : ℝ) ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mp hδ
  have h12_le : (D.card : ℝ) ^ 2 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) + 1 := by
    have hmul_le : (k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ) ≤ (k : ℝ) + 8 * (k : ℝ) * ε := by
      rw [mul_div_assoc]; linarith
    have ha : ((k : ℝ) + 8 * (k : ℝ) ^ 2 / (A.card : ℝ)) * intVariance A ≤
        ((k : ℝ) + 8 * (k : ℝ) * ε) * ((Real.pi / 24) * (n : ℝ) ^ 2) :=
      mul_le_mul hmul_le hvar_lt.le (intVariance_nonneg A) (by positivity)
    have h12 : ((D.card : ℝ) ^ 2 - 1) / 12 ≤
        ((k : ℝ) + 8 * (k : ℝ) * ε) * ((Real.pi / 24) * (n : ℝ) ^ 2) := hsq_le.trans ha
    have heq : 12 * (((k : ℝ) + 8 * (k : ℝ) * ε) * ((Real.pi / 24) * (n : ℝ) ^ 2)) =
        (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) := by ring
    linarith
  have h1_le_err : 1 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * ε := by
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hA ha)
      exact_mod_cast ha1.trans han
    have hn2 : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have hk23 : 1 ≤ (k : ℝ) * ε := by rw [hk23_eq]; exact Real.one_le_rpow hk1 (by norm_num)
    calc (1 : ℝ) ≤ (Real.pi / 2) * (n : ℝ) ^ 2 * ((k : ℝ) * ε) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpi hn2) hk23
      _ = (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * ε := by ring
  have hD_le : (D.card : ℝ) ≤ √(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h9 : (1 + 9 * ε) ≤ (1 + 5 * ε) ^ 2 := by
      have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith [show (1 + 5 * ε) ^ 2 = 1 + 10 * ε + 25 * ε ^ 2 by ring]
    have hpi_nn : 0 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 := by positivity
    calc (D.card : ℝ) ^ 2
        ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) + 1 := h12_le
      _ ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 8 * ε) +
            (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * ε := add_le_add_right h1_le_err _
      _ = (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 9 * ε) := by ring
      _ ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + 5 * ε) ^ 2 :=
          mul_le_mul_of_nonneg_left h9 hpi_nn
      _ = (√(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hAk_le : (A.card : ℝ) ^ k ≤
      fac * √(Real.pi * (k : ℝ) / 2) * ((1 + 5 * ε) / (1 - 150 * ε)) * (n : ℝ) := by
    have h1 : (1 - 150 * ε) * ((A.card : ℝ) ^ k / fac) ≤
        √(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) := hD_lb.trans hD_le
    have h2 : (A.card : ℝ) ^ k / fac ≤
        √(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) / (1 - 150 * ε) :=
      (le_div_iff₀' h1_150ε_pos).mpr h1
    calc (A.card : ℝ) ^ k = ((A.card : ℝ) ^ k / fac) * fac := (div_mul_cancel₀ _ hfac_pos.ne').symm
      _ ≤ (√(Real.pi * (k : ℝ) / 2) * (n : ℝ) * (1 + 5 * ε) / (1 - 150 * ε)) * fac :=
          mul_le_mul_of_nonneg_right h2 hfac_pos.le
      _ = fac * √(Real.pi * (k : ℝ) / 2) * ((1 + 5 * ε) / (1 - 150 * ε)) * (n : ℝ) := by ring
  have hratio : (1 + 5 * ε) / (1 - 150 * ε) ≤ 1 + 200 * ε := by
    rw [div_le_iff₀ h1_150ε_pos]
    have h200 : (1 + 200 * ε) * (1 - 150 * ε) = 1 + 5 * ε + ε * (45 - 30000 * ε) := by ring
    have h45 : 0 ≤ ε * (45 - 30000 * ε) := mul_nonneg hε_nn (by linarith)
    linarith
  have hfac_eq : fac = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) := by
    rw [ceil_half_natCast, floor_half_natCast]; dsimp only [fac]; push_cast; rfl
  calc (A.card : ℝ) ^ k
      ≤ fac * √(Real.pi * (k : ℝ) / 2) * ((1 + 5 * ε) / (1 - 150 * ε)) * (n : ℝ) := hAk_le
    _ ≤ fac * √(Real.pi * (k : ℝ) / 2) * (1 + 200 * ε) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hn_pos.le
    _ = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) * (1 + 200 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
        rw [hfac_eq]

end Papers.arxiv_2105_03706
