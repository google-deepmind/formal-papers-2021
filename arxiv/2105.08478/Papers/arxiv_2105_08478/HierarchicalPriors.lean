module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2105_08478.ParamSpace

import Papers.arxiv_2105_08478.PriorRatioBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical, Folded Bernoulli, and Uniform-Class-Size Priors

Formalizes the hierarchical prior normal form, the folded independent Bernoulli(`r`) prior
(including its uniform specialization at `r = 1 / 2` and its pushforward bridge to
`ProbabilityTheory.binomial`), and the uniform-on-class-size prior on the identifiable parameter
space $\Theta_n$ for the planted bisection model (`arXiv:2105.08478v2`), together with their
normalization identities and pairwise prior-ratio bounds under standard Lean axioms.

While the generic display Eq. (5) (`withmorepriors.tex:633-638`) writes
$m = 1, \ldots, \lfloor n / 2 \rfloor$, both the standing definition of $\Theta_n$ in Section 2
and Example 3.3 (`withmorepriors.tex:667-669`) include the homogeneous stratum $m = 0$; accordingly
`hierarchicalPrior` ranges over all strata $m \in \{0, \ldots, \lfloor n / 2 \rfloor\}$.

## Main declarations

- **General hierarchical priors**: `hierarchicalPrior`, `hierarchicalPrior_nonneg`,
  `hierarchicalPrior_pos`, `sum_hierarchicalPrior`, `hierarchicalPrior_ratio`.
- **Folded Bernoulli(`r`) prior and binomial folding law**: `bernoulliStratumWeight`,
  `bernoulliPrior`, `bernoulliPrior_eq_hierarchicalPrior`, `foldToParamSpace`,
  `filter_foldToParamSpace_eq`, `sum_fiber_foldToParamSpace_bernoulli`, `sum_bernoulliPrior`,
  `bernoulliStratumWeight_eq_sum_min`, `bernoulliStratumWeight_eq_map_binomial`,
  `sum_bernoulliWeight_eq_bin`, `sum_bernoulliWeight_eq_one`, `bernoulliPrior_half`,
  `bernoulliPrior_half_eq_inv_card`, `sqrt_bernoulliPrior_half_ratio`, `bernoulliPrior_ratio_le`.
- **Uniform-on-class-size prior**: `uniformSizeWeight`, `uniformSizePrior`,
  `sum_uniformSizePrior`, `uniformSizePrior_ratio_le`, `uniformSizePrior_ratio_le_exp`.

## Source correspondence

- `withmorepriors.tex`, Section 3 and
  Appendix B.3, `arXiv:2105.08478v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08478

/-! ### General Hierarchical Priors -/

/-- Hierarchical prior placing total weight `w m` on stratum $\Theta_{n, m}$ and distributing it
uniformly across the $|\Theta_{n, m}|$ identifiable labelings of that stratum. -/
noncomputable def hierarchicalPrior (n : ℕ) (w : ℕ → ℝ) (θ : ParamSpace n) : ℝ :=
  w (classOneSize θ.1) / ((paramStratum n (classOneSize θ.1)).card : ℝ)

/-- Defining formula for `hierarchicalPrior`. -/
theorem hierarchicalPrior_def (n : ℕ) (w : ℕ → ℝ) (θ : ParamSpace n) :
    hierarchicalPrior n w θ =
      w (classOneSize θ.1) / ((paramStratum n (classOneSize θ.1)).card : ℝ) := by rfl

/-- A hierarchical prior is nonnegative whenever its class-size weights are nonnegative on
`{0, ..., n / 2}`. -/
theorem hierarchicalPrior_nonneg {n : ℕ} {w : ℕ → ℝ} (hw : ∀ m ≤ n / 2, 0 ≤ w m)
    (θ : ParamSpace n) : 0 ≤ hierarchicalPrior n w θ := by
  rw [hierarchicalPrior_def]
  exact div_nonneg (hw _ (classOneSize_le_half θ)) (Nat.cast_nonneg _)

/-- A hierarchical prior is strictly positive whenever its class-size weights are strictly
positive on `{0, ..., n / 2}`. -/
theorem hierarchicalPrior_pos {n : ℕ} {w : ℕ → ℝ} (hw : ∀ m ≤ n / 2, 0 < w m)
    (θ : ParamSpace n) : 0 < hierarchicalPrior n w θ := by
  rw [hierarchicalPrior_def]
  exact div_pos (hw _ (classOneSize_le_half θ))
    (Nat.cast_pos.mpr (card_paramStratum_pos (classOneSize_le_half θ)))

/-- Total mass of a hierarchical prior over $\Theta_n$ equals the sum of its class-size weights
over `{0, ..., n / 2}`. -/
theorem sum_hierarchicalPrior (n : ℕ) (w : ℕ → ℝ) :
    ∑ θ : ParamSpace n, hierarchicalPrior n w θ = ∑ m ∈ Finset.range (n / 2 + 1), w m := by
  have hdisj :
      ((Finset.range (n / 2 + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (paramStratum n) :=
    (pairwiseDisjoint_paramStratum n).subset (Set.subset_univ _)
  calc
    ∑ θ : ParamSpace n, hierarchicalPrior n w θ
        = ∑ θ ∈ (Finset.range (n / 2 + 1)).biUnion (paramStratum n), hierarchicalPrior n w θ := by
      rw [biUnion_paramStratum n]
    _ = ∑ m ∈ Finset.range (n / 2 + 1), ∑ θ ∈ paramStratum n m, hierarchicalPrior n w θ :=
      Finset.sum_biUnion hdisj
    _ = ∑ m ∈ Finset.range (n / 2 + 1), w m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hcard_ne : ((paramStratum n m).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_paramStratum_pos hm_le).ne'
      have hterm : ∑ θ ∈ paramStratum n m, hierarchicalPrior n w θ =
          ∑ _θ ∈ paramStratum n m, w m / ((paramStratum n m).card : ℝ) :=
        Finset.sum_congr rfl fun θ hθ ↦ by rw [hierarchicalPrior_def, mem_paramStratum.mp hθ]
      rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]

/-- Ratio formula for a hierarchical prior across two parameters `θ, η ∈ ParamSpace n`. -/
theorem hierarchicalPrior_ratio {n : ℕ} (w : ℕ → ℝ) {θ η : ParamSpace n}
    (hw : w (classOneSize θ.1) ≠ 0) :
    hierarchicalPrior n w η / hierarchicalPrior n w θ =
      ((paramStratum n (classOneSize θ.1)).card * w (classOneSize η.1)) /
        ((paramStratum n (classOneSize η.1)).card * w (classOneSize θ.1)) := by
  rw [hierarchicalPrior_def, hierarchicalPrior_def]
  have hθ : ((paramStratum n (classOneSize θ.1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_paramStratum_pos (classOneSize_le_half θ)).ne'
  have hη : ((paramStratum n (classOneSize η.1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_paramStratum_pos (classOneSize_le_half η)).ne'
  field_simp

/-! ### Folded iid Bernoulli(`r`) Prior and Binomial Folding Law -/

/-- Class-size weight induced by folding an iid Bernoulli(`r`) vector onto $\Theta_n$. -/
noncomputable def bernoulliStratumWeight (n : ℕ) (r : ℝ) (m : ℕ) : ℝ :=
  (paramStratum n m).card * (r ^ m * (1 - r) ^ (n - m) + r ^ (n - m) * (1 - r) ^ m)

/-- Defining formula for `bernoulliStratumWeight`. -/
theorem bernoulliStratumWeight_def (n : ℕ) (r : ℝ) (m : ℕ) :
    bernoulliStratumWeight n r m =
      (paramStratum n m).card * (r ^ m * (1 - r) ^ (n - m) + r ^ (n - m) * (1 - r) ^ m) := by rfl

/-- Folded iid Bernoulli(`r`) prior on $\Theta_n$. -/
noncomputable def bernoulliPrior (n : ℕ) (r : ℝ) (θ : ParamSpace n) : ℝ :=
  r ^ classOneSize θ.1 * (1 - r) ^ (n - classOneSize θ.1) +
    r ^ (n - classOneSize θ.1) * (1 - r) ^ classOneSize θ.1

/-- Defining formula for `bernoulliPrior`. -/
theorem bernoulliPrior_def (n : ℕ) (r : ℝ) (θ : ParamSpace n) :
    bernoulliPrior n r θ =
      r ^ classOneSize θ.1 * (1 - r) ^ (n - classOneSize θ.1) +
        r ^ (n - classOneSize θ.1) * (1 - r) ^ classOneSize θ.1 := by rfl

/-- The folded Bernoulli(`r`) prior coincides with the hierarchical prior having weights
`bernoulliStratumWeight n r`. -/
theorem bernoulliPrior_eq_hierarchicalPrior (n : ℕ) (r : ℝ) (θ : ParamSpace n) :
    bernoulliPrior n r θ = hierarchicalPrior n (bernoulliStratumWeight n r) θ := by
  rw [bernoulliPrior_def, hierarchicalPrior_def, bernoulliStratumWeight_def]
  have hcard : ((paramStratum n (classOneSize θ.1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_paramStratum_pos (classOneSize_le_half θ)).ne'
  field_simp

/-- Canonical folding projection sending each labeling `θ : Fin n → Bool` to its identifiable
representative in $\Theta_n$ (replacing `θ` by `flipLabel θ` when `θ` is non-identifiable). -/
def foldToParamSpace (n : ℕ) (θ : Fin n → Bool) : ParamSpace n :=
  if h : isIdentifiable n θ then ⟨θ, h⟩
  else ⟨flipLabel θ, (isIdentifiable_or_flipLabel θ).resolve_left h⟩

/-- Defining formula for `foldToParamSpace`. -/
theorem foldToParamSpace_def (n : ℕ) (θ : Fin n → Bool) :
    foldToParamSpace n θ =
      if h : isIdentifiable n θ then ⟨θ, h⟩
      else ⟨flipLabel θ, (isIdentifiable_or_flipLabel θ).resolve_left h⟩ := by rfl

/-- On identifiable labelings, `foldToParamSpace` acts as subtype inclusion. -/
theorem foldToParamSpace_of_isIdentifiable {n : ℕ} {θ : Fin n → Bool} (h : isIdentifiable n θ) :
    foldToParamSpace n θ = ⟨θ, h⟩ := by
  rw [foldToParamSpace_def]; split_ifs; rfl

/-- On non-identifiable labelings, `foldToParamSpace` flips all community labels. -/
theorem foldToParamSpace_of_not_isIdentifiable {n : ℕ} {θ : Fin n → Bool}
    (h : ¬ isIdentifiable n θ) :
    foldToParamSpace n θ = ⟨flipLabel θ, (isIdentifiable_or_flipLabel θ).resolve_left h⟩ := by
  rw [foldToParamSpace_def]; split_ifs; rfl

/-- Folding the underlying vector of `x : ParamSpace n` recovers `x`. -/
@[simp]
theorem foldToParamSpace_coe {n : ℕ} (x : ParamSpace n) : foldToParamSpace n x.1 = x :=
  foldToParamSpace_of_isIdentifiable x.2

/-- For `1 ≤ n`, folding `flipLabel x.1` for `x : ParamSpace n` recovers `x`. -/
theorem foldToParamSpace_flipLabel {n : ℕ} (hn : 1 ≤ n) (x : ParamSpace n) :
    foldToParamSpace n (flipLabel x.1) = x := by
  rw [foldToParamSpace_of_not_isIdentifiable (not_isIdentifiable_flipLabel hn x.2)]
  exact Subtype.ext (flipLabel_flipLabel x.1)

/-- For `1 ≤ n`, the `Finset` fiber of `foldToParamSpace n` over `x ∈ ParamSpace n` is
`{x.1, flipLabel x.1}`. -/
theorem filter_foldToParamSpace_eq {n : ℕ} (hn : 1 ≤ n) (x : ParamSpace n) :
    Finset.univ.filter (fun θ ↦ foldToParamSpace n θ = x) = {x.1, flipLabel x.1} := by
  ext θ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hfold
    by_cases hident : isIdentifiable n θ
    · rw [foldToParamSpace_of_isIdentifiable hident] at hfold
      exact Or.inl (congrArg Subtype.val hfold)
    · rw [foldToParamSpace_of_not_isIdentifiable hident] at hfold
      have hflip : flipLabel θ = x.1 := congrArg Subtype.val hfold
      exact Or.inr (by simpa [flipLabel_flipLabel] using congrArg flipLabel hflip)
  · rintro (rfl | rfl)
    · exact foldToParamSpace_coe x
    · exact foldToParamSpace_flipLabel hn x

/-- Set-theoretic preimage form of `filter_foldToParamSpace_eq`. -/
theorem preimage_foldToParamSpace_singleton {n : ℕ} (hn : 1 ≤ n) (x : ParamSpace n) :
    foldToParamSpace n ⁻¹' {x} = {x.1, flipLabel x.1} := by
  ext θ
  simpa using Finset.ext_iff.mp (filter_foldToParamSpace_eq hn x) θ

/-- Product probability of an iid Bernoulli(`r`) vector `θ : Fin n → Bool` equals
`r ^ classOneSize θ * (1 - r) ^ (n - classOneSize θ)`. -/
theorem prod_bernoulli_eq_pow (n : ℕ) (r : ℝ) (θ : Fin n → Bool) :
    (∏ i : Fin n, if θ i then r else 1 - r) =
      r ^ classOneSize θ * (1 - r) ^ (n - classOneSize θ) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i ↦ θ i = true)
  have hs_card : s.card = classOneSize θ := by rw [classOneSize_def]
  have hsc_card : (Finset.univ \ s).card = n - classOneSize θ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin, hs_card]
  have hite : (∏ i : Fin n, if θ i then r else 1 - r) =
      ∏ i ∈ Finset.univ, if i ∈ s then r else 1 - r :=
    Finset.prod_congr rfl fun i _ ↦ by simp [s]
  have hnot : Finset.univ.filter (fun i : Fin n ↦ i ∉ s) = Finset.univ \ s := by ext i; simp
  rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, hnot,
    Finset.prod_const, Finset.prod_const, hs_card, hsc_card]

private lemma val_ne_flipLabel {n : ℕ} (hn : 1 ≤ n) (x : ParamSpace n) :
    x.1 ≠ flipLabel x.1 := fun h ↦
  not_isIdentifiable_flipLabel hn x.2 (h ▸ x.2)

/-- Summing `r ^ classOneSize θ * (1 - r) ^ (n - classOneSize θ)` over the folding fiber above `x`
recovers `bernoulliPrior n r x`. -/
theorem sum_fiber_foldToParamSpace_bernoulli {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (x : ParamSpace n) :
    ∑ θ ∈ Finset.univ.filter (fun θ ↦ foldToParamSpace n θ = x),
        r ^ classOneSize θ * (1 - r) ^ (n - classOneSize θ) =
      bernoulliPrior n r x := by
  have hx : classOneSize x.1 ≤ n := classOneSize_le x.1
  rw [filter_foldToParamSpace_eq hn x, Finset.sum_pair (val_ne_flipLabel hn x),
    classOneSize_flipLabel, Nat.sub_sub_self hx, bernoulliPrior_def]

/-- Product-form fiber sum identity for `foldToParamSpace`. -/
theorem sum_fiber_foldToParamSpace_prod_bernoulli {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (x : ParamSpace n) :
    ∑ θ ∈ Finset.univ.filter (fun θ ↦ foldToParamSpace n θ = x),
        (∏ i : Fin n, if θ i then r else 1 - r) =
      bernoulliPrior n r x := by
  simp_rw [prod_bernoulli_eq_pow]
  exact sum_fiber_foldToParamSpace_bernoulli hn r x

/-- For `1 ≤ n` and every `r : ℝ`, `bernoulliPrior n r` sums to `1` over $\Theta_n$. -/
theorem sum_bernoulliPrior {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∑ θ : ParamSpace n, bernoulliPrior n r θ = 1 := by
  have hfib : ∀ x ∈ (Finset.univ : Finset (ParamSpace n)),
      bernoulliPrior n r x =
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Bool ↦ foldToParamSpace n θ = x),
          ∏ i : Fin n, if θ i then r else 1 - r := fun x _ ↦
    (sum_fiber_foldToParamSpace_prod_bernoulli hn r x).symm
  calc
    ∑ x : ParamSpace n, bernoulliPrior n r x
        = ∑ x ∈ Finset.univ,
            ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Bool ↦ foldToParamSpace n θ = x),
              ∏ i : Fin n, if θ i then r else 1 - r := Finset.sum_congr rfl hfib
    _ = ∑ θ : Fin n → Bool, ∏ i : Fin n, if θ i then r else 1 - r := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∏ _i : Fin n, ∑ b : Bool, (if b then r else 1 - r) := by
      rw [← Fintype.prod_sum (fun (_i : Fin n) (b : Bool) ↦ if b then r else 1 - r)]
    _ = 1 := by simp

/-- Binomial folding sum identity: for `1 ≤ n` and `m ≤ n / 2`, `bernoulliStratumWeight n r m`
equals the sum of binomial weights $\binom{n}{k} r^k (1 - r)^{n - k}$ over `min k (n - k) = m`. -/
theorem bernoulliStratumWeight_eq_sum_min {n : ℕ} (hn : 1 ≤ n) (r : ℝ) {m : ℕ}
    (hm : m ≤ n / 2) :
    bernoulliStratumWeight n r m =
      ∑ k ∈ Finset.range (n + 1),
        if min k (n - k) = m then (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) else 0 := by
  rw [bernoulliStratumWeight_def]
  have hm_le : m ≤ n := le_trans hm (Nat.div_le_self n 2)
  rcases lt_or_eq_of_le (show 2 * m ≤ n by omega) with hlt | heq
  · have hne : m ≠ n - m := by omega
    have hcard : ((paramStratum n m).card : ℝ) = (n.choose m : ℝ) := by
      exact_mod_cast card_paramStratum_of_lt hlt
    have hsplit : Finset.range (n + 1) =
        insert m (insert (n - m) (((Finset.range (n + 1)).erase m).erase (n - m))) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      refine ⟨fun hk ↦ ?_, fun h ↦ by rcases h with rfl | rfl | ⟨_, _, hk⟩ <;> omega⟩
      by_cases hk1 : k = m
      · exact Or.inl hk1
      · by_cases hk2 : k = n - m
        · exact Or.inr (Or.inl hk2)
        · exact Or.inr (Or.inr ⟨hk2, hk1, hk⟩)
    have hm_not : m ∉ insert (n - m) (((Finset.range (n + 1)).erase m).erase (n - m)) := by
      simp [hne]
    have hnm_not : n - m ∉ ((Finset.range (n + 1)).erase m).erase (n - m) := by simp
    have hrest : ∑ k ∈ ((Finset.range (n + 1)).erase m).erase (n - m),
        (if min k (n - k) = m then (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hk
      exact ite_eq_right_iff.mpr fun hmin ↦ absurd hmin (by omega)
    rw [hsplit, Finset.sum_insert hm_not, Finset.sum_insert hnm_not, hrest, add_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      Nat.choose_symm hm_le, Nat.sub_sub_self hm_le, hcard]
    ring
  · have heven : Even n := ⟨m, by omega⟩
    have hm_half : m = n / 2 := by omega
    subst hm_half
    have hcard : ((paramStratum n (n / 2)).card : ℝ) = (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) :=
      card_paramStratum_half_real hn heven
    have hsub : n - n / 2 = n / 2 := by omega
    have hsingle : (∑ k ∈ Finset.range (n + 1),
        if min k (n - k) = n / 2 then (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) else 0) =
        (n.choose (n / 2) : ℝ) * r ^ (n / 2) * (1 - r) ^ (n - n / 2) := by
      rw [Finset.sum_eq_single (n / 2)]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      · intro k hk hne
        rw [Finset.mem_range] at hk
        exact ite_eq_right_iff.mpr fun hmin ↦ absurd hmin (by omega)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hcard, hsingle, hsub]
    ring

/-- Sum of the folded Bernoulli class-size weights equals the full binomial expansion over
`{0, ..., n}`. -/
theorem sum_bernoulliWeight_eq_bin {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∑ m ∈ Finset.range (n / 2 + 1), bernoulliStratumWeight n r m =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) := by
  have hcongr : ∑ m ∈ Finset.range (n / 2 + 1), bernoulliStratumWeight n r m =
      ∑ m ∈ Finset.range (n / 2 + 1), ∑ k ∈ Finset.range (n + 1),
        if min k (n - k) = m then (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) else 0 :=
    Finset.sum_congr rfl fun m hm ↦
      bernoulliStratumWeight_eq_sum_min hn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [hcongr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_single (min k (n - k))]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro m _ hm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega))) hnot

/-- For `1 ≤ n`, the folded Bernoulli class-size weights sum to `1`. -/
theorem sum_bernoulliWeight_eq_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∑ m ∈ Finset.range (n / 2 + 1), bernoulliStratumWeight n r m = 1 := by
  calc
    ∑ m ∈ Finset.range (n / 2 + 1), bernoulliStratumWeight n r m
        = ∑ θ : ParamSpace n, hierarchicalPrior n (bernoulliStratumWeight n r) θ :=
      (sum_hierarchicalPrior n (bernoulliStratumWeight n r)).symm
    _ = ∑ θ : ParamSpace n, bernoulliPrior n r θ :=
      Finset.sum_congr rfl fun θ _ ↦ (bernoulliPrior_eq_hierarchicalPrior n r θ).symm
    _ = 1 := sum_bernoulliPrior hn r

/-- Pushforward law identity: for `1 ≤ n`, `r ∈ [0, 1]`, and `m ≤ n / 2`, the folded Bernoulli
stratum weight `bernoulliStratumWeight n r m` equals the probability that `min Y (n - Y) = m`
under `Y ~ ProbabilityTheory.binomial n r`. -/
theorem bernoulliStratumWeight_eq_map_binomial {n : ℕ} (hn : 1 ≤ n) (r : unitInterval) {m : ℕ}
    (hm : m ≤ n / 2) :
    bernoulliStratumWeight n (r : ℝ) m =
      ((ProbabilityTheory.binomial n r).map (fun y ↦ min y (n - y))).real {m} := by
  let S : Set ℕ := (fun y ↦ min y (n - y)) ⁻¹' {m}
  rw [MeasureTheory.map_measureReal_apply .of_discrete .of_discrete,
    ← MeasureTheory.integral_indicator_one (s := S) .of_discrete,
    ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic,
    bernoulliStratumWeight_eq_sum_min hn (r : ℝ) hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : min k (n - k) = m <;> simp [S, hk]

/-- For `r ∈ (0, 1)`, `bernoulliPrior n r` is strictly positive everywhere on $\Theta_n$. -/
theorem bernoulliPrior_pos {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (θ : ParamSpace n) :
    0 < bernoulliPrior n r θ := by
  rw [bernoulliPrior_def]
  have hs : 0 < 1 - r := sub_pos.mpr hr.2
  have hr0 : 0 < r := hr.1
  positivity

/-- Uniform specialization (`r = 1 / 2`): `bernoulliPrior n (1 / 2) θ = 2 ^ (1 - (n : ℤ))`. -/
theorem bernoulliPrior_half (n : ℕ) (θ : ParamSpace n) :
    bernoulliPrior n (1 / 2) θ = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rw [bernoulliPrior_def]
  have hm : classOneSize θ.1 ≤ n := classOneSize_le θ.1
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_add, ← pow_add,
    Nat.add_sub_of_le hm, Nat.sub_add_cancel hm]
  have hpow : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
  rw [← two_mul, hpow, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

/-- For `1 ≤ n`, `bernoulliPrior n (1 / 2)` coincides with the uniform prior `1 / |\Theta_n|`
on $\Theta_n$. -/
theorem bernoulliPrior_half_eq_inv_card {n : ℕ} (hn : 1 ≤ n) (θ : ParamSpace n) :
    bernoulliPrior n (1 / 2) θ = 1 / (Fintype.card (ParamSpace n) : ℝ) := by
  rw [bernoulliPrior_half, card_paramSpace hn, Nat.cast_pow, Nat.cast_ofNat,
    one_div, ← zpow_natCast, ← zpow_neg]
  congr 1; omega

/-- Pairwise prior ratio for the uniform specialization `bernoulliPrior n (1 / 2)` equals `1`. -/
theorem bernoulliPrior_half_ratio (n : ℕ) (θ η : ParamSpace n) :
    bernoulliPrior n (1 / 2) η / bernoulliPrior n (1 / 2) θ = 1 := by
  rw [bernoulliPrior_half, bernoulliPrior_half, div_self (zpow_ne_zero _ (by norm_num))]

/-- Square-root prior ratio for the uniform specialization `bernoulliPrior n (1 / 2)`
equals `1`. -/
theorem sqrt_bernoulliPrior_half_ratio (n : ℕ) (θ η : ParamSpace n) :
    Real.sqrt (bernoulliPrior n (1 / 2) η / bernoulliPrior n (1 / 2) θ) = 1 := by
  rw [bernoulliPrior_half_ratio, Real.sqrt_one]

/-- Upper bound `2 * exp (g * n / 2)` on the pairwise ratio of `bernoulliPrior n r` when
`max (r / (1 - r)) ((1 - r) / r) ≤ exp g`. -/
theorem bernoulliPrior_ratio_le_of_le_exp {n : ℕ} {r g : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hg : max (r / (1 - r)) ((1 - r) / r) ≤ Real.exp g) (θ η : ParamSpace n) :
    bernoulliPrior n r η / bernoulliPrior n r θ ≤ 2 * Real.exp (g * n / 2) := by
  set m₁ := classOneSize η.1
  set m₂ := classOneSize θ.1
  have hm₁ : m₁ ≤ n / 2 := classOneSize_le_half η
  have hm₂ : m₂ ≤ n / 2 := classOneSize_le_half θ
  have hbd : bernoulliPrior n r η / bernoulliPrior n r θ ≤
      2 * max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) := by
    rw [bernoulliPrior_def, bernoulliPrior_def]
    exact (bernoulliFoldedWeight_ratio_bounds hm₁ hm₂ hr.1 hr.2).2
  set M := max (r / (1 - r)) ((1 - r) / r)
  have hs : 0 < 1 - r := sub_pos.mpr hr.2
  have hM_ge_one : 1 ≤ M := by
    rcases le_or_gt r (1 - r) with hle | hgt
    · exact ((one_le_div hr.1).mpr hle).trans (le_max_right _ _)
    · exact ((one_le_div hs).mpr hgt.le).trans (le_max_left _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hexp_le : (((m₂ : ℤ) - m₁ : ℤ) : ℝ) ≤ (n : ℝ) / 2 := by
    have h_nat : (m₂ : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast hm₂
    have h_div : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
      linarith
    have hm1_nonneg : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
    push_cast; linarith
  have hpow_le : M ^ ((m₂ : ℤ) - m₁) ≤ M ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_intCast M ((m₂ : ℤ) - m₁)]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge_one hexp_le
  have hM_exp : M ^ ((n : ℝ) / 2) ≤ Real.exp (g * n / 2) :=
    (Real.rpow_le_rpow hM_pos.le hg (by positivity)).trans_eq (by rw [← Real.exp_mul]; ring_nf)
  calc
    bernoulliPrior n r η / bernoulliPrior n r θ
        ≤ 2 * M ^ ((m₂ : ℤ) - m₁) := hbd
    _ ≤ 2 * M ^ ((n : ℝ) / 2) := by gcongr
    _ ≤ 2 * Real.exp (g * n / 2) := by gcongr

/-- Upper bound `2 * exp (g * n / 2)` on the pairwise ratio of `bernoulliPrior n r` when
`log (max (r / (1 - r)) ((1 - r) / r)) ≤ g`. -/
theorem bernoulliPrior_ratio_le {n : ℕ} {r g : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) (θ η : ParamSpace n) :
    bernoulliPrior n r η / bernoulliPrior n r θ ≤ 2 * Real.exp (g * n / 2) := by
  have hM_pos : 0 < max (r / (1 - r)) ((1 - r) / r) :=
    lt_max_of_lt_left (div_pos hr.1 (sub_pos.mpr hr.2))
  exact bernoulliPrior_ratio_le_of_le_exp hr ((Real.log_le_iff_le_exp hM_pos).mp hg) θ η

/-! ### Uniform-on-Class-Size Prior -/

/-- Uniform class-size weight `1 / (1 + ⌊n / 2⌋)` on `{0, ..., ⌊n / 2⌋}`. -/
noncomputable def uniformSizeWeight (n : ℕ) : ℕ → ℝ :=
  fun _ ↦ 1 / (1 + (n / 2 : ℕ))

/-- Defining formula for `uniformSizeWeight`. -/
theorem uniformSizeWeight_def (n m : ℕ) :
    uniformSizeWeight n m = 1 / (1 + (n / 2 : ℕ)) := by rfl

/-- Uniform-on-class-size hierarchical prior on $\Theta_n$. -/
noncomputable def uniformSizePrior (n : ℕ) (θ : ParamSpace n) : ℝ :=
  hierarchicalPrior n (uniformSizeWeight n) θ

/-- Defining formula for `uniformSizePrior`. -/
theorem uniformSizePrior_def (n : ℕ) (θ : ParamSpace n) :
    uniformSizePrior n θ = hierarchicalPrior n (uniformSizeWeight n) θ := by rfl

/-- Explicit point-mass formula `1 / ((1 + ⌊n / 2⌋) * |\Theta_{n, m_θ}|)` for
`uniformSizePrior`. -/
theorem uniformSizePrior_eq (n : ℕ) (θ : ParamSpace n) :
    uniformSizePrior n θ =
      1 / ((1 + (n / 2 : ℕ) : ℝ) * (paramStratum n (classOneSize θ.1)).card) := by
  rw [uniformSizePrior_def, hierarchicalPrior_def, uniformSizeWeight_def, div_div]

/-- `uniformSizePrior n` is strictly positive everywhere on $\Theta_n$. -/
theorem uniformSizePrior_pos (n : ℕ) (θ : ParamSpace n) : 0 < uniformSizePrior n θ := by
  refine hierarchicalPrior_pos (fun m _ ↦ ?_) θ
  rw [uniformSizeWeight_def]; positivity

/-- `uniformSizePrior n` sums to `1` over $\Theta_n$. -/
theorem sum_uniformSizePrior (n : ℕ) : ∑ θ : ParamSpace n, uniformSizePrior n θ = 1 := by
  simp_rw [uniformSizePrior_def]
  rw [sum_hierarchicalPrior]
  have hsum : ∑ m ∈ Finset.range (n / 2 + 1), uniformSizeWeight n m =
      ((n / 2 + 1 : ℕ) : ℝ) * (1 / (1 + ((n / 2 : ℕ) : ℝ))) := by
    simp [uniformSizeWeight_def]
  have hcast : ((n / 2 + 1 : ℕ) : ℝ) = 1 + ((n / 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hsum, hcast, mul_one_div_cancel (by positivity)]

/-- Exact pairwise ratio identity for `uniformSizePrior`. -/
theorem uniformSizePrior_ratio_eq (n : ℕ) (θ η : ParamSpace n) :
    uniformSizePrior n η / uniformSizePrior n θ =
      (paramStratum n (classOneSize θ.1)).card / (paramStratum n (classOneSize η.1)).card := by
  rw [uniformSizePrior_def, uniformSizePrior_def,
    hierarchicalPrior_ratio (uniformSizeWeight n) (by rw [uniformSizeWeight_def]; positivity),
    uniformSizeWeight_def, uniformSizeWeight_def]
  have hden : (1 / (1 + ((n / 2 : ℕ) : ℝ))) ≠ 0 := by positivity
  rw [mul_comm ((paramStratum n (classOneSize θ.1)).card : ℝ),
    mul_comm ((paramStratum n (classOneSize η.1)).card : ℝ),
    mul_div_mul_left _ _ hden]

/-- Binomial-coefficient upper bound `π_n(η) / π_n(θ) ≤ C(n, m_θ)` for `uniformSizePrior`. -/
theorem uniformSizePrior_ratio_le_choose (n : ℕ) (θ η : ParamSpace n) :
    uniformSizePrior n η / uniformSizePrior n θ ≤ (n.choose (classOneSize θ.1) : ℝ) := by
  rw [uniformSizePrior_ratio_eq]
  have hη : (1 : ℝ) ≤ (paramStratum n (classOneSize η.1)).card := by
    exact_mod_cast card_paramStratum_pos (classOneSize_le_half η)
  have hθ :
      ((paramStratum n (classOneSize θ.1)).card : ℝ) ≤ (n.choose (classOneSize θ.1) : ℝ) := by
    exact_mod_cast card_paramStratum_le_choose n (classOneSize θ.1)
  calc
    ((paramStratum n (classOneSize θ.1)).card : ℝ) / (paramStratum n (classOneSize η.1)).card
        ≤ ((paramStratum n (classOneSize θ.1)).card : ℝ) / 1 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hη
    _ = ((paramStratum n (classOneSize θ.1)).card : ℝ) := div_one _
    _ ≤ (n.choose (classOneSize θ.1) : ℝ) := hθ

/-- Upper bound `π_n(η) / π_n(θ) ≤ (2 * exp 1) ^ (n / 2)` for `uniformSizePrior`. -/
theorem uniformSizePrior_ratio_le (n : ℕ) (θ η : ParamSpace n) :
    uniformSizePrior n η / uniformSizePrior n θ ≤ (2 * Real.exp 1) ^ ((n : ℝ) / 2) := by
  have hm : classOneSize θ.1 ≤ n := classOneSize_le θ.1
  have hchoose_le : (n.choose (classOneSize θ.1) : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : n.choose (classOneSize θ.1) ≤ 2 ^ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans_eq (Nat.sum_range_choose n)
    exact_mod_cast hnat
  have h2_eq : (2 : ℝ) ^ n = (4 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast]
    congr 1; ring
  have h4_le : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    uniformSizePrior n η / uniformSizePrior n θ
        ≤ (n.choose (classOneSize θ.1) : ℝ) := uniformSizePrior_ratio_le_choose n θ η
    _ ≤ (2 : ℝ) ^ n := hchoose_le
    _ = (4 : ℝ) ^ ((n : ℝ) / 2) := h2_eq
    _ ≤ (2 * Real.exp 1) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) h4_le (by positivity)

/-- Exponential form of `uniformSizePrior_ratio_le` with growth constant `g = 1 + log 2`. -/
theorem uniformSizePrior_ratio_le_exp (n : ℕ) (θ η : ParamSpace n) :
    uniformSizePrior n η / uniformSizePrior n θ ≤ 2 * Real.exp ((1 + Real.log 2) * n / 2) := by
  have h_eq : (2 * Real.exp 1) ^ ((n : ℝ) / 2) = Real.exp ((1 + Real.log 2) * n / 2) := by
    have h2e : 2 * Real.exp 1 = Real.exp (1 + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2e, ← Real.exp_mul]; congr 1; ring
  have hexp_pos : 0 < Real.exp ((1 + Real.log 2) * n / 2) := Real.exp_pos _
  exact (uniformSizePrior_ratio_le n θ η).trans (by rw [h_eq]; linarith)

end Papers.arxiv_2105_08478
