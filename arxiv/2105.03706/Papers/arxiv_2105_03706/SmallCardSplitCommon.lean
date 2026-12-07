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
public import Papers.arxiv_2105_03706.UpperBoundStats

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2105_03706.GaussianCdf

/-!
# Shared Coin-Flip, Moment, Gaussian Window, and Fiber Helpers for $B_k[1]$ Splits

Shared combinatorial, algebraic, and Berry–Esseen Gaussian-window lemmas used by the random
balanced-partition upper bounds in `SmallCardSplit` and `SmallCardSplitMid` for Section 2
(Theorem 1.6) of Johnston, Tait, and Timmons (`arXiv:2105.03706v2`).

## Main declarations

* **List and real arithmetic helpers**: `mem_list_ofFn_iff`,
  `rpow_neg_third_le_ten_neg_four`, `rpow_neg_two_thirds_le`, `one_sub_mul_le_pow`.
* **Coin-flip subsets and empirical moments**: `posSub`, `posSub_def`, `negSub`, `negSub_def`,
  `boolFlip`, `boolFlip_def`, `signedBoolSum`, `signedBoolSum_def`,
  `negSub_eq_posSub_boolFlip`, `signedBoolSum_boolFlip`, `posSub_subset`, `negSub_subset`,
  `mem_posSub_iff`, `mem_negSub_iff`, `sum_posSub_eq`, `card_posSub_eq`,
  `sum_sub_const_eq_card_mul_intMean_sub`, `sum_sub_intMean_posSub`,
  `sum_sq_sub_intMean_coe_eq`, `sum_sq_sub_intMean_posSub`,
  `sum_sq_sub_eq_card_mul_intVariance_add`.
* **Product Berry–Esseen and Gaussian window bounds**: `indepFun_prod_fst_snd_comp`,
  `measureReal_prod_sidonSampleMeasure`, `sSup_abs_neg_sumRV_sub_cdf_gaussianReal_le`,
  `mul_exp_div_sub_two_mul_sSup_le_measureReal_shifted_Ioc`, `goodSplit_kolmogorov_part`,
  `goodSplit_gaussian_ratio_lb`.
* **Exact fiber counting**: `two_pow_sub_one_le_factorial`, `count_coe_list_ofFn`,
  `sum_map_coe_ofFn`, `card_ofFn_mul_prod_count_factorial_le`,
  `card_filter_pairDiff_in_Ioc_le`, `card_boolFun_fixing_disjoint_sets`,
  `card_triple_fiber_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_03706

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. List Membership and Real Exponent Inequalities -/

/-- Membership in `List.ofFn a` is equivalent to being an image `a i` for some `i : Fin p`. -/
theorem mem_list_ofFn_iff {α : Type*} :
    ∀ (p : ℕ) (a : Fin p → α) (z : α), z ∈ List.ofFn a ↔ ∃ i : Fin p, a i = z
  | 0, _, _ => by simp
  | p + 1, a, z => by
    rw [List.ofFn_succ', List.concat_eq_append, List.mem_append, List.mem_singleton,
      mem_list_ofFn_iff p (fun i ↦ a i.castSucc) z]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun hz ↦ ⟨Fin.last p, hz.symm⟩),
      ?_⟩
    rintro ⟨i, hi⟩
    by_cases h : i.1 < p
    · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
    · have hl : i = Fin.last p :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp h))
      exact Or.inr (hl ▸ hi).symm

/-- For `10^12 ≤ k`, `k^(-1/3) ≤ 1 / 10000`. -/
theorem rpow_neg_third_le_ten_neg_four {k : ℕ} (hk : 10 ^ 12 ≤ k) :
    (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 10000 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h13 : (10000 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (by omega : 10000 ^ 3 ≤ k) : (10000 : ℝ) ^ 3 ≤ k)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [show ((10000 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 10000 by
      rw [← Real.rpow_natCast (10000 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num] at h
  rw [Real.rpow_neg hk_pos.le]
  exact (inv_anti₀ (by norm_num) h13).trans_eq (by norm_num)

/-- For `10^12 ≤ k`, `k^(-2/3) ≤ (1 / 10000) * k^(-1/3)`. -/
theorem rpow_neg_two_thirds_le {k : ℕ} (hk : 10 ^ 12 ≤ k) :
    (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (1 / 10000 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (k : ℝ) ^ (-(2 / 3 : ℝ)) = ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hk_pos.le]
    congr 1; norm_num, sq]
  exact mul_le_mul_of_nonneg_right (rpow_neg_third_le_ten_neg_four hk) (by positivity)

/-- Bernoulli's inequality in the form `1 - m * x ≤ (1 - x)^m` for `x ≤ 1`. -/
theorem one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have hmx : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
    have hexp : (1 - (m : ℝ) * x) * (1 - x) = 1 - ((m : ℝ) + 1) * x + (m : ℝ) * x ^ 2 := by ring
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### 2. Balanced Coin-Flip Subsets and Moment Identities -/

/-- The subset `A^+` of elements `x ∈ A` selected with `η x = true`. -/
def posSub (A : Finset ℤ) (η : ↥A → Bool) : Finset ℤ :=
  (Finset.univ.filter fun x : ↥A ↦ η x = true).image Subtype.val

/-- Definitional equality unfolding `posSub`. -/
theorem posSub_def (A : Finset ℤ) (η : ↥A → Bool) :
    posSub A η = (Finset.univ.filter fun x : ↥A ↦ η x = true).image Subtype.val := by
  rfl

/-- The subset `A^-` of elements `x ∈ A` selected with `η x = false`. -/
def negSub (A : Finset ℤ) (η : ↥A → Bool) : Finset ℤ :=
  (Finset.univ.filter fun x : ↥A ↦ η x = false).image Subtype.val

/-- Definitional equality unfolding `negSub`. -/
theorem negSub_def (A : Finset ℤ) (η : ↥A → Bool) :
    negSub A η = (Finset.univ.filter fun x : ↥A ↦ η x = false).image Subtype.val := by
  rfl

/-- Bitwise negation of a coin-flip assignment `η : ↥A → Bool`. -/
def boolFlip {A : Finset ℤ} (η : ↥A → Bool) : ↥A → Bool := fun x ↦ !(η x)

/-- Definitional equality unfolding `boolFlip`. -/
theorem boolFlip_def {A : Finset ℤ} (η : ↥A → Bool) :
    boolFlip η = fun x ↦ !(η x) := by
  rfl

/-- Signed Rademacher sum `∑ x : ↥A, (if η x then 1 else -1) * f x`. -/
def signedBoolSum {A : Finset ℤ} (η : ↥A → Bool) (f : ↥A → ℝ) : ℝ :=
  ∑ x : ↥A, (if η x then (1 : ℝ) else -1) * f x

/-- Definitional equality unfolding `signedBoolSum`. -/
theorem signedBoolSum_def {A : Finset ℤ} (η : ↥A → Bool) (f : ↥A → ℝ) :
    signedBoolSum η f = ∑ x : ↥A, (if η x then (1 : ℝ) else -1) * f x := by
  rfl

/-- Flipping `η` swaps `negSub` and `posSub`. -/
theorem negSub_eq_posSub_boolFlip (A : Finset ℤ) (η : ↥A → Bool) :
    negSub A η = posSub A (boolFlip η) := by
  ext z
  simp [negSub_def, posSub_def, boolFlip_def]

/-- Flipping `η` negates `signedBoolSum`. -/
theorem signedBoolSum_boolFlip {A : Finset ℤ} (η : ↥A → Bool) (f : ↥A → ℝ) :
    signedBoolSum (boolFlip η) f = -signedBoolSum η f := by
  simp only [signedBoolSum_def, boolFlip_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : η x = true <;> simp [h]

/-- `posSub A η` is a subset of `A`. -/
theorem posSub_subset (A : Finset ℤ) (η : ↥A → Bool) : posSub A η ⊆ A := fun _ hz ↦
  let ⟨x, _, hx⟩ := Finset.mem_image.mp (posSub_def A η ▸ hz)
  hx ▸ x.2

/-- `negSub A η` is a subset of `A`. -/
theorem negSub_subset (A : Finset ℤ) (η : ↥A → Bool) : negSub A η ⊆ A := by
  rw [negSub_eq_posSub_boolFlip]
  exact posSub_subset A (boolFlip η)

/-- Membership characterization for `posSub A η`. -/
theorem mem_posSub_iff {A : Finset ℤ} {η : ↥A → Bool} {z : ℤ} :
    z ∈ posSub A η ↔ ∃ h : z ∈ A, η ⟨z, h⟩ = true := by
  simp only [posSub_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨w, hw⟩, hx, hxz⟩ ↦ by dsimp only at hxz; subst hxz; exact ⟨hw, hx⟩,
    fun ⟨h, hη⟩ ↦ ⟨⟨z, h⟩, hη, rfl⟩⟩

/-- Membership characterization for `negSub A η`. -/
theorem mem_negSub_iff {A : Finset ℤ} {η : ↥A → Bool} {z : ℤ} :
    z ∈ negSub A η ↔ ∃ h : z ∈ A, η ⟨z, h⟩ = false := by
  rw [negSub_eq_posSub_boolFlip, mem_posSub_iff]
  simp [boolFlip_def]

/-- Sum of `g` over `posSub A η` expressed via the total sum over `A` and `signedBoolSum`. -/
theorem sum_posSub_eq (A : Finset ℤ) (η : ↥A → Bool) (g : ℤ → ℝ) :
    ∑ y ∈ posSub A η, g y = ((∑ x : ↥A, g x.1) + signedBoolSum η fun x ↦ g x.1) / 2 := by
  rw [posSub_def, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finset.sum_filter,
    signedBoolSum_def, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : η x = true <;> simp [h]

/-- Cardinality of `posSub A η` expressed via `A.card` and `signedBoolSum η 1`. -/
theorem card_posSub_eq (A : Finset ℤ) (η : ↥A → Bool) :
    ((posSub A η).card : ℝ) = ((A.card : ℝ) + signedBoolSum η fun _ ↦ 1) / 2 := by
  have h := sum_posSub_eq A η (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe] at h
  exact h

/-- Sum of `(s - c)` over a nonempty integer finset `S` equals `|S| * (intMean S - c)`. -/
theorem sum_sub_const_eq_card_mul_intMean_sub {S : Finset ℤ} (hS : S.Nonempty) (c : ℝ) :
    ∑ s ∈ S, ((s : ℝ) - c) = (S.card : ℝ) * (intMean S - c) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, intMean_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hS.card_pos.ne')]

/-- Centered sum over `posSub A η` relative to `intMean A`. -/
theorem sum_sub_intMean_posSub {A : Finset ℤ} (hA : A.Nonempty) (η : ↥A → Bool) :
    ∑ y ∈ posSub A η, ((y : ℝ) - intMean A) =
      signedBoolSum η (fun x ↦ (x : ℝ) - intMean A) / 2 := by
  have h := sum_posSub_eq A η (fun z ↦ (z : ℝ) - intMean A)
  rw [Finset.sum_coe_sort A (fun z ↦ (z : ℝ) - intMean A),
    sum_sub_const_eq_card_mul_intMean_sub hA, sub_self, mul_zero, zero_add] at h
  exact h

/-- Sum of squared deviations `(x - intMean A)^2` over `↥A` equals `|A| * intVariance A`. -/
theorem sum_sq_sub_intMean_coe_eq (A : Finset ℤ) :
    ∑ x : ↥A, ((x : ℝ) - intMean A) ^ 2 = (A.card : ℝ) * intVariance A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [Finset.sum_coe_sort A (fun z ↦ ((z : ℝ) - intMean A) ^ 2), intVariance_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_pos.ne')]

/-- Sum of `(y - intMean A)^2` over `posSub A η` expressed via `intVariance A` and
`signedBoolSum`. -/
theorem sum_sq_sub_intMean_posSub (A : Finset ℤ) (η : ↥A → Bool) :
    ∑ y ∈ posSub A η, ((y : ℝ) - intMean A) ^ 2 =
      ((A.card : ℝ) * intVariance A +
        signedBoolSum η (fun x ↦ ((x : ℝ) - intMean A) ^ 2)) / 2 := by
  rw [sum_posSub_eq, sum_sq_sub_intMean_coe_eq A]

/-- Parallel-axis identity: `∑ s ∈ S, (s - c)^2 = |S| * intVariance S + |S| * (intMean S - c)^2`
for nonempty `S`. -/
theorem sum_sq_sub_eq_card_mul_intVariance_add {S : Finset ℤ} (hS : S.Nonempty) (c : ℝ) :
    ∑ s ∈ S, ((s : ℝ) - c) ^ 2 =
      (S.card : ℝ) * intVariance S + (S.card : ℝ) * (intMean S - c) ^ 2 := by
  have hzero := sum_sub_const_eq_card_mul_intMean_sub hS (intMean S)
  rw [sub_self, mul_zero] at hzero
  have hrew : ∀ s : ℤ, ((s : ℝ) - c) ^ 2 = ((s : ℝ) - intMean S) ^ 2 +
      2 * (intMean S - c) * ((s : ℝ) - intMean S) + (intMean S - c) ^ 2 := fun _ ↦ by ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, intVariance_def]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hS.card_pos.ne')]

/-! ### 3. Product Berry–Esseen Approximation and Shifted Gaussian Window -/

/-- Functions of independent coordinates under a product probability measure are independent. -/
theorem indepFun_prod_fst_snd_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (g : β → ℝ) :
    IndepFun (fun ab : α × β ↦ f ab.1) (fun ab : α × β ↦ g ab.2) (μ.prod ν) := by
  rw [IndepFun_iff]
  rintro t₁ t₂ ⟨s₁, _, rfl⟩ ⟨s₂, _, rfl⟩
  have h1 : (fun ab : α × β ↦ f ab.1) ⁻¹' s₁ = (f ⁻¹' s₁) ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  have h2 : (fun ab : α × β ↦ g ab.2) ⁻¹' s₂ = Set.univ ×ˢ (g ⁻¹' s₂) := by ext ⟨a, b⟩; simp
  have hi : ((f ⁻¹' s₁) ×ˢ Set.univ) ∩ (Set.univ ×ˢ (g ⁻¹' s₂)) = (f ⁻¹' s₁) ×ˢ (g ⁻¹' s₂) := by
    ext ⟨a, b⟩; simp
  rw [h1, h2, hi, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- Product-measure counting formula for events under
`sidonSampleMeasure p A₁ × sidonSampleMeasure q A₂`. -/
theorem measureReal_prod_sidonSampleMeasure {p q : ℕ} {A₁ A₂ : Finset ℤ}
    (Q : (Fin p → ↥A₁) × (Fin q → ↥A₂) → Prop) [DecidablePred Q] :
    ((sidonSampleMeasure p A₁).prod (sidonSampleMeasure q A₂)).real {ab | Q ab} =
      ((Finset.univ.filter Q).card : ℝ) / ((A₁.card : ℝ) ^ p * (A₂.card : ℝ) ^ q) := by
  have hset : {ab : (Fin p → ↥A₁) × (Fin q → ↥A₂) | Q ab} = ↑(Finset.univ.filter Q) := by
    ext ab; simp
  have hpt : ∀ ab : (Fin p → ↥A₁) × (Fin q → ↥A₂),
      ((sidonSampleMeasure p A₁).prod (sidonSampleMeasure q A₂)).real {ab} =
        ((A₁.card : ℝ) ^ p * (A₂.card : ℝ) ^ q)⁻¹ := by
    rintro ⟨a, b⟩
    have hs : ({(a, b)} : Set ((Fin p → ↥A₁) × (Fin q → ↥A₂))) = {a} ×ˢ {b} := by
      ext ⟨a', b'⟩; simp
    rw [measureReal_def, hs, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, sidonSampleMeasure_real_singleton, sidonSampleMeasure_real_singleton,
      mul_inv]
  rw [hset, ← sum_measureReal_singleton]
  simp only [hpt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Berry–Esseen Kolmogorov distance bound for `-sumRV k A` relative to
`N(0, k * intVariance A)`. -/
theorem sSup_abs_neg_sumRV_sub_cdf_gaussianReal_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hAne : A.Nonempty) (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hvar : 0 < intVariance A) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | -sumRV k A ω ≤ x} -
          cdf (gaussianReal 0 ⟨(k : ℝ) * intVariance A, by positivity⟩) x|) ≤
      27 / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
  have hne : Nonempty ↥A := hAne.to_subtype
  let P := sidonSampleMeasure k A
  let X : Fin k → (Fin k → ↥A) → ℝ := fun j ω ↦ -centeredCoordRV A j ω
  have hsum_var : ∑ j : Fin k, ∫ ω, X j ω ^ 2 ∂P = (k : ℝ) * intVariance A := by
    have hj : ∀ j : Fin k, ∫ ω, X j ω ^ 2 ∂P = intVariance A := fun j ↦ by
      simp_rw [X, neg_sq]; exact integral_centeredCoordRV_sq A j
    simp [hj]
  have hB : 0 < ∑ j : Fin k, ∫ ω, X j ω ^ 2 ∂P := by rw [hsum_var]; positivity
  have hbe := sSup_abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le (X := X)
    (fun _ ↦ (measurable_of_finite _).aemeasurable)
    ((iIndepFun_centeredCoordRV hAne).comp (fun _ u ↦ -u) fun _ ↦ measurable_neg)
    (fun _ ↦ Integrable.of_finite)
    (fun j ↦ by dsimp only [X]; rw [integral_neg, integral_centeredCoordRV, neg_zero]) hB
  have hsum_neg : ∀ ω : Fin k → ↥A, ∑ j : Fin k, X j ω = -sumRV k A ω := fun ω ↦ by
    simp [X, sumRV_apply]
  have hsum_cube : ∑ j : Fin k, ∫ ω, |X j ω| ^ 3 ∂P ≤ (k : ℝ) * (n : ℝ) * intVariance A := by
    have hj : ∀ j : Fin k, ∫ ω, |X j ω| ^ 3 ∂P ≤ (n : ℝ) * intVariance A := fun j ↦ by
      simp_rw [X, abs_neg]; exact integral_abs_centeredCoordRV_cube_le hA j
    exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  have hbe' : sSup (Set.range fun x : ℝ ↦ |(sidonSampleMeasure k A).real {ω | -sumRV k A ω ≤ x} -
        cdf (gaussianReal 0 ⟨(k : ℝ) * intVariance A, by positivity⟩) x|) ≤
      27 * ((√(∑ j : Fin k, ∫ ω, X j ω ^ 2 ∂P)) ^ 3)⁻¹ * ∑ j : Fin k, ∫ ω, |X j ω| ^ 3 ∂P := by
    have hcdf := congrArg (fun v : ℝ≥0 ↦ cdf (gaussianReal 0 v)) (Subtype.ext hsum_var :
      (⟨∑ j : Fin k, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩ : ℝ≥0) = ⟨(k : ℝ) * intVariance A, by positivity⟩)
    have h1 := hbe; simp_rw [hsum_neg] at h1; rw [hcdf] at h1; exact h1
  refine hbe'.trans ?_
  rw [hsum_var]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h_sqrt_eq : √((k : ℝ) * intVariance A) =
      √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) * (n : ℝ) := by
    rw [show (k : ℝ) * intVariance A = (k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 by
        field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hn_pos.le]
  have h_num : (k : ℝ) * (n : ℝ) * intVariance A =
      (√((k : ℝ) * (intVariance A / (n : ℝ) ^ 2))) ^ 2 * (n : ℝ) ^ 3 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  calc 27 * ((√((k : ℝ) * intVariance A)) ^ 3)⁻¹ * ∑ j : Fin k, ∫ ω, |X j ω| ^ 3 ∂P
      ≤ 27 * ((√((k : ℝ) * intVariance A)) ^ 3)⁻¹ * ((k : ℝ) * (n : ℝ) * intVariance A) :=
        mul_le_mul_of_nonneg_left hsum_cube (by positivity)
    _ = 27 / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
        rw [h_sqrt_eq, h_num]; field_simp

/-- Lower bound on the probability that `W` falls in the shifted interval `(-t - Δ, t - Δ]` in
terms of the Gaussian density minimum and twice the Kolmogorov distance. -/
theorem mul_exp_div_sub_two_mul_sSup_le_measureReal_shifted_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : AEMeasurable W P) {σ t Δ : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    2 * t * Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) -
        2 * sSup (Set.range fun x : ℝ ↦
          |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x|) ≤
      P.real {ω | -t - Δ < W ω ∧ W ω ≤ t - Δ} := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hnt : -t - Δ ≤ t - Δ := by linarith
  have hpt : ∀ x ∈ Set.Ioc (-t - Δ) (t - Δ),
      gaussianPDFReal 0 v (t + |Δ|) ≤ gaussianPDFReal 0 v x := fun x hx ↦ by
    rw [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hΔ1 : -|Δ| ≤ -Δ := neg_le_neg (le_abs_self Δ)
    have hΔ2 : -Δ ≤ |Δ| := neg_le_abs Δ
    have hx_sq : (x - 0) ^ 2 ≤ (t + |Δ| - 0) ^ 2 := by
      rw [sub_zero, sub_zero, sq_le_sq, abs_of_nonneg (add_nonneg ht (abs_nonneg Δ))]
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact div_le_div_of_nonneg_right (neg_le_neg hx_sq) (by positivity)
  have hgauss_lb : 2 * t * Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) ≤
      cdf (gaussianReal 0 v) (t - Δ) - cdf (gaussianReal 0 v) (-t - Δ) := by
    rw [cdf_eq_real, cdf_eq_real,
      ← measureReal_sdiff (Set.Iic_subset_Iic.mpr hnt) measurableSet_Iic, Set.Iic_sdiff_Iic]
    have hint_le : (2 * t) * gaussianPDFReal 0 v (t + |Δ|) ≤
        (gaussianReal 0 v).real (Set.Ioc (-t - Δ) (t - Δ)) := by
      calc (2 * t) * gaussianPDFReal 0 v (t + |Δ|)
          = volume.real (Set.Ioc (-t - Δ) (t - Δ)) * gaussianPDFReal 0 v (t + |Δ|) := by
            rw [Real.volume_real_Ioc_of_le hnt]; ring_nf
        _ = ∫ _ in Set.Ioc (-t - Δ) (t - Δ), gaussianPDFReal 0 v (t + |Δ|) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in Set.Ioc (-t - Δ) (t - Δ), gaussianPDFReal 0 v x :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Ioc hpt
        _ = (gaussianReal 0 v).real (Set.Ioc (-t - Δ) (t - Δ)) := by
            rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
              (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ gaussianPDFReal_nonneg 0 v x)]
    refine le_trans (le_of_eq ?_) hint_le
    rw [gaussianPDFReal_def]; dsimp only
    rw [show (v : ℝ) = σ ^ 2 from rfl, sub_zero, neg_div,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le, mul_inv]; ring
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 v) x|) :=
    ⟨2, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (by
      linarith [(abs_of_nonneg (measureReal_nonneg (μ := P) (s := {ω | W ω ≤ x}))).trans_le
        (measureReal_le_one (μ := P) (s := {ω | W ω ≤ x})),
        (abs_of_nonneg (cdf_nonneg (gaussianReal 0 v) x)).trans_le
          (cdf_le_one (gaussianReal 0 v) x)])⟩
  have h_pos := le_csSup hbdd ⟨t - Δ, rfl⟩
  have h_neg := le_csSup hbdd ⟨-t - Δ, rfl⟩
  have hmeas_sub : P.real {ω | -t - Δ < W ω ∧ W ω ≤ t - Δ} =
      P.real {ω | W ω ≤ t - Δ} - P.real {ω | W ω ≤ -t - Δ} := by
    have hpre : {ω | -t - Δ < W ω ∧ W ω ≤ t - Δ} = W ⁻¹' Set.Ioc (-t - Δ) (t - Δ) := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hW measurableSet_Ioc, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.mpr hnt) measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hW measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hW measurableSet_Iic]; rfl
  rw [hmeas_sub]
  linarith [hgauss_lb, neg_abs_le (P.real {ω | W ω ≤ t - Δ} - cdf (gaussianReal 0 v) (t - Δ)),
    le_abs_self (P.real {ω | W ω ≤ -t - Δ} - cdf (gaussianReal 0 v) (-t - Δ))]

/-- Comparison of the half-sample Berry–Esseen error term against `k * (intVariance A / n^2)`. -/
theorem goodSplit_kolmogorov_part {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A S : Finset ℤ} (hm_ge : (499 / 1000 : ℝ) * (k : ℝ) ≤ (m : ℝ))
    (hvar_pos : 0 < intVariance A) (hvarS_lo : (999 / 1000 : ℝ) * intVariance A ≤ intVariance S) :
    (27 : ℝ) / √((m : ℝ) * (intVariance S / (n : ℝ) ^ 2)) ≤
      (270 / 7 : ℝ) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
  have hδ_pos : 0 < intVariance A / (n : ℝ) ^ 2 :=
    div_pos hvar_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn))
  have hm_49 : (49 / 100 : ℝ) * (k : ℝ) * (intVariance A / (n : ℝ) ^ 2) ≤
      (m : ℝ) * (intVariance S / (n : ℝ) ^ 2) := by
    have h1 : (49 / 100 : ℝ) * (k : ℝ) ≤ (m : ℝ) * (999 / 1000 : ℝ) := by nlinarith
    have h2 : (999 / 1000 : ℝ) * (intVariance A / (n : ℝ) ^ 2) ≤ intVariance S / (n : ℝ) ^ 2 := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hvarS_lo (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ_pos.le,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)]
  have hsqrt : (7 / 10 : ℝ) * √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      √((m : ℝ) * (intVariance S / (n : ℝ) ^ 2)) := by
    have h1 := Real.sqrt_le_sqrt hm_49
    have h49 : √(49 / 100 : ℝ) = 7 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]; norm_num
    rwa [mul_assoc, Real.sqrt_mul (by norm_num), h49] at h1
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt).trans_eq (by ring)

/-- Quantitative lower bound on the ratio of the shifted Gaussian window probability estimate to
`2 * t / (n * √(π * k / 2))`. -/
theorem goodSplit_gaussian_ratio_lb {k n : ℕ} (hk : 10 ^ 12 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hδ : Real.pi / 24 ≤ intVariance A / (n : ℝ) ^ 2)
    {σ t Δ kol : ℝ} (hσ_pos : 0 < σ) (ht_pos : 0 < t)
    (hσ_lo : (999 / 1000 : ℝ) * (k : ℝ) * intVariance A ≤ σ ^ 2)
    (hσ_hi : σ ^ 2 ≤ (1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (k : ℝ) * intVariance A)
    (ht_ge : 3 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ≤ t)
    (ht_le : t ≤ (31 / 10 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ))
    (hΔ : |Δ| ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ))
    (hkol : kol ≤ (540 / 7 : ℝ) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2))) :
    1 - 249 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (2 * t * Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) - 2 * kol) *
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * t) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hvar_pos : 0 < intVariance A :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hn_pos)).mp (by linarith)
  have hu := rpow_neg_third_le_ten_neg_four hk
  have hu2 := rpow_neg_two_thirds_le hk
  have hexp_lb : 1 - 68 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) := by
    have h1 := Real.one_sub_le_exp_neg ((t + |Δ|) ^ 2 / (2 * σ ^ 2))
    have htΔ_sq : (t + |Δ|) ^ 2 ≤ (1681 / 100 : ℝ) * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ 2 := by
      linarith [pow_le_pow_left₀ (add_nonneg ht_pos.le (abs_nonneg _))
        (by linarith : t + |Δ| ≤ (41 / 10 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) 2]
    have hvar_lb : (3 / 24 : ℝ) * (n : ℝ) ^ 2 ≤ intVariance A := by
      have h1 : (3 / 24 : ℝ) ≤ intVariance A / (n : ℝ) ^ 2 := by linarith
      rwa [le_div_iff₀ (sq_pos_of_pos hn_pos)] at h1
    have h2σ_lb : (999 / 4000 : ℝ) * (k : ℝ) * (n : ℝ) ^ 2 ≤ 2 * σ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hvar_lb
        (by positivity : 0 ≤ (999 / 1000 : ℝ) * (k : ℝ))]
    have hk_cube : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (k : ℝ) = (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hk_pos.le]
      nth_rw 2 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_sub hk_pos]; congr 1; norm_num
    have hratio : (t + |Δ|) ^ 2 / (2 * σ ^ 2) ≤ 68 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc (t + |Δ|) ^ 2 / (2 * σ ^ 2) ≤
          ((1681 / 100 : ℝ) * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ 2) /
            ((999 / 4000 : ℝ) * (k : ℝ) * (n : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) htΔ_sq (by positivity) h2σ_lb
        _ = (67240 / 999 : ℝ) * (((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (k : ℝ)) := by field_simp; ring
        _ ≤ 68 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [hk_cube]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hσ_le : σ * √(2 * Real.pi) ≤
      (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) * ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) := by
    have hvar_quarter : intVariance A ≤ (n : ℝ) ^ 2 / 4 := by
      have hq := intVariance_div_sq_le_quarter hA
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)] at hq; linarith
    have hσ_ub : σ ≤ (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) * (√(k : ℝ) * (n : ℝ) / 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, show (√(k : ℝ) * (n : ℝ) / 2) ^ 2 = (k : ℝ) * ((n : ℝ) ^ 2 / 4) by
          rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring]
      have h15_le : 1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
        nlinarith [show 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) by positivity]
      have hvar_nn : 0 ≤ intVariance A := hvar_pos.le
      calc σ ^ 2 ≤ (1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (k : ℝ) * intVariance A := hσ_hi
        _ ≤ (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * (k : ℝ) * ((n : ℝ) ^ 2 / 4) := by gcongr
        _ = (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ((k : ℝ) * ((n : ℝ) ^ 2 / 4)) := by ring
    have hpi_eq : (√(k : ℝ) / 2) * √(2 * Real.pi) = √(Real.pi * (k : ℝ) / 2) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring
    exact (mul_le_mul_of_nonneg_right hσ_ub (Real.sqrt_nonneg _)).trans_eq (by rw [← hpi_eq]; ring)
  have hinv_σ : 1 - (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (σ * √(2 * Real.pi)) := by
    have h1 : (1 + (k : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ ≤
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (σ * √(2 * Real.pi)) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hσ_le (by positivity)).trans_eq
        (inv_mul_cancel_left₀ (by positivity) _)
    have h2 : 1 - (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (1 + (k : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) ^ (-(1 / 3 : ℝ)))]
    exact h2.trans h1
  have hmain_term : 1 - 69 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (2 * t * Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi))) *
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * t) := by
    rw [show (2 * t * Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi))) *
          ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * t) =
        Real.exp (-((t + |Δ|) ^ 2 / (2 * σ ^ 2))) *
          (((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (σ * √(2 * Real.pi))) by field_simp]
    have hcomb : 1 - 69 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (1 - 68 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
      nlinarith [sq_nonneg ((k : ℝ) ^ (-(1 / 3 : ℝ)))]
    exact hcomb.trans (mul_le_mul hexp_lb hinv_σ (by linarith) (Real.exp_pos _).le)
  have hkol_term : (2 * kol) * ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * t) ≤
      90 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hratio_sqrt :
        √(Real.pi * (k : ℝ) / 2) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤ 7 / 2 := by
      have hden_lb := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hδ hk_pos.le)
      have hsq : (√(Real.pi * (k : ℝ) / 2) / √((k : ℝ) * (Real.pi / 24))) ^ 2 ≤ (7 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          show (Real.pi * (k : ℝ) / 2) / ((k : ℝ) * (Real.pi / 24)) = 12 by field_simp; ring]
        norm_num
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_lb).trans
        (le_of_sq_le_sq hsq (by norm_num))
    have hnt_le : (n : ℝ) / t ≤ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le, ← one_div, div_le_iff₀ ht_pos]
      have hk13_pos : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (n : ℝ) = (1 / 3 : ℝ) * (1 / (k : ℝ) ^ (1 / 3 : ℝ)) *
              (3 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ht_ge (by positivity)
    calc (2 * kol) * ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * t)
        ≤ (2 * ((540 / 7 : ℝ) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)))) *
            ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * t) := by gcongr
      _ = (540 / 7 : ℝ) * ((n : ℝ) / t) *
            (√(Real.pi * (k : ℝ) / 2) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by field_simp
      _ ≤ (540 / 7 : ℝ) * ((1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (7 / 2 : ℝ) := by gcongr
      _ = 90 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  rw [sub_mul, sub_div]
  linarith [show 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) by positivity]

/-! ### 4. Exact Fiber Counting Helpers -/

/-- For `1 ≤ j`, `2^(j - 1) ≤ j!`. -/
theorem two_pow_sub_one_le_factorial {j : ℕ} (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · norm_num
    · have hih := ih (Nat.one_le_iff_ne_zero.mpr hj0)
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) hih

/-- Multiplicity of `x` in the multiset `(List.ofFn a : Multiset α)` equals the number of
coordinates `i : Fin p` with `a i = x`. -/
theorem count_coe_list_ofFn {α : Type*} [DecidableEq α] :
    ∀ (p : ℕ) (a : Fin p → α) (x : α),
      (List.ofFn a : Multiset α).count x = (Finset.univ.filter fun i : Fin p ↦ a i = x).card
  | 0, _, _ => by simp
  | p + 1, a, x => by
    have ih := count_coe_list_ofFn p (fun i ↦ a i.castSucc) x
    rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add, Multiset.count_add, ih,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    congr 1
    change ({a (Fin.last p)} : Multiset α).count x = if a (Fin.last p) = x then 1 else 0
    rw [Multiset.count_singleton]
    by_cases h : x = a (Fin.last p)
    · simp [h]
    · simp [h, Ne.symm h]

/-- Sum of `f` mapped over `Multiset.ofList (List.ofFn a)` equals `∑ i : Fin p, f (a i)`. -/
theorem sum_map_coe_ofFn {α : Type*} (f : α → ℤ) :
    ∀ (p : ℕ) (a : Fin p → α),
      ((Multiset.ofList (List.ofFn a)).map f).sum = ∑ i : Fin p, f (a i)
  | 0, _ => by simp
  | p + 1, a => by
    have ih := sum_map_coe_ofFn f p (fun i ↦ a i.castSucc)
    rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add, Multiset.map_add,
      Multiset.sum_add, ih, Fin.sum_univ_castSucc]; simp

/-- Orbit-stabilizer bound: the number of ordered tuples `a : Fin p → α` with multiset `m₀`
times `∏ x ∈ m₀.toFinset, (m₀.count x)!` is at most `p!`. -/
theorem card_ofFn_mul_prod_count_factorial_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ) (m₀ : Multiset α) :
    (Finset.univ.filter fun a : Fin p → α ↦ (List.ofFn a : Multiset α) = m₀).card *
      ∏ x ∈ m₀.toFinset, (m₀.count x).factorial ≤ p.factorial := by
  let F := {a : Fin p → α // (List.ofFn a : Multiset α) = m₀}
  rcases isEmpty_or_nonempty F with hEmpty | hNonempty
  · have hzero : (Finset.univ.filter fun a : Fin p → α ↦ (List.ofFn a : Multiset α) = m₀).card =
        0 := by rw [← Fintype.card_subtype]; exact @Fintype.card_eq_zero _ _ hEmpty
    simp [hzero]
  · obtain ⟨a₀⟩ := hNonempty
    let fib (a : F) (x : m₀.toFinset) : Finset (Fin p) :=
      Finset.univ.filter fun i : Fin p ↦ a.1 i = x.1
    have hcard : ∀ (a : F) (x : m₀.toFinset), (fib a x).card = m₀.count x.1 := fun a x ↦ by
      dsimp only [fib]; rw [← count_coe_list_ofFn, a.2]
    let β (a : F) (x : m₀.toFinset) : ↥(fib a x) ≃ Fin (m₀.count x.1) :=
      (fib a x).equivFinOfCardEq (hcard a x)
    have hmem : ∀ (a : F) (i : Fin p), a.1 i ∈ m₀.toFinset := fun a i ↦ by
      let l := a.1; have hl : (List.ofFn l : Multiset α) = m₀ := a.2
      have hm : l i ∈ (List.ofFn l : Multiset α) :=
        Multiset.mem_coe.mpr ((mem_list_ofFn_iff p l (l i)).mpr ⟨i, rfl⟩)
      rw [hl] at hm; exact Multiset.mem_toFinset.mpr hm
    let mapIdx (a : F) (σ : ∀ x : m₀.toFinset, Equiv.Perm (Fin (m₀.count x.1)))
        (i : Fin p) : Fin p :=
      let x : m₀.toFinset := ⟨a.1 i, hmem a i⟩
      ((β a₀ x).symm (σ x (β a x ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))).1
    have ha0_map : ∀ a σ i, a₀.1 (mapIdx a σ i) = a.1 i := fun a σ i ↦ by
      dsimp only [mapIdx]
      exact (Finset.mem_filter.mp ((β a₀ ⟨a.1 i, hmem a i⟩).symm _).2).2
    have hmap_val : ∀ {a σ i} {x' : m₀.toFinset} (hi : a.1 i = x'.1),
        mapIdx a σ i =
          ((β a₀ x').symm (σ x' (β a x' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hi⟩⟩))).1 := by
      intro a σ i x' hi
      have hx : (⟨a.1 i, hmem a i⟩ : m₀.toFinset) = x' := Subtype.ext hi
      subst hx; rfl
    let g : F × (∀ x : m₀.toFinset, Equiv.Perm (Fin (m₀.count x.1))) → Equiv.Perm (Fin p) :=
      fun ⟨a, σ⟩ ↦
        have hinj : Function.Injective (mapIdx a σ) := fun i₁ i₂ heq ↦ by
          have ha_eq : a.1 i₁ = a.1 i₂ := (ha0_map a σ i₁).symm.trans (heq ▸ ha0_map a σ i₂)
          let x : m₀.toFinset := ⟨a.1 i₁, hmem a i₁⟩
          rw [hmap_val (a := a) (σ := σ) (x' := x) rfl,
            hmap_val (a := a) (σ := σ) (x' := x) ha_eq.symm] at heq
          exact congrArg Subtype.val ((β a x).injective ((σ x).injective
            ((β a₀ x).symm.injective (Subtype.ext heq))))
        Equiv.ofBijective (mapIdx a σ)
          ((Fintype.bijective_iff_injective_and_card (mapIdx a σ)).mpr ⟨hinj, rfl⟩)
    have hginj : Function.Injective g := by
      rintro ⟨a₁, σ₁⟩ ⟨a₂, σ₂⟩ h
      have ha_eq : a₁ = a₂ := Subtype.ext (funext fun i ↦ by
        have hi := congrArg (fun τ : Equiv.Perm (Fin p) ↦ a₀.1 (τ i)) h
        exact (ha0_map a₁ σ₁ i).symm.trans (hi.trans (ha0_map a₂ σ₂ i)))
      subst ha_eq
      refine Prod.ext rfl (funext fun x ↦ Equiv.ext fun j ↦ ?_)
      let u := (β a₁ x).symm j
      have hu : a₁.1 u.1 = x.1 := (Finset.mem_filter.mp u.2).2
      have hτ := congrArg (fun τ : Equiv.Perm (Fin p) ↦ τ u.1) h
      change mapIdx a₁ σ₁ u.1 = mapIdx a₁ σ₂ u.1 at hτ
      rw [hmap_val (a := a₁) (σ := σ₁) hu, hmap_val (a := a₁) (σ := σ₂) hu,
        show (⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩ : ↥(fib a₁ x)) = u from rfl,
        Equiv.apply_symm_apply] at hτ
      exact (β a₀ x).symm.injective (Subtype.ext hτ)
    have hle := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_fin] at hle
    simp_rw [Fintype.card_perm, Fintype.card_fin,
      Finset.prod_coe_sort m₀.toFinset (fun x ↦ (m₀.count x).factorial)] at hle
    exact hle

/-- For an additive $B_k[1]$ set `A` and `p + q = k`, at most `2 * t` pairs in
`disjointMultisetPairs A p q` have difference `disjointMultisetPairDiff M` inside `(μ - t, μ + t]`.
-/
theorem card_filter_pairDiff_in_Ioc_le {k p q : ℕ} (hpq : p + q = k) {A : Finset ℤ}
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) (μ : ℝ) (t : ℕ)
    [DecidablePred fun M : Sym ↥A p × Sym ↥A q ↦
      -((t : ℕ) : ℝ) < (disjointMultisetPairDiff M : ℝ) - μ ∧
        (disjointMultisetPairDiff M : ℝ) - μ ≤ ((t : ℕ) : ℝ)] :
    ((disjointMultisetPairs A p q).filter fun M ↦
        -((t : ℕ) : ℝ) < (disjointMultisetPairDiff M : ℝ) - μ ∧
          (disjointMultisetPairDiff M : ℝ) - μ ≤ ((t : ℕ) : ℝ)).card ≤
      2 * t := by
  let I := Finset.Ioc (⌊μ⌋ - (t : ℤ)) (⌊μ⌋ + (t : ℤ))
  let W := (disjointMultisetPairs A p q).filter fun M ↦
    -((t : ℕ) : ℝ) < (disjointMultisetPairDiff M : ℝ) - μ ∧
      (disjointMultisetPairDiff M : ℝ) - μ ≤ ((t : ℕ) : ℝ)
  have hmem_I : ∀ M ∈ W, disjointMultisetPairDiff M ∈ I := fun M hM ↦ by
    have hwin := (Finset.mem_filter.mp hM).2
    rw [Finset.mem_Ioc]
    have h1 : μ - ((t : ℤ) : ℝ) < (disjointMultisetPairDiff M : ℝ) := by push_cast; linarith
    have h2 : (disjointMultisetPairDiff M : ℝ) ≤ μ + ((t : ℤ) : ℝ) := by push_cast; linarith
    rw [← Int.floor_lt, Int.floor_sub_intCast] at h1
    rw [← Int.le_floor, Int.floor_add_intCast] at h2
    exact ⟨h1, h2⟩
  have hinj : (W : Set (Sym ↥A p × Sym ↥A q)).InjOn disjointMultisetPairDiff :=
    (injOn_disjointMultisetPairDiff hpq hSidon).mono
      fun _ hM ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hM).1
  calc W.card = (W.image disjointMultisetPairDiff).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ I.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmem_I)
    _ = 2 * t := by rw [Int.card_Ioc]; omega

/-- Number of Boolean assignments `η : α → Bool` taking `true` on `S₁` and `false` on a disjoint
set `S₂` equals `2 ^ (|α| - (|S₁| + |S₂|))`. -/
theorem card_boolFun_fixing_disjoint_sets {α : Type*} [Fintype α] [DecidableEq α]
    {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂) :
    (Finset.univ.filter fun η : α → Bool ↦
        (∀ x ∈ S₁, η x = true) ∧ (∀ y ∈ S₂, η y = false)).card =
      2 ^ (Fintype.card α - (S₁.card + S₂.card)) := by
  let R := Finset.univ \ (S₁ ∪ S₂)
  let F := Finset.univ.filter fun η : α → Bool ↦ (∀ x ∈ S₁, η x = true) ∧ (∀ y ∈ S₂, η y = false)
  let e : F ≃ (↥R → Bool) :=
    { toFun := fun η x ↦ η.1 x.1
      invFun := fun η' ↦
        ⟨fun x ↦ if hx1 : x ∈ S₁ then true else if hx2 : x ∈ S₂ then false else
            η' ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx1, hx2]⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by simp [hx], fun y hy ↦ by
            have hnot : y ∉ S₁ := Finset.disjoint_right.mp hdisj hy; simp [hnot, hy]⟩⟩
      left_inv := fun η ↦ Subtype.ext (funext fun x ↦ by
        have hspec := (Finset.mem_filter.mp η.2).2
        by_cases hx1 : x ∈ S₁
        · simp [hx1, hspec.1 x hx1]
        · by_cases hx2 : x ∈ S₂ <;> simp [hx1, hx2, hspec.2])
      right_inv := fun η' ↦ funext fun ⟨x, hx⟩ ↦ by
        have hnot : x ∉ S₁ ∧ x ∉ S₂ := by simpa [R] using Finset.mem_sdiff.mp hx
        simp [hnot.1, hnot.2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]
  dsimp only [R]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_union_of_disjoint hdisj]

/-- Fiber-product bound over a disjoint multiset pair `M ∈ disjointMultisetPairs A p q`: the product
of the number of consistent splits `η`, `p`-tuples realizing `M.1`, and `q`-tuples realizing `M.2`
is at most `2 ^ (|A| - k) * p! * q!`. -/
theorem card_triple_fiber_le {k p q : ℕ} (hpq : p + q = k) {A : Finset ℤ}
    (hkA : k ≤ A.card) {M : Sym ↥A p × Sym ↥A q} (hM : M ∈ disjointMultisetPairs A p q) :
    (Finset.univ.filter fun η : ↥A → Bool ↦
        (∀ x ∈ (M.1 : Multiset ↥A).toFinset, η x = true) ∧
        (∀ y ∈ (M.2 : Multiset ↥A).toFinset, η y = false)).card *
      (Finset.univ.filter fun a : Fin p → ↥A ↦
        (List.ofFn a : Multiset ↥A) = (M.1 : Multiset ↥A)).card *
      (Finset.univ.filter fun b : Fin q → ↥A ↦
        (List.ofFn b : Multiset ↥A) = (M.2 : Multiset ↥A)).card ≤
      2 ^ (A.card - k) * p.factorial * q.factorial := by
  have hdisj : Disjoint (M.1 : Multiset ↥A).toFinset (M.2 : Multiset ↥A).toFinset :=
    mem_disjointMultisetPairs.mp hM
  set r₁ := (M.1 : Multiset ↥A).toFinset.card
  set r₂ := (M.2 : Multiset ↥A).toFinset.card
  have hr1 : r₁ ≤ p := (Multiset.toFinset_card_le _).trans (by rw [Sym.card_coe])
  have hr2 : r₂ ≤ q := (Multiset.toFinset_card_le _).trans (by rw [Sym.card_coe])
  set P₁ := ∏ x ∈ (M.1 : Multiset ↥A).toFinset, ((M.1 : Multiset ↥A).count x).factorial
  set P₂ := ∏ y ∈ (M.2 : Multiset ↥A).toFinset, ((M.2 : Multiset ↥A).count y).factorial
  let Fη := Finset.univ.filter fun η : ↥A → Bool ↦
    (∀ x ∈ (M.1 : Multiset ↥A).toFinset, η x = true) ∧
      (∀ y ∈ (M.2 : Multiset ↥A).toFinset, η y = false)
  let Fa := Finset.univ.filter fun a : Fin p →
    ↥A ↦ (List.ofFn a : Multiset ↥A) = (M.1 : Multiset ↥A)
  let Fb := Finset.univ.filter fun b : Fin q →
    ↥A ↦ (List.ofFn b : Multiset ↥A) = (M.2 : Multiset ↥A)
  change Fη.card * Fa.card * Fb.card ≤ 2 ^ (A.card - k) * p.factorial * q.factorial
  have hFa := card_ofFn_mul_prod_count_factorial_le p (M.1 : Multiset ↥A)
  have hFb := card_ofFn_mul_prod_count_factorial_le q (M.2 : Multiset ↥A)
  have hpow_le_prod : ∀ {s : ℕ} (N : Sym ↥A s), 2 ^ (s - (N : Multiset ↥A).toFinset.card) ≤
      ∏ x ∈ (N : Multiset ↥A).toFinset, ((N : Multiset ↥A).count x).factorial := fun {s} N ↦ by
    have hsum : ∑ x ∈ (N : Multiset ↥A).toFinset, ((N : Multiset ↥A).count x - 1) =
        s - (N : Multiset ↥A).toFinset.card := by
      have hadd : ∑ x ∈ (N : Multiset ↥A).toFinset, (((N : Multiset ↥A).count x - 1) + 1) = s :=
        (Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
          (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hx)))).trans
          (by rw [Multiset.toFinset_sum_count_eq, Sym.card_coe])
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
      exact Nat.eq_sub_of_add_eq hadd
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun x hx ↦ two_pow_sub_one_le_factorial ?_
    exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hx))
  have hP1 := hpow_le_prod M.1
  have hP2 := hpow_le_prod M.2
  have hP_pos : 0 < P₁ * P₂ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hP1)
      (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hP2)
  have hFη : Fη.card = 2 ^ (A.card - (r₁ + r₂)) := by
    simpa [Fη, Fintype.card_coe] using card_boolFun_fixing_disjoint_sets hdisj
  have hexp_eq : (A.card - k) + ((p - r₁) + (q - r₂)) = A.card - (r₁ + r₂) := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hP_pos
  calc Fη.card * Fa.card * Fb.card * (P₁ * P₂)
      = 2 ^ (A.card - (r₁ + r₂)) * (Fa.card * P₁) * (Fb.card * P₂) := by rw [hFη]; ring
    _ ≤ 2 ^ (A.card - (r₁ + r₂)) * p.factorial * q.factorial :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hFa) hFb
    _ = 2 ^ (A.card - k) * (2 ^ (p - r₁) * 2 ^ (q - r₂)) * p.factorial * q.factorial := by
        rw [← pow_add, ← pow_add, hexp_eq]
    _ ≤ 2 ^ (A.card - k) * (P₁ * P₂) * p.factorial * q.factorial := by gcongr
    _ = (2 ^ (A.card - k) * p.factorial * q.factorial) * (P₁ * P₂) := by ring

end Papers.arxiv_2105_03706
