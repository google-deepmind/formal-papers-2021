module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Goal Seeking
   Quadratic Unconstrained Binary Optimization", arXiv:2103.12951 (v2),
   https://arxiv.org/abs/2103.12951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2103_12951.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landscape Local-Optima Bounds and Lemma 1 Errata Repair

Combinatorial cardinality and monotonicity analysis of the QUBO local-optima estimators in
Section 2 (Equations (1)–(4) and Lemma 1) of Verma and Lewis (`arXiv:2103.12951v2`), built
under standard Lean axioms.

## Main declarations

- **Hamming ball cardinality**: `card_hammingBall_eq_hammingBallCard`, `hammingBallCard_pos`,
  `hammingBallCard_strictMono`, `hammingBallCard_le_two_pow_sub_one`.
- **Exact estimator monotonicity & Lemma 1 counterexample**: `localOptimaEstimate_pos`,
  `localOptimaEstimate_strictAnti`, `localOptimaEstimate_four_zero`,
  `localOptimaEstimate_four_one`, `lemma1_counterexample`,
  `two_le_localOptimaEstimate_of_two_mul_add_two_le`.
- **Lovász exponential lower-bound proxy**: `lovasz_exponent_sign_eq`,
  `lovaszLocalOptimaBound_pos`, `log_lovaszLocalOptimaBound`,
  `hasDerivAt_log_lovaszLocalOptimaBound`, `deriv_log_lovaszLocalOptimaBound`,
  `lovaszLocalOptimaBound_strictMonoOn`.

## Source correspondence

Corresponds to `targetQv8a.tex` (`arXiv:2103.12951v2`),
Section 2, Equations (1)–(4) and Lemma 1 (lines 171–195).

## Formalization Notes

Lemma 1 of `targetQv8a.tex` (lines 182–195) asserts that the exact estimator
`M(n, l) = 2^n / ∑_{i=0}^l choose(n, i)` in Equation (2) increases with the neighborhood radius
`l`. Because the denominator `hammingBallCard n l` is strictly increasing for `0 ≤ l ≤ n`,
`localOptimaEstimate n l` is in fact strictly *decreasing* (`localOptimaEstimate_strictAnti`), as
witnessed by `lemma1_counterexample` at `n = 4` (`M(4, 1) = 16 / 5 < 16 = M(4, 0)`). Moreover, the
proof of Lemma 1 upper-bounds the denominator via the Lovász tail bound (Equation (3)) and
substitutes it into the denominator of Equation (2) without reversing the inequality, yielding the
exponential *lower* bound `lovaszLocalOptimaBound n l` in Equation (4), which is strictly
increasing in `l` for `0 ≤ l` and `2 * l + 2 ≤ n` (`lovaszLocalOptimaBound_strictMonoOn`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_12951

/-! ### Hamming ball cardinality in `{0, 1}^n` -/

section HammingBall

/-- Bijection between binary vectors `Fin n → Bool` and coordinate-flip subsets `Finset (Fin n)`
centered at `x₀`. -/
private def hammingBallEquiv {n : ℕ} (x₀ : Fin n → Bool) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i ↦ x₀ i ≠ x i
  invFun S := fun i ↦ Bool.xor (x₀ i) (decide (i ∈ S))
  left_inv x := by
    funext i
    cases hx0 : x₀ i <;> cases hx : x i <;> simp [hx0, hx]
  right_inv S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> cases hx0 : x₀ i <;> simp [hi]

private lemma hammingDist_eq_card_hammingBallEquiv {n : ℕ} (x₀ x : Fin n → Bool) :
    hammingDist x₀ x = (hammingBallEquiv x₀ x).card := by
  rw [hammingDist]
  rfl

/-- The number of binary vectors in `{0, 1}^n` within Hamming distance `l` of `x₀` equals
`hammingBallCard n l = ∑_{i=0}^l choose(n, i)`. -/
theorem card_hammingBall_eq_hammingBallCard (n l : ℕ) (x₀ : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ hammingDist x₀ x ≤ l).card =
      hammingBallCard n l := by
  rw [← Finset.card_map (hammingBallEquiv x₀).toEmbedding]
  have hmap :
      (Finset.univ.filter fun x : Fin n → Bool ↦ hammingDist x₀ x ≤ l).map
        (hammingBallEquiv x₀).toEmbedding =
      (Finset.range (l + 1)).biUnion fun i ↦ Finset.univ.powersetCard i := by
    ext S
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨x, hdist, rfl⟩
      rw [hammingDist_eq_card_hammingBallEquiv] at hdist
      exact ⟨(hammingBallEquiv x₀ x).card, Nat.lt_succ_of_le hdist, rfl⟩
    · rintro ⟨i, hi, hcard⟩
      refine ⟨(hammingBallEquiv x₀).symm S, ?_, Equiv.apply_symm_apply _ _⟩
      rw [hammingDist_eq_card_hammingBallEquiv, Equiv.apply_symm_apply, hcard]
      exact Nat.le_of_lt_succ hi
  rw [hmap, Finset.card_biUnion, hammingBallCard_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj ↦ ?_
    have hiS := (Finset.mem_powersetCard.mp hSi).2
    have hjS := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hiS.symm.trans hjS)

/-- Every Hamming ball cardinality `∑_{i=0}^l choose(n, i)` is strictly positive. -/
theorem hammingBallCard_pos (n l : ℕ) : 0 < hammingBallCard n l := by
  rw [hammingBallCard_def]
  have hmem : 0 ∈ Finset.range (l + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ l)
  have hle : n.choose 0 ≤ ∑ i ∈ Finset.range (l + 1), n.choose i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  simp only [Nat.choose_zero_right] at hle
  omega

/-- For `l₁ < l₂ ≤ n`, the Hamming ball cardinality `hammingBallCard n l` is strictly increasing
in `l`. -/
theorem hammingBallCard_strictMono {n l₁ l₂ : ℕ} (hl₁ : l₁ < l₂) (hl₂ : l₂ ≤ n) :
    hammingBallCard n l₁ < hammingBallCard n l₂ := by
  have hstep : hammingBallCard n l₁ < hammingBallCard n (l₁ + 1) := by
    rw [hammingBallCard_def (n := n) (l := l₁ + 1), Finset.sum_range_succ, ← hammingBallCard_def]
    have hpos : 0 < n.choose (l₁ + 1) := Nat.choose_pos (by omega)
    omega
  have hmono : hammingBallCard n (l₁ + 1) ≤ hammingBallCard n l₂ := by
    rw [hammingBallCard_def, hammingBallCard_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact lt_of_lt_of_le hstep hmono

/-- When `2 * l + 2 ≤ n`, symmetry of binomial coefficients bounds `hammingBallCard n l` by
half the hypercube, i.e., `hammingBallCard n l ≤ 2 ^ (n - 1)`. -/
theorem hammingBallCard_le_two_pow_sub_one {n l : ℕ} (h : 2 * l + 2 ≤ n) :
    hammingBallCard n l ≤ 2 ^ (n - 1) := by
  let A := Finset.range (l + 1)
  let B := A.image fun i ↦ n - i
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_range] at hxA
    rcases Finset.mem_image.mp hxB with ⟨i, hiA, rfl⟩
    rw [Finset.mem_range] at hiA
    omega
  have hsub : A ∪ B ⊆ Finset.range (n + 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · rw [Finset.mem_range] at hxA ⊢
      omega
    · rcases Finset.mem_image.mp hxB with ⟨i, hiA, rfl⟩
      rw [Finset.mem_range] at hiA ⊢
      omega
  have hsumB : ∑ j ∈ B, n.choose j = hammingBallCard n l := by
    rw [Finset.sum_image]
    · rw [hammingBallCard_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact Nat.choose_symm (by omega)
    · intro i hi j hj hij
      have hi' : i ∈ A := Finset.mem_coe.mp hi
      have hj' : j ∈ A := Finset.mem_coe.mp hj
      rw [Finset.mem_range] at hi' hj'
      dsimp only at hij
      omega
  have hdouble : 2 * hammingBallCard n l ≤ 2 ^ n := by
    calc 2 * hammingBallCard n l
        = (∑ j ∈ A, n.choose j) + (∑ j ∈ B, n.choose j) := by
          rw [hsumB, hammingBallCard_def]
          dsimp only [A]
          ring
      _ = ∑ j ∈ A ∪ B, n.choose j := (Finset.sum_union hdisj).symm
      _ ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ n := Nat.sum_range_choose n
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  omega

end HammingBall

/-! ### Exact local-optima estimator `M(n, l)` and Lemma 1 errata repair -/

section ExactEstimator

/-- The Equation (2) local-optima estimator `localOptimaEstimate n l` is strictly positive. -/
theorem localOptimaEstimate_pos (n l : ℕ) : 0 < localOptimaEstimate n l := by
  rw [localOptimaEstimate_def]
  have hpos : (0 : ℝ) < (hammingBallCard n l : ℝ) := Nat.cast_pos.mpr (hammingBallCard_pos n l)
  positivity

/-- **Lemma 1 Errata Repair (Part A)**: for `l₁ < l₂ ≤ n`, the exact Equation (2) estimator
`M(n, l) = 2^n / ∑_{i=0}^l choose(n, i)` is strictly *decreasing* (antitone) in `l`. -/
theorem localOptimaEstimate_strictAnti {n l₁ l₂ : ℕ} (hl₁ : l₁ < l₂) (hl₂ : l₂ ≤ n) :
    localOptimaEstimate n l₂ < localOptimaEstimate n l₁ := by
  rw [localOptimaEstimate_def, localOptimaEstimate_def]
  have hlt : (hammingBallCard n l₁ : ℝ) < (hammingBallCard n l₂ : ℝ) :=
    Nat.cast_lt.mpr (hammingBallCard_strictMono hl₁ hl₂)
  have hpos : (0 : ℝ) < (hammingBallCard n l₁ : ℝ) := Nat.cast_pos.mpr (hammingBallCard_pos n l₁)
  exact div_lt_div_of_pos_left (by positivity) hpos hlt

/-- Exact value `M(4, 0) = 16` of the Equation (2) estimator at `n = 4, l = 0`. -/
theorem localOptimaEstimate_four_zero : localOptimaEstimate 4 0 = 16 := by
  have h0 : hammingBallCard 4 0 = 1 := by decide
  rw [localOptimaEstimate_def, h0]
  norm_num

/-- Exact value `M(4, 1) = 16 / 5` of the Equation (2) estimator at `n = 4, l = 1`. -/
theorem localOptimaEstimate_four_one : localOptimaEstimate 4 1 = 16 / 5 := by
  have h1 : hammingBallCard 4 1 = 5 := by decide
  rw [localOptimaEstimate_def, h1]
  norm_num

/-- **Counterexample to literal Lemma 1**: at `n = 4`, increasing the neighborhood radius from
`l = 0` to `l = 1` strictly *decreases* `M(4, l)` from `16` to `16 / 5`. -/
theorem lemma1_counterexample : localOptimaEstimate 4 1 < localOptimaEstimate 4 0 := by
  rw [localOptimaEstimate_four_zero, localOptimaEstimate_four_one]
  norm_num

/-- Whenever `2 * l + 2 ≤ n`, the exact estimator satisfies `2 ≤ localOptimaEstimate n l`,
matching the `l → -∞` asymptote of the Lovász lower bound `lovaszLocalOptimaBound`. -/
theorem two_le_localOptimaEstimate_of_two_mul_add_two_le {n l : ℕ} (h : 2 * l + 2 ≤ n) :
    2 ≤ localOptimaEstimate n l := by
  rw [localOptimaEstimate_def]
  have hball : (hammingBallCard n l : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast hammingBallCard_le_two_pow_sub_one h
  have hpos : (0 : ℝ) < (hammingBallCard n l : ℝ) := Nat.cast_pos.mpr (hammingBallCard_pos n l)
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [le_div_iff₀ hpos]
  linarith

end ExactEstimator

/-! ### Lovász exponential lower-bound proxy and monotonicity -/

section LovaszBound

/-- Sign-flip algebraic identity connecting the exponent in Equation (3) with denominator
`4 (1 + l - n)` to the exponent in Equation (4) with denominator `4 (n - l - 1)`. -/
theorem lovasz_exponent_sign_eq {n l : ℝ} (hl : l ≠ n - 1) :
    -((n - 2 * l - 2) ^ 2 / (4 * (1 + l - n))) =
      (n - 2 * l - 2) ^ 2 / (4 * (n - l - 1)) := by
  have h1 : 1 + l - n ≠ 0 := by
    intro h
    apply hl
    linarith
  have h2 : n - l - 1 ≠ 0 := by
    intro h
    apply hl
    linarith
  field_simp
  ring

/-- The Equation (4) exponential proxy `lovaszLocalOptimaBound n l` is strictly positive. -/
theorem lovaszLocalOptimaBound_pos (n l : ℝ) : 0 < lovaszLocalOptimaBound n l := by
  rw [lovaszLocalOptimaBound_def]
  positivity

/-- Logarithm of the Equation (4) Lovász local-optima bound:
`log(M̃(n, l)) = log 2 - (n - 2 l - 2)^2 / (4 (n - l - 1))`. -/
theorem log_lovaszLocalOptimaBound (n l : ℝ) :
    Real.log (lovaszLocalOptimaBound n l) =
      Real.log 2 - (n - 2 * l - 2) ^ 2 / (4 * (n - l - 1)) := by
  rw [lovaszLocalOptimaBound_def, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Exact derivative of `l ↦ log(lovaszLocalOptimaBound n l)` for `l ≠ n - 1`:
`d/dl log(M̃(n, l)) = (n - 2 l - 2)(3 n - 2 l - 2) / (4 (n - l - 1)^2)`. -/
theorem hasDerivAt_log_lovaszLocalOptimaBound {n l : ℝ} (hl : l ≠ n - 1) :
    HasDerivAt (fun x ↦ Real.log (lovaszLocalOptimaBound n x))
      ((n - 2 * l - 2) * (3 * n - 2 * l - 2) / (4 * (n - l - 1) ^ 2)) l := by
  have hfn : (fun x ↦ Real.log (lovaszLocalOptimaBound n x)) =
      fun x ↦ Real.log 2 - (n - 2 * x - 2) ^ 2 / (4 * (n - x - 1)) := by
    funext x
    exact log_lovaszLocalOptimaBound n x
  rw [hfn]
  have hnum1 : HasDerivAt (fun x ↦ n - 2 * x - 2) (-2) l := by
    simpa using ((hasDerivAt_const l n).sub ((hasDerivAt_id l).const_mul 2)).sub_const 2
  have hnum : HasDerivAt (fun x ↦ (n - 2 * x - 2) ^ 2)
      (2 * (n - 2 * l - 2) ^ (2 - 1) * (-2)) l := hnum1.pow 2
  have hden : HasDerivAt (fun x ↦ 4 * (n - x - 1)) (-4) l := by
    have hinner : HasDerivAt (fun x ↦ n - x - 1) (-1) l := by
      simpa using ((hasDerivAt_const l n).sub (hasDerivAt_id l)).sub_const 1
    simpa using hinner.const_mul 4
  have hden_ne : 4 * (n - l - 1) ≠ 0 := by
    intro h
    apply hl
    linarith
  have hquot := hnum.div hden hden_ne
  refine ((hasDerivAt_const l (Real.log 2)).sub hquot).congr_deriv ?_
  have hnl : n - l - 1 ≠ 0 := by
    intro h
    apply hl
    linarith
  field_simp
  ring

/-- Derivative value of `l ↦ log(lovaszLocalOptimaBound n l)` for `l ≠ n - 1`. -/
theorem deriv_log_lovaszLocalOptimaBound {n l : ℝ} (hl : l ≠ n - 1) :
    deriv (fun x ↦ Real.log (lovaszLocalOptimaBound n x)) l =
      (n - 2 * l - 2) * (3 * n - 2 * l - 2) / (4 * (n - l - 1) ^ 2) :=
  (hasDerivAt_log_lovaszLocalOptimaBound hl).deriv

/-- **Lemma 1 Errata Repair (Part B)**: for any `n : ℝ`, the Equation (4) Lovász exponential
lower-bound proxy `lovaszLocalOptimaBound n` is strictly increasing in `l` on the radius regime
`{l : ℝ | 0 ≤ l ∧ 2 * l + 2 ≤ n}`. -/
theorem lovaszLocalOptimaBound_strictMonoOn (n : ℝ) :
    StrictMonoOn (lovaszLocalOptimaBound n) {l : ℝ | 0 ≤ l ∧ 2 * l + 2 ≤ n} := by
  let S : Set ℝ := {l : ℝ | 0 ≤ l ∧ 2 * l + 2 ≤ n}
  have hconv : Convex ℝ S := by
    have hEq : S = Set.Ici (0 : ℝ) ∩ Set.Iic ((n - 2) / 2) := by
      ext l
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hEq]
    exact (convex_Ici (0 : ℝ)).inter (convex_Iic ((n - 2) / 2))
  have hlog_mono : StrictMonoOn (fun x ↦ Real.log (lovaszLocalOptimaBound n x)) S := by
    refine strictMonoOn_of_deriv_pos hconv ?_ ?_
    · intro x hx
      have hne : x ≠ n - 1 := by
        rcases hx with ⟨hx0, hxn⟩
        linarith
      exact (hasDerivAt_log_lovaszLocalOptimaBound hne).continuousAt.continuousWithinAt
    · intro x hx
      have hxS : x ∈ S := interior_subset hx
      rcases hxS with ⟨hx0, hxn⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hmem : x + ε / 2 ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith
      have hx_eps : x + ε / 2 ∈ S := interior_subset (hball hmem)
      have hlt : 2 * x + 2 < n := by
        rcases hx_eps with ⟨_, hxn'⟩
        linarith
      have hne : x ≠ n - 1 := by linarith
      rw [deriv_log_lovaszLocalOptimaBound hne]
      have hnum1 : 0 < n - 2 * x - 2 := by linarith
      have hnum2 : 0 < 3 * n - 2 * x - 2 := by linarith
      have hden_ne : n - x - 1 ≠ 0 := by linarith
      positivity
  intro x hx y hy hxy
  have hlt := hlog_mono hx hy hxy
  have hexp := Real.exp_strictMono hlt
  rwa [Real.exp_log (lovaszLocalOptimaBound_pos n x),
    Real.exp_log (lovaszLocalOptimaBound_pos n y)] at hexp

end LovaszBound

end Papers.arxiv_2103_12951
