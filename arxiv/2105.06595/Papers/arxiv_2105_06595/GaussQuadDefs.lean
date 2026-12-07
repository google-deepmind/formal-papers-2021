module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Chen, Thomas Trogdon, Shashanka
   Ubaru, "Analysis of stochastic Lanczos quadrature for spectrum approximation",
   arXiv:2105.06595 (v2), https://arxiv.org/abs/2105.06595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06595.Defs

/-!
# Gaussian Quadrature Rules and Sign-Change Definitions

Gaussian quadrature definitions, uniqueness (`IsGaussQuadRule.unique`), upper/lower interlacing
envelopes (`gaussQuadLowerRules`, `gaussQuadUpperRules`), and sign-change predicates
(`HasSignChange`, `HasSignChangeOn`, `signChangeCountOn`, `weak_sign_iff`) for
`arXiv:2105.06595v2`, formalized under standard Lean axioms.

## Source correspondence

- `lanczos_spec_body.tex` Section 3.2 (lines 501–561) and `lanczos_spec_appendix.tex`
  lines 239–247.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2105_06595

section GaussianQuadratureAndSignChanges

/-- `IsGaussQuadRuleWith μ k θ d ν` asserts that `ν` is a $k$-point Gaussian quadrature rule for
`μ` realized by sorted nodes `θ : Fin k → ℝ` and nonnegative weights `d : Fin k → ℝ`. -/
def IsGaussQuadRuleWith (μ : ℝ → ℝ) (k : ℕ) (θ d : Fin k → ℝ) (ν : ℝ → ℝ) : Prop :=
  1 ≤ k ∧ Monotone θ ∧ (∀ j, 0 ≤ d j) ∧ (∀ x, ν x = stepCdf θ d x) ∧
    MomentsEqualUpTo μ ν (2 * k - 1)

/-- Definitional unfolding of `IsGaussQuadRuleWith`. -/
theorem isGaussQuadRuleWith_def (μ : ℝ → ℝ) (k : ℕ) (θ d : Fin k → ℝ) (ν : ℝ → ℝ) :
    IsGaussQuadRuleWith μ k θ d ν ↔
      1 ≤ k ∧ Monotone θ ∧ (∀ j, 0 ≤ d j) ∧ (∀ x, ν x = stepCdf θ d x) ∧
        MomentsEqualUpTo μ ν (2 * k - 1) := by
  rfl

/-- `IsGaussQuadRule μ k ν` asserts that `ν` is a $k$-point Gaussian quadrature rule for `μ`. -/
def IsGaussQuadRule (μ : ℝ → ℝ) (k : ℕ) (ν : ℝ → ℝ) : Prop :=
  ∃ θ d : Fin k → ℝ, IsGaussQuadRuleWith μ k θ d ν

/-- Definitional unfolding of `IsGaussQuadRule`. -/
theorem isGaussQuadRule_def (μ : ℝ → ℝ) (k : ℕ) (ν : ℝ → ℝ) :
    IsGaussQuadRule μ k ν ↔ ∃ θ d : Fin k → ℝ, IsGaussQuadRuleWith μ k θ d ν := by
  rfl

private lemma sum_weighted_eq_sum_image {k : ℕ} (θ d : Fin k → ℝ) (g : ℝ → ℝ) :
    ∑ j : Fin k, d j * g (θ j) =
      ∑ z ∈ (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image θ,
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ j = z), d j) * g z := by
  classical
  let s₀ : Finset (Fin k) := Finset.univ.filter fun j ↦ d j ≠ 0
  have hsplit : ∑ j : Fin k, d j * g (θ j) = ∑ j ∈ s₀, d j * g (θ j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ d j ≠ 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ d j ≠ 0), d j * g (θ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hj
        rw [hj, zero_mul]
    rw [hzero, add_zero]
  rw [hsplit,
    ← Finset.sum_fiberwise_of_maps_to (s := s₀) (fun _ hj ↦ Finset.mem_image_of_mem θ hj)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hθ : θ j = z
  · by_cases hd : d j ≠ 0
    · simp [hθ, hd]
    · have hd0 : d j = 0 := not_not.mp hd
      simp [hθ, hd0]
  · simp [hθ]

private lemma stepCdf_eq_sum_support {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j) :
    let S : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image θ
    let w : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ j = z), d j
    (∀ z ∈ S, 0 < w z) ∧
    (∀ x : ℝ, stepCdf θ d x = ∑ z ∈ S, w z * if z ≤ x then 1 else 0) ∧
    (∀ P : ℝ[X], ∑ j : Fin k, d j * P.eval (θ j) = ∑ z ∈ S, w z * P.eval z) := by
  classical
  refine ⟨fun z hz ↦ ?_,
    fun x ↦ by
      rw [stepCdf_apply]; exact sum_weighted_eq_sum_image θ d fun z ↦ if z ≤ x then 1 else 0,
    fun P ↦ sum_weighted_eq_sum_image θ d fun z ↦ P.eval z⟩
  rcases Finset.mem_image.mp hz with ⟨j₀, hj₀, rfl⟩
  rw [Finset.mem_filter] at hj₀
  exact lt_of_lt_of_le (lt_of_le_of_ne (hd j₀) hj₀.2.symm)
    (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩))

private lemma eq_and_weights_eq_of_subset {k : ℕ} (hk : 1 ≤ k) {S₁ S₂ : Finset ℝ}
    {w₁ w₂ : ℝ → ℝ} (hsub : S₂ ⊆ S₁) (hcard : S₁.card ≤ k) (hw₁ : ∀ z ∈ S₁, 0 < w₁ z)
    (heq : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
      ∑ z ∈ S₁, w₁ z * P.eval z = ∑ z ∈ S₂, w₂ z * P.eval z) :
    S₁ = S₂ ∧ ∀ z ∈ S₁, w₁ z = w₂ z := by
  classical
  have hw : ∀ z ∈ S₁, z ∈ S₂ ∧ w₁ z = w₂ z := by
    intro z₀ hz₀
    let Q : ℝ[X] := ∏ z ∈ S₁.erase z₀, (X - C z)
    have hQ_deg : Q.natDegree ≤ 2 * k - 1 := by
      have hle : Q.natDegree ≤ (S₁.erase z₀).card :=
        (natDegree_prod_le (S₁.erase z₀) fun z ↦ X - C z).trans (by simp)
      have hce : (S₁.erase z₀).card ≤ S₁.card := Finset.card_erase_le
      omega
    have hQ_eval : ∀ z ∈ S₁, z ≠ z₀ → Q.eval z = 0 := fun z hz hzz₀ ↦ by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hzz₀, hz⟩) (by simp)
    have hQ_ne : Q.eval z₀ ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro z hz; simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact (Finset.mem_erase.mp hz).1.symm
    have hL : ∑ z ∈ S₁, w₁ z * Q.eval z = w₁ z₀ * Q.eval z₀ := by
      rw [← Finset.add_sum_erase S₁ (fun z ↦ w₁ z * Q.eval z) hz₀, add_eq_left]
      exact Finset.sum_eq_zero fun z hz ↦
        by rw [hQ_eval z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1, mul_zero]
    have hR : ∑ y ∈ S₂, w₂ y * Q.eval y = if z₀ ∈ S₂ then w₂ z₀ * Q.eval z₀ else 0 := by
      split_ifs with hz₀₂
      · rw [← Finset.add_sum_erase S₂ (fun y ↦ w₂ y * Q.eval y) hz₀₂, add_eq_left]
        exact Finset.sum_eq_zero fun y hy ↦ by
          have hy' := Finset.mem_erase.mp hy
          rw [hQ_eval y (hsub hy'.2) hy'.1, mul_zero]
      · exact Finset.sum_eq_zero fun y hy ↦
          by rw [hQ_eval y (hsub hy) (fun h ↦ hz₀₂ (h ▸ hy)), mul_zero]
    have hmul := heq Q hQ_deg
    rw [hL, hR] at hmul
    split_ifs at hmul with hz₀₂
    · exact ⟨hz₀₂, mul_right_cancel₀ hQ_ne hmul⟩
    · exact absurd ((mul_eq_zero.mp hmul).resolve_right hQ_ne) (hw₁ z₀ hz₀).ne'
  exact ⟨Finset.Subset.antisymm (fun z hz ↦ (hw z hz).1) hsub, fun z hz ↦ (hw z hz).2⟩

private lemma subset_of_card_lt {k : ℕ} (hk : 1 ≤ k) {S₁ S₂ : Finset ℝ} {w₁ w₂ : ℝ → ℝ}
    (hcard₁ : S₁.card < k) (hw₂ : ∀ z ∈ S₂, 0 < w₂ z)
    (heq : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
      ∑ z ∈ S₁, w₁ z * P.eval z = ∑ z ∈ S₂, w₂ z * P.eval z) :
    S₂ ⊆ S₁ := by
  classical
  let P : ℝ[X] := ∏ z ∈ S₁, (X - C z) ^ 2
  have hdeg : P.natDegree ≤ 2 * k - 1 := by
    have hle : P.natDegree ≤ ∑ z ∈ S₁, ((X - C z) ^ 2).natDegree :=
      natDegree_prod_le S₁ fun z ↦ (X - C z) ^ 2
    have hsum : ∑ z ∈ S₁, ((X - C z) ^ 2).natDegree ≤ S₁.card * 2 :=
      (Finset.sum_le_card_nsmul S₁ (fun z ↦ ((X - C z) ^ 2).natDegree) 2 fun z _ ↦
        natDegree_pow_le.trans (by simp)).trans_eq (smul_eq_mul _ _)
    omega
  have hL0 : ∑ z ∈ S₁, w₁ z * P.eval z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have hPz : P.eval z = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero hz (by simp)
      rw [hPz, mul_zero]
  have hR0 : ∑ y ∈ S₂, w₂ y * P.eval y = 0 := (heq P hdeg).symm.trans hL0
  intro y hy
  have hy0 : w₂ y * P.eval y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ mul_nonneg (hw₂ u hu).le
      (by rw [eval_prod]; exact Finset.prod_nonneg fun z _ ↦ by simp [sq_nonneg])).mp hR0 y hy
  rcases mul_eq_zero.mp hy0 with hw0 | hPy
  · exact absurd hw0 (hw₂ y hy).ne'
  · rw [eval_prod, Finset.prod_eq_zero_iff] at hPy
    rcases hPy with ⟨z, hz, hzy⟩
    simp only [eval_pow, eval_sub, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, sub_eq_zero] at hzy
    rwa [hzy]

private lemma measureOfCdf_congr {μ₁ μ₂ : ℝ → ℝ} (h₁ : IsCdf μ₁) (h₂ : IsCdf μ₂) (h : μ₁ = μ₂) :
    measureOfCdf μ₁ h₁ = measureOfCdf μ₂ h₂ := by
  subst h; rfl

/-- Uniqueness of the $k$-point Gaussian quadrature rule: if `ν₁` and `ν₂` are both $k$-point
Gaussian quadrature rules for `μ`, then `ν₁ = ν₂`. -/
theorem IsGaussQuadRule.unique {μ : ℝ → ℝ} {k : ℕ} {ν₁ ν₂ : ℝ → ℝ}
    (h₁ : IsGaussQuadRule μ k ν₁) (h₂ : IsGaussQuadRule μ k ν₂) : ν₁ = ν₂ := by
  classical
  rcases h₁ with ⟨θ₁, d₁, hk, _, hd₁, hν₁_eq, hm₁⟩
  rcases h₂ with ⟨θ₂, d₂, _, _, hd₂, hν₂_eq, hm₂⟩
  have hν₁_cdf : IsCdf ν₁ := hm₁.isCdf_right
  have hν₂_cdf : IsCdf ν₂ := hm₂.isCdf_right
  have hmom := (momentsEqualUpTo_iff hν₁_cdf hν₂_cdf (2 * k - 1)).mp
    (momentsEqualUpTo_trans (momentsEqualUpTo_symm hm₁) hm₂)
  have hsum₁ : ∑ j, d₁ j = 1 := tendsto_nhds_unique
    ((tendsto_stepCdf_atTop_sum θ₁ d₁).congr fun x ↦ (hν₁_eq x).symm) hν₁_cdf.tendsto_atTop
  have hsum₂ : ∑ j, d₂ j = 1 := tendsto_nhds_unique
    ((tendsto_stepCdf_atTop_sum θ₂ d₂).congr fun x ↦ (hν₂_eq x).symm) hν₂_cdf.tendsto_atTop
  have hPoly : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
      ∑ j : Fin k, d₁ j * P.eval (θ₁ j) = ∑ j : Fin k, d₂ j * P.eval (θ₂ j) := by
    intro P hP
    have hp_mem : P ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) :=
      Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hP)
    rw [← integral_measureOfCdf_stepCdf θ₁ hd₁ hsum₁ (isCdf_stepCdf θ₁ hd₁ hsum₁)
        (fun x ↦ P.eval x),
      ← integral_measureOfCdf_stepCdf θ₂ hd₂ hsum₂ (isCdf_stepCdf θ₂ hd₂ hsum₂)
        (fun x ↦ P.eval x),
      measureOfCdf_congr _ hν₁_cdf (funext hν₁_eq).symm,
      measureOfCdf_congr _ hν₂_cdf (funext hν₂_eq).symm, (hmom P hp_mem).2.2]
  let S₁ : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d₁ j ≠ 0).image θ₁
  let w₁ : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ₁ j = z), d₁ j
  let S₂ : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d₂ j ≠ 0).image θ₂
  let w₂ : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ₂ j = z), d₂ j
  obtain ⟨hw₁, hstep₁, hsumP₁⟩ := stepCdf_eq_sum_support θ₁ hd₁
  obtain ⟨hw₂, hstep₂, hsumP₂⟩ := stepCdf_eq_sum_support θ₂ hd₂
  have heqS : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
      ∑ z ∈ S₁, w₁ z * P.eval z = ∑ z ∈ S₂, w₂ z * P.eval z := fun P hP ↦ by
    rw [← hsumP₁ P, ← hsumP₂ P, hPoly P hP]
  have hc₁_le : S₁.card ≤ k :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))
  have hc₂_le : S₂.card ≤ k :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))
  suffices hSw : S₁ = S₂ ∧ ∀ z ∈ S₁, w₁ z = w₂ z by
    ext x; rw [hν₁_eq x, hν₂_eq x, hstep₁ x, hstep₂ x]
    change (∑ z ∈ S₁, w₁ z * if z ≤ x then 1 else 0) =
      ∑ z ∈ S₂, w₂ z * if z ≤ x then 1 else 0
    rw [← hSw.1]; exact Finset.sum_congr rfl fun z hz ↦ by rw [hSw.2 z hz]
  by_cases hlt₁ : S₁.card < k
  · exact eq_and_weights_eq_of_subset hk (subset_of_card_lt hk hlt₁ hw₂ heqS) hc₁_le hw₁ heqS
  · by_cases hlt₂ : S₂.card < k
    · have heqS' : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
          ∑ z ∈ S₂, w₂ z * P.eval z = ∑ z ∈ S₁, w₁ z * P.eval z := fun P hP ↦ (heqS P hP).symm
      obtain ⟨hS', hw'⟩ :=
        eq_and_weights_eq_of_subset hk (subset_of_card_lt hk hlt₂ hw₁ heqS') hc₂_le hw₂ heqS'
      exact ⟨hS'.symm, fun z hz ↦ (hw' z (hS' ▸ hz)).symm⟩
    · have hc₁ : S₁.card = k := le_antisymm hc₁_le (not_lt.mp hlt₁)
      have hc₂ : S₂.card = k := le_antisymm hc₂_le (not_lt.mp hlt₂)
      let p₁ : ℝ[X] := ∏ z ∈ S₁, (X - C z)
      let p₂ : ℝ[X] := ∏ y ∈ S₂, (X - C y)
      have hp₁_mon : p₁.Monic := monic_prod_of_monic S₁ _ fun z _ ↦ monic_X_sub_C z
      have hp₂_mon : p₂.Monic := monic_prod_of_monic S₂ _ fun y _ ↦ monic_X_sub_C y
      have hp₁_deg : p₁.natDegree = k := by
        rw [natDegree_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z]; simp [hc₁]
      have hp₂_deg : p₂.natDegree = k := by
        rw [natDegree_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y]; simp [hc₂]
      have hq_deg : (p₁ - p₂).natDegree ≤ k - 1 := by
        by_cases hp12 : p₁ - p₂ = 0
        · simp [hp12]
        · have hdeg_lt : (p₁ - p₂).degree < p₁.degree := Polynomial.degree_sub_lt_left
            (by rw [Polynomial.degree_eq_natDegree hp₁_mon.ne_zero,
              Polynomial.degree_eq_natDegree hp₂_mon.ne_zero, hp₁_deg, hp₂_deg])
            hp₁_mon.ne_zero (hp₁_mon.leadingCoeff.trans hp₂_mon.leadingCoeff.symm)
          rw [Polynomial.degree_eq_natDegree hp12, Polynomial.degree_eq_natDegree hp₁_mon.ne_zero,
            hp₁_deg] at hdeg_lt
          have hlt_k : (p₁ - p₂).natDegree < k := WithBot.coe_lt_coe.mp hdeg_lt
          omega
      have hqp_deg : ((p₁ - p₂) * p₂).natDegree ≤ 2 * k - 1 := natDegree_mul_le.trans (by omega)
      have hR0 : ∑ y ∈ S₂, w₂ y * ((p₁ - p₂) * p₂).eval y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hp₂y : p₂.eval y = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero hy (by simp)
          simp [hp₂y]
      have hL0 : ∑ z ∈ S₁, w₁ z * (p₂.eval z) ^ 2 = 0 := by
        have hL_eq : ∑ z ∈ S₁, w₁ z * ((p₁ - p₂) * p₂).eval z =
            - ∑ z ∈ S₁, w₁ z * (p₂.eval z) ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hp₁z : p₁.eval z = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero hz (by simp)
          simp only [eval_mul, eval_sub, hp₁z, zero_sub]; ring
        have heq0 := heqS ((p₁ - p₂) * p₂) hqp_deg
        rw [hL_eq, hR0] at heq0
        linarith
      have hsub : S₁ ⊆ S₂ := by
        intro z hz
        have hz0 : w₁ z * (p₂.eval z) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
            mul_nonneg (hw₁ u hu).le (sq_nonneg _)).mp hL0 z hz
        rcases mul_eq_zero.mp hz0 with hw0 | hp₂z
        · exact absurd hw0 (hw₁ z hz).ne'
        · have hp₂z' : p₂.eval z = 0 := sq_eq_zero_iff.mp hp₂z
          rw [eval_prod, Finset.prod_eq_zero_iff] at hp₂z'
          rcases hp₂z' with ⟨y, hy, hyz⟩
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hyz
          rwa [hyz]
      have hS_eq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact eq_and_weights_eq_of_subset hk hS_eq.superset hc₁_le hw₁ heqS

/-- The $k$-point Gaussian quadrature rule $[\mu]_k^{\mathrm{gq}}$ for `μ`. -/
noncomputable def gaussQuadRule (μ : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  Classical.epsilon (IsGaussQuadRule μ k)

/-- Definitional unfolding of `gaussQuadRule`. -/
theorem gaussQuadRule_def (μ : ℝ → ℝ) (k : ℕ) :
    gaussQuadRule μ k = Classical.epsilon (IsGaussQuadRule μ k) := by rfl

/-- If `IsGaussQuadRule μ k ν`, then `gaussQuadRule μ k = ν`. -/
theorem gaussQuadRule_eq_of_isGaussQuadRule {μ : ℝ → ℝ} {k : ℕ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRule μ k ν) : gaussQuadRule μ k = ν :=
  (Classical.epsilon_spec ⟨ν, h⟩).unique h

/-- Whenever a $k$-point Gaussian quadrature rule exists, `gaussQuadRule μ k` satisfies
`IsGaussQuadRule μ k`. -/
theorem isGaussQuadRule_gaussQuadRule {μ : ℝ → ℝ} {k : ℕ}
    (h : ∃ ν, IsGaussQuadRule μ k ν) : IsGaussQuadRule μ k (gaussQuadRule μ k) :=
  Classical.epsilon_spec h

/-- Lower Gaussian quadrature envelope $[\mu]_k^{\downarrow}(x) :=
\sum_{j=1}^{k-1} d_j \mathbf{1}[\theta_{j+1} \le x]$. -/
noncomputable def gaussQuadLowerRules {k : ℕ} (θ d : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (k - 1), d ⟨j, by omega⟩ * if θ ⟨j + 1, by omega⟩ ≤ x then 1 else 0

/-- Definitional unfolding of `gaussQuadLowerRules`. -/
theorem gaussQuadLowerRules_def {k : ℕ} (θ d : Fin k → ℝ) (x : ℝ) :
    gaussQuadLowerRules θ d x =
      ∑ j : Fin (k - 1), d ⟨j, by omega⟩ * if θ ⟨j + 1, by omega⟩ ≤ x then 1 else 0 := by rfl

/-- Upper Gaussian quadrature envelope $[\mu]_k^{\uparrow}(x) :=
d_1 + \sum_{j=2}^{k} d_j \mathbf{1}[\theta_{j-1} \le x]$. -/
noncomputable def gaussQuadUpperRules {k : ℕ} (hk : 1 ≤ k) (θ d : Fin k → ℝ) (x : ℝ) : ℝ :=
  d ⟨0, hk⟩ +
    ∑ j : Fin (k - 1), d ⟨j + 1, by omega⟩ * if θ ⟨j, by omega⟩ ≤ x then 1 else 0

/-- Definitional unfolding of `gaussQuadUpperRules`. -/
theorem gaussQuadUpperRules_def {k : ℕ} (hk : 1 ≤ k) (θ d : Fin k → ℝ) (x : ℝ) :
    gaussQuadUpperRules hk θ d x =
      d ⟨0, hk⟩ +
        ∑ j : Fin (k - 1), d ⟨j + 1, by omega⟩ * if θ ⟨j, by omega⟩ ≤ x then 1 else 0 := by rfl

/-- When `θ` is monotone and `d` is nonnegative, `gaussQuadLowerRules θ d x ≤ stepCdf θ d x`. -/
theorem gaussQuadLowerRules_le_stepCdf {k : ℕ} {θ d : Fin k → ℝ} (hθ : Monotone θ)
    (hd : ∀ j, 0 ≤ d j) (x : ℝ) :
    gaussQuadLowerRules θ d x ≤ stepCdf θ d x := by
  cases k with
  | zero =>
    have h0 : IsEmpty (Fin (0 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    rw [gaussQuadLowerRules_def, stepCdf_apply, @Fintype.sum_empty _ _ _ _ h0, Fintype.sum_empty]
  | succ m =>
    rw [gaussQuadLowerRules_def, stepCdf_apply, Fin.sum_univ_castSucc]
    change (∑ j : Fin m, d j.castSucc * if θ j.succ ≤ x then 1 else 0) ≤
      (∑ j : Fin m, d j.castSucc * if θ j.castSucc ≤ x then 1 else 0) +
        d (Fin.last m) * if θ (Fin.last m) ≤ x then 1 else 0
    have hle : ∑ j : Fin m, d j.castSucc * (if θ j.succ ≤ x then 1 else 0) ≤
        ∑ j : Fin m, d j.castSucc * (if θ j.castSucc ≤ x then 1 else 0) := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hd j.castSucc)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ((hθ (Fin.castSucc_le_succ j)).trans h1) h2
      · exact zero_le_one
      · exact le_rfl
    have hnonneg : 0 ≤ d (Fin.last m) * if θ (Fin.last m) ≤ x then 1 else 0 :=
      mul_nonneg (hd (Fin.last m)) (by split_ifs <;> norm_num)
    linarith

/-- When `θ` is monotone and `d` is nonnegative, `stepCdf θ d x ≤ gaussQuadUpperRules hk θ d x`. -/
theorem stepCdf_le_gaussQuadUpperRules {k : ℕ} (hk : 1 ≤ k) {θ d : Fin k → ℝ} (hθ : Monotone θ)
    (hd : ∀ j, 0 ≤ d j) (x : ℝ) :
    stepCdf θ d x ≤ gaussQuadUpperRules hk θ d x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [gaussQuadUpperRules_def, stepCdf_apply, Fin.sum_univ_succ]
  change d ⟨0, hk⟩ * (if θ ⟨0, hk⟩ ≤ x then 1 else 0) +
      (∑ j : Fin m, d j.succ * if θ j.succ ≤ x then 1 else 0) ≤
    d ⟨0, hk⟩ + ∑ j : Fin m, d j.succ * if θ j.castSucc ≤ x then 1 else 0
  have h0 : d ⟨0, hk⟩ * (if θ ⟨0, hk⟩ ≤ x then 1 else 0) ≤ d ⟨0, hk⟩ :=
    mul_le_of_le_one_right (hd ⟨0, hk⟩) (by split_ifs <;> norm_num)
  have hrest : ∑ j : Fin m, d j.succ * (if θ j.succ ≤ x then 1 else 0) ≤
      ∑ j : Fin m, d j.succ * (if θ j.castSucc ≤ x then 1 else 0) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hd j.succ)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((hθ (Fin.castSucc_le_succ j)).trans h1) h2
    · exact zero_le_one
    · exact le_rfl
  linarith

/-- `HasSignChange γ x` asserts that `γ` changes sign at `x`. -/
def HasSignChange (γ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ x' < x, γ x' ≠ 0 ∧ {t : ℝ | x' < t ∧ γ t * γ x' < 0}.Nonempty ∧
    x = sInf {t : ℝ | x' < t ∧ γ t * γ x' < 0}

/-- Definitional unfolding of `HasSignChange`. -/
theorem hasSignChange_def (γ : ℝ → ℝ) (x : ℝ) :
    HasSignChange γ x ↔
      ∃ x' < x, γ x' ≠ 0 ∧ {t : ℝ | x' < t ∧ γ t * γ x' < 0}.Nonempty ∧
        x = sInf {t : ℝ | x' < t ∧ γ t * γ x' < 0} := Iff.rfl

/-- `HasSignChangeOn γ a b x` asserts that `γ` has a sign change at `x ∈ (a, b)` witnessed on
`(a, x)`. -/
def HasSignChangeOn (γ : ℝ → ℝ) (a b x : ℝ) : Prop :=
  x ∈ Set.Ioo a b ∧ ∃ x' ∈ Set.Ioo a x, γ x' ≠ 0 ∧
    {t : ℝ | x' < t ∧ γ t * γ x' < 0}.Nonempty ∧
    x = sInf {t : ℝ | x' < t ∧ γ t * γ x' < 0}

/-- Definitional unfolding of `HasSignChangeOn`. -/
theorem hasSignChangeOn_def (γ : ℝ → ℝ) (a b x : ℝ) :
    HasSignChangeOn γ a b x ↔
      x ∈ Set.Ioo a b ∧ ∃ x' ∈ Set.Ioo a x, γ x' ≠ 0 ∧
        {t : ℝ | x' < t ∧ γ t * γ x' < 0}.Nonempty ∧
        x = sInf {t : ℝ | x' < t ∧ γ t * γ x' < 0} := Iff.rfl

/-- Any sign change on `(a, b)` is a global sign change on `ℝ`. -/
theorem HasSignChangeOn.hasSignChange {γ : ℝ → ℝ} {a b x : ℝ} (h : HasSignChangeOn γ a b x) :
    HasSignChange γ x := by
  rcases h with ⟨_, x', hx', hx'0, hne, hinf⟩
  exact ⟨x', hx'.2, hx'0, hne, hinf⟩

/-- `signChangeCountOn γ a b s` asserts that `γ` changes sign at least `s` times on `(a, b)`. -/
def signChangeCountOn (γ : ℝ → ℝ) (a b : ℝ) (s : ℕ) : Prop :=
  ∃ f : Fin s → ℝ, StrictMono f ∧ ∀ j : Fin s, HasSignChangeOn γ a b (f j)

/-- Definitional unfolding of `signChangeCountOn`. -/
theorem signChangeCountOn_def (γ : ℝ → ℝ) (a b : ℝ) (s : ℕ) :
    signChangeCountOn γ a b s ↔
      ∃ f : Fin s → ℝ, StrictMono f ∧ ∀ j : Fin s, HasSignChangeOn γ a b (f j) := Iff.rfl

/-- Monotonicity of `signChangeCountOn` in `s₁ ≤ s₂`. -/
theorem signChangeCountOn_mono {γ : ℝ → ℝ} {a b : ℝ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : signChangeCountOn γ a b s₂) : signChangeCountOn γ a b s₁ := by
  rcases h with ⟨f, hf_mono, hf⟩
  exact ⟨fun j ↦ f ⟨j, lt_of_lt_of_le j.2 hs⟩, fun i j hij ↦ hf_mono hij,
    fun j ↦ hf ⟨j, lt_of_lt_of_le j.2 hs⟩⟩

/-- Sign-change characterization for functions weakly increasing on `(a, b)`. -/
theorem weak_sign_iff {γ : ℝ → ℝ} {a b x : ℝ} (hmono : MonotoneOn γ (Set.Ioo a b))
    (hx : x ∈ Set.Ioo a b) :
    HasSignChangeOn γ a b x ↔
      ∃ x' ∈ Set.Ioo a x, γ x' < 0 ∧ (∀ y ∈ Set.Ioo a x, γ y ≤ 0) ∧
        (∀ y ∈ Set.Ioo x b, 0 < γ y) := by
  refine ⟨fun h ↦ ?_, fun ⟨x', hx', hx'neg, hle, hgt⟩ ↦ ?_⟩
  · rcases h with ⟨_, x', hx', _, hS_ne, hx_eq⟩
    set S : Set ℝ := {t : ℝ | x' < t ∧ γ t * γ x' < 0}
    have hbdd : BddBelow S := ⟨x', fun t (ht : x' < t ∧ γ t * γ x' < 0) ↦ ht.1.le⟩
    obtain ⟨t₀, ht₀, ht₀b⟩ := exists_lt_of_csInf_lt hS_ne (hx_eq ▸ hx.2)
    have ht₀_mem : t₀ ∈ Set.Ioo a b := ⟨hx'.1.trans ht₀.1, ht₀b⟩
    have hx'_mem : x' ∈ Set.Ioo a b := ⟨hx'.1, hx'.2.trans hx.2⟩
    have hx'neg : γ x' < 0 := by
      by_contra h0
      have hx'pos : 0 ≤ γ x' := le_of_not_gt h0
      exact (not_le_of_gt ht₀.2)
        (mul_nonneg (hx'pos.trans (hmono hx'_mem ht₀_mem ht₀.1.le)) hx'pos)
    refine ⟨x', hx', hx'neg, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hy_mem : y ∈ Set.Ioo a b := ⟨hy.1, hy.2.trans hx.2⟩
      rcases le_or_gt y x' with hyx' | hx'y
      · exact (hmono hy_mem hx'_mem hyx').trans hx'neg.le
      · have hy_not : y ∉ S := notMem_of_lt_csInf (hx_eq ▸ hy.2) hbdd
        have hmul : 0 ≤ γ y * γ x' := le_of_not_gt fun hlt ↦ hy_not ⟨hx'y, hlt⟩
        by_contra hpos
        exact (not_le_of_gt (mul_neg_of_pos_of_neg (lt_of_not_ge hpos) hx'neg)) hmul
    · obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt hS_ne (hx_eq ▸ hy.1)
      have ht_pos : 0 < γ t := pos_of_mul_neg_left ht.2 hx'neg.le
      exact lt_of_lt_of_le ht_pos
        (hmono ⟨hx'.1.trans ht.1, hty.trans hy.2⟩ ⟨hx.1.trans hy.1, hy.2⟩ hty.le)
  · set S : Set ℝ := {t : ℝ | x' < t ∧ γ t * γ x' < 0}
    have hbdd : BddBelow S := ⟨x', fun t (ht : x' < t ∧ γ t * γ x' < 0) ↦ ht.1.le⟩
    have hIxb_sub : Set.Ioo x b ⊆ S := fun y hy ↦
      ⟨hx'.2.trans hy.1, mul_neg_of_pos_of_neg (hgt y hy) hx'neg⟩
    have hS_ne : S.Nonempty := ⟨(x + b) / 2, hIxb_sub ⟨by linarith [hx.2], by linarith [hx.2]⟩⟩
    refine ⟨hx, x', hx', hx'neg.ne, hS_ne, le_antisymm ?_ ?_⟩
    · refine le_csInf hS_ne fun t ht ↦ ?_
      by_contra htx
      exact (not_le_of_gt ht.2)
        (mul_nonneg_of_nonpos_of_nonpos (hle t ⟨hx'.1.trans ht.1, lt_of_not_ge htx⟩) hx'neg.le)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let y := min (x + ε) ((x + b) / 2)
      have hy_mem : y ∈ Set.Ioo x b :=
        ⟨lt_min (by linarith) (by linarith [hx.2]),
          (min_le_right _ _).trans_lt (by linarith [hx.2])⟩
      exact (csInf_le hbdd (hIxb_sub hy_mem)).trans (min_le_left _ _)

end GaussianQuadratureAndSignChanges

end Papers.arxiv_2105_06595
