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

public import Papers.arxiv_2105_08478.BayesDisintegration
public import Papers.arxiv_2105_08478.LikelihoodRatioTest

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Posterior Concentration, Hamming-Shell Bounds, and Tail Sums

Formalizes general finite-sample posterior concentration bounds on parameter subsets separated by
edge disagreements, specializations to Hamming shells, parameter-space complements, and
symmetrized Hamming ball complements, and the binomial-exponential tail sum inequality for
almost-exact recovery in the planted bi-section stochastic block model (`arXiv:2105.08478v2`),
proved under standard Lean axioms.

## Main declarations

- **General posterior concentration**:
  `integral_posteriorMass_le_of_card_le` and `posterior_conv_set`.
- **Hamming-shell and complement posterior bounds**:
  `integral_posteriorMass_hammingShell_le`,
  `integral_posteriorMass_hammingShell_le_choose_mul`,
  `integral_posteriorMass_hammingShell_le_choose_sup`, `integral_posteriorMass_erase_le`, and
  `integral_posteriorMass_sdiff_hammingBall_le`.
- **Tail binomial-exponential bound**: `sum_choose_mul_exp_tail_le`.

## Source correspondence

* `withmorepriors.tex`, Section 2, Appendix B.1, Appendix B.3, Appendix B.4, and Appendix C
  (Lemma D.1, `withmorepriors.tex:2537-2542` application), `arXiv:2105.08478v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2105_08478

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  have h := IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ (α := α))
  rwa [IntegrableOn, Measure.restrict_univ] at h

/-! ### General Posterior Concentration and Hamming-Shell Bounds -/

/-- General posterior concentration bound on any finite parameter subset `S` whose elements all
have at least `B` edge disagreements with the true parameter `θ`. -/
theorem integral_posteriorMass_le_of_card_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (S : Finset (ParamSpace n)) (B : ℕ)
    (hB : ∀ η ∈ S, B ≤ (agreeDisagreePairs θ.1 η.1 ∪ disagreeAgreePairs θ.1 η.1).card) :
    ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1) ≤
      bernoulliHellingerAffinity p q ^ B *
        ∑ η ∈ S, Real.sqrt (π η) / Real.sqrt (π θ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  let φ : ParamSpace n → SimpleGraph (Fin n) → ℝ := fun η ↦ likelihoodRatioTest p q π θ η
  let φS : SimpleGraph (Fin n) → ℝ := fun G ↦ S.sup' hS (fun η ↦ φ η G)
  have hφS_bounds : ∀ G, 0 ≤ φS G ∧ φS G ≤ 1 := fun G ↦ by
    have ⟨η₀, hη₀⟩ := hS
    refine ⟨(likelihoodRatioTest_nonneg p q π θ η₀ G).trans
      (Finset.le_sup' (fun ξ ↦ φ ξ G) hη₀), ?_⟩
    exact Finset.sup'_le hS _ fun η _ ↦ likelihoodRatioTest_le_one p q π θ η G
  have hkleijn :=
    kleijn_posterior_test_bound_singleton_of_isPosPrior hp hq hπ θ S φS hφS_bounds
  have h_first : ∫ G, φS G ∂(graphMeasure p q θ.1) ≤
      ∑ η ∈ S, ∫ G, φ η G ∂(graphMeasure p q θ.1) := by
    have := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
    have hpw : ∀ G, φS G ≤ ∑ η ∈ S, φ η G := fun G ↦
      Finset.sup'_le hS _ fun η hη ↦
        Finset.single_le_sum (fun ξ _ ↦ likelihoodRatioTest_nonneg p q π θ ξ G) hη
    calc
      ∫ G, φS G ∂(graphMeasure p q θ.1)
          ≤ ∫ G, (∑ η ∈ S, φ η G) ∂(graphMeasure p q θ.1) :=
        integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _) hpw
      _ = ∑ η ∈ S, ∫ G, φ η G ∂(graphMeasure p q θ.1) :=
        integral_finsetSum S fun η _ ↦ integrable_of_finite _ _
  have h_second : (1 / π θ) * ∑ η ∈ S, π η * ∫ G, 1 - φS G ∂(graphMeasure p q η.1) ≤
      ∑ η ∈ S, (π η / π θ) * ∫ G, 1 - φ η G ∂(graphMeasure p q η.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η hη ↦ ?_
    have := isProbabilityMeasure_graphMeasure hpIcc hqIcc η.1
    have hmono : ∫ G, 1 - φS G ∂(graphMeasure p q η.1) ≤
        ∫ G, 1 - φ η G ∂(graphMeasure p q η.1) := by
      refine integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _) fun G ↦ ?_
      exact sub_le_sub_left (Finset.le_sup' (fun ξ ↦ φ ξ G) hη) 1
    calc
      1 / π θ * (π η * ∫ G, 1 - φS G ∂(graphMeasure p q η.1))
          = (π η / π θ) * ∫ G, 1 - φS G ∂(graphMeasure p q η.1) := by ring
      _ ≤ (π η / π θ) * ∫ G, 1 - φ η G ∂(graphMeasure p q η.1) :=
          mul_le_mul_of_nonneg_left hmono (div_nonneg (hπ.pos η).le (hπ.pos θ).le)
  have h_pair : ∀ η ∈ S,
      ∫ G, φ η G ∂(graphMeasure p q θ.1) + (π η / π θ) * ∫ G, 1 - φ η G ∂(graphMeasure p q η.1) ≤
        bernoulliHellingerAffinity p q ^ B * (Real.sqrt (π η) / Real.sqrt (π θ)) := by
    intro η hη
    have hpow_pair := likelihoodRatioTest_testing_power hpIcc hqIcc θ η
      (hπ.pos θ).le (hπ.pos η).le
    have hπθ_pos : 0 < π θ := hπ.pos θ
    have hsqrt_θ : 0 < Real.sqrt (π θ) := Real.sqrt_pos.mpr hπθ_pos
    have hdiv := div_le_div_of_nonneg_right hpow_pair hπθ_pos.le
    have h_lhs_eq :
        (π θ * (∫ G, φ η G ∂(graphMeasure p q θ.1)) +
            π η * (∫ G, 1 - φ η G ∂(graphMeasure p q η.1))) / π θ =
          ∫ G, φ η G ∂(graphMeasure p q θ.1) +
            (π η / π θ) * ∫ G, 1 - φ η G ∂(graphMeasure p q η.1) := by
      field_simp [hπθ_pos.ne']
    have h_rhs_eq :
        (Real.sqrt (π θ) * Real.sqrt (π η) *
            bernoulliHellingerAffinity p q ^
              ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card)) / π θ =
          bernoulliHellingerAffinity p q ^
              ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card) *
            (Real.sqrt (π η) / Real.sqrt (π θ)) := by
      have hsq : π θ = Real.sqrt (π θ) * Real.sqrt (π θ) := (Real.mul_self_sqrt hπθ_pos.le).symm
      set R : ℝ := bernoulliHellingerAffinity p q ^
        ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card)
      calc
        (Real.sqrt (π θ) * Real.sqrt (π η) * R) / π θ
            = (Real.sqrt (π θ) * (Real.sqrt (π η) * R)) /
                (Real.sqrt (π θ) * Real.sqrt (π θ)) := by
              rw [← hsq]; ring
        _ = (Real.sqrt (π η) * R) / Real.sqrt (π θ) :=
              mul_div_mul_left _ _ hsqrt_θ.ne'
        _ = R * (Real.sqrt (π η) / Real.sqrt (π θ)) := by ring
    rw [h_lhs_eq, h_rhs_eq] at hdiv
    have hB_le : B ≤ (agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card := by
      rw [← Finset.card_union_of_disjoint
        (disjoint_agreeDisagreePairs_disagreeAgreePairs θ.1 η.1)]
      exact hB η hη
    have hρ_pow :
        bernoulliHellingerAffinity p q ^
            ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card) ≤
          bernoulliHellingerAffinity p q ^ B :=
      pow_le_pow_of_le_one (bernoulliHellingerAffinity_nonneg p q)
        (bernoulliHellingerAffinity_le_one hpIcc hqIcc) hB_le
    refine hdiv.trans ?_
    exact mul_le_mul_of_nonneg_right hρ_pow (div_nonneg (Real.sqrt_nonneg _) hsqrt_θ.le)
  calc
    ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1)
        ≤ ∫ G, φS G ∂(graphMeasure p q θ.1) +
            (1 / π θ) * ∑ η ∈ S, π η * ∫ G, 1 - φS G ∂(graphMeasure p q η.1) := hkleijn
    _ ≤ (∑ η ∈ S, ∫ G, φ η G ∂(graphMeasure p q θ.1)) +
          ∑ η ∈ S, (π η / π θ) * ∫ G, 1 - φ η G ∂(graphMeasure p q η.1) :=
        add_le_add h_first h_second
    _ = ∑ η ∈ S,
          (∫ G, φ η G ∂(graphMeasure p q θ.1) +
            (π η / π θ) * ∫ G, 1 - φ η G ∂(graphMeasure p q η.1)) := by
        rw [Finset.sum_add_distrib]
    _ ≤ ∑ η ∈ S,
          bernoulliHellingerAffinity p q ^ B * (Real.sqrt (π η) / Real.sqrt (π θ)) :=
        Finset.sum_le_sum h_pair
    _ = bernoulliHellingerAffinity p q ^ B * ∑ η ∈ S, Real.sqrt (π η) / Real.sqrt (π θ) := by
        rw [Finset.mul_sum]

/-- Posterior concentration bound on a nonempty subset `S` in terms of the minimum number of edge
disagreements `min_{η ∈ S} |D_1(θ, η) ∪ D_2(θ, η)|`. -/
theorem posterior_conv_set {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (S : Finset (ParamSpace n)) (hS : S.Nonempty) (B : ℕ)
    (hB : B ≤ S.inf' hS
      (fun η ↦ (agreeDisagreePairs θ.1 η.1 ∪ disagreeAgreePairs θ.1 η.1).card)) :
    ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1) ≤
      bernoulliHellingerAffinity p q ^ B *
        ∑ η ∈ S, Real.sqrt (π η) / Real.sqrt (π θ) :=
  integral_posteriorMass_le_of_card_le hp hq hπ θ S B fun _ hη ↦
    hB.trans (Finset.inf'_le _ hη)

/-- Expected posterior mass of the Hamming shell `hammingShell n k θ`. -/
theorem integral_posteriorMass_hammingShell_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (k : ℕ) :
    ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1) ≤
      bernoulliHellingerAffinity p q ^ (k * (n - k)) *
        ∑ η ∈ hammingShell n k θ, Real.sqrt (π η / π θ) := by
  have hbd := integral_posteriorMass_le_of_card_le hp hq hπ θ (hammingShell n k θ)
    (k * (n - k)) fun η hη ↦ by
      rw [mem_hammingShell] at hη
      rw [card_agreeDisagreePairs_union_disagreeAgreePairs, hη]
  have hsum : ∑ η ∈ hammingShell n k θ, Real.sqrt (π η) / Real.sqrt (π θ) =
      ∑ η ∈ hammingShell n k θ, Real.sqrt (π η / π θ) := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Real.sqrt_div (hπ.pos η).le]
  rwa [hsum] at hbd

private lemma integral_posteriorMass_hammingShell_le_of_le {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ : ParamSpace n) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ η ∈ hammingShell n k θ, Real.sqrt (π η / π θ) ≤ M) :
    ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1) ≤
      bernoulliHellingerAffinity p q ^ (k * (n - k)) * (n.choose k : ℝ) * M := by
  have hsum : ∑ η ∈ hammingShell n k θ, Real.sqrt (π η / π θ) ≤ (n.choose k : ℝ) * M := by
    calc
      ∑ η ∈ hammingShell n k θ, Real.sqrt (π η / π θ)
          ≤ ∑ _ ∈ hammingShell n k θ, M := Finset.sum_le_sum hbound
      _ = ((hammingShell n k θ).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        exact_mod_cast card_hammingShell_le_choose n k θ
  have hρ_pow : 0 ≤ bernoulliHellingerAffinity p q ^ (k * (n - k)) :=
    pow_nonneg (bernoulliHellingerAffinity_nonneg p q) _
  calc
    ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1)
        ≤ bernoulliHellingerAffinity p q ^ (k * (n - k)) *
            ∑ η ∈ hammingShell n k θ, Real.sqrt (π η / π θ) :=
          integral_posteriorMass_hammingShell_le hp hq hπ θ k
    _ ≤ bernoulliHellingerAffinity p q ^ (k * (n - k)) * ((n.choose k : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum hρ_pow
    _ = bernoulliHellingerAffinity p q ^ (k * (n - k)) * (n.choose k : ℝ) * M := by ring

/-- Expected posterior mass of `hammingShell n k θ` bounded via `n.choose k` and a uniform shell
prior-ratio bound `C`. -/
theorem integral_posteriorMass_hammingShell_le_choose_mul {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ : ParamSpace n) (k : ℕ) {C : ℝ}
    (hC : ∀ η ∈ hammingShell n k θ, π η / π θ ≤ C) :
    ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1) ≤
      bernoulliHellingerAffinity p q ^ (k * (n - k)) * (n.choose k : ℝ) * Real.sqrt C :=
  integral_posteriorMass_hammingShell_le_of_le hp hq hπ θ k (Real.sqrt_nonneg C) fun η hη ↦
    Real.sqrt_le_sqrt (hC η hη)

/-- Expected posterior mass of `hammingShell n k θ` bounded via `n.choose k` and the supremum of
`√(π η / π θ)` over `hammingShell n k θ`. -/
theorem integral_posteriorMass_hammingShell_le_choose_sup {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ : ParamSpace n) (k : ℕ) :
    ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1) ≤
      bernoulliHellingerAffinity p q ^ (k * (n - k)) * (n.choose k : ℝ) *
        sSup ((fun η ↦ Real.sqrt (π η / π θ)) '' (hammingShell n k θ : Set (ParamSpace n))) := by
  set M : ℝ :=
    sSup ((fun η ↦ Real.sqrt (π η / π θ)) '' (hammingShell n k θ : Set (ParamSpace n)))
  rcases (hammingShell n k θ).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, M]
  have hbdd : BddAbove
      ((fun η ↦ Real.sqrt (π η / π θ)) '' (hammingShell n k θ : Set (ParamSpace n))) :=
    (Finset.finite_toSet _).image _ |>.bddAbove
  obtain ⟨η₀, hη₀⟩ := hne
  have hM_nonneg : 0 ≤ M := le_trans (Real.sqrt_nonneg _)
    (le_csSup hbdd (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hη₀)))
  exact integral_posteriorMass_hammingShell_le_of_le hp hq hπ θ k hM_nonneg fun η hη ↦
    le_csSup hbdd (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hη))

/-- Expected posterior mass outside `{θ}` bounded by a binomial-Hellinger shell sum times `√C`,
given a uniform prior-ratio bound `π η / π θ ≤ C` on `Finset.univ.erase θ`. -/
theorem integral_posteriorMass_erase_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) {C : ℝ} (hC : ∀ η ∈ Finset.univ.erase θ, π η / π θ ≤ C) :
    ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤
      Real.sqrt C * ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : Finset.univ.erase θ = ∅ := by
      ext η
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
    simp [hemp]
  rw [erase_univ_eq_biUnion_hammingShell hn θ,
    integral_posteriorMass_biUnion hpIcc hqIcc
      ((pairwiseDisjoint_hammingShell n θ).subset (Set.subset_univ _)) θ.1]
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1) ≤
        Real.sqrt C * ((n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k))) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hbd := integral_posteriorMass_hammingShell_le_choose_mul hp hq hπ θ k
      fun η hη ↦ hC η (Finset.mem_erase.mpr ⟨fun heq ↦ by
        rw [mem_hammingShell] at hη
        subst heq
        simp only [hammingDist_self] at hη
        omega, Finset.mem_univ η⟩)
    linarith
  calc
    ∑ k ∈ Finset.Ico 1 n,
        ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1)
        ≤ ∑ k ∈ Finset.Ico 1 n,
            Real.sqrt C * ((n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k))) :=
          Finset.sum_le_sum hterm
    _ = Real.sqrt C * ∑ k ∈ Finset.Ico 1 n,
          (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := by
        rw [← Finset.mul_sum]

/-- Expected posterior mass outside the open symmetrized Hamming ball `hammingBall n k₀ θ` bounded
by a binomial-Hellinger shell sum times `√C`, given `π η / π θ ≤ C` off `hammingBall n k₀ θ`. -/
theorem integral_posteriorMass_sdiff_hammingBall_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (k₀ : ℕ) {C : ℝ}
    (hC : ∀ η ∈ Finset.univ \ hammingBall n k₀ θ, π η / π θ ≤ C) :
    ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G ∂(graphMeasure p q θ.1) ≤
      Real.sqrt C * ∑ k ∈ Finset.Icc k₀ (n - k₀),
        (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  rw [sdiff_hammingBall_eq_biUnion_hammingShell n k₀ θ,
    integral_posteriorMass_biUnion hpIcc hqIcc
      ((pairwiseDisjoint_hammingShell n θ).subset (Set.subset_univ _)) θ.1]
  have hterm : ∀ k ∈ Finset.Icc k₀ (n - k₀),
      ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1) ≤
        Real.sqrt C * ((n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k))) := by
    intro k hk
    have hbd := integral_posteriorMass_hammingShell_le_choose_mul hp hq hπ θ k
      fun η hη ↦ hC η (by
        rw [sdiff_hammingBall_eq_biUnion_hammingShell]
        exact Finset.mem_biUnion.mpr ⟨k, hk, hη⟩)
    linarith
  calc
    ∑ k ∈ Finset.Icc k₀ (n - k₀),
        ∫ G, posteriorMass p q π (hammingShell n k θ) G ∂(graphMeasure p q θ.1)
        ≤ ∑ k ∈ Finset.Icc k₀ (n - k₀),
            Real.sqrt C * ((n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k))) :=
          Finset.sum_le_sum hterm
    _ = Real.sqrt C * ∑ k ∈ Finset.Icc k₀ (n - k₀),
          (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := by
        rw [← Finset.mul_sum]

/-! ### Tail Binomial-Exponential Bound -/

private lemma choose_le_exp_binary_entropy {n k : ℕ} (hk0 : 0 < k) (hk_lt : k < n) :
    (n.choose k : ℝ) ≤
      Real.exp (-((k : ℝ) * Real.log ((k : ℝ) / n)) -
        ((n - k : ℕ) : ℝ) * Real.log (((n - k : ℕ) : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set t : ℝ := (k : ℝ) / n
  have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have h1t_eq : 1 - t = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk_lt.le]
    simp only [t]
    field_simp
  have h1t_pos : 0 < 1 - t := by
    rw [h1t_eq]
    exact div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk_lt)) hn_pos
  have hbinom : (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) ≤ 1 := by
    have h_t_sum : t + (1 - t) = 1 := by ring
    have hsum : ∑ j ∈ Finset.range (n + 1),
        t ^ j * (1 - t) ^ (n - j) * (n.choose j : ℝ) = 1 := by
      rw [← add_pow, h_t_sum, one_pow]
    have hsum' : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) = 1 := by
      calc
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)
            = ∑ j ∈ Finset.range (n + 1), t ^ j * (1 - t) ^ (n - j) * (n.choose j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 1 := hsum
    calc
      (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k)
          ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
        refine Finset.single_le_sum
          (f := fun j ↦ (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) (fun j _ ↦ ?_)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_lt.le))
        have : 0 ≤ t := ht_pos.le
        have : 0 ≤ 1 - t := h1t_pos.le
        positivity
      _ = 1 := hsum'
  have h_prod_pos : 0 < t ^ k * (1 - t) ^ (n - k) := by positivity
  have h_le_inv : (n.choose k : ℝ) ≤ (t ^ k * (1 - t) ^ (n - k))⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ h_prod_pos).mpr (by linarith)
  have h_exp_eq : (t ^ k * (1 - t) ^ (n - k))⁻¹ =
      Real.exp (-((k : ℝ) * Real.log t) - ((n - k : ℕ) : ℝ) * Real.log (1 - t)) := by
    rw [Real.exp_sub, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log ht_pos,
      Real.exp_log h1t_pos]
    ring
  rw [← h1t_eq, ← h_exp_eq]
  exact h_le_inv

private lemma one_sub_mul_log_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -t + t ^ 2 / 2 ≤ (1 - t) * Real.log (1 - t) := by
  let f : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) + (u - u ^ 2 / 2)
  have hf_cont : ContinuousOn f (Set.Ico 0 1) := by
    refine ContinuousOn.add ?_ (continuousOn_id.sub (continuousOn_id.pow 2 |>.div_const 2))
    refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_
    refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
    exact (Real.continuousAt_log h1u).comp (continuous_const.sub continuous_id).continuousAt
  have hf_deriv : ∀ u ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt f (-Real.log (1 - u) - u) (interior (Set.Ico 0 1)) u := by
    intro u hu
    rw [interior_Ico] at hu
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have h_sub : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub 1
    have h_log : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log h1u_pos.ne').comp u h_sub
    have h_mul := h_sub.fun_mul h_log
    have h_poly : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2) (1 - u) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) (2 * u / 2) u :=
        ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
      simpa using (hasDerivAt_id' u).fun_sub hsq
    have h_all : HasDerivAt f
        ((-1) * Real.log (1 - u) + (1 - u) * ((1 - u)⁻¹ * (-1)) + (1 - u)) u :=
      h_mul.fun_add h_poly
    refine h_all.hasDerivWithinAt.congr_deriv ?_
    field_simp [h1u_pos.ne']
    ring
  have hf_nonneg : ∀ u ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ -Real.log (1 - u) - u := by
    intro u hu
    rw [interior_Ico] at hu
    have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hu.2)
    linarith
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hf_cont hf_deriv hf_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Tail binomial-exponential bound used for almost-exact recovery: for `1 ≤ k₀ ≤ n / 2`,
`0 < α`, `α * n ≤ k₀`, and `0 ≤ log α + β / 2 - 1`,
`min (1 / (2 √2)) (∑ k ∈ [k₀, n/2], C(n, k) exp (-β k (n - k) / n))
  ≤ exp (-α n (log α + β / 2 - 1) / 4)`. -/
theorem sum_choose_mul_exp_tail_le {n k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀_le : k₀ ≤ n / 2)
    {α β : ℝ} (hα_pos : 0 < α) (hα_le : α * n ≤ k₀) (hx : 0 ≤ Real.log α + β / 2 - 1) :
    min (1 / (2 * Real.sqrt 2))
        (∑ k ∈ Finset.Icc k₀ (n / 2),
          (n.choose k : ℝ) * Real.exp (-(β * (k * (n - k) : ℕ) / n))) ≤
      Real.exp (-(α * n * (Real.log α + β / 2 - 1) / 4)) := by
  set x : ℝ := Real.log α + β / 2 - 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h_alpha_le_half : α ≤ 1 / 2 := by
    have hk_le_half : (k₀ : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * k₀ ≤ n := by omega
      have : (2 : ℝ) * k₀ ≤ n := by exact_mod_cast this
      linarith
    have h1 : (k₀ : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
    have h2 : α ≤ (k₀ : ℝ) / n := (le_div_iff₀ hn_pos).mpr hα_le
    linarith
  have h_log_alpha_neg : Real.log α < 0 :=
    Real.log_neg hα_pos (lt_of_le_of_lt h_alpha_le_half (by norm_num))
  have hβ_ge : 2 ≤ β := by
    have hx' : 0 ≤ Real.log α + β / 2 - 1 := hx
    linarith
  have h_term : ∀ k ∈ Finset.Icc k₀ (n / 2),
      (n.choose k : ℝ) * Real.exp (-(β * (k * (n - k) : ℕ) / n)) ≤
        (Real.exp (-(1 / 4 + x))) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : 0 < k := by omega
    have hk_lt_n : k < n := by omega
    set t : ℝ := (k : ℝ) / n
    have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
    have ht_le_half : t ≤ 1 / 2 := by
      have : 2 * k ≤ n := by omega
      have : (2 : ℝ) * k ≤ n := by exact_mod_cast this
      rw [div_le_iff₀ hn_pos]
      linarith
    have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
    have h_alpha_le_t : α ≤ t := by
      have hk0_le_k : (k₀ : ℝ) ≤ k := by exact_mod_cast hk.1
      exact (le_div_iff₀ hn_pos).mpr (le_trans hα_le hk0_le_k)
    have h_log_le : Real.log α ≤ Real.log t := Real.log_le_log hα_pos h_alpha_le_t
    have h1t_eq : ((n - k : ℕ) : ℝ) / n = 1 - t := by
      rw [Nat.cast_sub hk_lt_n.le]
      simp only [t]
      field_simp
    have hch := choose_le_exp_binary_entropy hk_pos hk_lt_n
    rw [h1t_eq] at hch
    have h_ent := one_sub_mul_log_one_sub_ge ht_pos.le ht_lt_one
    have h_exp_bound : -((k : ℝ) * Real.log t) - ((n - k : ℕ) : ℝ) * Real.log (1 - t) -
        β * (k * (n - k) : ℕ) / n ≤ -(1 / 4 + x) * k := by
      have h_nk_cast : ((n - k : ℕ) : ℝ) = n * (1 - t) := by
        rw [Nat.cast_sub hk_lt_n.le]
        simp only [t]
        field_simp
      have h_prod_cast : ((k * (n - k) : ℕ) : ℝ) / n = (k : ℝ) * (1 - t) := by
        rw [Nat.cast_mul, h_nk_cast]
        field_simp [hn_pos.ne']
      have hk_eq : (k : ℝ) = n * t := by simp only [t]; field_simp [hn_pos.ne']
      have h_rhs_sub : -((k : ℝ) * Real.log t) - ((n - k : ℕ) : ℝ) * Real.log (1 - t) -
          β * (k * (n - k) : ℕ) / n =
          (k : ℝ) * (-Real.log t) - n * ((1 - t) * Real.log (1 - t)) -
            β * ((k : ℝ) * (1 - t)) := by
        rw [h_nk_cast]
        have h_div : β * (k * (n - k) : ℕ) / n = β * (((k * (n - k) : ℕ) : ℝ) / n) := by ring
        rw [h_div, h_prod_cast]
        ring
      rw [h_rhs_sub]
      have h_neg_ent : -n * ((1 - t) * Real.log (1 - t)) ≤ -n * (-t + t ^ 2 / 2) :=
        mul_le_mul_of_nonpos_left h_ent (by linarith)
      have h_step : (k : ℝ) * (-Real.log t) - n * ((1 - t) * Real.log (1 - t)) -
            β * ((k : ℝ) * (1 - t)) ≤
          (k : ℝ) * (-Real.log t + 1 - t / 2 - β * (1 - t)) := by
        have h_eq1 : -n * (-t + t ^ 2 / 2) = (k : ℝ) * (1 - t / 2) := by
          rw [hk_eq]; ring
        linarith
      refine h_step.trans ?_
      rw [mul_comm (-(1 / 4 + x)) (k : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
      have h_diff : -Real.log t + 1 - t / 2 - β * (1 - t) + (1 / 4 + x) =
          (Real.log α - Real.log t) + (1 / 2 - β) * (1 / 2 - t) := by
        simp only [x]; ring
      have h_nonpos : (Real.log α - Real.log t) + (1 / 2 - β) * (1 / 2 - t) ≤ 0 := by
        have h_b1 : Real.log α - Real.log t ≤ 0 := sub_nonpos.mpr h_log_le
        have h_b2 : (1 / 2 - β) * (1 / 2 - t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht_le_half)
        linarith
      linarith
    calc
      (n.choose k : ℝ) * Real.exp (-(β * (k * (n - k) : ℕ) / n))
          ≤ Real.exp (-((k : ℝ) * Real.log t) - ((n - k : ℕ) : ℝ) * Real.log (1 - t)) *
            Real.exp (-(β * (k * (n - k) : ℕ) / n)) :=
        mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
      _ = Real.exp (-((k : ℝ) * Real.log t) - ((n - k : ℕ) : ℝ) * Real.log (1 - t) -
            β * (k * (n - k) : ℕ) / n) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(1 / 4 + x) * k) := Real.exp_le_exp.mpr h_exp_bound
      _ = (Real.exp (-(1 / 4 + x))) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
  set q : ℝ := Real.exp (-(1 / 4 + x))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ Real.exp (-1 / 4) := Real.exp_le_exp.mpr (by linarith)
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_geom :
      ∑ k ∈ Finset.Icc k₀ (n / 2),
        (n.choose k : ℝ) * Real.exp (-(β * (k * (n - k) : ℕ) / n)) ≤
        q ^ k₀ / (1 - Real.exp (-1 / 4)) := by
    have h1 := Finset.sum_le_sum h_term
    have h2 : ∑ k ∈ Finset.Icc k₀ (n / 2), q ^ k ≤ q ^ k₀ / (1 - q) := by
      have h_eq : ∑ k ∈ Finset.Icc k₀ (n / 2), q ^ k =
          q ^ k₀ * ∑ j ∈ Finset.range (n / 2 + 1 - k₀), q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - k₀) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + k₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [← pow_add, add_comm k₀ (k - k₀), Nat.sub_add_cancel hk.1]
      have h_geom : ∑ j ∈ Finset.range (n / 2 + 1 - k₀), q ^ j ≤ 1 / (1 - q) := by
        have h_id := geom_sum_mul q (n / 2 + 1 - k₀)
        have h_one_sub_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
        have h_mul : (∑ j ∈ Finset.range (n / 2 + 1 - k₀), q ^ j) * (1 - q) ≤ 1 := by
          have : (∑ j ∈ Finset.range (n / 2 + 1 - k₀), q ^ j) * (1 - q) =
              1 - q ^ (n / 2 + 1 - k₀) := by linarith
          rw [this]
          linarith [pow_nonneg hq_pos.le (n / 2 + 1 - k₀)]
        exact (le_div_iff₀ h_one_sub_pos).mpr (by linarith)
      calc
        ∑ k ∈ Finset.Icc k₀ (n / 2), q ^ k
            = q ^ k₀ * ∑ j ∈ Finset.range (n / 2 + 1 - k₀), q ^ j := h_eq
        _ ≤ q ^ k₀ * (1 / (1 - q)) := mul_le_mul_of_nonneg_left h_geom (pow_nonneg hq_pos.le k₀)
        _ = q ^ k₀ / (1 - q) := by ring
    have h3 : q ^ k₀ / (1 - q) ≤ q ^ k₀ / (1 - Real.exp (-1 / 4)) := by
      have h_e4_pos : 0 < 1 - Real.exp (-1 / 4) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      exact div_le_div_of_nonneg_left (pow_nonneg hq_pos.le k₀) h_e4_pos (by linarith)
    exact h1.trans (h2.trans h3)
  have hk_bd : Real.exp (-(k₀ * x / 4)) ≤ Real.exp (-(α * n * x / 4)) := by
    refine Real.exp_le_exp.mpr ?_
    have : α * n * x ≤ k₀ * x := mul_le_mul_of_nonneg_right hα_le hx
    linarith
  rcases le_or_gt ((k₀ : ℝ) * x) (6 * Real.log 2) with h_small | h_large
  · refine le_trans (min_le_left _ _) ?_
    refine le_trans ?_ hk_bd
    have h_lhs_eq : 1 / (2 * Real.sqrt 2) = Real.exp (-(3 / 2 : ℝ) * Real.log 2) := by
      have h_pow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 * Real.sqrt 2) := by
        rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
      rw [← h_pow, Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [h_lhs_eq]
    refine Real.exp_le_exp.mpr ?_
    linarith
  · refine le_trans (min_le_right _ _) ?_
    refine le_trans hsum_geom (le_trans ?_ hk_bd)
    have hq_k0 : q ^ k₀ = Real.exp (-(k₀ : ℝ) / 4) * Real.exp (-(k₀ * x)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have h_e_k0 : Real.exp (-(k₀ : ℝ) / 4) ≤ Real.exp (-1 / 4) := by
      refine Real.exp_le_exp.mpr ?_
      have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
      linarith
    have h_div_4 : Real.exp (-1 / 4) / (1 - Real.exp (-1 / 4)) ≤ 4 := by
      have h_e4_gt : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have h_e4_sub : (1 / 4 : ℝ) ≤ Real.exp (1 / 4) - 1 := by linarith
      have h_eq : Real.exp (-1 / 4) / (1 - Real.exp (-1 / 4)) = 1 / (Real.exp (1 / 4) - 1) := by
        have hmul := Real.exp_pos (1 / 4 : ℝ)
        rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg]
        field_simp [hmul.ne']
      rw [h_eq]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h_4_le : 4 ≤ Real.exp ((3 / 4 : ℝ) * (k₀ * x)) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2log2 : 2 * Real.log 2 ≤ (3 / 4 : ℝ) * (k₀ * x) := by linarith
      have h4_eq : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
          ← Real.log_pow (2 : ℝ) 2, Real.exp_log (by positivity)]
        norm_num
      conv_lhs => rw [h4_eq]
      exact Real.exp_le_exp.mpr h2log2
    have h_e4_pos : 0 < 1 - Real.exp (-1 / 4) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    calc
      q ^ k₀ / (1 - Real.exp (-1 / 4))
          = (Real.exp (-(k₀ : ℝ) / 4) / (1 - Real.exp (-1 / 4))) * Real.exp (-(k₀ * x)) := by
        rw [hq_k0]; ring
      _ ≤ (Real.exp (-1 / 4) / (1 - Real.exp (-1 / 4))) * Real.exp (-(k₀ * x)) := by
        gcongr
      _ ≤ 4 * Real.exp (-(k₀ * x)) := by gcongr
      _ ≤ Real.exp ((3 / 4 : ℝ) * (k₀ * x)) * Real.exp (-(k₀ * x)) := by gcongr
      _ = Real.exp (-(k₀ * x / 4)) := by rw [← Real.exp_add]; ring_nf

end Papers.arxiv_2105_08478
end
