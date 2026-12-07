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

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequentist Uncertainty Quantification and Posterior Odds Testing

Formalizes the general frequentist coverage results for credible sets and enlarged credible sets,
bridges to `PaperLib.Statistics.Bayesian.CredibleConfidence`, and frequentist error bounds for
Bayesian posterior odds hypothesis testing (`arXiv:2105.08478v2`), under standard Lean axioms.

## Main declarations

- **Credible sets and $k$-enlargements**:
  - `IsCredibleSet`, `isCredibleSet_def`, `isCredibleSet_iff`, `IsCredibleSet.mass_ge`,
    `IsCredibleSet.to_horizonIsCredibleSet`
  - `enlargeSet`, `enlargeSet_def`, `mem_enlargeSet`,
    `mem_enlargeSet_iff_nonempty_inter_hammingBall`, `enlargeSet_zero`, `enlargeSet_empty`,
    `subset_enlargeSet`, `enlargeSet_mono`, `disjoint_hammingBall_iff_not_mem_enlargeSet`,
    `enlargeSet_coe_eq_enlargeUnder`
- **Frequentist coverage of credible sets**:
  - `prob_posteriorMass_ge_one_sub`
  - `credibleSet_coverage`, `isConfidenceSet_of_credibleSet_coverage`
  - `enlargedCredibleSet_coverage`, `isConfidenceSet_of_enlargedCredibleSet_coverage`
- **Posterior odds and testing error bounds**:
  - `posteriorOdds`, `posteriorOdds_def`, `posteriorOdds_nonneg`, `posteriorOdds_pos`,
    `posteriorOdds_mul_symm`, `posteriorOdds_symm`, `posteriorOdds_lt_iff_inv_lt`,
    `le_posteriorOdds_iff_inv_le`
  - `posteriorOdds_tail_bound_two`, `posteriorOdds_tail_bound`,
    `posteriorOdds_le_tail_bound`, `posteriorOdds_lt_tail_bound`, `prob_gt_posteriorOdds_ge`

## Source correspondence

- `withmorepriors.tex`, Section 5, Section 6,
  and Appendix.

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

/-! ### Section 1: Credible Sets and $k$-Enlargements -/

/-- A set-valued map `D` is a `(1 - γ)`-credible set if for every graph `G`, the posterior mass
of `D G` is at least `1 - γ`. -/
def IsCredibleSet {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ) (γ : ℝ)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n)) : Prop :=
  ∀ G : SimpleGraph (Fin n), 1 - γ ≤ posteriorMass p q π (D G) G

/-- Unfolding characterization of `IsCredibleSet`. -/
theorem isCredibleSet_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ) (γ : ℝ)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n)) :
    IsCredibleSet p q π γ D ↔
      ∀ G : SimpleGraph (Fin n), 1 - γ ≤ posteriorMass p q π (D G) G :=
  Iff.rfl

/-- Implicit-argument characterization of `IsCredibleSet`. -/
theorem isCredibleSet_iff {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ} {γ : ℝ}
    {D : SimpleGraph (Fin n) → Finset (ParamSpace n)} :
    IsCredibleSet p q π γ D ↔
      ∀ G : SimpleGraph (Fin n), 1 - γ ≤ posteriorMass p q π (D G) G :=
  Iff.rfl

/-- A `(1 - γ)`-credible set `D` has posterior mass at least `1 - γ` at every graph `G`. -/
theorem IsCredibleSet.mass_ge {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ} {γ : ℝ}
    {D : SimpleGraph (Fin n) → Finset (ParamSpace n)} (hD : IsCredibleSet p q π γ D)
    (G : SimpleGraph (Fin n)) : 1 - γ ≤ posteriorMass p q π (D G) G :=
  hD G

/-- Bridge identifying `IsCredibleSet p q π γ D` with `ProbabilityTheory.IsCredibleSet` for
`priorPredictive p q π` and `posteriorKernel p q π`. -/
theorem IsCredibleSet.to_horizonIsCredibleSet {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ} {γ : ℝ}
    {D : SimpleGraph (Fin n) → Finset (ParamSpace n)} (hD : IsCredibleSet p q π γ D)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π) :
    ProbabilityTheory.IsCredibleSet (priorPredictive p q π) (posteriorKernel p q π) (1 - γ)
      (fun G ↦ (D G : Set (ParamSpace n))) := by
  rw [ProbabilityTheory.isCredibleSet_iff]
  refine ⟨fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _,
    Filter.Eventually.of_forall fun G ↦ ?_⟩
  rw [posteriorKernel_apply,
    posteriorMeasure_real_apply_finset (Set.Ioo_subset_Icc_self hp)
      (Set.Ioo_subset_Icc_self hq) hπ]
  exact hD.mass_ge G

/-- The `k`-enlargement of a parameter subset `S`, consisting of all `θ : ParamSpace n` with
symmetrized Hamming distance strictly less than `k` to some `η ∈ S`. -/
def enlargeSet {n : ℕ} (k : ℕ) (S : Finset (ParamSpace n)) : Finset (ParamSpace n) :=
  Finset.univ.filter (fun θ ↦ ∃ η ∈ S, symmHammingDist θ.1 η.1 < k)

theorem enlargeSet_def {n : ℕ} (k : ℕ) (S : Finset (ParamSpace n)) :
    enlargeSet k S = Finset.univ.filter (fun θ ↦ ∃ η ∈ S, symmHammingDist θ.1 η.1 < k) := by
  rfl

@[simp]
theorem mem_enlargeSet {n : ℕ} {k : ℕ} {S : Finset (ParamSpace n)} {θ : ParamSpace n} :
    θ ∈ enlargeSet k S ↔ ∃ η ∈ S, symmHammingDist θ.1 η.1 < k := by
  simp [enlargeSet_def]

/-- Membership of `θ` in the `k`-enlargement of `S` is equivalent to `S` meeting the open
symmetrized Hamming ball of radius `k` centered at `θ`. -/
theorem mem_enlargeSet_iff_nonempty_inter_hammingBall {n : ℕ} {k : ℕ}
    {S : Finset (ParamSpace n)} {θ : ParamSpace n} :
    θ ∈ enlargeSet k S ↔ (S ∩ hammingBall n k θ).Nonempty := by
  simp [Finset.Nonempty]

@[simp]
theorem enlargeSet_zero {n : ℕ} (S : Finset (ParamSpace n)) : enlargeSet 0 S = ∅ := by
  ext θ
  simp

@[simp]
theorem enlargeSet_empty {n : ℕ} (k : ℕ) :
    enlargeSet k (∅ : Finset (ParamSpace n)) = ∅ := by
  ext θ
  simp

theorem subset_enlargeSet {n k : ℕ} (hk : 0 < k) (S : Finset (ParamSpace n)) :
    S ⊆ enlargeSet k S := by
  intro θ hθ
  exact mem_enlargeSet.mpr ⟨θ, hθ, by simpa using hk⟩

theorem enlargeSet_mono {n k : ℕ} {S T : Finset (ParamSpace n)} (hST : S ⊆ T) :
    enlargeSet k S ⊆ enlargeSet k T := by
  intro θ hθ
  rcases mem_enlargeSet.mp hθ with ⟨η, hη, hdist⟩
  exact mem_enlargeSet.mpr ⟨η, hST hη, hdist⟩

theorem disjoint_hammingBall_iff_not_mem_enlargeSet {n k : ℕ}
    {S : Finset (ParamSpace n)} {θ : ParamSpace n} :
    Disjoint S (hammingBall n k θ) ↔ θ ∉ enlargeSet k S := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
    ← mem_enlargeSet_iff_nonempty_inter_hammingBall]

/-- Bridge identifying `(enlargeSet k S : Set (ParamSpace n))` with
`ProbabilityTheory.enlargeUnder` under open symmetrized Hamming balls. -/
theorem enlargeSet_coe_eq_enlargeUnder {n : ℕ} (k : ℕ) (S : Finset (ParamSpace n)) :
    (enlargeSet k S : Set (ParamSpace n)) =
      ProbabilityTheory.enlargeUnder (fun θ ↦ (hammingBall n k θ : Set (ParamSpace n)))
        (S : Set (ParamSpace n)) := by
  ext θ
  rw [Finset.mem_coe, mem_enlargeSet_iff_nonempty_inter_hammingBall,
    ProbabilityTheory.mem_enlargeUnder_iff_exists]
  simp [Finset.Nonempty, and_comm]

/-! ### Section 2: Frequentist Coverage of Credible Sets -/

private lemma prob_compl_le_div_of_integral_ge {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (S : SimpleGraph (Fin n) → Finset (ParamSpace n))
    {E : Set (SimpleGraph (Fin n))} {x c : ℝ} (hc : 0 < c)
    (hx : 1 - x ≤ ∫ G, posteriorMass p q π (S G) G ∂(graphMeasure p q θ.1))
    (hE : ∀ G ∉ E, posteriorMass p q π (S G) G ≤ 1 - c) :
    1 - x / c ≤ (graphMeasure p q θ.1).real E := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hprob : IsProbabilityMeasure (graphMeasure p q θ.1) :=
    isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
  let μ := graphMeasure p q θ.1
  let f : SimpleGraph (Fin n) → ℝ := fun G ↦ 1 - posteriorMass p q π (S G) G
  have hf_nonneg : 0 ≤ᵐ[μ] f :=
    ae_of_all _ fun G ↦ sub_nonneg.mpr (posteriorMass_le_one hpIcc hqIcc hπ (S G) G)
  have hmarkov : c * μ.real {G | c ≤ f G} ≤ ∫ G, f G ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hf_nonneg (integrable_of_finite μ f) c
  have hint_f : ∫ G, f G ∂μ ≤ x := by
    have hsub : ∫ G, f G ∂μ =
        (∫ _ : SimpleGraph (Fin n), (1 : ℝ) ∂μ) -
          ∫ G, posteriorMass p q π (S G) G ∂μ :=
      integral_sub (integrable_const 1) (integrable_of_finite μ _)
    have hconst : ∫ _ : SimpleGraph (Fin n), (1 : ℝ) ∂μ = 1 := by simp
    linarith
  have hsub_compl : Eᶜ ⊆ {G | c ≤ f G} := by
    intro G hG
    have hle := hE G hG
    change c ≤ 1 - posteriorMass p q π (S G) G
    linarith
  have hmeas_le : μ.real Eᶜ ≤ μ.real {G | c ≤ f G} :=
    measureReal_mono hsub_compl (measure_ne_top μ _)
  have hmul_le : c * μ.real Eᶜ ≤ x :=
    (mul_le_mul_of_nonneg_left hmeas_le hc.le).trans (hmarkov.trans hint_f)
  have hcompl_div : μ.real Eᶜ ≤ x / c := (le_div_iff₀' hc).mpr hmul_le
  have hcompl_eq : μ.real Eᶜ = 1 - μ.real E :=
    probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet E)
  linarith

private lemma posteriorMass_le_gamma_of_disjoint {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π) {γ : ℝ}
    {D : SimpleGraph (Fin n) → Finset (ParamSpace n)} (hD : IsCredibleSet p q π γ D)
    (G : SimpleGraph (Fin n)) {S : Finset (ParamSpace n)} (hdisj : Disjoint (D G) S) :
    posteriorMass p q π S G ≤ γ := by
  have hsub : S ⊆ (D G)ᶜ := by
    intro η hη
    rw [Finset.mem_compl]
    exact Finset.disjoint_right.mp hdisj hη
  have hmono : posteriorMass p q π S G ≤ posteriorMass p q π (D G)ᶜ G :=
    posteriorMass_mono (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) hπ hsub G
  have hcompl := posteriorMass_add_compl hp hq hπ (D G) G
  have hmass := hD.mass_ge G
  linarith

/-- If the expected posterior mass of `B G` under `graphMeasure p q θ.1` is at least `1 - a`,
then for any `r > 0`, the posterior mass of `B G` is at least `1 - r` with `P_θ`-probability
at least `1 - a / r`. -/
theorem prob_posteriorMass_ge_one_sub {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (B : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (a r : ℝ) (hr0 : 0 < r)
    (hB : 1 - a ≤ ∫ G, posteriorMass p q π (B G) G ∂(graphMeasure p q θ.1)) :
    1 - a / r ≤ (graphMeasure p q θ.1).real {G | 1 - r ≤ posteriorMass p q π (B G) G} := by
  refine prob_compl_le_div_of_integral_ge hp hq hπ θ B hr0 hB fun G hG ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hG
  exact hG.le

/-- A `(1 - γ)`-credible set `D` (with `γ < 1`) covers `θ` with frequentist `P_θ`-probability
at least `1 - x / (1 - γ)` whenever the expected posterior mass of `{θ}` is at least `1 - x`. -/
theorem credibleSet_coverage {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (x γ : ℝ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hpost : 1 - x ≤ ∫ G, posteriorMass p q π {θ} G ∂(graphMeasure p q θ.1))
    (hD : IsCredibleSet p q π γ D) :
    1 - x / (1 - γ) ≤ (graphMeasure p q θ.1).real {G | θ ∈ D G} := by
  refine prob_compl_le_div_of_integral_ge hp hq hπ θ (fun _ ↦ {θ}) (sub_pos.mpr hγ1) hpost
    fun G hG ↦ ?_
  rw [Set.mem_ofPred_eq] at hG
  have hle := posteriorMass_le_gamma_of_disjoint hp hq hπ hD G
    (Finset.disjoint_singleton_right.mpr hG)
  linarith

/-- Bridge identifying a `(1 - γ)`-credible set with a frequentist confidence set in the sense
of `ProbabilityTheory.IsConfidenceSet` when the posterior concentration bound holds uniformly
over `θ : ParamSpace n`. -/
theorem isConfidenceSet_of_credibleSet_coverage {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (x γ : ℝ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hpost : ∀ θ : ParamSpace n,
      1 - x ≤ ∫ G, posteriorMass p q π {θ} G ∂(graphMeasure p q θ.1))
    (hD : IsCredibleSet p q π γ D) :
    ProbabilityTheory.IsConfidenceSet (graphKernel p q) (x / (1 - γ))
      (fun G ↦ (D G : Set (ParamSpace n))) := by
  rw [ProbabilityTheory.isConfidenceSet_iff]
  intro θ
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1
  have hcov := credibleSet_coverage hp hq hπ θ x γ hγ1 D (hpost θ) hD
  have hset : {G : SimpleGraph (Fin n) | θ ∉ (D G : Set (ParamSpace n))} =
      {G : SimpleGraph (Fin n) | θ ∈ D G}ᶜ := by
    ext G; simp
  rw [graphKernel_apply, hset,
    probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _)]
  linarith

/-- The `k`-enlargement of a `(1 - γ)`-credible set `D` (with `γ < 1`) covers `θ` with
frequentist `P_θ`-probability at least `1 - x / (1 - γ)` whenever the expected posterior mass
of `hammingBall n k θ` is at least `1 - x`. -/
theorem enlargedCredibleSet_coverage {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (k : ℕ) (x γ : ℝ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hpost : 1 - x ≤ ∫ G, posteriorMass p q π (hammingBall n k θ) G ∂(graphMeasure p q θ.1))
    (hD : IsCredibleSet p q π γ D) :
    1 - x / (1 - γ) ≤ (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet k (D G)} := by
  refine prob_compl_le_div_of_integral_ge hp hq hπ θ (fun _ ↦ hammingBall n k θ)
    (sub_pos.mpr hγ1) hpost fun G hG ↦ ?_
  rw [Set.mem_ofPred_eq] at hG
  have hle := posteriorMass_le_gamma_of_disjoint hp hq hπ hD G
    (disjoint_hammingBall_iff_not_mem_enlargeSet.mpr hG)
  linarith

/-- Bridge identifying the `k`-enlargement of a `(1 - γ)`-credible set with a frequentist
confidence set in the sense of `ProbabilityTheory.IsConfidenceSet` when the Hamming-ball
posterior concentration bound holds uniformly over `θ : ParamSpace n`. -/
theorem isConfidenceSet_of_enlargedCredibleSet_coverage {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (k : ℕ) (x γ : ℝ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hpost : ∀ θ : ParamSpace n,
      1 - x ≤ ∫ G, posteriorMass p q π (hammingBall n k θ) G ∂(graphMeasure p q θ.1))
    (hD : IsCredibleSet p q π γ D) :
    ProbabilityTheory.IsConfidenceSet (graphKernel p q) (x / (1 - γ))
      (fun G ↦ (enlargeSet k (D G) : Set (ParamSpace n))) := by
  rw [ProbabilityTheory.isConfidenceSet_iff]
  intro θ
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1
  have hcov := enlargedCredibleSet_coverage hp hq hπ θ k x γ hγ1 D (hpost θ) hD
  have hset : {G : SimpleGraph (Fin n) | θ ∉ (enlargeSet k (D G) : Set (ParamSpace n))} =
      {G : SimpleGraph (Fin n) | θ ∈ enlargeSet k (D G)}ᶜ := by
    ext G; simp
  rw [graphKernel_apply, hset,
    probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _)]
  linarith

/-! ### Section 3: Posterior Odds and Hypothesis Testing Bounds -/

/-- Posterior odds $\Pi_n(B \mid G) / \Pi_n(A \mid G)$ for testing `H₀ : θ ∈ A` against
`H₁ : θ ∈ B`. -/
noncomputable def posteriorOdds {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (A B : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) : ℝ :=
  posteriorMass p q π B G / posteriorMass p q π A G

theorem posteriorOdds_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (A B : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) :
    posteriorOdds p q π A B G = posteriorMass p q π B G / posteriorMass p q π A G := by
  rfl

theorem posteriorOdds_nonneg {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (A B : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) :
    0 ≤ posteriorOdds p q π A B G :=
  div_nonneg (posteriorMass_nonneg hp hq hπ B G) (posteriorMass_nonneg hp hq hπ A G)

theorem posteriorOdds_pos {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {A B : Finset (ParamSpace n)} {G : SimpleGraph (Fin n)}
    (hA : 0 < posteriorMass p q π A G) (hB : 0 < posteriorMass p q π B G) :
    0 < posteriorOdds p q π A B G :=
  div_pos hB hA

theorem posteriorOdds_mul_symm {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {A B : Finset (ParamSpace n)} {G : SimpleGraph (Fin n)}
    (hA : 0 < posteriorMass p q π A G) (hB : 0 < posteriorMass p q π B G) :
    posteriorOdds p q π A B G * posteriorOdds p q π B A G = 1 := by
  rw [posteriorOdds_def, posteriorOdds_def]
  field_simp [hA.ne', hB.ne']

theorem posteriorOdds_symm {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {A B : Finset (ParamSpace n)} {G : SimpleGraph (Fin n)}
    (hA : 0 < posteriorMass p q π A G) (hB : 0 < posteriorMass p q π B G) :
    (posteriorOdds p q π A B G)⁻¹ = posteriorOdds p q π B A G :=
  (eq_inv_of_mul_eq_one_right (posteriorOdds_mul_symm hA hB)).symm

theorem posteriorOdds_lt_iff_inv_lt {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {A B : Finset (ParamSpace n)} {G : SimpleGraph (Fin n)}
    (hA : 0 < posteriorMass p q π A G) (hB : 0 < posteriorMass p q π B G)
    {t : ℝ} (ht : 0 < t) :
    posteriorOdds p q π A B G < t ↔ 1 / t < posteriorOdds p q π B A G := by
  have hpos : 0 < posteriorOdds p q π A B G := posteriorOdds_pos hA hB
  rw [← posteriorOdds_symm hA hB, one_div]
  exact (inv_lt_inv₀ ht hpos).symm

theorem le_posteriorOdds_iff_inv_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {A B : Finset (ParamSpace n)} {G : SimpleGraph (Fin n)}
    (hA : 0 < posteriorMass p q π A G) (hB : 0 < posteriorMass p q π B G)
    {t : ℝ} (ht : 0 < t) :
    t ≤ posteriorOdds p q π A B G ↔ posteriorOdds p q π B A G ≤ 1 / t := by
  have hpos : 0 < posteriorOdds p q π A B G := posteriorOdds_pos hA hB
  rw [← posteriorOdds_symm hA hB, one_div]
  exact (inv_le_inv₀ hpos ht).symm

private lemma prob_posteriorMass_lt_half_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (S : Finset (ParamSpace n)) (a : ℝ)
    (hS : 1 - a ≤ ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1)) :
    (graphMeasure p q θ.1).real {G | posteriorMass p q π S G < 1 / 2} ≤ 2 * a := by
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1
  have hge := prob_posteriorMass_ge_one_sub hp hq hπ θ (fun _ ↦ S) a (1 / 2) (by norm_num) hS
  have hset : {G | posteriorMass p q π S G < 1 / 2} =
      {G | 1 - (1 / 2 : ℝ) ≤ posteriorMass p q π S G}ᶜ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    norm_num
  have hcompl := probReal_compl_eq_one_sub (μ := graphMeasure p q θ.1)
    (DiscreteMeasurableSpace.forall_measurableSet
      {G | 1 - (1 / 2 : ℝ) ≤ posteriorMass p q π S G})
  rw [hset, hcompl]
  linarith

private lemma prob_posteriorMass_ge_le_div {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (S : Finset (ParamSpace n)) {b c : ℝ} (hc : 0 < c)
    (hS : ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1) ≤ b) :
    (graphMeasure p q θ.1).real {G | c ≤ posteriorMass p q π S G} ≤ b / c := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hprob := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
  have hnonneg : 0 ≤ᵐ[graphMeasure p q θ.1] fun G ↦ posteriorMass p q π S G :=
    ae_of_all _ fun G ↦ posteriorMass_nonneg hpIcc hqIcc hπ S G
  have hmarkov : c * (graphMeasure p q θ.1).real {G | c ≤ posteriorMass p q π S G} ≤
      ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1) :=
    mul_meas_ge_le_integral_of_nonneg hnonneg (integrable_of_finite _ _) c
  exact (le_div_iff₀' hc).mpr (hmarkov.trans hS)

/-- Two-bound frequentist tail inequality for posterior odds: if
`1 - a ≤ ∫ G, posteriorMass p q π A G ∂(graphMeasure p q θ.1)` and
`∫ G, posteriorMass p q π B G ∂(graphMeasure p q θ.1) ≤ b`, then for any `t > 0`,
`P_θ(posteriorOdds p q π A B G > t) ≤ 2 * a + 2 * b / t`. -/
theorem posteriorOdds_tail_bound_two {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (A B : Finset (ParamSpace n)) (a b t : ℝ) (ht : 0 < t)
    (hA : 1 - a ≤ ∫ G, posteriorMass p q π A G ∂(graphMeasure p q θ.1))
    (hB : ∫ G, posteriorMass p q π B G ∂(graphMeasure p q θ.1) ≤ b) :
    (graphMeasure p q θ.1).real {G | t < posteriorOdds p q π A B G} ≤ 2 * a + 2 * b / t := by
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1
  have h1 := prob_posteriorMass_lt_half_le hp hq hπ θ A a hA
  have h2 := prob_posteriorMass_ge_le_div hp hq hπ θ B (half_pos ht) hB
  have hsub : {G | t < posteriorOdds p q π A B G} ⊆
      {G | posteriorMass p q π A G < 1 / 2} ∪ {G | t / 2 ≤ posteriorMass p q π B G} := by
    intro G hG
    rw [Set.mem_ofPred_eq] at hG
    by_cases hA_half : posteriorMass p q π A G < 1 / 2
    · exact Or.inl hA_half
    · right
      have hA_ge : (1 / 2 : ℝ) ≤ posteriorMass p q π A G := not_lt.mp hA_half
      have hA_pos : 0 < posteriorMass p q π A G := by linarith
      rw [posteriorOdds_def, lt_div_iff₀ hA_pos] at hG
      change t / 2 ≤ posteriorMass p q π B G
      nlinarith
  have hmeas := measureReal_mono hsub (measure_ne_top (graphMeasure p q θ.1) _)
  have hunion := measureReal_union_le (μ := graphMeasure p q θ.1)
    {G | posteriorMass p q π A G < 1 / 2} {G | t / 2 ≤ posteriorMass p q π B G}
  have heq : b / (t / 2) = 2 * b / t := by ring
  linarith

/-- Frequentist tail bound for posterior odds against disjoint alternatives `A` and `B`:
if `1 - a ≤ ∫ G, posteriorMass p q π A G ∂(graphMeasure p q θ.1)`, then for any `t > 0`,
`P_θ(posteriorOdds p q π A B G > t) ≤ 2 * a * (1 + 1 / t)`. -/
theorem posteriorOdds_tail_bound {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (A B : Finset (ParamSpace n)) (hAB : Disjoint A B)
    (a t : ℝ) (ht : 0 < t)
    (hA : 1 - a ≤ ∫ G, posteriorMass p q π A G ∂(graphMeasure p q θ.1)) :
    (graphMeasure p q θ.1).real {G | t < posteriorOdds p q π A B G} ≤ 2 * a * (1 + 1 / t) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hadd := integral_posteriorMass_add_of_disjoint (π := π) hpIcc hqIcc hAB θ.1
  have hle1 := integral_posteriorMass_le_one hpIcc hqIcc hπ (A ∪ B) θ.1
  have hB : ∫ G, posteriorMass p q π B G ∂(graphMeasure p q θ.1) ≤ a := by linarith
  have htwo := posteriorOdds_tail_bound_two hp hq hπ θ A B a a t ht hA hB
  have heq : 2 * a + 2 * a / t = 2 * a * (1 + 1 / t) := by ring
  linarith

/-- Frequentist bound on `{G | posteriorOdds p q π A B G ≤ t}` for disjoint `A`, `B` under a
strictly positive prior and nonempty `A`: if `1 - b ≤ ∫ G, posteriorMass p q π B G ∂P_θ`, then
for any `t > 0`, `P_θ(posteriorOdds p q π A B G ≤ t) ≤ 2 * b * (1 + t)`. -/
theorem posteriorOdds_le_tail_bound {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (A B : Finset (ParamSpace n)) (hAne : A.Nonempty) (hAB : Disjoint A B)
    (b t : ℝ) (ht : 0 < t)
    (hB : 1 - b ≤ ∫ G, posteriorMass p q π B G ∂(graphMeasure p q θ.1)) :
    (graphMeasure p q θ.1).real {G | posteriorOdds p q π A B G ≤ t} ≤ 2 * b * (1 + t) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hprob := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
  have hadd := integral_posteriorMass_add_of_disjoint (π := π) hpIcc hqIcc hAB θ.1
  have hle1 := integral_posteriorMass_le_one hpIcc hqIcc hπ.isPrior (A ∪ B) θ.1
  have hA : ∫ G, posteriorMass p q π A G ∂(graphMeasure p q θ.1) ≤ b := by linarith
  have h1 := prob_posteriorMass_lt_half_le hp hq hπ.isPrior θ B b hB
  have h2 := prob_posteriorMass_ge_le_div hp hq hπ.isPrior θ A
    (show (0 : ℝ) < 1 / (2 * t) by positivity) hA
  have hsub : {G | posteriorOdds p q π A B G ≤ t} ⊆
      {G | posteriorMass p q π B G < 1 / 2} ∪
        {G | 1 / (2 * t) ≤ posteriorMass p q π A G} := by
    intro G hG
    rw [Set.mem_ofPred_eq] at hG
    by_cases hB_half : posteriorMass p q π B G < 1 / 2
    · exact Or.inl hB_half
    · right
      have hB_ge : (1 / 2 : ℝ) ≤ posteriorMass p q π B G := not_lt.mp hB_half
      have hA_pos : 0 < posteriorMass p q π A G :=
        posteriorMass_pos_of_nonempty hp hq hπ hAne G
      rw [posteriorOdds_def, div_le_iff₀ hA_pos] at hG
      change 1 / (2 * t) ≤ posteriorMass p q π A G
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hmeas := measureReal_mono hsub (measure_ne_top (graphMeasure p q θ.1) _)
  have hunion := measureReal_union_le (μ := graphMeasure p q θ.1)
    {G | posteriorMass p q π B G < 1 / 2} {G | 1 / (2 * t) ≤ posteriorMass p q π A G}
  have heq : b / (1 / (2 * t)) = 2 * b * t := by field_simp [ht.ne']
  have heq2 : 2 * b + 2 * b * t = 2 * b * (1 + t) := by ring
  linarith

/-- Frequentist Type II error bound on `{G | posteriorOdds p q π A B G < t}` for disjoint `A`, `B`
under a strictly positive prior and nonempty `A`. -/
theorem posteriorOdds_lt_tail_bound {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (A B : Finset (ParamSpace n)) (hAne : A.Nonempty) (hAB : Disjoint A B)
    (b t : ℝ) (ht : 0 < t)
    (hB : 1 - b ≤ ∫ G, posteriorMass p q π B G ∂(graphMeasure p q θ.1)) :
    (graphMeasure p q θ.1).real {G | posteriorOdds p q π A B G < t} ≤ 2 * b * (1 + t) := by
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1
  have hsub :
      {G | posteriorOdds p q π A B G < t} ⊆ {G | posteriorOdds p q π A B G ≤ t} := by
    intro G hG
    rw [Set.mem_ofPred_eq] at hG ⊢
    exact hG.le
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (posteriorOdds_le_tail_bound hp hq hπ θ A B hAne hAB b t ht hB)

/-- Frequentist power lower bound on `{G | t < posteriorOdds p q π A B G}` for disjoint
`A`, `B` under a strictly positive prior and nonempty `A`: if
`1 - b ≤ ∫ G, posteriorMass p q π B G ∂P_θ`, then for any `t > 0`,
`1 - 2 * b * (1 + t) ≤ P_θ(posteriorOdds p q π A B G > t)`. -/
theorem prob_gt_posteriorOdds_ge {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) (A B : Finset (ParamSpace n)) (hAne : A.Nonempty) (hAB : Disjoint A B)
    (b t : ℝ) (ht : 0 < t)
    (hB : 1 - b ≤ ∫ G, posteriorMass p q π B G ∂(graphMeasure p q θ.1)) :
    1 - 2 * b * (1 + t) ≤ (graphMeasure p q θ.1).real {G | t < posteriorOdds p q π A B G} := by
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1
  have hle := posteriorOdds_le_tail_bound hp hq hπ θ A B hAne hAB b t ht hB
  have hset :
      {G | posteriorOdds p q π A B G ≤ t} = {G | t < posteriorOdds p q π A B G}ᶜ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  have hcompl := probReal_compl_eq_one_sub (μ := graphMeasure p q θ.1)
    (DiscreteMeasurableSpace.forall_measurableSet {G | t < posteriorOdds p q π A B G})
  rw [hset, hcompl] at hle
  linarith

end Papers.arxiv_2105_08478
end
