module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donniell E. Fishkind, Felix Parker,
   Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey E. Priebe, Vince
   Lyzinski, "The Phantom Alignment Strength Conjecture: Practical use of graph matching
   alignment strength to indicate a meaningful graph match", arXiv:2103.00624v2,
   https://arxiv.org/abs/2103.00624, DOI: https://doi.org/10.1007/s41109-021-00398-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00624.CorrelatedBernoulli
public import Papers.arxiv_2103_00624.SeededGraphMatching

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2103_00624.PairPermOrbits
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Theoretical Matchability Threshold for Correlated Erdős–Rényi Random Graphs

This module proves under standard Lean axioms the correlated Erdős–Rényi random graph
matchability threshold theorem of Vince Lyzinski, Donniell E. Fishkind, and Carey E. Priebe (2014)
as formulated in terms of total correlation $\varrho_T$ in Section 5.3 (`\label{sec:comp}`) of
Donniell E. Fishkind, Felix Parker, Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya,
Carey Priebe, and Vince Lyzinski, *"The Phantom Alignment Strength Conjecture: Practical use of
graph matching alignment strength to indicate a meaningful graph match"* (`arXiv:2103.00624v2`):

1. **Threshold constants** (`Papers.«arxiv-2103.00624».matchabilityUpperConst`,
   `Papers.«arxiv-2103.00624».matchabilityLowerConst`): explicit positive constants
   $c_1(p) = \frac{12}{p(1 - p)}$ and $c_2(p) = \frac{p(1 - p)}{2}$ for $p \in (0, 1)$
   satisfying $0 < c_2(p) < c_1(p)$.
2. **Upper matchability threshold**: finite-$n$ failure-probability bound $\le 6 / n^2$ on
   `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure` via 3-coloring
   `Papers.«arxiv-2103.00624».movedPairsColor` and sub-Gaussian Hoeffding concentration across
   moved-vertex support sizes, together with First Borel–Cantelli almost-always exact recovery of
   `Equiv.refl (V n)` for both `Papers.«arxiv-2103.00624».IsOptimalSeededMatch` and
   `Papers.«arxiv-2103.00624».optimalSeededMatch` at $s = 0$ seeds.
3. **Lower matchability threshold**: transposition injection, independent $\{-1, 0, 1\}$ difference
   decomposition along `(Finset.univ.erase u).erase v`, tilted central binomial lower bounds, and
   divergence $\lim_{n \to \infty} \mathbb{E}|\{\varphi \in \Pi : \mathcal{D}'(\varphi) <
   \mathcal{D}'(\varphi^*)\}| = \infty$ below $c_2(p) \sqrt{\frac{\log n}{n}}$.
4. **Combined threshold theorem and product-space witnesses**:
   `Papers.«arxiv-2103.00624».exists_matchability_threshold_consts`,
   `Papers.«arxiv-2103.00624».exists_matchability_threshold_consts_forall_ge`, and concrete
   `Measure.infinitePi` witnesses at $p = 1/2$ on `Fin n` in both correlation regimes.

## Main declarations

- `Papers.«arxiv-2103.00624».matchabilityUpperConst`,
  `Papers.«arxiv-2103.00624».matchabilityUpperConst_pos`,
  `Papers.«arxiv-2103.00624».matchabilityLowerConst`,
  `Papers.«arxiv-2103.00624».matchabilityLowerConst_pos`,
  `Papers.«arxiv-2103.00624».matchabilityLowerConst_lt_matchabilityUpperConst`.
- `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure_real_exists_ne_refl_fullDisagreements_le`,
  `Papers.«arxiv-2103.00624».measureReal_exists_ne_refl_fullDisagreements_le`,
  `Papers.«arxiv-2103.00624».ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold`,
  `Papers.«arxiv-2103.00624».ae_eventually_optimalSeededMatch_eq_refl_of_ge_threshold`.
- `Papers.«arxiv-2103.00624».integrable_ncard_lt_fullDisagreements`,
  `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure_real_fullDisagreements_swap_lt_ge`,
  `Papers.«arxiv-2103.00624».integral_ncard_lt_fullDisagreements_correlatedBernoulliMeasure_ge`,
  `Papers.«arxiv-2103.00624».tendsto_integral_ncard_lt_fullDisagreements_atTop_of_le_threshold`.
- `Papers.«arxiv-2103.00624».exists_matchability_threshold_consts`,
  `Papers.«arxiv-2103.00624».exists_matchability_threshold_consts_forall_ge`,
  `Papers.«arxiv-2103.00624».exists_infinitePi_high_corr_witness`,
  `Papers.«arxiv-2103.00624».exists_infinitePi_low_corr_witness`.

## Source correspondence

`manuscript.tex` (`arXiv:2103.00624v2`, `\label{sec:comp}`,
Section 5.3, lines 978–990):
- Theoretical matchability threshold theorem for unseeded ($s = 0$) correlated Erdős–Rényi random
  graphs in terms of total correlation $\varrho_T = \varrho_e$:
  `Papers.«arxiv-2103.00624».exists_matchability_threshold_consts`,
  `Papers.«arxiv-2103.00624».exists_matchability_threshold_consts_forall_ge`,
  `Papers.«arxiv-2103.00624».ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold`,
  `Papers.«arxiv-2103.00624».ae_eventually_optimalSeededMatch_eq_refl_of_ge_threshold`,
  `Papers.«arxiv-2103.00624».tendsto_integral_ncard_lt_fullDisagreements_atTop_of_le_threshold`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Explicit matchability threshold constants -/

section ThresholdConstants

/-- Explicit upper threshold constant $c_1(p) = \frac{12}{p(1 - p)}$ governing almost-always exact
recovery in correlated Erdős–Rényi graph matching. -/
noncomputable def matchabilityUpperConst (p : unitInterval) : ℝ :=
  12 / ((p : ℝ) * (1 - (p : ℝ)))

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».matchabilityUpperConst`. -/
theorem matchabilityUpperConst_def (p : unitInterval) :
    matchabilityUpperConst p = 12 / ((p : ℝ) * (1 - (p : ℝ))) := rfl

/-- For $0 < p < 1$, `matchabilityUpperConst p` is strictly positive. -/
theorem matchabilityUpperConst_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < matchabilityUpperConst p := by
  rw [matchabilityUpperConst_def]
  have hs : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  positivity

/-- Explicit lower threshold constant $c_2(p) = \frac{p(1 - p)}{2}$ below which the expected number
of strictly better bijections diverges to $+\infty$. -/
noncomputable def matchabilityLowerConst (p : unitInterval) : ℝ :=
  (p : ℝ) * (1 - (p : ℝ)) / 2

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».matchabilityLowerConst`. -/
theorem matchabilityLowerConst_def (p : unitInterval) :
    matchabilityLowerConst p = (p : ℝ) * (1 - (p : ℝ)) / 2 := rfl

/-- For $0 < p < 1$, `matchabilityLowerConst p` is strictly positive. -/
theorem matchabilityLowerConst_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < matchabilityLowerConst p := by
  rw [matchabilityLowerConst_def]
  have hs : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  positivity

private lemma mul_one_sub_le_quarter (p : unitInterval) :
    (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (1 - 2 * (p : ℝ))]

/-- For $0 < p < 1$, `matchabilityLowerConst p < matchabilityUpperConst p`. -/
theorem matchabilityLowerConst_lt_matchabilityUpperConst {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    matchabilityLowerConst p < matchabilityUpperConst p := by
  rw [matchabilityLowerConst_def, matchabilityUpperConst_def]
  have hs0 : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hs4 : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := mul_one_sub_le_quarter p
  have h2 : (48 : ℝ) ≤ 12 / ((p : ℝ) * (1 - (p : ℝ))) := by rw [le_div_iff₀ hs0]; linarith
  linarith

end ThresholdConstants

/-! ### 2. Two-edge independence and joint marginal helpers -/

section TwoEdgeHelpers

private noncomputable def edgeBoolPair {V : Type*} (e : Sym2 V)
    (x : SimpleGraph V × SimpleGraph V) : Bool × Bool :=
  (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _),
   @decide (e ∈ x.2.edgeSet) (Classical.propDecidable _))

private lemma measurable_edgeBoolPair {V : Type*} [Finite V] (e : Sym2 V) :
    Measurable (edgeBoolPair (V := V) e) :=
  measurable_of_finite _

private lemma sym2_map_refl {V : Type*} (e : Sym2 V) : Sym2.map (Equiv.refl V) e = e := by
  induction e using Sym2.ind with | _ _ _ => rfl

variable {V : Type*} [Fintype V]

private lemma measureReal_two_edgeBoolPair (p ρe : unitInterval) {e₁ e₂ : Sym2 V}
    (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) (b₁ b₂ : Bool × Bool) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | edgeBoolPair e₁ x = b₁ ∧ edgeBoolPair e₂ x = b₂} =
      correlatedEdgeProb p ρe b₁.1 b₁.2 * correlatedEdgeProb p ρe b₂.1 b₂.2 := by
  classical
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe
  let Y : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V × SimpleGraph V → Bool × Bool :=
    fun e x ↦ (decide (e.1 ∈ x.1.edgeSet), decide (e.1 ∈ x.2.edgeSet))
  have hind : IndepFun (Y ⟨e₁, he₁⟩) (Y ⟨e₂, he₂⟩) μ :=
    (iIndepFun_edgePair_correlatedBernoulliMeasure (fun _ ↦ p) ρe).indepFun
      fun h ↦ hne (congrArg Subtype.val h)
  have hm := congrArg ENNReal.toReal <| hind.measure_inter_preimage_eq_mul {b₁} {b₂}
    (measurableSet_singleton b₁) (measurableSet_singleton b₂)
  rw [ENNReal.toReal_mul] at hm
  have hp : ∀ (e : Sym2 V) (he : ¬ e.IsDiag) (b : Bool × Bool),
      (μ (Y ⟨e, he⟩ ⁻¹' {b})).toReal = correlatedEdgeProb p ρe b.1 b.2 := fun e he b ↦ by
    change μ.real (Y ⟨e, he⟩ ⁻¹' {b}) = _
    rw [show Y ⟨e, he⟩ ⁻¹' {b} = {x | decide (e ∈ x.1.edgeSet) = b.1 ∧
      decide (e ∈ x.2.edgeSet) = b.2} by ext x; simp [Y, Prod.ext_iff]]
    exact correlatedBernoulliMeasure_real_edgePair (fun _ ↦ p) ρe he b.1 b.2
  change (μ {x | edgeBoolPair e₁ x = b₁ ∧ edgeBoolPair e₂ x = b₂}).toReal = _
  rw [show {x | edgeBoolPair e₁ x = b₁ ∧ edgeBoolPair e₂ x = b₂} =
      Y ⟨e₁, he₁⟩ ⁻¹' {b₁} ∩ Y ⟨e₂, he₂⟩ ⁻¹' {b₂} by
    ext x; by_cases h11 : e₁ ∈ x.1.edgeSet <;> by_cases h12 : e₁ ∈ x.2.edgeSet <;>
      by_cases h21 : e₂ ∈ x.1.edgeSet <;> by_cases h22 : e₂ ∈ x.2.edgeSet <;>
      simp [edgeBoolPair, Y, h11, h12, h21, h22], hm, hp e₁ he₁ b₁, hp e₂ he₂ b₂]

private lemma integral_two_edgeBoolPair (p ρe : unitInterval) {e₁ e₂ : Sym2 V}
    (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂)
    (f : (Bool × Bool) → (Bool × Bool) → ℝ) :
    ∫ x, f (edgeBoolPair e₁ x) (edgeBoolPair e₂ x) ∂(correlatedBernoulliMeasure V (fun _ ↦ p) ρe) =
      ∑ b₁ : Bool × Bool, ∑ b₂ : Bool × Bool,
        correlatedEdgeProb p ρe b₁.1 b₁.2 * correlatedEdgeProb p ρe b₂.1 b₂.2 * f b₁ b₂ := by
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe
  let Φ : SimpleGraph V × SimpleGraph V → (Bool × Bool) × (Bool × Bool) :=
    fun x ↦ (edgeBoolPair e₁ x, edgeBoolPair e₂ x)
  let F : (Bool × Bool) × (Bool × Bool) → ℝ := fun b ↦ f b.1 b.2
  have hΦ : Measurable Φ := (measurable_edgeBoolPair e₁).prodMk (measurable_edgeBoolPair e₂)
  change ∫ x, F (Φ x) ∂μ = _
  rw [← integral_map hΦ.aemeasurable
      (Integrable.of_finite (μ := μ.map Φ) (f := F)).aestronglyMeasurable,
    integral_fintype (f := F) Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply hΦ (measurableSet_singleton (b₁, b₂)),
    show Φ ⁻¹' {(b₁, b₂)} = {x | edgeBoolPair e₁ x = b₁ ∧ edgeBoolPair e₂ x = b₂} by
      ext x; simp [Φ, Prod.ext_iff], measureReal_two_edgeBoolPair p ρe he₁ he₂ hne b₁ b₂]

private lemma measureReal_two_edgeBoolPair_pred (p ρe : unitInterval) {e₁ e₂ : Sym2 V}
    (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂)
    (P : (Bool × Bool) → (Bool × Bool) → Prop) [∀ b₁ b₂, Decidable (P b₁ b₂)] :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | P (edgeBoolPair e₁ x) (edgeBoolPair e₂ x)} =
      ∑ b₁ : Bool × Bool, ∑ b₂ : Bool × Bool,
        if P b₁ b₂ then correlatedEdgeProb p ρe b₁.1 b₁.2 * correlatedEdgeProb p ρe b₂.1 b₂.2
        else 0 := by
  let g : (Bool × Bool) → (Bool × Bool) → ℝ := fun b₁ b₂ ↦ if P b₁ b₂ then 1 else 0
  have hind : (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | P (edgeBoolPair e₁ x) (edgeBoolPair e₂ x)} =
      ∫ x, g (edgeBoolPair e₁ x) (edgeBoolPair e₂ x)
        ∂(correlatedBernoulliMeasure V (fun _ ↦ p) ρe) := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : P (edgeBoolPair e₁ x) (edgeBoolPair e₂ x) <;> simp [g, hx])
  rw [hind, integral_two_edgeBoolPair p ρe he₁ he₂ hne g]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  dsimp [g]; split_ifs <;> ring

private lemma iIndepFun_two_edgeBoolPair_comp [DecidableEq V] {κ β : Type*} [MeasurableSpace β]
    (p ρe : unitInterval) (S : Finset κ) (e₁ e₂ : κ → Sym2 V)
    (he₁ : ∀ k ∈ S, ¬ (e₁ k).IsDiag) (he₂ : ∀ k ∈ S, ¬ (e₂ k).IsDiag)
    (hdisj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ →
      Disjoint ({e₁ k₁, e₂ k₁} : Finset (Sym2 V)) {e₁ k₂, e₂ k₂})
    (g : S → (Bool × Bool) → (Bool × Bool) → β) :
    iIndepFun (fun (k : S) x ↦ g k (edgeBoolPair (e₁ k.1) x) (edgeBoolPair (e₂ k.1) x))
      (correlatedBernoulliMeasure V (fun _ ↦ p) ρe) := by
  classical
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe
  let Y : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V × SimpleGraph V → Bool × Bool :=
    fun e x ↦ (decide (e.1 ∈ x.1.edgeSet), decide (e.1 ∈ x.2.edgeSet))
  have hY : iIndepFun Y μ := iIndepFun_edgePair_correlatedBernoulliMeasure (fun _ ↦ p) ρe
  have hY_meas : ∀ e, Measurable (Y e) := fun _ ↦ measurable_of_finite _
  let F : S → Finset {e : Sym2 V // ¬ e.IsDiag} := fun k ↦
    {⟨e₁ k.1, he₁ k.1 k.2⟩, ⟨e₂ k.1, he₂ k.1 k.2⟩}
  have hm_pair : ∀ {k : S} {z}, z ∈ F k → z.1 ∈ ({e₁ k.1, e₂ k.1} : Finset (Sym2 V)) := by
    intro k z hz; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  have hF_disj : ∀ k₁ k₂ : S, k₁ ≠ k₂ → Disjoint (F k₁) (F k₂) := fun k₁ k₂ hne ↦
    Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ Finset.disjoint_left.mp
      (hdisj k₁.1 k₁.2 k₂.1 k₂.2 fun h ↦ hne (Subtype.ext h)) (hm_pair hz₁) (hm_pair hz₂)
  let X : S → SimpleGraph V × SimpleGraph V → β :=
    fun k x ↦ g k (Y ⟨e₁ k.1, he₁ k.1 k.2⟩ x) (Y ⟨e₂ k.1, he₂ k.1 k.2⟩ x)
  have hX_eq : (fun (k : S) x ↦ g k (edgeBoolPair (e₁ k.1) x) (edgeBoolPair (e₂ k.1) x)) = X := by
    funext k x
    have hpair : ∀ (e : Sym2 V) (he : ¬ e.IsDiag), edgeBoolPair e x = Y ⟨e, he⟩ x := fun e _ ↦ by
      by_cases ha : e ∈ x.1.edgeSet <;> by_cases hb : e ∈ x.2.edgeSet <;>
        simp [edgeBoolPair, Y, ha, hb]
    rw [hpair _ (he₁ k.1 k.2), hpair _ (he₂ k.1 k.2)]
  rw [hX_eq, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k₀ T' hk₀ ih =>
    have hdisj_T' : Disjoint (F k₀) (T'.biUnion F) := Finset.disjoint_left.mpr fun z hz0 hzT ↦ by
      rcases Finset.mem_biUnion.mp hzT with ⟨k, hk, hzk⟩
      exact Finset.disjoint_left.mp (hF_disj k₀ k fun h ↦ hk₀ (h ▸ hk)) hz0 hzk
    let φL : (F k₀ → Bool × Bool) → β := fun u ↦
      g k₀ (u ⟨⟨e₁ k₀.1, he₁ k₀.1 k₀.2⟩, Finset.mem_insert_self _ _⟩)
        (u ⟨⟨e₂ k₀.1, he₂ k₀.1 k₀.2⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    let φR : (T'.biUnion F → Bool × Bool) → T' → β := fun u k ↦
      g k.1 (u ⟨⟨e₁ k.1.1, he₁ k.1.1 k.1.2⟩,
          Finset.mem_biUnion.mpr ⟨k.1, k.2, Finset.mem_insert_self _ _⟩⟩)
        (u ⟨⟨e₂ k.1.1, he₂ k.1.1 k.1.2⟩, Finset.mem_biUnion.mpr ⟨k.1, k.2,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩)
    have hind_step : IndepFun (X k₀) (fun x (k : T') ↦ X k.1 x) μ :=
      (hY.indepFun_finset (F k₀) (T'.biUnion F) hdisj_T' hY_meas).comp
        (measurable_of_finite φL) (measurable_of_finite φR)
    have hpre : (fun x (k : T') ↦ X k.1 x) ⁻¹' (Set.univ.pi fun k : T' ↦ sets k.1) =
        ⋂ k ∈ T', X k ⁻¹' sets k := by ext x; simp
    rw [show (⋂ k ∈ insert k₀ T', X k ⁻¹' sets k) = X k₀ ⁻¹' sets k₀ ∩ ⋂ k ∈ T', X k ⁻¹' sets k
        by ext x; simp, Finset.prod_insert hk₀, ← hpre,
      hind_step.measure_inter_preimage_eq_mul _ _ (hsets k₀ (Finset.mem_insert_self k₀ T'))
        (MeasurableSet.univ_pi fun k ↦ hsets k.1 (Finset.mem_insert_of_mem k.2)),
      hpre, ih fun k hk ↦ hsets k (Finset.mem_insert_of_mem hk)]

end TwoEdgeHelpers

/-! ### 3. Upper matchability threshold (Part 1) -/

section UpperThreshold

private def upperPairFn (b₁ b₂ : Bool × Bool) : ℝ :=
  (if b₁.1 then 1 else 0) * ((if b₁.2 then 1 else 0) - (if b₂.2 then 1 else 0))

private lemma neg_upperPairFn_mem_Icc (b₁ b₂ : Bool × Bool) :
    -upperPairFn b₁ b₂ ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases b₁ with ⟨a₁, a₂⟩; rcases b₂ with ⟨_, c₂⟩
  cases a₁ <;> cases a₂ <;> cases c₂ <;> simp [upperPairFn]

private lemma integral_upperPairFn {V : Type*} [Fintype V] (p ρe : unitInterval)
    {e₁ e₂ : Sym2 V} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    ∫ x, upperPairFn (edgeBoolPair e₁ x) (edgeBoolPair e₂ x)
      ∂(correlatedBernoulliMeasure V (fun _ ↦ p) ρe) =
      (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [integral_two_edgeBoolPair p ρe he₁ he₂ hne upperPairFn]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, upperPairFn, ↓reduceIte, Bool.false_eq_true,
    correlatedEdgeProb_true_true, correlatedEdgeProb_true_false, correlatedEdgeProb_false_true,
    correlatedEdgeProb_false_false]; ring

private lemma fullDisagreements_sub_refl_real {V : Type*} [Fintype V] [DecidableEq V]
    (x : SimpleGraph V × SimpleGraph V) (φ : Equiv.Perm V) :
    (fullDisagreements x.1 x.2 φ : ℝ) - (fullDisagreements x.1 x.2 (Equiv.refl V) : ℝ) =
      2 * ∑ e ∈ movedPairs φ, upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x) := by
  classical
  rw [cast_fullDisagreements_real_eq_sum, cast_fullDisagreements_real_eq_sum]
  simp_rw [cast_edgeDisagreement_real, sym2_map_refl]
  let a : Sym2 V → ℝ := fun e ↦ if e ∈ x.1.edgeSet then 1 else 0
  let b : Sym2 V → ℝ := fun e ↦ if e ∈ x.2.edgeSet then 1 else 0
  change (∑ e ∈ nonDiagSym2Finset V, (a e + b (Sym2.map φ e) - 2 * a e * b (Sym2.map φ e))) -
      (∑ e ∈ nonDiagSym2Finset V, (a e + b e - 2 * a e * b e)) = _
  rw [sum_nonDiagSym2Finset_disagreement_sub φ a b]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [a, b, upperPairFn, edgeBoolPair]
  by_cases h1 : e ∈ x.1.edgeSet <;> by_cases h2 : e ∈ x.2.edgeSet <;>
    by_cases h3 : Sym2.map φ e ∈ x.2.edgeSet <;> simp [h1, h2, h3]

private lemma measureReal_color_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    (p ρe : unitInterval) (φ : Equiv.Perm V) (r : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | ε ≤ ∑ e ∈ movedPairsColor φ r,
        ((ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ)) -
          upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x))} ≤
      Real.exp (-ε ^ 2 / (2 * (#(movedPairs φ) : ℝ))) := by
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe
  let S := movedPairsColor φ r
  let μZ : ℝ := (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  by_cases hS : S = ∅
  · rw [show {x : SimpleGraph V × SimpleGraph V | ε ≤ ∑ e ∈ S,
        (μZ - upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x))} = ∅ by
      ext x; simp [hS, not_le.mpr hε], measureReal_empty]
    exact Real.exp_nonneg _
  · have hS_pos : 0 < #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hSM : #S ≤ #(movedPairs φ) := Finset.card_le_card (movedPairsColor_subset φ r)
    have he₁ : ∀ e ∈ S, ¬ e.IsDiag := fun e he ↦
      (mem_movedPairs_iff.mp (movedPairsColor_subset φ r he)).1
    have he₂ : ∀ e ∈ S, ¬ (Sym2.map φ e).IsDiag := fun e he ↦
      (mem_movedPairs_iff.mp (sym2_map_mem_movedPairs_iff.mpr (movedPairsColor_subset φ r he))).1
    let g : S → (Bool × Bool) → (Bool × Bool) → ℝ := fun _ b₁ b₂ ↦ μZ - upperPairFn b₁ b₂
    have hind : iIndepFun
        (fun (e : S) x ↦ g e (edgeBoolPair e.1 x) (edgeBoolPair (Sym2.map φ e.1) x)) μ :=
      iIndepFun_two_edgeBoolPair_comp p ρe S id (Sym2.map φ) he₁ he₂
        (fun _ he₁' _ he₂' hne ↦ disjoint_pair_of_mem_movedPairsColor he₁' he₂' hne) g
    have hsubG : ∀ e ∈ (Finset.univ : Finset S),
        HasSubgaussianMGF
          (fun x ↦ g e (edgeBoolPair e.1 x) (edgeBoolPair (Sym2.map φ e.1) x)) 1 μ := by
      intro e _
      have hmov : e.1 ≠ Sym2.map φ e.1 :=
        (mem_movedPairs_iff.mp (movedPairsColor_subset φ r e.2)).2.symm
      let Zneg : SimpleGraph V × SimpleGraph V → ℝ :=
        fun x ↦ -upperPairFn (edgeBoolPair e.1 x) (edgeBoolPair (Sym2.map φ e.1) x)
      have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ) (measurable_of_finite Zneg).aemeasurable
        (Eventually.of_forall fun _ ↦ neg_upperPairFn_mem_Icc _ _)
      have hc1 : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by ext; simp; norm_num
      have hint : ∫ x, Zneg x ∂μ = -μZ := by
        dsimp [Zneg]; rw [integral_neg, integral_upperPairFn p ρe (he₁ e.1 e.2) (he₂ e.1 e.2) hmov]
      rw [hc1, hint] at hsg
      exact hsg.congr (Eventually.of_forall fun x ↦ by dsimp only [Zneg, g]; ring)
    have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hind hsubG hε.le
    rw [show {x : SimpleGraph V × SimpleGraph V | ε ≤ ∑ e ∈ S,
        (μZ - upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x))} =
        {x | ε ≤ ∑ e ∈ (Finset.univ : Finset S),
          g e (edgeBoolPair e.1 x) (edgeBoolPair (Sym2.map φ e.1) x)} by
      ext x; simp only [Set.mem_ofPred_eq, Finset.univ_eq_attach, ← Finset.sum_attach S]; rfl]
    refine hhoeff.trans ?_
    rw [show (∑ _e ∈ (Finset.univ : Finset S), (1 : ℝ≥0) : ℝ≥0) = (#S : ℝ≥0) by simp,
      NNReal.coe_natCast, Real.exp_le_exp]
    have hdiv : ε ^ 2 / (2 * (#(movedPairs φ) : ℝ)) ≤ ε ^ 2 / (2 * (#S : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 2 hSM)
    linarith [neg_div (2 * (#(movedPairs φ) : ℝ)) (ε ^ 2), neg_div (2 * (#S : ℝ)) (ε ^ 2)]

private lemma measureReal_fullDisagreements_le_of_ne_refl {V : Type*} [Fintype V] [DecidableEq V]
    {p ρe : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hV : 4 ≤ Fintype.card V)
    (hρ : matchabilityUpperConst p * Real.sqrt (Real.log (Fintype.card V) / Fintype.card V) ≤
      (ρe : ℝ)) {φ : Equiv.Perm V} (hφ : φ ≠ 1) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)} ≤
      3 * ((Fintype.card V : ℝ) ^ (2 * #(movedVerts φ)))⁻¹ := by
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe
  set n := Fintype.card V; set k := #(movedVerts φ); set M := #(movedPairs φ)
  set μZ : ℝ := (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hk2 : 2 ≤ k := two_le_card_movedVerts_of_ne_one hφ
  have hkn_M : k * n ≤ 4 * M := card_movedVerts_mul_card_le_four_mul_card_movedPairs hV φ
  have hM_pos : 0 < M := by have := Nat.mul_le_mul hk2 hV; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hμZ_ge : 12 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ μZ := by
    rw [matchabilityUpperConst_def] at hρ
    linarith [mul_le_mul_of_nonneg_right hρ hs_pos.le,
      show 12 / ((p : ℝ) * (1 - (p : ℝ))) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) *
        ((p : ℝ) * (1 - (p : ℝ))) = 12 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) by
          field_simp [hs_pos.ne']]
  have hμZ_pos : 0 < μZ := by linarith [Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)]
  let ε : ℝ := (M : ℝ) * μZ / 3
  have hε_pos : 0 < ε := by positivity
  have hsub : {x : SimpleGraph V × SimpleGraph V |
      fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)} ⊆
      ⋃ r : Fin 3, {x | ε ≤ ∑ e ∈ movedPairsColor φ r,
        (μZ - upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x))} := by
    intro x hx
    have hreal : (fullDisagreements x.1 x.2 φ : ℝ) -
        (fullDisagreements x.1 x.2 (Equiv.refl V) : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hx)
    rw [fullDisagreements_sub_refl_real x φ] at hreal
    have hsum_diff : (M : ℝ) * μZ ≤ ∑ r : Fin 3, ∑ e ∈ movedPairsColor φ r,
        (μZ - upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x)) := by
      rw [← sum_movedPairs_eq_sum_movedPairsColor, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]; linarith
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
    rw [Fin.sum_univ_three] at hsum_diff
    have h0 := hnone 0; have h1 := hnone 1; have h2 := hnone 2
    dsimp only [ε] at h0 h1 h2; linarith
  have hexp_bound : Real.exp (-ε ^ 2 / (2 * (M : ℝ))) ≤ ((n : ℝ) ^ (2 * k))⁻¹ := by
    have hμZ_sq : 144 * (Real.log (n : ℝ) / (n : ℝ)) ≤ μZ ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hμZ_ge
      rw [← Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]; nlinarith
    have hM_ge : (k : ℝ) * (n : ℝ) / 4 ≤ (M : ℝ) := by
      linarith [show (k : ℝ) * (n : ℝ) ≤ 4 * (M : ℝ) by exact_mod_cast hkn_M]
    have hrate : 2 * (k : ℝ) * Real.log (n : ℝ) ≤ ε ^ 2 / (2 * (M : ℝ)) := by
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      rw [show ε ^ 2 / (2 * (M : ℝ)) = (M : ℝ) * μZ ^ 2 / 18 by
        dsimp only [ε]; field_simp [hM_ne]; ring]
      calc 2 * (k : ℝ) * Real.log (n : ℝ)
          = ((k : ℝ) * (n : ℝ) / 4) * (144 * (Real.log (n : ℝ) / (n : ℝ))) / 18 := by
              field_simp [hn_pos.ne']; ring
        _ ≤ (M : ℝ) * μZ ^ 2 / 18 := by gcongr
    rw [← show Real.exp (-(2 * (k : ℝ) * Real.log (n : ℝ))) = ((n : ℝ) ^ (2 * k))⁻¹ by
      rw [Real.exp_neg, show 2 * (k : ℝ) * Real.log (n : ℝ) = ((2 * k : ℕ) : ℝ) * Real.log (n : ℝ)
        by push_cast; ring, Real.exp_nat_mul, Real.exp_log hn_pos], Real.exp_le_exp]
    linarith [neg_div (2 * (M : ℝ)) (ε ^ 2)]
  calc μ.real {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)}
      ≤ ∑ r : Fin 3, μ.real {x | ε ≤ ∑ e ∈ movedPairsColor φ r,
          (μZ - upperPairFn (edgeBoolPair e x) (edgeBoolPair (Sym2.map φ e) x))} :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _r : Fin 3, ((n : ℝ) ^ (2 * k))⁻¹ :=
        Finset.sum_le_sum fun r _ ↦ (measureReal_color_ge_le p ρe φ r hε_pos).trans hexp_bound
    _ = 3 * ((n : ℝ) ^ (2 * k))⁻¹ := by simp

/-- **Finite-`n` matchability failure tail bound** on `correlatedBernoulliMeasure`: for `0 < p < 1`,
`4 ≤ Fintype.card V`, and `(ρe : ℝ) ≥ matchabilityUpperConst p * √(log |V| / |V|)`, the probability
that some non-identity bijection `φ ≠ Equiv.refl V` has at most as many full disagreements as
`Equiv.refl V` is bounded above by `6 / |V| ^ 2`. -/
theorem correlatedBernoulliMeasure_real_exists_ne_refl_fullDisagreements_le
    {V : Type*} [Fintype V] {p ρe : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hV : 4 ≤ Fintype.card V)
    (hρ : matchabilityUpperConst p * Real.sqrt (Real.log (Fintype.card V) / Fintype.card V) ≤
      (ρe : ℝ)) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | ∃ φ : V ≃ V, φ ≠ Equiv.refl V ∧
        fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)} ≤
      6 / (Fintype.card V : ℝ) ^ 2 := by
  classical
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe; set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let Sk : ℕ → Finset (Equiv.Perm V) := fun k ↦
    (Finset.univ : Finset (Equiv.Perm V)).filter fun φ ↦ #(movedVerts φ) = k
  have hcover : {x : SimpleGraph V × SimpleGraph V | ∃ φ : V ≃ V, φ ≠ Equiv.refl V ∧
      fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)} ⊆
      ⋃ k ∈ Finset.Icc 2 n, ⋃ φ ∈ Sk k,
        {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)} := by
    rintro x ⟨φ, hne, hle⟩
    exact Set.mem_biUnion
      (Finset.mem_Icc.mpr ⟨two_le_card_movedVerts_of_ne_one hne, card_movedVerts_le φ⟩)
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, rfl⟩) hle)
  have hstep_k : ∀ k ∈ Finset.Icc 2 n,
      μ.real (⋃ φ ∈ Sk k,
        {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)}) ≤
        3 * ((n : ℝ)⁻¹) ^ k := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hterm : ∀ φ ∈ Sk k,
        μ.real {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)} ≤
          3 * ((n : ℝ) ^ (2 * k))⁻¹ := fun φ hφ_mem ↦ by
      have hcard_eq : #(movedVerts φ) = k := (Finset.mem_filter.mp hφ_mem).2
      have hφ1 : φ ≠ 1 := fun h1 ↦ by rw [h1, movedVerts_one, Finset.card_empty] at hcard_eq; omega
      simpa [hcard_eq] using measureReal_fullDisagreements_le_of_ne_refl hp0 hp1 hV hρ hφ1
    have hcard_Sk : (#(Sk k) : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast card_perm_movedVerts_eq_le (V := V) k
    calc μ.real (⋃ φ ∈ Sk k,
          {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)})
        ≤ ∑ φ ∈ Sk k, μ.real {x | fullDisagreements x.1 x.2 φ ≤
            fullDisagreements x.1 x.2 (Equiv.refl V)} := measureReal_biUnion_finset_le (Sk k) _
      _ ≤ ∑ _φ ∈ Sk k, 3 * ((n : ℝ) ^ (2 * k))⁻¹ := Finset.sum_le_sum hterm
      _ = (#(Sk k) : ℝ) * (3 * ((n : ℝ) ^ (2 * k))⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ k * (3 * ((n : ℝ) ^ (2 * k))⁻¹) := by gcongr
      _ = 3 * ((n : ℝ)⁻¹) ^ k := by
          have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
          rw [show 2 * k = k + k by omega, pow_add, mul_inv, inv_pow]; field_simp [hnk_ne]
  have hgeom : ∑ k ∈ Finset.Icc 2 n, ((n : ℝ)⁻¹) ^ k ≤ 2 / (n : ℝ) ^ 2 := by
    let r : ℝ := (n : ℝ)⁻¹
    have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hn_pos.le
    have hr_le : r ≤ 1 / 4 := by
      dsimp only [r]; rw [inv_le_comm₀ hn_pos (by norm_num), one_div, inv_inv]; exact_mod_cast hV
    have hbij : ∑ k ∈ Finset.Icc 2 n, r ^ k = r ^ 2 * ∑ i ∈ Finset.range (n - 1), r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 2)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun i hi ↦ ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        fun k hk ↦ by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]
    have hsum_le_two : ∑ i ∈ Finset.range (n - 1), r ^ i ≤ 2 := by
      nlinarith [mul_neg_geom_sum r (n - 1),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.range (n - 1)) ↦ pow_nonneg hr_nonneg i,
        pow_nonneg hr_nonneg (n - 1)]
    calc ∑ k ∈ Finset.Icc 2 n, r ^ k = r ^ 2 * ∑ i ∈ Finset.range (n - 1), r ^ i := hbij
      _ ≤ r ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_le_two (sq_nonneg r)
      _ = 2 / (n : ℝ) ^ 2 := by dsimp [r]; rw [inv_pow]; ring
  calc μ.real {x | ∃ φ : V ≃ V, φ ≠ Equiv.refl V ∧
        fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)}
      ≤ μ.real (⋃ k ∈ Finset.Icc 2 n, ⋃ φ ∈ Sk k,
          {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)}) :=
        measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.Icc 2 n, μ.real (⋃ φ ∈ Sk k,
          {x | fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 2 n, 3 * ((n : ℝ)⁻¹) ^ k := Finset.sum_le_sum hstep_k
    _ = 3 * ∑ k ∈ Finset.Icc 2 n, ((n : ℝ)⁻¹) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * (2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = 6 / (n : ℝ) ^ 2 := by ring

/-- **Finite-`n` matchability failure tail bound** for any correlated Erdős–Rényi pair `(G₁, G₂)` on
a probability space `(Ω, P)` stated in terms of `Papers.«arxiv-2103.00624».graphTotalCorr`. -/
theorem measureReal_exists_ne_refl_fullDisagreements_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type*} [Fintype V] {p ρe : unitInterval} {G₁ G₂ : Ω → SimpleGraph V}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hV : 4 ≤ Fintype.card V)
    (hpair : IsCorrelatedBernoulliPair P (fun _ ↦ p) ρe G₁ G₂)
    (hρ : matchabilityUpperConst p * Real.sqrt (Real.log (Fintype.card V) / Fintype.card V) ≤
      graphTotalCorr (fun _ : Sym2 V ↦ p) ρe) :
    P.real {ω | ∃ φ : V ≃ V, φ ≠ Equiv.refl V ∧
      fullDisagreements (G₁ ω) (G₂ ω) φ ≤ fullDisagreements (G₁ ω) (G₂ ω) (Equiv.refl V)} ≤
      6 / (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨hG₁, hG₂, hmap⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp hpair
  rw [graphTotalCorr_const] at hρ
  let A : Set (SimpleGraph V × SimpleGraph V) := {x | ∃ φ : V ≃ V, φ ≠ Equiv.refl V ∧
    fullDisagreements x.1 x.2 φ ≤ fullDisagreements x.1 x.2 (Equiv.refl V)}
  change P.real ((fun ω ↦ (G₁ ω, G₂ ω)) ⁻¹' A) ≤ _
  rw [← map_measureReal_apply (hG₁.prodMk hG₂) (Set.toFinite A).measurableSet, hmap]
  exact correlatedBernoulliMeasure_real_exists_ne_refl_fullDisagreements_le hp0 hp1 hV hρ

/-- **Upper matchability threshold (unique optimal recovery)**: for a sequence of correlated
Erdős–Rényi random graphs on `n`-vertex sets `V n` with fixed edge probability $p \in (0, 1)$, if
$\varrho_T \ge c_1(p) \sqrt{\frac{\log n}{n}}$ for all sufficiently large $n$, then with
probability $1$, for all but finitely many $n$, every unseeded optimal match $\hat{\varphi} \in
\arg\min_{\varphi \in \Pi} \mathcal{D}'(\varphi)$ equals the ground-truth identity bijection
`Equiv.refl (V n)`. -/
theorem ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Type*} [∀ n, Fintype (V n)] {p : unitInterval} {ρe : ℕ → unitInterval}
    {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (hpair : ∀ n, 1 ≤ n → IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n))
    (hρ : ∀ᶠ (n : ℕ) in atTop,
      matchabilityUpperConst p * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
        graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ φHat : V n ≃ V n,
      IsOptimalSeededMatch (G₁ n ω) (G₂ n ω) ∅ (Equiv.refl (V n)) φHat →
        φHat = Equiv.refl (V n) := by
  let E : ℕ → Set Ω := fun n ↦ {ω | ∃ φ : V n ≃ V n, φ ≠ Equiv.refl (V n) ∧
    fullDisagreements (G₁ n ω) (G₂ n ω) φ ≤ fullDisagreements (G₁ n ω) (G₂ n ω) (Equiv.refl (V n))}
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hρ
  let N : ℕ := max 4 N₀
  let B : ℕ → ℝ≥0∞ := fun n ↦ if n < N then 1 else ENNReal.ofReal (6 / (n : ℝ) ^ 2)
  have hEB : ∀ n, P (E n) ≤ B n := fun n ↦ by
    dsimp only [B]; split_ifs with hlt
    · exact prob_le_one
    · have hn4 : 4 ≤ n := (le_max_left 4 N₀).trans (le_of_not_gt hlt)
      have hnN₀ : N₀ ≤ n := (le_max_right 4 N₀).trans (le_of_not_gt hlt)
      have hcard_n : Fintype.card (V n) = n := hcard n (by omega)
      have hb := measureReal_exists_ne_refl_fullDisagreements_le hp0 hp1
        (by omega : 4 ≤ Fintype.card (V n)) (hpair n (by omega))
        (by simpa [hcard_n] using hN₀ n hnN₀)
      rw [← ofReal_measureReal (μ := P) (s := E n)]
      exact ENNReal.ofReal_le_ofReal (by simpa [E, hcard_n] using hb)
  have hB_ne_top : (∑' n, B n) ≠ ∞ := by
    have hsum_real : Summable (fun n : ℕ ↦ 6 / (n : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (6 : ℝ)
    let B₁ : ℕ → ℝ≥0∞ := fun n ↦ if n < N then 1 else 0
    have hB_bound : B ≤ fun n ↦ B₁ n + ENNReal.ofReal (6 / (n : ℝ) ^ 2) := fun n ↦ by
      dsimp only [B, B₁]; split_ifs <;> simp
    have hB₁_lt : (∑' n, B₁ n) < ∞ := by
      rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        have hge : ¬ n < N := by simpa using hn
        simp [B₁, hge]]
      exact ENNReal.sum_lt_top.mpr fun n _ ↦ by dsimp [B₁]; split_ifs <;> simp
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hB_bound)
    rw [tsum_add]; exact (ENNReal.add_lt_top.mpr ⟨hB₁_lt, hsum_real.tsum_ofReal_ne_top.lt_top⟩).ne
  refine (ae_eventually_notMem (ne_top_of_le_ne_top hB_ne_top (tsum_le_tsum hEB))).mono
    fun ω hω ↦ hω.mono fun n hn ↦ ?_
  rw [forall_isOptimalSeededMatch_eq_iff]
  exact fun φ _ hne ↦ by_contra fun hnot_lt ↦ hn ⟨φ, hne, le_of_not_gt hnot_lt⟩

/-- **Upper matchability threshold (`optimalSeededMatch` selector form)**: under the hypotheses of
`ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold`, with probability $1$, for all but
finitely many $n$, the canonical optimal unseeded match recovers `Equiv.refl (V n)`. -/
theorem ae_eventually_optimalSeededMatch_eq_refl_of_ge_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Type*} [∀ n, Fintype (V n)] {p : unitInterval} {ρe : ℕ → unitInterval}
    {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (hpair : ∀ n, 1 ≤ n → IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n))
    (hρ : ∀ᶠ (n : ℕ) in atTop,
      matchabilityUpperConst p * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
        graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      optimalSeededMatch (G₁ n ω) (G₂ n ω) ∅ (Equiv.refl (V n)) = Equiv.refl (V n) :=
  (ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold hp0 hp1 hcard hpair hρ).mono
    fun _ hω ↦ hω.mono fun n hn ↦
      hn _ (isOptimalSeededMatch_optimalSeededMatch _ _ ∅ (Equiv.refl (V n)))

end UpperThreshold

/-! ### 4. Lower matchability threshold (Part 2) -/

section LowerThreshold

/-- Under `IsCorrelatedBernoulliPair P p ρe G₁ G₂` on a probability space, the count of bijections
strictly improving upon `Equiv.refl V` in `fullDisagreements` is Bochner integrable. -/
theorem integrable_ncard_lt_fullDisagreements
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type*} [Fintype V] {p : Sym2 V → unitInterval} {ρe : unitInterval}
    {G₁ G₂ : Ω → SimpleGraph V} (hpair : IsCorrelatedBernoulliPair P p ρe G₁ G₂) :
    Integrable (fun ω ↦ ({φ : V ≃ V | fullDisagreements (G₁ ω) (G₂ ω) φ <
      fullDisagreements (G₁ ω) (G₂ ω) (Equiv.refl V)}.ncard : ℝ)) P := by
  classical
  obtain ⟨hG₁, hG₂, _⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp hpair
  let f : SimpleGraph V × SimpleGraph V → ℝ := fun x ↦
    ({φ : V ≃ V | fullDisagreements x.1 x.2 φ < fullDisagreements x.1 x.2 (Equiv.refl V)}.ncard : ℝ)
  refine Integrable.of_bound ((measurable_of_finite f).comp (hG₁.prodMk hG₂)).aestronglyMeasurable
    ((Fintype.card (V ≃ V) : ℕ) : ℝ) (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

private def sym2ToSwap {V : Type*} [DecidableEq V] : Sym2 V → Equiv.Perm V :=
  Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩

private lemma movedVerts_swap {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (hu : u ≠ v) :
    movedVerts (Equiv.swap u v) = {u, v} := by
  ext w; simp only [mem_movedVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hwu : w = u
  · subst hwu; simp [hu.symm]
  · by_cases hwv : w = v
    · subst hwv; simp [hu]
    · simp [hwu, hwv, Equiv.swap_apply_of_ne_of_ne hwu hwv]

private lemma injOn_sym2ToSwap {V : Type*} [Fintype V] [DecidableEq V] :
    Set.InjOn (sym2ToSwap (V := V)) (nonDiagSym2Finset V : Set (Sym2 V)) := by
  intro e₁ he₁ e₂ he₂ hEq
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h1 : u₁ ≠ v₁ := by
    simpa [Sym2.mk_isDiag_iff] using mem_nonDiagSym2Finset_iff.mp (Finset.mem_coe.mp he₁)
  have h2 : u₂ ≠ v₂ := by
    simpa [Sym2.mk_isDiag_iff] using mem_nonDiagSym2Finset_iff.mp (Finset.mem_coe.mp he₂)
  have hmv : ({u₁, v₁} : Finset V) = {u₂, v₂} := by
    rw [← movedVerts_swap h1, ← movedVerts_swap h2]; exact congrArg movedVerts hEq
  have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := hmv ▸ Finset.mem_insert_self u₁ {v₁}
  have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
    hmv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
  rw [Sym2.eq_iff]
  rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
  · exact (h1 rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (h1 rfl).elim

private def swapPairVal (b₁ b₂ : Bool × Bool) : ℤ :=
  ((if b₁.1 then 1 else 0) - (if b₂.1 then 1 else 0)) *
    ((if b₁.2 then 1 else 0) - (if b₂.2 then 1 else 0))

private lemma fullDisagreements_swap_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (hu : u ≠ v) (x : SimpleGraph V × SimpleGraph V) :
    fullDisagreements x.1 x.2 (Equiv.swap u v) < fullDisagreements x.1 x.2 (Equiv.refl V) ↔
      ∑ w ∈ (Finset.univ.erase u).erase v,
        swapPairVal (edgeBoolPair s(u, w) x) (edgeBoolPair s(v, w) x) < 0 := by
  have hsub : (fullDisagreements x.1 x.2 (Equiv.swap u v) : ℤ) -
      (fullDisagreements x.1 x.2 (Equiv.refl V) : ℤ) =
      2 * ∑ w ∈ (Finset.univ.erase u).erase v,
        swapPairVal (edgeBoolPair s(u, w) x) (edgeBoolPair s(v, w) x) := by
    classical
    rw [cast_fullDisagreements_int_eq_sum, cast_fullDisagreements_int_eq_sum]
    simp_rw [cast_edgeDisagreement_int, sym2_map_refl]
    let a : Sym2 V → ℤ := fun e ↦ if e ∈ x.1.edgeSet then 1 else 0
    let b : Sym2 V → ℤ := fun e ↦ if e ∈ x.2.edgeSet then 1 else 0
    change (∑ e ∈ nonDiagSym2Finset V,
          (a e + b (Sym2.map (Equiv.swap u v) e) - 2 * a e * b (Sym2.map (Equiv.swap u v) e))) -
        (∑ e ∈ nonDiagSym2Finset V, (a e + b e - 2 * a e * b e)) = _
    rw [sum_nonDiagSym2Finset_disagreement_sub (Equiv.swap u v) a b, sum_movedPairs_swap_eq hu a b]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [a, b, swapPairVal, edgeBoolPair]
    by_cases h1 : s(u, w) ∈ x.1.edgeSet <;> by_cases h2 : s(u, w) ∈ x.2.edgeSet <;>
      by_cases h3 : s(v, w) ∈ x.1.edgeSet <;> by_cases h4 : s(v, w) ∈ x.2.edgeSet <;>
      simp [h1, h2, h3, h4]
  omega

private lemma measureReal_swapPairVal_one {V : Type*} [Fintype V] (p ρe : unitInterval)
    {e₁ e₂ : Sym2 V} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | swapPairVal (edgeBoolPair e₁ x) (edgeBoolPair e₂ x) = 1} =
      2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false := by
  rw [measureReal_two_edgeBoolPair_pred p ρe he₁ he₂ hne fun b₁ b₂ ↦ swapPairVal b₁ b₂ = 1]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, swapPairVal]; norm_num; ring

private lemma measureReal_swapPairVal_neg_one {V : Type*} [Fintype V] (p ρe : unitInterval)
    {e₁ e₂ : Sym2 V} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | swapPairVal (edgeBoolPair e₁ x) (edgeBoolPair e₂ x) = -1} =
      2 * (correlatedEdgeProb p ρe true false) ^ 2 := by
  rw [measureReal_two_edgeBoolPair_pred p ρe he₁ he₂ hne fun b₁ b₂ ↦ swapPairVal b₁ b₂ = -1]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, swapPairVal, correlatedEdgeProb_false_true]
  norm_num; ring

private lemma measureReal_swapPairVal_zero {V : Type*} [Fintype V] (p ρe : unitInterval)
    {e₁ e₂ : Sym2 V} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
      {x | swapPairVal (edgeBoolPair e₁ x) (edgeBoolPair e₂ x) = 0} =
      1 - (2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false +
        2 * (correlatedEdgeProb p ρe true false) ^ 2) := by
  rw [measureReal_two_edgeBoolPair_pred p ρe he₁ he₂ hne fun b₁ b₂ ↦ swapPairVal b₁ b₂ = 0]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, swapPairVal, correlatedEdgeProb_true_true,
    correlatedEdgeProb_true_false, correlatedEdgeProb_false_true, correlatedEdgeProb_false_false]
  norm_num; ring

private lemma card_erase_erase_eq {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (hu : u ≠ v) :
    #((Finset.univ : Finset V).erase u |>.erase v) = Fintype.card V - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega

private def swapCfgVal {V : Type*} [DecidableEq V] (S0 Sm : Finset V) (w : V) : ℤ :=
  if w ∈ S0 then 0 else if w ∈ Sm then -1 else 1

private def swapCfgEvent {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (S0 Sm : Finset V) : Set (SimpleGraph V × SimpleGraph V) :=
  {x | ∀ w : (Finset.univ.erase u).erase v,
    swapPairVal (edgeBoolPair s(u, w.1) x) (edgeBoolPair s(v, w.1) x) = swapCfgVal S0 Sm w.1}

private lemma measureReal_swapCfgEvent {V : Type*} [Fintype V] [DecidableEq V]
    (p ρe : unitInterval) {u v : V} (hu : u ≠ v) {t : ℕ} (ht : 2 ≤ t)
    (htm : t ≤ Fintype.card V - 2)
    {S0 : Finset V}
    (hS0 : S0 ∈ ((Finset.univ.erase u).erase v).powersetCard (Fintype.card V - 2 - t))
    {Sm : Finset V}
    (hSm : Sm ∈ (((Finset.univ.erase u).erase v) \ S0).powersetCard (t / 2 + 1)) :
    (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real (swapCfgEvent u v S0 Sm) =
      (1 - (2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false +
          2 * (correlatedEdgeProb p ρe true false) ^ 2)) ^ (Fintype.card V - 2 - t) *
        (2 * (correlatedEdgeProb p ρe true false) ^ 2) ^ (t / 2 + 1) *
        (2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false) ^
          (t - (t / 2 + 1)) := by
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe; set m := Fintype.card V - 2
  set U : Finset V := (Finset.univ.erase u).erase v
  have hU_card : #U = m := card_erase_erase_eq hu
  obtain ⟨hS0_sub, hS0_card⟩ := Finset.mem_powersetCard.mp hS0
  obtain ⟨hSm_sub, hSm_card⟩ := Finset.mem_powersetCard.mp hSm
  let W : U → SimpleGraph V × SimpleGraph V → ℤ :=
    fun w x ↦ swapPairVal (edgeBoolPair s(u, w.1) x) (edgeBoolPair s(v, w.1) x)
  have hW_indep : iIndepFun W μ :=
    iIndepFun_two_edgeBoolPair_comp p ρe U (fun w ↦ s(u, w)) (fun w ↦ s(v, w))
      (fun _ hw ↦ not_isDiag_left_of_mem_erase hw) (fun _ hw ↦ not_isDiag_right_of_mem_erase hw)
      (fun _ hw₁ _ _ hne ↦ disjoint_swap_pair_of_mem_erase hw₁ hne) (fun _ ↦ swapPairVal)
  have hm_prod := hW_indep.measure_inter_preimage_eq_mul Finset.univ
    fun w _ ↦ measurableSet_singleton (swapCfgVal S0 Sm w.1)
  have hreal_prod : μ.real (swapCfgEvent u v S0 Sm) =
      ∏ w : U, μ.real (W w ⁻¹' {swapCfgVal S0 Sm w.1}) := by
    change (μ (swapCfgEvent u v S0 Sm)).toReal = _
    rw [show swapCfgEvent u v S0 Sm = ⋂ w ∈ (Finset.univ : Finset U), W w ⁻¹' {swapCfgVal S0 Sm w.1}
      by ext x; simp [swapCfgEvent, W, U], hm_prod, ENNReal.toReal_prod]; rfl
  set qPlus : ℝ := 2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false
  set qMinus : ℝ := 2 * (correlatedEdgeProb p ρe true false) ^ 2
  have hfactor : ∀ w : U, μ.real (W w ⁻¹' {swapCfgVal S0 Sm w.1}) =
      if w.1 ∈ S0 then 1 - (qPlus + qMinus) else if w.1 ∈ Sm then qMinus else qPlus := fun w ↦ by
    have hw1 := not_isDiag_left_of_mem_erase w.2; have hw2 := not_isDiag_right_of_mem_erase w.2
    have hwne := sym2_mk_ne_of_ne hu w.1
    by_cases hw0 : w.1 ∈ S0
    · simp only [swapCfgVal, hw0, ↓reduceIte]; exact measureReal_swapPairVal_zero p ρe hw1 hw2 hwne
    · by_cases hwm : w.1 ∈ Sm <;> simp only [swapCfgVal, hw0, hwm, ↓reduceIte]
      · exact measureReal_swapPairVal_neg_one p ρe hw1 hw2 hwne
      · exact measureReal_swapPairVal_one p ρe hw1 hw2 hwne
  rw [hreal_prod]; simp_rw [hfactor]
  rw [Finset.univ_eq_attach, Finset.prod_attach U
    (fun w ↦ if w ∈ S0 then 1 - (qPlus + qMinus) else if w ∈ Sm then qMinus else qPlus)]
  conv_lhs => rw [(Finset.union_sdiff_of_subset hS0_sub).symm]
  rw [Finset.prod_union Finset.disjoint_sdiff,
    Finset.prod_congr rfl (s₁ := S0) (g := fun _ ↦ 1 - (qPlus + qMinus)) fun w hw ↦ by simp [hw],
    Finset.prod_const, hS0_card,
    Finset.prod_congr rfl (s₁ := U \ S0) (g := fun w ↦ if w ∈ Sm then qMinus else qPlus)
      fun w hw ↦ by simp [(Finset.mem_sdiff.mp hw).2]]
  conv_lhs => rhs; rw [(Finset.union_sdiff_of_subset hSm_sub).symm]
  rw [Finset.prod_union Finset.disjoint_sdiff,
    Finset.prod_congr rfl (s₁ := Sm) (g := fun _ ↦ qMinus) fun w hw ↦ by simp [hw],
    Finset.prod_congr rfl (s₁ := (U \ S0) \ Sm) (g := fun _ ↦ qPlus)
      fun w hw ↦ by simp [(Finset.mem_sdiff.mp hw).2],
    Finset.prod_const, Finset.prod_const, hSm_card, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hSm_sub, Finset.card_sdiff, Finset.inter_eq_left.mpr hS0_sub,
    hU_card, hS0_card, hSm_card, show m - (m - t) - (t / 2 + 1) = t - (t / 2 + 1) by omega,
    mul_assoc]

private lemma sum_binom_swap_le_measureReal_swap_lt {V : Type*} [Fintype V] [DecidableEq V]
    (p ρe : unitInterval) {u v : V} (hu : u ≠ v) :
    let m := Fintype.card V - 2
    let qPlus := 2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false
    let qMinus := 2 * (correlatedEdgeProb p ρe true false) ^ 2
    (∑ t ∈ Finset.Icc 2 m,
      (m.choose t : ℝ) * (1 - (qPlus + qMinus)) ^ (m - t) *
        ((t.choose (t / 2 + 1) : ℝ) * qMinus ^ (t / 2 + 1) * qPlus ^ (t - (t / 2 + 1)))) ≤
      (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
        {x | fullDisagreements x.1 x.2 (Equiv.swap u v) <
          fullDisagreements x.1 x.2 (Equiv.refl V)} := by
  intro m qPlus qMinus
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe
  set U : Finset V := (Finset.univ.erase u).erase v
  have hU_card : #U = m := card_erase_erase_eq hu
  let Idx : Finset (Σ _t : ℕ, Finset V × Finset V) :=
    (Finset.Icc 2 m).sigma fun t ↦ (U.powersetCard (m - t)).biUnion fun S0 ↦
      ((U \ S0).powersetCard (t / 2 + 1)).image fun Sm ↦ (S0, Sm)
  have hS0_char : ∀ {x} {S0 Sm : Finset V}, S0 ⊆ U → x ∈ swapCfgEvent u v S0 Sm →
      S0 = U.filter fun w ↦ swapPairVal (edgeBoolPair s(u, w) x) (edgeBoolPair s(v, w) x) = 0 := by
    intro x S0 Sm hsub hx; ext w; simp only [Finset.mem_filter]
    refine ⟨fun hw ↦ ⟨hsub hw, by simpa [swapCfgVal, hw] using hx ⟨w, hsub hw⟩⟩, fun ⟨hwU, h0⟩ ↦ ?_⟩
    have hv := (hx ⟨w, hwU⟩).symm.trans h0
    by_contra hnot; by_cases hm : w ∈ Sm <;> simp [swapCfgVal, hnot, hm] at hv
  have hSm_char : ∀ {x} {S0 Sm : Finset V}, Sm ⊆ U \ S0 → x ∈ swapCfgEvent u v S0 Sm →
      Sm = (U \ S0).filter fun w ↦
        swapPairVal (edgeBoolPair s(u, w) x) (edgeBoolPair s(v, w) x) = -1 := by
    intro x S0 Sm hsub hx; ext w; simp only [Finset.mem_filter]
    refine ⟨fun hw ↦ ⟨hsub hw, by
        obtain ⟨hwU, hw0⟩ := Finset.mem_sdiff.mp (hsub hw)
        simpa [swapCfgVal, hw0, hw] using hx ⟨w, hwU⟩⟩, fun ⟨hwU0, hm1⟩ ↦ ?_⟩
    obtain ⟨hwU, hw0⟩ := Finset.mem_sdiff.mp hwU0
    have hv := (hx ⟨w, hwU⟩).symm.trans hm1
    by_contra hnot; simp [swapCfgVal, hw0, hnot] at hv
  have hIdx_disj : (Idx : Set (Σ _t : ℕ, Finset V × Finset V)).PairwiseDisjoint
      fun idx ↦ swapCfgEvent u v idx.2.1 idx.2.2 := by
    rintro ⟨t₁, S0₁, Sm₁⟩ h₁ ⟨t₂, S0₂, Sm₂⟩ h₂ hne
    simp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne
    simp only [Finset.mem_coe, Idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨_, ht₁m⟩, S0₁', ⟨hS0₁_sub, hS0₁_card⟩, Sm₁', ⟨hSm₁_sub, _⟩, rfl, rfl⟩
    rcases h₂ with ⟨⟨_, ht₂m⟩, S0₂', ⟨hS0₂_sub, hS0₂_card⟩, Sm₂', ⟨hSm₂_sub, _⟩, rfl, rfl⟩
    have hS0_eq : S0₁' = S0₂' := (hS0_char hS0₁_sub hx₁).trans (hS0_char hS0₂_sub hx₂).symm
    subst hS0_eq; have ht_eq : t₁ = t₂ := by omega
    subst ht_eq
    have hSm_eq : Sm₁' = Sm₂' := (hSm_char hSm₁_sub hx₁).trans (hSm_char hSm₂_sub hx₂).symm
    subst hSm_eq; rfl
  have hIdx_sub : (⋃ idx ∈ Idx, swapCfgEvent u v idx.2.1 idx.2.2) ⊆
      {x | fullDisagreements x.1 x.2 (Equiv.swap u v) <
        fullDisagreements x.1 x.2 (Equiv.refl V)} := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨⟨t, S0, Sm⟩, hmem, hxEv⟩
    simp only [Idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨_, htm⟩, S0', ⟨hS0_sub, hS0_card⟩, Sm', ⟨hSm_sub, hSm_card⟩, rfl, rfl⟩
    rw [Set.mem_ofPred_eq, fullDisagreements_swap_lt_iff hu x, ← Finset.sum_attach U,
      Finset.sum_congr rfl fun w _ ↦ hxEv w, Finset.sum_attach U (swapCfgVal S0' Sm')]
    conv_lhs => rw [(Finset.union_sdiff_of_subset hS0_sub).symm]
    rw [Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_eq_zero (s := S0') fun w hw ↦ by simp [swapCfgVal, hw], zero_add,
      Finset.sum_congr rfl (s₁ := U \ S0') (g := fun w ↦ if w ∈ Sm' then (-1 : ℤ) else 1)
        fun w hw ↦ by simp [swapCfgVal, (Finset.mem_sdiff.mp hw).2]]
    conv_lhs => rw [(Finset.union_sdiff_of_subset hSm_sub).symm]
    rw [Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_congr rfl (s₁ := Sm') (g := fun _ ↦ (-1 : ℤ)) fun w hw ↦ by simp [hw],
      Finset.sum_congr rfl (s₁ := (U \ S0') \ Sm') (g := fun _ ↦ (1 : ℤ))
        fun w hw ↦ by simp [(Finset.mem_sdiff.mp hw).2],
      Finset.sum_const, Finset.sum_const, hSm_card, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hSm_sub, Finset.card_sdiff, Finset.inter_eq_left.mpr hS0_sub,
      hU_card, hS0_card, hSm_card, nsmul_eq_mul, nsmul_eq_mul]; omega
  refine (le_of_eq ?_).trans
    ((measureReal_biUnion_finset (μ := μ) hIdx_disj fun _ _ ↦ (Set.toFinite _).measurableSet) ▸
      measureReal_mono hIdx_sub (measure_ne_top μ _))
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht2, htm⟩ := Finset.mem_Icc.mp ht
  have hdisj_bi : ((U.powersetCard (m - t) : Set (Finset V)).PairwiseDisjoint
      fun S0 ↦ ((U \ S0).powersetCard (t / 2 + 1)).image fun Sm ↦ (S0, Sm)) := by
    intro S0₁ _ S0₂ _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  rw [Finset.sum_biUnion hdisj_bi]
  have hinner : ∀ S0 ∈ U.powersetCard (m - t),
      (∑ pair ∈ ((U \ S0).powersetCard (t / 2 + 1)).image (fun Sm ↦ (S0, Sm)),
        μ.real (swapCfgEvent u v pair.1 pair.2)) =
      (t.choose (t / 2 + 1) : ℝ) *
        ((1 - (qPlus + qMinus)) ^ (m - t) * qMinus ^ (t / 2 + 1) * qPlus ^ (t - (t / 2 + 1))) := by
    intro S0 hS0; obtain ⟨hS0_sub, hS0_card⟩ := Finset.mem_powersetCard.mp hS0
    rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2,
      Finset.sum_congr rfl fun Sm hSm ↦ measureReal_swapCfgEvent p ρe hu ht2 htm hS0 hSm,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hS0_sub, hU_card, hS0_card, show m - (m - t) = t by omega,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hU_card,
    Nat.choose_symm htm, nsmul_eq_mul]; ring

private lemma binomial_tail_from_two_ge_half {m : ℕ} {q : ℝ} (hm : 2 ≤ m)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hy : 32 ≤ ((m - 1 : ℕ) : ℝ) * q) :
    1 / 2 ≤ ∑ t ∈ Finset.Icc 2 m, (m.choose t : ℝ) * q ^ t * (1 - q) ^ (m - t) := by
  set y : ℝ := ((m - 1 : ℕ) : ℝ) * q
  have hy_pos : 0 < y := by linarith
  have h1mq : 0 ≤ 1 - q := by linarith
  have hexp_pow : (1 - q) ^ (m - 1) ≤ Real.exp (-y) := by
    calc (1 - q) ^ (m - 1)
        ≤ (Real.exp (-q)) ^ (m - 1) :=
          pow_le_pow_left₀ h1mq (by linarith [Real.add_one_le_exp (-q)]) (m - 1)
      _ = Real.exp (-y) := by rw [← Real.exp_nat_mul]; dsimp [y]; ring_nf
  have hexp_y_ge : y ^ 2 / 4 ≤ Real.exp y := by
    have hsq := mul_self_le_mul_self (by positivity) (Real.add_one_le_exp (y / 2))
    rw [← Real.exp_add, add_halves] at hsq; nlinarith
  have hpow_m1 : (1 - q) ^ (m - 1) ≤ 4 / y ^ 2 := hexp_pow.trans <| by
    rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hy_pos), inv_mul_le_iff₀ (Real.exp_pos y)]
    linarith
  have hterm0 : (1 - q) ^ m ≤ 1 / 4 := by
    have hle_m1 : (1 - q) ^ m ≤ (1 - q) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg h1mq _) (by linarith)
    exact hle_m1.trans (hpow_m1.trans
      ((div_le_div_iff₀ (sq_pos_of_pos hy_pos) (by norm_num)).mpr (by nlinarith)))
  have hterm1 : (m : ℝ) * q * (1 - q) ^ (m - 1) ≤ 1 / 4 := by
    have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - 1))
    calc (m : ℝ) * q * (1 - q) ^ (m - 1)
        ≤ (2 * y) * (4 / y ^ 2) :=
          mul_le_mul (by dsimp [y]; nlinarith) hpow_m1 (pow_nonneg h1mq _) (by positivity)
      _ = 8 / y := by field_simp [hy_pos.ne']; ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hy_pos (by norm_num)]; linarith
  have hbinom : ∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ) * q ^ t * (1 - q) ^ (m - t) = 1 := by
    have h := add_pow q (1 - q) m; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun t _ ↦ by ring).trans h.symm
  have hsplit : Finset.range (m + 1) = {0, 1} ∪ Finset.Icc 2 m := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]; omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 m) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hbinom
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_one_right, pow_one] at hbinom
  linarith

private lemma exp_neg_half_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-(Real.log x / 2)) = (Real.sqrt x)⁻¹ := by
  rw [Real.exp_neg]; congr 1
  exact (sq_eq_sq₀ (Real.exp_nonneg _) (Real.sqrt_nonneg x)).mp
    (by rw [sq, ← Real.exp_add, add_halves, Real.exp_log hx, sq, Real.mul_self_sqrt hx.le])

private lemma tilted_binom_term_ge {n t : ℕ} {q qPlus qMinus θ : ℝ}
    (hn : 4 ≤ n) (ht2 : 2 ≤ t) (htm : t ≤ n - 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ)
    (h4θ2 : 4 * θ ^ 2 ≤ (1 / 16) * (Real.log (n : ℝ) / (n : ℝ)))
    (hqMinus : qMinus = q * ((1 - 2 * θ) / 2)) (hqPlus : qPlus = q * (1 - (1 - 2 * θ) / 2)) :
    (((n - 2).choose t : ℝ) * q ^ t * (1 - q) ^ (n - 2 - t)) *
        (1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ))) ≤
      ((n - 2).choose t : ℝ) * (1 - q) ^ (n - 2 - t) *
        ((t.choose (t / 2 + 1) : ℝ) * qMinus ^ (t / 2 + 1) * qPlus ^ (t - (t / 2 + 1))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_div1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hn_pos])
  have hpow_split : qMinus ^ (t / 2 + 1) * qPlus ^ (t - (t / 2 + 1)) =
      q ^ t * (((1 - 2 * θ) / 2) ^ (t / 2 + 1) * (1 - (1 - 2 * θ) / 2) ^ (t - (t / 2 + 1))) := by
    rw [hqMinus, hqPlus, mul_pow, mul_pow]
    calc q ^ (t / 2 + 1) * ((1 - 2 * θ) / 2) ^ (t / 2 + 1) *
          (q ^ (t - (t / 2 + 1)) * (1 - (1 - 2 * θ) / 2) ^ (t - (t / 2 + 1)))
        = (q ^ (t / 2 + 1) * q ^ (t - (t / 2 + 1))) *
            (((1 - 2 * θ) / 2) ^ (t / 2 + 1) * (1 - (1 - 2 * θ) / 2) ^ (t - (t / 2 + 1))) := by ring
      _ = _ := by rw [← pow_add, show (t / 2 + 1) + (t - (t / 2 + 1)) = t by omega]
  have hrate_ub : 2 * ((t - (t / 2 + 1) : ℕ) : ℝ) * (4 * θ ^ 2) ≤ Real.log (n : ℝ) / 2 := by
    have hk_le : ((t - (t / 2 + 1) : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      linarith [show (2 : ℝ) * ((t - (t / 2 + 1) : ℕ) : ℝ) ≤ (n : ℝ) by
        exact_mod_cast (by omega : 2 * (t - (t / 2 + 1)) ≤ n)]
    calc 2 * ((t - (t / 2 + 1) : ℕ) : ℝ) * (4 * θ ^ 2)
        ≤ 2 * ((n : ℝ) / 2) * ((1 / 16) * (Real.log (n : ℝ) / (n : ℝ))) := by gcongr
      _ = Real.log (n : ℝ) / 16 := by field_simp [hn_pos.ne']
      _ ≤ Real.log (n : ℝ) / 2 := by linarith
  have hexp_sqrt : (Real.sqrt (n : ℝ))⁻¹ ≤ (1 - 4 * θ ^ 2) ^ (t - (t / 2 + 1)) := by
    rw [← exp_neg_half_log hn_pos]
    exact (Real.exp_le_exp.mpr (neg_le_neg hrate_ub)).trans
      (exp_neg_two_mul_le_one_sub_pow (by positivity) (by linarith) (t - (t / 2 + 1)))
  have h18 : 1 / (8 * (n : ℝ)) ≤ 1 / (8 * (t + 1 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (by linarith [show (t + 1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : t + 1 ≤ n)])
  have hinner_ge : 1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
      (t.choose (t / 2 + 1) : ℝ) * ((1 - 2 * θ) / 2) ^ (t / 2 + 1) *
        (1 - (1 - 2 * θ) / 2) ^ (t - (t / 2 + 1)) :=
    calc 1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ))
        = (1 / (8 * (n : ℝ))) * (Real.sqrt (n : ℝ))⁻¹ := by rw [one_div, one_div, mul_inv]
      _ ≤ (1 / (8 * (t + 1 : ℝ))) * (1 - 4 * θ ^ 2) ^ (t - (t / 2 + 1)) := by gcongr
      _ ≤ _ := central_binomial_tilted_ge ht2 hθ0 (by nlinarith)
  calc (((n - 2).choose t : ℝ) * q ^ t * (1 - q) ^ (n - 2 - t)) *
        (1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ)))
      ≤ (((n - 2).choose t : ℝ) * q ^ t * (1 - q) ^ (n - 2 - t)) *
          ((t.choose (t / 2 + 1) : ℝ) * ((1 - 2 * θ) / 2) ^ (t / 2 + 1) *
            (1 - (1 - 2 * θ) / 2) ^ (t - (t / 2 + 1))) :=
        mul_le_mul_of_nonneg_left hinner_ge
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
            (pow_nonneg (by linarith) _))
    _ = ((n - 2).choose t : ℝ) * (1 - q) ^ (n - 2 - t) *
          ((t.choose (t / 2 + 1) : ℝ) * qMinus ^ (t / 2 + 1) * qPlus ^ (t - (t / 2 + 1))) := by
        conv_rhs => rw [mul_assoc (t.choose (t / 2 + 1) : ℝ), hpow_split]
        ring

/-- **Finite-`n` single-transposition disagreement improvement lower bound**: for distinct vertices
`u ≠ v`, `8 / (p(1 - p))^2 + 3 ≤ |V|`, and `(ρe : ℝ) ≤ matchabilityLowerConst p * √(log |V| / |V|)`,
the transposition `Equiv.swap u v` achieves strictly fewer full disagreements than `Equiv.refl V`
with probability at least `1 / (16 * |V| * √|V|)`. -/
theorem correlatedBernoulliMeasure_real_fullDisagreements_swap_lt_ge
    {V : Type*} [Fintype V] [DecidableEq V] {p ρe : unitInterval} {u v : V}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hV : 8 / ((p : ℝ) * (1 - (p : ℝ))) ^ 2 + 3 ≤ (Fintype.card V : ℝ))
    (hρ : (ρe : ℝ) ≤
      matchabilityLowerConst p * Real.sqrt (Real.log (Fintype.card V) / Fintype.card V))
    (hu : u ≠ v) :
    1 / (16 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) ≤
      (correlatedBernoulliMeasure V (fun _ ↦ p) ρe).real
        {x | fullDisagreements x.1 x.2 (Equiv.swap u v) <
          fullDisagreements x.1 x.2 (Equiv.refl V)} := by
  set n := Fintype.card V; set s : ℝ := (p : ℝ) * (1 - (p : ℝ))
  have hs_pos : 0 < s := mul_pos hp0 (sub_pos.mpr hp1)
  have hs_le : s ≤ 1 / 4 := mul_one_sub_le_quarter p
  have hn_ge_4 : 4 ≤ n := by
    have h8 : (128 : ℝ) ≤ 8 / s ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith
    exact_mod_cast (by linarith : (4 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set m := n - 2
  set qPlus : ℝ := 2 * correlatedEdgeProb p ρe true true * correlatedEdgeProb p ρe false false
  set qMinus : ℝ := 2 * (correlatedEdgeProb p ρe true false) ^ 2
  set q : ℝ := qPlus + qMinus
  have hsum_q : qPlus + qMinus = q := rfl
  have hq_diff : qPlus - qMinus = 2 * (ρe : ℝ) * s := by
    dsimp only [qPlus, qMinus, s]
    simp only [correlatedEdgeProb_true_true, correlatedEdgeProb_false_false,
      correlatedEdgeProb_true_false]; ring
  have hρ0 : 0 ≤ (ρe : ℝ) := ρe.2.1
  have hq_ge : 4 * s ^ 2 ≤ q := by
    have hq_id : q = 4 * s ^ 2 + 2 * (ρe : ℝ) * s * (1 - 2 * (p : ℝ)) ^ 2 +
        4 * (ρe : ℝ) ^ 2 * s ^ 2 := by
      dsimp only [q, qPlus, qMinus, s]
      simp only [correlatedEdgeProb_true_true, correlatedEdgeProb_false_false,
        correlatedEdgeProb_true_false]; ring
    have hrem : 0 ≤ 2 * (ρe : ℝ) * s * (1 - 2 * (p : ℝ)) ^ 2 + 4 * (ρe : ℝ) ^ 2 * s ^ 2 := by
      positivity
    linarith [hq_id]
  have hq_pos : 0 < q := (show 0 < 4 * s ^ 2 by positivity).trans_le hq_ge
  have hq_le_one : q ≤ 1 := by
    have hsum1 : correlatedEdgeProb p ρe true true + 2 * correlatedEdgeProb p ρe true false +
        correlatedEdgeProb p ρe false false = 1 := by
      simp only [correlatedEdgeProb_true_true, correlatedEdgeProb_true_false,
        correlatedEdgeProb_false_false]; ring
    have htt := correlatedEdgeProb_nonneg p ρe true true
    have htf := correlatedEdgeProb_nonneg p ρe true false
    have hff := correlatedEdgeProb_nonneg p ρe false false
    dsimp only [q, qPlus, qMinus]
    nlinarith [sq_nonneg (correlatedEdgeProb p ρe true true - correlatedEdgeProb p ρe false false)]
  set θ : ℝ := (ρe : ℝ) * s / q
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hlog_div_nonneg : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hn_pos.le
  have hθ_bound : θ ≤ (1 / 8) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [matchabilityLowerConst_def] at hρ
    calc θ ≤ (ρe : ℝ) * s / (4 * s ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hρ0 hs_pos.le) (by positivity) hq_ge
      _ = (ρe : ℝ) / (4 * s) := by field_simp [hs_pos.ne']
      _ ≤ ((s / 2) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) / (4 * s) :=
          div_le_div_of_nonneg_right (by simpa [s] using hρ) (by positivity)
      _ = (1 / 8) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by field_simp [hs_pos.ne']; ring
  have h4θ2_le : 4 * θ ^ 2 ≤ (1 / 16) * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hsq := mul_self_le_mul_self hθ0 hθ_bound
    rw [← Real.sq_sqrt hlog_div_nonneg]; nlinarith
  have hqMinus_eq : qMinus = q * ((1 - 2 * θ) / 2) := by
    dsimp only [θ]; field_simp [hq_pos.ne']; linarith [hq_diff, hsum_q]
  have hqPlus_eq : qPlus = q * (1 - (1 - 2 * θ) / 2) := by
    dsimp only [θ]; field_simp [hq_pos.ne']; linarith [hq_diff, hsum_q]
  have hy32 : 32 ≤ ((m - 1 : ℕ) : ℝ) * q := by
    have hm1_ge : 8 / s ^ 2 ≤ ((m - 1 : ℕ) : ℝ) := by
      linarith [show 8 / s ^ 2 + 3 ≤ (n : ℝ) from hV,
        show ((m - 1 : ℕ) : ℝ) + 3 = (n : ℝ) by exact_mod_cast (by omega : (m - 1) + 3 = n)]
    calc (32 : ℝ) = (8 / s ^ 2) * (4 * s ^ 2) := by field_simp [hs_pos.ne']; ring
      _ ≤ ((m - 1 : ℕ) : ℝ) * q := mul_le_mul hm1_ge hq_ge (by positivity) (by positivity)
  calc 1 / (16 * (n : ℝ) * Real.sqrt (n : ℝ))
      = (1 / 2) * (1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
    _ ≤ (∑ t ∈ Finset.Icc 2 m, (m.choose t : ℝ) * q ^ t * (1 - q) ^ (m - t)) *
          (1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (binomial_tail_from_two_ge_half (by omega) hq_pos.le hq_le_one hy32) (by positivity)
    _ = ∑ t ∈ Finset.Icc 2 m, ((m.choose t : ℝ) * q ^ t * (1 - q) ^ (m - t)) *
          (1 / (8 * (n : ℝ) * Real.sqrt (n : ℝ))) := Finset.sum_mul _ _ _
    _ ≤ ∑ t ∈ Finset.Icc 2 m, (m.choose t : ℝ) * (1 - q) ^ (m - t) *
          ((t.choose (t / 2 + 1) : ℝ) * qMinus ^ (t / 2 + 1) * qPlus ^ (t - (t / 2 + 1))) :=
        Finset.sum_le_sum fun t ht ↦ tilted_binom_term_ge hn_ge_4 (Finset.mem_Icc.mp ht).1
          (Finset.mem_Icc.mp ht).2 hq_pos.le hq_le_one hθ0 h4θ2_le hqMinus_eq hqPlus_eq
    _ ≤ _ := sum_binom_swap_le_measureReal_swap_lt p ρe hu

/-- **Finite-`n` expected strictly-better bijection count lower bound** on
`correlatedBernoulliMeasure`: for `0 < p < 1`, `8 / (p(1 - p))^2 + 3 ≤ |V|`, and
`(ρe : ℝ) ≤ matchabilityLowerConst p * √(log |V| / |V|)`, the expected number of bijections strictly
improving upon `Equiv.refl V` in `fullDisagreements` is at least `√|V| / 64`. -/
theorem integral_ncard_lt_fullDisagreements_correlatedBernoulliMeasure_ge
    {V : Type*} [Fintype V] {p ρe : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hV : 8 / ((p : ℝ) * (1 - (p : ℝ))) ^ 2 + 3 ≤ (Fintype.card V : ℝ))
    (hρ : (ρe : ℝ) ≤
      matchabilityLowerConst p * Real.sqrt (Real.log (Fintype.card V) / Fintype.card V)) :
    Real.sqrt (Fintype.card V) / 64 ≤
      ∫ x, ({φ : V ≃ V |
        fullDisagreements x.1 x.2 φ < fullDisagreements x.1 x.2 (Equiv.refl V)}.ncard : ℝ)
        ∂(correlatedBernoulliMeasure V (fun _ ↦ p) ρe) := by
  classical
  set μ := correlatedBernoulliMeasure V (fun _ ↦ p) ρe; set n := Fintype.card V
  have hs_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hs_le : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := mul_one_sub_le_quarter p
  have hn_ge_4 : 4 ≤ n := by
    have h8 : (128 : ℝ) ≤ 8 / ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith
    exact_mod_cast (by linarith : (4 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpt : ∀ x : SimpleGraph V × SimpleGraph V,
      ∑ e ∈ nonDiagSym2Finset V,
        (if fullDisagreements x.1 x.2 (sym2ToSwap e) < fullDisagreements x.1 x.2 (Equiv.refl V)
          then (1 : ℝ) else 0) ≤
      ({φ : V ≃ V |
        fullDisagreements x.1 x.2 φ < fullDisagreements x.1 x.2 (Equiv.refl V)}.ncard : ℝ) := by
    intro x
    let B : Finset (V ≃ V) := Finset.univ.filter fun φ ↦
      fullDisagreements x.1 x.2 φ < fullDisagreements x.1 x.2 (Equiv.refl V)
    let E : Finset (Sym2 V) := (nonDiagSym2Finset V).filter fun e ↦
      fullDisagreements x.1 x.2 (sym2ToSwap e) < fullDisagreements x.1 x.2 (Equiv.refl V)
    have hncard : ({φ : V ≃ V | fullDisagreements x.1 x.2 φ <
        fullDisagreements x.1 x.2 (Equiv.refl V)}.ncard : ℝ) = (#B : ℝ) := by
      rw [show {φ : V ≃ V | fullDisagreements x.1 x.2 φ <
        fullDisagreements x.1 x.2 (Equiv.refl V)} = (B : Set (V ≃ V)) by ext φ; simp [B],
        Set.ncard_coe_finset]
    have hsum_E : (∑ e ∈ nonDiagSym2Finset V, if fullDisagreements x.1 x.2 (sym2ToSwap e) <
        fullDisagreements x.1 x.2 (Equiv.refl V) then (1 : ℝ) else 0) = (#E : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    have hinj : Set.InjOn (fun e : Sym2 V ↦ (sym2ToSwap e : V ≃ V)) (E : Set (Sym2 V)) :=
      injOn_sym2ToSwap.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hcard_le : #E ≤ #B := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card fun φ hφ ↦ by
        rcases Finset.mem_image.mp hφ with ⟨e, he, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    rw [hncard, hsum_E]; exact_mod_cast hcard_le
  have hint_le : (∑ e ∈ nonDiagSym2Finset V, μ.real {x | fullDisagreements x.1 x.2 (sym2ToSwap e) <
      fullDisagreements x.1 x.2 (Equiv.refl V)}) ≤ ∫ x, ({φ : V ≃ V |
        fullDisagreements x.1 x.2 φ < fullDisagreements x.1 x.2 (Equiv.refl V)}.ncard : ℝ) ∂μ := by
    have hlhs : (∑ e ∈ nonDiagSym2Finset V, μ.real {x | fullDisagreements x.1 x.2 (sym2ToSwap e) <
        fullDisagreements x.1 x.2 (Equiv.refl V)}) = ∫ x, (∑ e ∈ nonDiagSym2Finset V,
          if fullDisagreements x.1 x.2 (sym2ToSwap e) < fullDisagreements x.1 x.2 (Equiv.refl V)
            then (1 : ℝ) else 0) ∂μ := by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← integral_indicator_one (Set.toFinite _).measurableSet]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : fullDisagreements x.1 x.2 (sym2ToSwap e) <
          fullDisagreements x.1 x.2 (Equiv.refl V) <;> simp [hx])
    rw [hlhs]; exact integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hterm : ∀ e ∈ nonDiagSym2Finset V, 1 / (16 * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
      μ.real {x | fullDisagreements x.1 x.2 (sym2ToSwap e) <
        fullDisagreements x.1 x.2 (Equiv.refl V)} := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    exact correlatedBernoulliMeasure_real_fullDisagreements_swap_lt_ge hp0 hp1 hV hρ
      (by simpa [Sym2.mk_isDiag_iff] using mem_nonDiagSym2Finset_iff.mp he)
  have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    have hc2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hnat : n * n ≤ 4 * n.choose 2 := by
      rw [show 4 * n.choose 2 = 2 * (n * (n - 1)) by omega]
      calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n (by omega)
        _ = 2 * (n * (n - 1)) := by ring
    linarith [show (n : ℝ) * (n : ℝ) ≤ 4 * (n.choose 2 : ℝ) by exact_mod_cast hnat]
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  calc Real.sqrt (n : ℝ) / 64
      = ((n : ℝ) ^ 2 / 4) * (1 / (16 * (n : ℝ) * Real.sqrt (n : ℝ))) := by
          field_simp [hn_pos.ne', hsqrt_ne]; rw [Real.sq_sqrt hn_pos.le]; ring
    _ ≤ (n.choose 2 : ℝ) * (1 / (16 * (n : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hchoose_ge (by positivity)
    _ = ∑ _e ∈ nonDiagSym2Finset V, 1 / (16 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum hterm).trans hint_le

/-- **Lower matchability threshold**: for a sequence of correlated Erdős–Rényi random graphs on
`n`-vertex sets `V n` with fixed edge probability $p \in (0, 1)$, if
$\varrho_T \le c_2(p) \sqrt{\frac{\log n}{n}}$ for all sufficiently large $n$, then
$\lim_{n \to \infty}
\mathbb{E}|\{\varphi \in \Pi : \mathcal{D}'(\varphi) < \mathcal{D}'(\varphi^*)\}| = \infty$. -/
theorem tendsto_integral_ncard_lt_fullDisagreements_atTop_of_le_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Type*} [∀ n, Fintype (V n)] {p : unitInterval} {ρe : ℕ → unitInterval}
    {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (hpair : ∀ n, 1 ≤ n → IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n))
    (hρ : ∀ᶠ (n : ℕ) in atTop,
      graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n) ≤
        matchabilityLowerConst p * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    Tendsto (fun n ↦ ∫ ω, ({φ : V n ≃ V n | fullDisagreements (G₁ n ω) (G₂ n ω) φ <
      fullDisagreements (G₁ n ω) (G₂ n ω) (Equiv.refl (V n))}.ncard : ℝ) ∂P) atTop atTop := by
  have htend_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 64) atTop atTop := by
    rw [tendsto_atTop]; intro B
    refine eventually_atTop.mpr ⟨Nat.ceil ((max 0 (64 * B)) ^ 2), fun n hn ↦ ?_⟩
    have hceil : (max 0 (64 * B)) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hsqrt : max 0 (64 * B) ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (le_max_left 0 _)).symm.trans_le (Real.sqrt_le_sqrt hceil)
    linarith [le_max_right 0 (64 * B)]
  refine tendsto_atTop_mono' atTop ?_ htend_sqrt
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hρ
  let N₁ : ℕ := Nat.ceil (8 / ((p : ℝ) * (1 - (p : ℝ))) ^ 2 + 3)
  refine eventually_atTop.mpr ⟨max 1 (max N₀ N₁), fun n hn ↦ ?_⟩
  dsimp only
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnN₀ : N₀ ≤ n := ((le_max_left N₀ N₁).trans (le_max_right 1 _)).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_right N₀ N₁).trans (le_max_right 1 _)).trans hn
  have hcard_n : Fintype.card (V n) = n := hcard n hn1
  have hV_ge : 8 / ((p : ℝ) * (1 - (p : ℝ))) ^ 2 + 3 ≤ (Fintype.card (V n) : ℝ) := by
    rw [hcard_n]; exact (Nat.le_ceil _).trans (by exact_mod_cast hnN₁)
  have hρ_n : (ρe n : ℝ) ≤ matchabilityLowerConst p *
      Real.sqrt (Real.log (Fintype.card (V n)) / Fintype.card (V n)) := by
    have h := hN₀ n hnN₀; rw [graphTotalCorr_const] at h; rwa [hcard_n]
  obtain ⟨hG₁, hG₂, hmap⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp (hpair n hn1)
  let f : SimpleGraph (V n) × SimpleGraph (V n) → ℝ := fun x ↦ ({φ : V n ≃ V n |
    fullDisagreements x.1 x.2 φ < fullDisagreements x.1 x.2 (Equiv.refl (V n))}.ncard : ℝ)
  have hint_eq : ∫ ω, f (G₁ n ω, G₂ n ω) ∂P =
      ∫ x, f x ∂(correlatedBernoulliMeasure (V n) (fun _ ↦ p) (ρe n)) := by
    rw [← hmap, integral_map (hG₁.prodMk hG₂).aemeasurable
      (Integrable.of_finite (μ := P.map (fun ω ↦ (G₁ n ω, G₂ n ω))) (f := f)).aestronglyMeasurable]
  have hge := integral_ncard_lt_fullDisagreements_correlatedBernoulliMeasure_ge hp0 hp1 hV_ge hρ_n
  rw [hcard_n] at hge; exact hge.trans_eq hint_eq.symm

end LowerThreshold

/-! ### 5. Combined threshold theorem and `Measure.infinitePi` existence witnesses -/

section CombinedAndWitnesses

universe u v

/-- **Correlated Erdős–Rényi theoretical matchability threshold theorem** (Lyzinski, Fishkind, and
Priebe 2014; Section 5.3 of `arXiv:2103.00624v2`): for any fixed edge probability $p \in (0, 1)$,
there exist positive real constants $c_1, c_2 > 0$ such that on any probability space carrying a
sequence of $n$-vertex correlated Erdős–Rényi random graphs ($s = 0$ seeds, ground truth
`Equiv.refl (V n)`):
1. If $\varrho_T \ge c_1 \sqrt{\frac{\log n}{n}}$ for all sufficiently large $n$, then almost
   always $\hat{\varphi} = \varphi^*$ (both for every optimal matching `IsOptimalSeededMatch` and
   for `optimalSeededMatch`).
2. If $\varrho_T \le c_2 \sqrt{\frac{\log n}{n}}$ for all sufficiently large $n$, then
   $\lim_{n \to \infty}
   \mathbb{E}|\{\varphi \in \Pi : \mathcal{D}'(\varphi) < \mathcal{D}'(\varphi^*)\}| = \infty$. -/
theorem exists_matchability_threshold_consts {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {V : ℕ → Type v} [∀ n, Fintype (V n)] {ρe : ℕ → unitInterval}
        {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)},
        (∀ n, 1 ≤ n → Fintype.card (V n) = n) →
        (∀ n, 1 ≤ n →
          IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n)) →
        (∀ᶠ (n : ℕ) in atTop, c₁ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
          graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n)) →
        (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ φHat : V n ≃ V n,
          IsOptimalSeededMatch (G₁ n ω) (G₂ n ω) ∅ (Equiv.refl (V n)) φHat →
            φHat = Equiv.refl (V n)) ∧
          (∀ᵐ ω ∂P, ∀ᶠ n in atTop,
            optimalSeededMatch (G₁ n ω) (G₂ n ω) ∅ (Equiv.refl (V n)) = Equiv.refl (V n))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {V : ℕ → Type v} [∀ n, Fintype (V n)] {ρe : ℕ → unitInterval}
        {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)},
        (∀ n, 1 ≤ n → Fintype.card (V n) = n) →
        (∀ n, 1 ≤ n →
          IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n)) →
        (∀ᶠ (n : ℕ) in atTop, graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n) ≤
          c₂ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) →
        Tendsto (fun n ↦ ∫ ω, ({φ : V n ≃ V n | fullDisagreements (G₁ n ω) (G₂ n ω) φ <
          fullDisagreements (G₁ n ω) (G₂ n ω) (Equiv.refl (V n))}.ncard : ℝ) ∂P) atTop atTop) :=
  ⟨matchabilityUpperConst p, matchabilityUpperConst_pos hp0 hp1,
    matchabilityLowerConst p, matchabilityLowerConst_pos hp0 hp1,
    fun hcard hpair hρ ↦ ⟨ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold hp0 hp1 hcard
      hpair hρ, ae_eventually_optimalSeededMatch_eq_refl_of_ge_threshold hp0 hp1 hcard hpair hρ⟩,
    fun hcard hpair hρ ↦
      tendsto_integral_ncard_lt_fullDisagreements_atTop_of_le_threshold hp0 hp1 hcard hpair hρ⟩

/-- Explicit quantifier specialization of `exists_matchability_threshold_consts` taking a finite
starting threshold `N₀` for the upper regime and universal validity across all `2 ≤ n` for the
lower regime. -/
theorem exists_matchability_threshold_consts_forall_ge {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {V : ℕ → Type v} [∀ n, Fintype (V n)] {ρe : ℕ → unitInterval}
        {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)},
        (∀ n, 1 ≤ n → Fintype.card (V n) = n) →
        (∀ n, 1 ≤ n →
          IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n)) →
        (∃ N₀ : ℕ, ∀ n, N₀ ≤ n → c₁ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
          graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n)) →
        (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ φHat : V n ≃ V n,
          IsOptimalSeededMatch (G₁ n ω) (G₂ n ω) ∅ (Equiv.refl (V n)) φHat →
            φHat = Equiv.refl (V n)) ∧
          (∀ᵐ ω ∂P, ∀ᶠ n in atTop,
            optimalSeededMatch (G₁ n ω) (G₂ n ω) ∅ (Equiv.refl (V n)) = Equiv.refl (V n))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {V : ℕ → Type v} [∀ n, Fintype (V n)] {ρe : ℕ → unitInterval}
        {G₁ G₂ : ∀ n, Ω → SimpleGraph (V n)},
        (∀ n, 1 ≤ n → Fintype.card (V n) = n) →
        (∀ n, 1 ≤ n →
          IsCorrelatedBernoulliPair P (fun _ : Sym2 (V n) ↦ p) (ρe n) (G₁ n) (G₂ n)) →
        (∀ n, 2 ≤ n → graphTotalCorr (fun _ : Sym2 (V n) ↦ p) (ρe n) ≤
          c₂ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) →
        Tendsto (fun n ↦ ∫ ω, ({φ : V n ≃ V n | fullDisagreements (G₁ n ω) (G₂ n ω) φ <
          fullDisagreements (G₁ n ω) (G₂ n ω) (Equiv.refl (V n))}.ncard : ℝ) ∂P) atTop atTop) :=
  ⟨matchabilityUpperConst p, matchabilityUpperConst_pos hp0 hp1,
    matchabilityLowerConst p, matchabilityLowerConst_pos hp0 hp1,
    fun hcard hpair ⟨N₀, hρ⟩ ↦
      ⟨ae_eventually_isOptimalSeededMatch_eq_refl_of_ge_threshold hp0 hp1 hcard hpair
          (eventually_atTop.mpr ⟨N₀, hρ⟩),
        ae_eventually_optimalSeededMatch_eq_refl_of_ge_threshold hp0 hp1 hcard hpair
          (eventually_atTop.mpr ⟨N₀, hρ⟩)⟩,
    fun hcard hpair hρ ↦ tendsto_integral_ncard_lt_fullDisagreements_atTop_of_le_threshold
      hp0 hp1 hcard hpair (eventually_atTop.mpr ⟨2, hρ⟩)⟩

private lemma isCorrelatedBernoulliPair_infinitePi_eval (p : unitInterval) (ρe : ℕ → unitInterval)
    (n : ℕ) :
    IsCorrelatedBernoulliPair
      (Measure.infinitePi fun m : ℕ ↦ correlatedBernoulliMeasure (Fin m) (fun _ ↦ p) (ρe m))
      (fun _ : Sym2 (Fin n) ↦ p) (ρe n) (fun ω ↦ (ω n).1) (fun ω ↦ (ω n).2) := by
  rw [isCorrelatedBernoulliPair_iff_map_eq]
  refine ⟨measurable_fst.comp (measurable_pi_apply n),
    measurable_snd.comp (measurable_pi_apply n), ?_⟩
  simpa using Measure.infinitePi_map_eval
    (fun m : ℕ ↦ correlatedBernoulliMeasure (Fin m) (fun _ ↦ p) (ρe m)) n

/-- Concrete `Measure.infinitePi` existence witness at $p = 1/2$ on `Fin n` inhabiting all
hypotheses of the upper matchability threshold theorem simultaneously. -/
theorem exists_infinitePi_high_corr_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ ρe : ℕ → unitInterval,
      let P := Measure.infinitePi fun n : ℕ ↦
        correlatedBernoulliMeasure (Fin n) (fun _ ↦ half) (ρe n)
      (∀ n, IsCorrelatedBernoulliPair P (fun _ : Sym2 (Fin n) ↦ half) (ρe n)
        (fun ω ↦ (ω n).1) (fun ω ↦ (ω n).2)) ∧
      (∀ᶠ (n : ℕ) in atTop, matchabilityUpperConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
        graphTotalCorr (fun _ : Sym2 (Fin n) ↦ half) (ρe n)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        optimalSeededMatch (ω n).1 (ω n).2 ∅ (Equiv.refl (Fin n)) = Equiv.refl (Fin n)) := by
  intro half
  have hpos : 0 < matchabilityUpperConst half :=
    matchabilityUpperConst_pos (by norm_num [half]) (by norm_num [half])
  let ρe : ℕ → unitInterval := fun n ↦
    ⟨min 1 (matchabilityUpperConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))),
      le_min zero_le_one (mul_nonneg hpos.le (Real.sqrt_nonneg _)), min_le_left _ _⟩
  have hev : ∀ᶠ (n : ℕ) in atTop,
      matchabilityUpperConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
        graphTotalCorr (fun _ : Sym2 (Fin n) ↦ half) (ρe n) := by
    refine eventually_atTop.mpr ⟨max 1 (Nat.ceil ((2 * (matchabilityUpperConst half) ^ 2) ^ 2)),
      fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast ((le_max_left 1 _).trans hn)
    have hn_ceil : (2 * (matchabilityUpperConst half) ^ 2) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 _).trans hn))
    have hsqrt_n_ge : 2 * (matchabilityUpperConst half) ^ 2 ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hn_ceil)
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      rw [Real.log_sqrt hn_pos.le] at h1; linarith
    have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (matchabilityUpperConst half) ^ 2 := by
      have h2 : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
        calc Real.log (n : ℝ) / (n : ℝ)
            ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hlog_le hn_pos.le
          _ = 2 / Real.sqrt (n : ℝ) := by
              have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
              field_simp [hn_pos.ne', hsq_ne]; rw [Real.sq_sqrt hn_pos.le]
      refine h2.trans ((div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (sq_pos_of_pos hpos)).mpr ?_)
      linarith
    have hprod_le_one :
        matchabilityUpperConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
      calc matchabilityUpperConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
          ≤ matchabilityUpperConst half * Real.sqrt (1 / (matchabilityUpperConst half) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hpos.le
        _ = 1 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le,
            mul_div_cancel₀ _ hpos.ne']
    rw [graphTotalCorr_const]; exact le_min hprod_le_one le_rfl
  exact ⟨ρe, isCorrelatedBernoulliPair_infinitePi_eval half ρe, hev,
    ae_eventually_optimalSeededMatch_eq_refl_of_ge_threshold (by norm_num [half])
      (by norm_num [half]) (fun n _ ↦ Fintype.card_fin n)
      (fun n _ ↦ isCorrelatedBernoulliPair_infinitePi_eval half ρe n) hev⟩

/-- Concrete `Measure.infinitePi` existence witness at $p = 1/2$ on `Fin n` inhabiting all
hypotheses of the lower matchability threshold theorem simultaneously (for every `n : ℕ`). -/
theorem exists_infinitePi_low_corr_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ ρe : ℕ → unitInterval,
      let P := Measure.infinitePi fun n : ℕ ↦
        correlatedBernoulliMeasure (Fin n) (fun _ ↦ half) (ρe n)
      (∀ n, IsCorrelatedBernoulliPair P (fun _ : Sym2 (Fin n) ↦ half) (ρe n)
        (fun ω ↦ (ω n).1) (fun ω ↦ (ω n).2)) ∧
      (∀ n, graphTotalCorr (fun _ : Sym2 (Fin n) ↦ half) (ρe n) ≤
        matchabilityLowerConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ∧
      Tendsto (fun n ↦ ∫ ω, ({φ : Fin n ≃ Fin n | fullDisagreements (ω n).1 (ω n).2 φ <
        fullDisagreements (ω n).1 (ω n).2 (Equiv.refl (Fin n))}.ncard : ℝ) ∂P) atTop atTop := by
  intro half
  have hpos : 0 < matchabilityLowerConst half :=
    matchabilityLowerConst_pos (by norm_num [half]) (by norm_num [half])
  let ρe : ℕ → unitInterval := fun n ↦
    ⟨min 1 (matchabilityLowerConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))),
      le_min zero_le_one (mul_nonneg hpos.le (Real.sqrt_nonneg _)), min_le_left _ _⟩
  have hle : ∀ n, graphTotalCorr (fun _ : Sym2 (Fin n) ↦ half) (ρe n) ≤
      matchabilityLowerConst half * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := fun n ↦ by
    rw [graphTotalCorr_const]; exact min_le_right 1 _
  exact ⟨ρe, isCorrelatedBernoulliPair_infinitePi_eval half ρe, hle,
    tendsto_integral_ncard_lt_fullDisagreements_atTop_of_le_threshold (by norm_num [half])
      (by norm_num [half]) (fun n _ ↦ Fintype.card_fin n)
      (fun n _ ↦ isCorrelatedBernoulliPair_infinitePi_eval half ρe n) (Eventually.of_forall hle)⟩

end CombinedAndWitnesses

end Papers.arxiv_2103_00624
