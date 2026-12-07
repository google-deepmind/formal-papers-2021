module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Mammarella, Victor Mirasierra,
   Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene, "Chance constrained sets approximation: A
   probabilistic scaling approach -- EXTENDED VERSION", arXiv:2101.06052 (v2),
   https://arxiv.org/abs/2101.06052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.OrderStatisticDiscard
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2101_06052.Defs

import PaperLib.Optimization.ChanceConstrained.LpDualAttainment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Scaling of Simple Approximating Sets for Chance-Constrained Sets

Order-statistic discarding cardinality bounds, Borel measurability of maximal scaling factors on
second-countable Euclidean parameter spaces, random-set order-statistic scaling guarantees for
closed convex sets and star-shaped shapes, probabilistic inner-approximation theorems for uncertain
linear inequalities, explicit linear-in-$1/\varepsilon$ sample-size and discarding rules with
numerical benchmarks, recentered sampled-polytope candidate shapes and Chebyshev inscribed-ball
characterizations, and extensions to binary performance indicators and nonlinear sublevel
specifications, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06052.card_lt_orderStatistic_le`,
  `Papers.arxiv_2101_06052.ncard_lt_orderStatistic_le`: at most $r$ sample entries lie strictly
  below the $(r + 1)$-st order statistic $\gamma_{r+1:N}$.
- `Papers.arxiv_2101_06052.measurable_setScalingFactor_convex`,
  `Papers.arxiv_2101_06052.measurable_setScalingFactor_starShaped`,
  `Papers.arxiv_2101_06052.measurable_scalingFactor`: Borel measurability of `setScalingFactor`
  and `scalingFactor`.
- `Papers.arxiv_2101_06052.property_scale_sets_convex`,
  `Papers.arxiv_2101_06052.property_scale_sets_starShaped`: order-statistic violation bounds for
  i.i.d. random closed convex sets and random closed sets with star-shaped shapes.
- `Papers.arxiv_2101_06052.probabilistic_scaling`,
  `Papers.arxiv_2101_06052.probabilistic_scaling_univ`: $(1 - \delta)$-confidence inner
  approximation $\theta_c \oplus \bar\gamma \mathbb{S} \subseteq \mathbb{X}_\varepsilon$ under
  $B(r; N_\gamma, \varepsilon) \le \delta$.
- `Papers.arxiv_2101_06052.algorithmSampleBound`,
  `Papers.arxiv_2101_06052.algorithmDiscardCount`,
  `Papers.arxiv_2101_06052.binomialCdf_le_of_algorithm_rule`,
  `Papers.arxiv_2101_06052.probabilistic_scaling_algorithm`,
  `Papers.arxiv_2101_06052.probabilistic_scaling_algorithm_univ`,
  `Papers.arxiv_2101_06052.algorithmSampleBound_benchmarks`: explicit sample bound
  $(7.47 / \varepsilon) \ln(1 / \delta)$, discarding rule
  $\lfloor \varepsilon N_\gamma / 2 \rfloor$, resulting $(1 - \delta)$-confidence inner
  approximation, and $\varepsilon = 0.05$, $\delta = 10^{-6}$ sample-size benchmarks
  $N_\gamma \in \{2065, 2120\}$.
- `Papers.arxiv_2101_06052.recenteredSampledShape`,
  `Papers.arxiv_2101_06052.scalableSAS_recenteredSampledShape_one`,
  `Papers.arxiv_2101_06052.sampledPolytope_probabilistic_scaling`,
  `Papers.arxiv_2101_06052.sampledPolytope_probabilistic_scaling_algorithm`,
  `Papers.arxiv_2101_06052.chebyshevBall_subset_sampledConstraintSet_iff`,
  `Papers.arxiv_2101_06052.chebyshevBall_subset_sampledConstraintSet_univ_iff`: recentered
  sampled-polytope shapes $\mathbb{S}_{N_S} \ominus \theta_c$, unit-scaling recovery, probabilistic
  scaling guarantees, and Chebyshev Euclidean ball containment equivalences.
- `Papers.arxiv_2101_06052.binaryViolationProb`, `Papers.arxiv_2101_06052.binaryChanceSet`,
  `Papers.arxiv_2101_06052.binaryScenarioSet`, `Papers.arxiv_2101_06052.linearPerfSpec`,
  `Papers.arxiv_2101_06052.binary_probabilistic_scaling`,
  `Papers.arxiv_2101_06052.sublevelScenarioSet`, `Papers.arxiv_2101_06052.sublevelChanceSet`,
  `Papers.arxiv_2101_06052.measurable_setScalingFactor_sublevel_starShaped`,
  `Papers.arxiv_2101_06052.measurable_setScalingFactor_sublevel_convex`,
  `Papers.arxiv_2101_06052.continuous_sublevel_probabilistic_scaling`,
  `Papers.arxiv_2101_06052.convex_sublevel_probabilistic_scaling`: binary performance functions,
  linear-inequality reduction, and continuous/convex nonlinear sublevel probabilistic scaling.

## Source correspondence

Anchored to `Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`):
- Subsection 1.1 (`189-198`, `\eqref{eq:bin}`): `card_lt_orderStatistic_le`,
  `ncard_lt_orderStatistic_le`.
- Section 4 (`638-776`, `\eqref{SASgamma}`, ``, ``,
  `\eqref{eq:Bin}`, ``, `\eqref{N_alg}`, `\eqref{eq:opt-alg1}`,
  ``, `\eqref{eq:Ngamma}`): `measurable_scalingFactor`,
  `probabilistic_scaling`, `probabilistic_scaling_univ`, `algorithmSampleBound`,
  `algorithmDiscardCount`, `binomialCdf_le_of_algorithm_rule`, `probabilistic_scaling_algorithm`,
  `probabilistic_scaling_algorithm_univ`.
- Section 5 & Section 7 (`778-830, 978`, `\eqref{eq:sampledSAS}`):
  `algorithmSampleBound_benchmarks`, `recenteredSampledShape`,
  `scalableSAS_recenteredSampledShape_one`, `sampledPolytope_probabilistic_scaling`,
  `sampledPolytope_probabilistic_scaling_algorithm`,
  `chebyshevBall_subset_sampledConstraintSet_iff`,
  `chebyshevBall_subset_sampledConstraintSet_univ_iff`.
- Section 8 (`1026-1066`, `\eqref{spec}` and Footnote 4): `binaryViolationProb`,
  `binaryViolationProb_eq_integral`, `binaryChanceSet`, `binaryScenarioSet`, `linearPerfSpec`,
  `binaryChanceSet_linearPerfSpec`, `binary_probabilistic_scaling`, `sublevelScenarioSet`,
  `sublevelChanceSet`, `measurable_setScalingFactor_sublevel_starShaped`,
  `measurable_setScalingFactor_sublevel_convex`, `continuous_sublevel_probabilistic_scaling`,
  `convex_sublevel_probabilistic_scaling`.
- Appendix A.2 (`1132-1168`, ``): `property_scale_sets_convex`,
  `property_scale_sets_starShaped`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06052

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Order-Statistic Discarding Cardinality Bound -/

/-- For any finite tuple `γ : Fin N → α` in a linear order and index `r : Fin N`, at most `r`
indices `i : Fin N` satisfy `γ i < TauCeti.orderStatistic r γ`. -/
theorem card_lt_orderStatistic_le {α : Type*} [LinearOrder α] {N : ℕ} (r : Fin N)
    (γ : Fin N → α) :
    (Finset.univ.filter fun i : Fin N ↦ γ i < TauCeti.orderStatistic r γ).card ≤ r.val := by
  by_contra! hlt; exact lt_irrefl _ ((TauCeti.orderStatistic_lt_iff r γ _).mpr hlt)

/-- Set-cardinality form of the order-statistic discarding property: no more than `r` elements of
`{0, …, N - 1}` have value strictly smaller than `TauCeti.orderStatistic r γ`. -/
theorem ncard_lt_orderStatistic_le {α : Type*} [LinearOrder α] {N : ℕ} (r : Fin N)
    (γ : Fin N → α) : {i : Fin N | γ i < TauCeti.orderStatistic r γ}.ncard ≤ r.val := by
  rw [Set.ncard_eq_toFinset_card']; simpa using card_lt_orderStatistic_le r γ

/-! ### Borel Measurability of Maximal Scaling Factors -/

private lemma measurable_setScalingFactor_inter {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    (Θ 𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ) {Y : 𝒲 → Set (Fin nθ → ℝ)}
    (hY_closed : ∀ w, IsClosed (Y w))
    (hY_mono : ∀ w, θc ∈ Y w → ∀ {r₁ r₂ : ℝ≥0},
      r₁ ≤ r₂ → scalableSAS θc 𝕊 r₂ ⊆ Y w → scalableSAS θc 𝕊 r₁ ⊆ Y w)
    (hY_meas : ∀ θ : Fin nθ → ℝ, MeasurableSet {w : 𝒲 | θ ∈ Y w}) :
    Measurable fun w ↦ setScalingFactor θc 𝕊 (Θ ∩ Y w) := by
  classical
  refine measurable_of_Ioi fun a ↦ ?_
  cases a with
  | top =>
    have hemp : {w : 𝒲 | (⊤ : ℝ≥0∞) < setScalingFactor θc 𝕊 (Θ ∩ Y w)} = ∅ := by ext w; simp
    change MeasurableSet {w : 𝒲 | (⊤ : ℝ≥0∞) < setScalingFactor θc 𝕊 (Θ ∩ Y w)}
    exact hemp ▸ MeasurableSet.empty
  | coe r₀ =>
    let W₀ : Set 𝒲 := {w : 𝒲 | θc ∈ Θ ∩ Y w}
    have hW₀_meas : MeasurableSet W₀ := by
      by_cases hθcΘ : θc ∈ Θ
      · have heq : W₀ = {w : 𝒲 | θc ∈ Y w} := by ext w; simp [W₀, hθcΘ]
        exact heq ▸ hY_meas θc
      · have heq : W₀ = ∅ := by ext w; simp [W₀, hθcΘ]
        exact heq ▸ MeasurableSet.empty
    let A : Set ℝ≥0 := {r : ℝ≥0 | r₀ < r ∧ scalableSAS θc 𝕊 r ⊆ Θ}
    rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
    · have hemp : {w : 𝒲 | (r₀ : ℝ≥0∞) < setScalingFactor θc 𝕊 (Θ ∩ Y w)} = ∅ := by
        ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_cases hw : θc ∈ Θ ∩ Y w
        · rw [setScalingFactor_eq_iSup_of_mem hw]; refine iSup₂_le fun r hr ↦ ?_
          by_contra! hlt
          have hrA : r ∈ A := ⟨ENNReal.coe_lt_coe.mp hlt, hr.trans inter_subset_left⟩
          rw [hA_empty] at hrA; exact hrA
        · rw [setScalingFactor_eq_zero_of_notMem hw]; exact bot_le
      change MeasurableSet {w : 𝒲 | (r₀ : ℝ≥0∞) < setScalingFactor θc 𝕊 (Θ ∩ Y w)}
      exact hemp ▸ MeasurableSet.empty
    · obtain ⟨E₀, hE₀_count, hE₀_dense⟩ := TopologicalSpace.exists_countable_dense A
      let E : Set ℝ≥0 := insert (sInf A) (Subtype.val '' E₀)
      have hE_count : E.Countable := (hE₀_count.image _).insert _
      obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense 𝕊
      let D : Set (Fin nθ → ℝ) := Subtype.val '' D₀
      have hD_sub : D ⊆ 𝕊 := by rintro _ ⟨s, _, rfl⟩; exact s.2
      have hD_count : D.Countable := hD₀_count.image _
      have hdense_iff : ∀ (w : 𝒲) (r : ℝ≥0),
          scalableSAS θc 𝕊 r ⊆ Y w ↔ ∀ s ∈ D, θc + (r : ℝ) • s ∈ Y w := fun w r ↦ by
        refine ⟨fun h s hs ↦ h (mem_scalableSAS_iff.mpr ⟨s, hD_sub hs, rfl⟩), fun h θ hθ ↦ ?_⟩
        rcases mem_scalableSAS_iff.mp hθ with ⟨s, hs, rfl⟩
        have hcont : Continuous fun x : Fin nθ → ℝ ↦ θc + (r : ℝ) • x := by fun_prop
        have hclosed : IsClosed {x : Fin nθ → ℝ | θc + (r : ℝ) • x ∈ Y w} :=
          (hY_closed w).preimage hcont
        have hmem : (⟨s, hs⟩ : 𝕊) ∈ closure D₀ := hD₀_dense ⟨s, hs⟩
        have hs_clos : s ∈ closure D := by
          rw [Metric.mem_closure_iff] at hmem ⊢; intro δ hδ
          obtain ⟨y, hyD₀, hydist⟩ := hmem δ hδ; exact ⟨y.1, ⟨y, hyD₀, rfl⟩, hydist⟩
        have hD_sub_Y : D ⊆ {x : Fin nθ → ℝ | θc + (r : ℝ) • x ∈ Y w} := fun x hx ↦ h x hx
        exact hclosed.closure_subset (closure_mono hD_sub_Y hs_clos)
      have hevent_eq : {w : 𝒲 | (r₀ : ℝ≥0∞) < setScalingFactor θc 𝕊 (Θ ∩ Y w)} =
          W₀ ∩ ⋃ r ∈ E ∩ A, ⋂ s ∈ D, {w : 𝒲 | θc + (r : ℝ) • s ∈ Y w} := by
        ext w; simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, exists_prop]
        constructor
        · intro hlt
          have hpos : 0 < setScalingFactor θc 𝕊 (Θ ∩ Y w) :=
            (bot_le : (0 : ℝ≥0∞) ≤ _).trans_lt hlt
          have hw : θc ∈ Θ ∩ Y w := by
            by_contra hnot; exact lt_irrefl 0 (setScalingFactor_eq_zero_of_notMem hnot ▸ hpos)
          refine ⟨hw, ?_⟩
          rw [setScalingFactor_eq_iSup_of_mem hw, lt_iSup_iff] at hlt
          obtain ⟨r₁, hr₁_lt⟩ := hlt; obtain ⟨hr₁_sat, hr₀_r₁⟩ := lt_iSup_iff.mp hr₁_lt
          have hr₁A : r₁ ∈ A := ⟨ENNReal.coe_lt_coe.mp hr₀_r₁, hr₁_sat.trans inter_subset_left⟩
          rcases eq_or_lt_of_le (csInf_le (OrderBot.bddBelow A) hr₁A) with hinf_eq | hinf_lt
          · refine ⟨sInf A, ⟨Or.inl rfl, hinf_eq ▸ hr₁A⟩, ?_⟩
            rw [hinf_eq, ← hdense_iff w r₁]; exact hr₁_sat.trans inter_subset_right
          · obtain ⟨a, haA, ha_lt⟩ := (csInf_lt_iff (OrderBot.bddBelow A) hA_ne).mp hinf_lt
            let δ : ℝ := min (a - r₀ : ℝ) (r₁ - a : ℝ)
            have hδ : 0 < δ := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr haA.1))
              (sub_pos.mpr (NNReal.coe_lt_coe.mpr ha_lt))
            obtain ⟨y, hyE₀, hydist⟩ := Metric.mem_closure_iff.mp (hE₀_dense ⟨a, haA⟩) δ hδ
            have hy_lt : y.1 < r₁ := by
              rw [Subtype.dist_eq, NNReal.dist_eq, abs_sub_lt_iff] at hydist
              have h1 : (y.1 : ℝ) - (a : ℝ) < (r₁ : ℝ) - (a : ℝ) :=
                hydist.2.trans_le (min_le_right _ _)
              exact NNReal.coe_lt_coe.mp (by linarith)
            exact ⟨y.1, ⟨Or.inr ⟨y, hyE₀, rfl⟩, y.2⟩, (hdense_iff w y.1).mp
              (hY_mono w hw.2 hy_lt.le (hr₁_sat.trans inter_subset_right))⟩
        · rintro ⟨hw, r, ⟨_, hrA⟩, hsat⟩
          exact (ENNReal.coe_lt_coe.mpr hrA.1).trans_le
            (le_setScalingFactor_of_subset hw (subset_inter hrA.2 ((hdense_iff w r).mpr hsat)))
      change MeasurableSet {w : 𝒲 | (r₀ : ℝ≥0∞) < setScalingFactor θc 𝕊 (Θ ∩ Y w)}
      rw [hevent_eq]
      exact hW₀_meas.inter (MeasurableSet.biUnion (hE_count.mono inter_subset_left) fun r _ ↦
        MeasurableSet.biInter hD_count fun s _ ↦ hY_meas (θc + (r : ℝ) • s))

/-- Borel measurability of `w ↦ setScalingFactor θc 𝕊 (X w)` for any shape `𝕊` and family `X` of
closed convex sets with measurable point-membership events `{w | θ ∈ X w}`. -/
theorem measurable_setScalingFactor_convex {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    (𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ) {X : 𝒲 → Set (Fin nθ → ℝ)}
    (hX_closed : ∀ w, IsClosed (X w)) (hX_conv : ∀ w, Convex ℝ (X w))
    (hX_meas : ∀ θ : Fin nθ → ℝ, MeasurableSet {w : 𝒲 | θ ∈ X w}) :
    Measurable fun w ↦ setScalingFactor θc 𝕊 (X w) := by
  simpa using measurable_setScalingFactor_inter Set.univ 𝕊 θc hX_closed
    (fun w hθc _ _ hr hsub ↦ scalableSAS_mono_of_convex hθc (hX_conv w) hr hsub) hX_meas

/-- Borel measurability of `w ↦ setScalingFactor θc 𝕊 (X w)` for any origin-star-shaped set `𝕊`
and family `X` of closed sets with measurable point-membership events `{w | θ ∈ X w}`. -/
theorem measurable_setScalingFactor_starShaped {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    {𝕊 : Set (Fin nθ → ℝ)} (θc : Fin nθ → ℝ) {X : 𝒲 → Set (Fin nθ → ℝ)}
    (hX_closed : ∀ w, IsClosed (X w))
    (hX_meas : ∀ θ : Fin nθ → ℝ, MeasurableSet {w : 𝒲 | θ ∈ X w})
    (h𝕊_star : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊) :
    Measurable fun w ↦ setScalingFactor θc 𝕊 (X w) := by
  simpa using measurable_setScalingFactor_inter Set.univ 𝕊 θc hX_closed
    (fun _ _ _ _ hr hsub ↦ (scalableSAS_mono_of_starShaped h𝕊_star hr).trans hsub) hX_meas

/-- Borel measurability of `w ↦ scalingFactor Θ 𝕊 θc F g w` for arbitrary parameter and shape sets
`Θ, 𝕊 ⊆ ℝ^{n_θ}` and entrywise measurable `F` and `g`. -/
@[fun_prop]
theorem measurable_scalingFactor {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ nℓ : ℕ}
    (Θ 𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ)
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) :
    Measurable fun w ↦ scalingFactor Θ 𝕊 θc F g w := by
  let Y : 𝒲 → Set (Fin nθ → ℝ) :=
    fun w ↦ {θ : Fin nθ → ℝ | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ}
  have hY_closed : ∀ w, IsClosed (Y w) := fun w ↦ by
    simpa [Y, scenarioSet_def] using isClosed_scenarioSet isClosed_univ F g w
  have hY_conv : ∀ w, Convex ℝ (Y w) := fun w ↦ by
    simpa [Y, scenarioSet_def] using convex_scenarioSet convex_univ F g w
  have hY_meas : ∀ θ : Fin nθ → ℝ, MeasurableSet {w : 𝒲 | θ ∈ Y w} := fun θ ↦ by
    simpa [Y, scenarioSet_def] using measurableSet_scenarioSet_mem Set.univ hF hg θ
  have hm := measurable_setScalingFactor_inter Θ 𝕊 θc hY_closed
    (fun w hθc _ _ hr hsub ↦ scalableSAS_mono_of_convex hθc (hY_conv w) hr hsub) hY_meas
  have heq : (fun w ↦ scalingFactor Θ 𝕊 θc F g w) =
      fun w ↦ setScalingFactor θc 𝕊 (Θ ∩ Y w) := by
    ext w; rw [scalingFactor_def]; congr 1; ext θ; simp [Y, mem_scenarioSet_iff]
  exact heq ▸ hm

/-! ### Random-Set Order-Statistic Scaling Property -/

private lemma property_scale_sets_of_mono {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    (𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ) {X : 𝒲 → Set (Fin nθ → ℝ)}
    {γ : 𝒲 → ℝ≥0∞} (hγ_meas : Measurable γ)
    (hsub : ∀ (w : 𝒲) {γ₀ : ℝ≥0∞}, 0 < γ₀ → γ₀ ≤ γ w → extScalableSAS θc 𝕊 γ₀ ⊆ X w)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    {N r : ℕ} (hBin : ChanceConstrained.binomialCdf r N ε ≤ δ)
    (r' : Fin N) (hr' : r'.val = r) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → 𝒲 | 0 < TauCeti.orderStatistic r' (fun i ↦ γ (ω i)) →
        P.real {w : 𝒲 | ¬ extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆ X w} ≤ ε} := by
  let μN : Measure (Fin N → 𝒲) := Measure.pi fun _ : Fin N ↦ P
  let μ : Measure ℝ≥0∞ := P.map γ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hγ_meas.aemeasurable).mpr inferInstance
  let Z : Fin N → (Fin N → 𝒲) → ℝ≥0∞ := fun i ω ↦ γ (ω i)
  have hindep : iIndepFun Z μN :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp (fun _ ↦ γ) (fun _ ↦ hγ_meas)
  have hlaw : ∀ i : Fin N, HasLaw (Z i) μ μN := fun i ↦
    (hasLaw_map hγ_meas.aemeasurable).comp (measurePreserving_eval (fun _ : Fin N ↦ P) i).hasLaw
  have hr'_eq : r' = ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩ :=
    Fin.ext hr'
  subst hr'_eq
  have hord := (ChanceConstrained.orderStatistic_scaling μ hε0 hε1 hδ1 hBin hindep hlaw).2.2
  refine hord.trans (measureReal_mono fun ω hω hpos ↦ ?_)
  let γBar : ℝ≥0∞ := TauCeti.orderStatistic ⟨r,
    ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩ (fun i ↦ γ (ω i))
  have hbad_sub : {w : 𝒲 | ¬ extScalableSAS θc 𝕊 γBar ⊆ X w} ⊆ γ ⁻¹' Set.Iio γBar := by
    intro w hw; rw [mem_preimage, mem_Iio]; by_contra! hle; exact hw (hsub w hpos hle)
  calc
    P.real {w : 𝒲 | ¬ extScalableSAS θc 𝕊 γBar ⊆ X w}
        ≤ P.real (γ ⁻¹' Set.Iio γBar) := measureReal_mono hbad_sub
    _ = μ.real (Set.Iio γBar) := (map_measureReal_apply hγ_meas measurableSet_Iio).symm
    _ ≤ ε := hω hpos

/-- **Random-set probabilistic scaling for closed convex sets**: for i.i.d. closed convex sets
`X(ω_0), …, X(ω_{N-1})` with measurable point-membership events `{w | θ ∈ X w}` and parameters
`ε ∈ (0, 1)`, `δ < 1` satisfying `binomialCdf r N ε ≤ δ`, the `(r + 1)`-st order statistic `γBar`
of `w ↦ setScalingFactor θc 𝕊 (X w)` satisfies `0 < γBar → P{θc ⊕ γBar 𝕊 ⊈ X} ≤ ε` with
probability at least `1 - δ`. -/
theorem property_scale_sets_convex {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    (𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ) {X : 𝒲 → Set (Fin nθ → ℝ)}
    (hX_closed : ∀ w, IsClosed (X w)) (hX_conv : ∀ w, Convex ℝ (X w))
    (hX_meas : ∀ θ : Fin nθ → ℝ, MeasurableSet {w : 𝒲 | θ ∈ X w})
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    {N r : ℕ} (hBin : ChanceConstrained.binomialCdf r N ε ≤ δ) :
    let r' : Fin N := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    let γ : 𝒲 → ℝ≥0∞ := fun w ↦ setScalingFactor θc 𝕊 (X w)
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → 𝒲 | 0 < TauCeti.orderStatistic r' (fun i ↦ γ (ω i)) →
        P.real {w : 𝒲 | ¬ extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆ X w} ≤ ε} := by
  intro r' _
  exact property_scale_sets_of_mono P 𝕊 θc (measurable_setScalingFactor_convex 𝕊 θc hX_closed
    hX_conv hX_meas) (fun w _ hpos hle ↦
      extScalableSAS_subset_of_le_setScalingFactor_convex (hX_closed w) (hX_conv w) hpos hle)
    hε0 hε1 hδ1 hBin r' rfl

/-- **Random-set probabilistic scaling for closed sets with star-shaped shapes**: for an
origin-star-shaped set `𝕊` and i.i.d. closed sets `X(ω_0), …, X(ω_{N-1})` (not necessarily convex)
with measurable point-membership events `{w | θ ∈ X w}`, if `binomialCdf r N ε ≤ δ`, the
`(r + 1)`-st order statistic `γBar` satisfies `0 < γBar → P{θc ⊕ γBar 𝕊 ⊈ X} ≤ ε` with
probability at least `1 - δ`. -/
theorem property_scale_sets_starShaped {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    {𝕊 : Set (Fin nθ → ℝ)} (θc : Fin nθ → ℝ) {X : 𝒲 → Set (Fin nθ → ℝ)}
    (hX_closed : ∀ w, IsClosed (X w))
    (hX_meas : ∀ θ : Fin nθ → ℝ, MeasurableSet {w : 𝒲 | θ ∈ X w})
    (h𝕊_star : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    {N r : ℕ} (hBin : ChanceConstrained.binomialCdf r N ε ≤ δ) :
    let r' : Fin N := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    let γ : 𝒲 → ℝ≥0∞ := fun w ↦ setScalingFactor θc 𝕊 (X w)
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → 𝒲 | 0 < TauCeti.orderStatistic r' (fun i ↦ γ (ω i)) →
        P.real {w : 𝒲 | ¬ extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆ X w} ≤ ε} := by
  intro r' _
  exact property_scale_sets_of_mono P 𝕊 θc (measurable_setScalingFactor_starShaped θc hX_closed
    hX_meas h𝕊_star) (fun w _ hpos hle ↦
      extScalableSAS_subset_of_le_setScalingFactor_starShaped (hX_closed w) h𝕊_star hpos hle)
    hε0 hε1 hδ1 hBin r' rfl

private lemma inner_approx_of_scale_sets {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    (𝕊 C : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ) {X : 𝒲 → Set (Fin nθ → ℝ)}
    {γ : 𝒲 → ℝ≥0∞} (hγ_meas : Measurable γ)
    (hsub : ∀ (w : 𝒲) {γ₀ : ℝ≥0∞}, 0 < γ₀ → γ₀ ≤ γ w → extScalableSAS θc 𝕊 γ₀ ⊆ X w)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1) (hθc : θc ∈ C)
    (hC_of_le : ∀ {θ : Fin nθ → ℝ} {w₀ : 𝒲} {γBar : ℝ≥0∞},
      θ ∈ X w₀ → θ ∈ extScalableSAS θc 𝕊 γBar →
        P.real {w : 𝒲 | ¬ extScalableSAS θc 𝕊 γBar ⊆ X w} ≤ ε → θ ∈ C)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ)
    (r' : Fin Nγ) (hr' : r'.val = r) :
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real
      {ω : Fin Nγ → 𝒲 |
        extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆ C} := by
  have hprop := property_scale_sets_of_mono (X := X) P 𝕊 θc hγ_meas hsub hε0 hε1 hδ1 hBin r' hr'
  refine hprop.trans (measureReal_mono fun ω hω θ hθ ↦ ?_)
  let γBar : ℝ≥0∞ := TauCeti.orderStatistic r' (fun i ↦ γ (ω i))
  rcases eq_or_ne γBar 0 with h0 | hne
  · have hmem0 : θ ∈ extScalableSAS θc 𝕊 0 := h0 ▸ hθ
    exact (mem_singleton_iff.mp (extScalableSAS_zero_subset θc 𝕊 hmem0)) ▸ hθc
  · have hpos : 0 < γBar := pos_iff_ne_zero.mpr hne
    let i₀ : Fin Nγ := Tuple.sort (fun i ↦ γ (ω i)) r'
    have hle_i₀ : γBar ≤ γ (ω i₀) := (TauCeti.orderStatistic_def r' (fun i ↦ γ (ω i))).le
    exact hC_of_le (hsub (ω i₀) hpos hle_i₀ hθ) hθ (hω hpos)

/-! ### Probabilistic Scaling Guarantee for Uncertain Linear Inequalities -/

/-- **Probabilistic scaling inner-approximation theorem**: for a closed convex parameter domain
`Θ ⊆ ℝ^{n_θ}`, arbitrary shape `𝕊 ⊆ ℝ^{n_θ}`, center `θc ∈ chanceConstrainedSet P Θ F g ε`,
entrywise measurable `F` and `g`, accuracy `ε ∈ (0, 1)`, confidence threshold `δ < 1`, and
`binomialCdf r Nγ ε ≤ δ`, the `(r + 1)`-st order statistic `γBar` of `Nγ` i.i.d. scaling factors
satisfies `extScalableSAS θc 𝕊 γBar ⊆ chanceConstrainedSet P Θ F g ε` with probability at least
`1 - δ`. -/
theorem probabilistic_scaling {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ : ℕ}
    (Θ 𝕊 : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hθc : θc ∈ chanceConstrainedSet P Θ F g ε)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ) :
    let r' : Fin Nγ := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → 𝒲 |
      extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
        chanceConstrainedSet P Θ F g ε} := by
  intro r'
  refine inner_approx_of_scale_sets (X := scenarioSet Θ F g) P 𝕊 (chanceConstrainedSet P Θ F g ε)
    θc (measurable_scalingFactor Θ 𝕊 θc hF hg)
    (fun _ _ hpos hle ↦ extScalableSAS_subset_of_le_scalingFactor hΘ_closed hΘ_conv hpos hle)
    hε0 hε1 hδ1 hθc (fun hx₀ hθ hP_le ↦ ?_) hBin r' rfl
  rw [mem_chanceConstrainedSet_iff, violationProb_def]
  have hbad : {w : 𝒲 | ¬ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) _ ≤ g w ℓ} ⊆
      {w : 𝒲 | ¬ extScalableSAS θc 𝕊 _ ⊆ scenarioSet Θ F g w} :=
    fun w hw hsub ↦ hw (mem_scenarioSet_iff.mp (hsub hθ)).2
  exact ⟨(mem_scenarioSet_iff.mp hx₀).1, (measureReal_mono hbad).trans hP_le⟩

/-- Unconstrained-domain (`Θ = Set.univ`) specialization of `probabilistic_scaling`. -/
theorem probabilistic_scaling_univ {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ : ℕ}
    (𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hθc : θc ∈ chanceConstrainedSet P Set.univ F g ε)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ) :
    let r' : Fin Nγ := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → 𝒲 | extScalableSAS θc 𝕊
      (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Set.univ 𝕊 θc F g (ω i))) ⊆
        chanceConstrainedSet P Set.univ F g ε} := by
  exact probabilistic_scaling P Set.univ 𝕊 isClosed_univ convex_univ θc F hF g hg hε0 hε1 hδ1
    hθc hBin

/-! ### Explicit Sample-Size Bound, Discarding Rule, and Numerical Benchmarks -/

/-- Explicit linear-in-$1/\varepsilon$ sample-size lower bound
$(7.47 / \varepsilon) \ln(1 / \delta)$ for probabilistic scaling. -/
noncomputable def algorithmSampleBound (ε δ : ℝ) : ℝ := (7.47 / ε) * Real.log (1 / δ)

/-- Definitional expansion of `algorithmSampleBound`. -/
theorem algorithmSampleBound_def (ε δ : ℝ) :
    algorithmSampleBound ε δ = (7.47 / ε) * Real.log (1 / δ) := by rfl

/-- Explicit discarding count $\lfloor \varepsilon N_\gamma / 2 \rfloor$ for probabilistic
scaling. -/
noncomputable def algorithmDiscardCount (ε : ℝ) (Nγ : ℕ) : ℕ := Nat.floor (ε * Nγ / 2)

/-- Definitional expansion of `algorithmDiscardCount`. -/
theorem algorithmDiscardCount_def (ε : ℝ) (Nγ : ℕ) :
    algorithmDiscardCount ε Nγ = Nat.floor (ε * Nγ / 2) := by rfl

/-- **Explicit linear-in-$1/\varepsilon$ binomial tail rule**: for `ε ∈ (0, 1)`, `δ ∈ (0, 1)`, and
`Nγ : ℕ` satisfying `algorithmSampleBound ε δ ≤ Nγ`, the discarding count
`algorithmDiscardCount ε Nγ` satisfies
`ChanceConstrained.binomialCdf (algorithmDiscardCount ε Nγ) Nγ ε ≤ δ`. -/
theorem binomialCdf_le_of_algorithm_rule {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {Nγ : ℕ} (hN : algorithmSampleBound ε δ ≤ Nγ) :
    ChanceConstrained.binomialCdf (algorithmDiscardCount ε Nγ) Nγ ε ≤ δ := by
  rw [algorithmSampleBound_def] at hN
  set L : ℝ := Real.log (1 / δ)
  have hLpos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hNpos : (0 : ℝ) < Nγ := lt_of_lt_of_le (by positivity) hN
  set r : ℕ := algorithmDiscardCount ε Nγ
  have hr_le : (r : ℝ) ≤ ε * Nγ / 2 := by
    rw [show r = Nat.floor (ε * Nγ / 2) from algorithmDiscardCount_def ε Nγ]
    exact Nat.floor_le (by positivity)
  set u : ℝ := Real.sqrt (Nγ : ℝ)
  set a : ℝ := Real.sqrt (L / ε)
  have h747 : (1 + Real.sqrt 3) ^ 2 < 7.47 := by
    have hsqrt3 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    exact (sq_lt_sq' (by linarith) (by linarith : 1 + Real.sqrt 3 < 1 + 1.7321)).trans
      (by norm_num)
  have hu_ge : (1 + Real.sqrt 3) * a ≤ u := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hNpos.le]
    calc
      (1 + Real.sqrt 3) ^ 2 * (L / ε) ≤ 7.47 * (L / ε) := by gcongr
      _ = (7.47 / ε) * L := by ring
      _ ≤ Nγ := hN
  have hquad : 0 ≤ u ^ 2 - 2 * a * u - 2 * a ^ 2 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hfac : u ^ 2 - 2 * a * u - 2 * a ^ 2 =
        (u - (1 + Real.sqrt 3) * a) * (u + (Real.sqrt 3 - 1) * a) := by
      ring_nf; rw [hs3]; ring
    have hs3_gt : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hu_ge) (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hs3_gt.le) (Real.sqrt_nonneg _)))
  have halg : u ^ 2 / 2 + a ^ 2 + u * a ≤ u ^ 2 := by
    have hua_nn : 0 ≤ u * a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hhalf_eps : ε * Nγ / 2 + L + Real.sqrt (2 * (ε * Nγ / 2) * L) ≤ ε * Nγ := by
    have husq : u ^ 2 = Nγ := Real.sq_sqrt hNpos.le
    have hasq : a ^ 2 = L / ε := Real.sq_sqrt (by positivity)
    have hrt : Real.sqrt (2 * (ε * Nγ / 2) * L) = ε * (u * a) := by
      have heq : 2 * (ε * Nγ / 2) * L = ε ^ 2 * (Nγ * (L / ε)) := by field_simp
      rw [heq, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0.le, Real.sqrt_mul hNpos.le]
    have hmul := mul_le_mul_of_nonneg_left halg hε0.le
    rw [mul_add, mul_add, husq, hasq, mul_div_cancel₀ _ hε0.ne'] at hmul
    linarith
  refine ChanceConstrained.binomialCdf_le_of_alamo_bound hε0 hε1 hδ0 hδ1.le ?_
  rw [one_div, inv_mul_le_iff₀ hε0]
  exact (show (r : ℝ) + L + Real.sqrt (2 * r * L) ≤
    ε * Nγ / 2 + L + Real.sqrt (2 * (ε * Nγ / 2) * L) by gcongr).trans hhalf_eps

/-- **Probabilistic scaling algorithm guarantee**: choosing `Nγ ≥ algorithmSampleBound ε δ` and
discarding the `r = algorithmDiscardCount ε Nγ` smallest sample scaling factors guarantees
`extScalableSAS θc 𝕊 γBar ⊆ chanceConstrainedSet P Θ F g ε` with probability at least `1 - δ`. -/
theorem probabilistic_scaling_algorithm {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ : ℕ}
    (Θ 𝕊 : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθc : θc ∈ chanceConstrainedSet P Θ F g ε)
    {Nγ : ℕ} (hN : algorithmSampleBound ε δ ≤ Nγ) :
    let r' : Fin Nγ := ⟨algorithmDiscardCount ε Nγ,
      ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1
        (binomialCdf_le_of_algorithm_rule hε0 hε1 hδ0 hδ1 hN)⟩
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → 𝒲 |
      extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
        chanceConstrainedSet P Θ F g ε} := by
  exact probabilistic_scaling P Θ 𝕊 hΘ_closed hΘ_conv θc F hF g hg hε0 hε1 hδ1 hθc
    (binomialCdf_le_of_algorithm_rule hε0 hε1 hδ0 hδ1 hN)

/-- Unconstrained-domain (`Θ = Set.univ`) specialization of `probabilistic_scaling_algorithm`. -/
theorem probabilistic_scaling_algorithm_univ {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ : ℕ}
    (𝕊 : Set (Fin nθ → ℝ)) (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθc : θc ∈ chanceConstrainedSet P Set.univ F g ε)
    {Nγ : ℕ} (hN : algorithmSampleBound ε δ ≤ Nγ) :
    let r' : Fin Nγ := ⟨algorithmDiscardCount ε Nγ,
      ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1
        (binomialCdf_le_of_algorithm_rule hε0 hε1 hδ0 hδ1 hN)⟩
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → 𝒲 | extScalableSAS θc 𝕊
      (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Set.univ 𝕊 θc F g (ω i))) ⊆
        chanceConstrainedSet P Set.univ F g ε} := by
  exact probabilistic_scaling_algorithm P Set.univ 𝕊 isClosed_univ convex_univ θc F hF g hg
    hε0 hε1 hδ0 hδ1 hθc hN

/-- Numerical sample-size benchmarks at `ε = 0.05` and `δ = 10⁻⁶`:
`⌈algorithmSampleBound 0.05 10⁻⁶⌉ = 2065` with discarding count `51`, and both `Nγ = 2065` and
`Nγ = 2120` satisfy `algorithmSampleBound ε δ ≤ Nγ`. -/
theorem algorithmSampleBound_benchmarks :
    let ε : ℝ := 0.05
    let δ : ℝ := 10 ^ (-6 : ℤ)
    2064 < algorithmSampleBound ε δ ∧
      algorithmSampleBound ε δ ≤ 2065 ∧
      algorithmDiscardCount ε 2065 = 51 ∧
      ChanceConstrained.binomialCdf 51 2065 ε ≤ δ ∧
      algorithmSampleBound ε δ ≤ 2120 := by
  intro ε δ
  have hlog_rel : 3 * Real.log 10 = 10 * Real.log 2 - Real.log ((128 : ℝ) / 125) := by
    have h1 : Real.log ((2 : ℝ) ^ 10) =
        Real.log ((10 : ℝ) ^ 3) + Real.log ((128 : ℝ) / 125) := by
      rw [show (2 : ℝ) ^ 10 = (10 : ℝ) ^ 3 * ((128 : ℝ) / 125) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    rw [Real.log_pow, Real.log_pow] at h1; linarith
  have hlog128_ub : Real.log ((128 : ℝ) / 125) < 0.02376 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep : 1 + (0.02376 : ℝ) / 16 ≤ Real.exp ((0.02376 : ℝ) / 16) := by
      linarith [Real.add_one_le_exp ((0.02376 : ℝ) / 16)]
    have hpow := pow_le_pow_left₀ (by norm_num) hstep 16
    have hexp16 : (Real.exp ((0.02376 : ℝ) / 16)) ^ 16 = Real.exp 0.02376 := by
      rw [← Real.exp_nat_mul]; norm_num
    exact (show ((128 : ℝ) / 125) < (1 + (0.02376 : ℝ) / 16) ^ 16 by norm_num).trans_le
      (hexp16 ▸ hpow)
  have hlog128_lb : (3 : ℝ) / 128 ≤ Real.log ((128 : ℝ) / 125) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (125 : ℝ) / 128)
    have hinv : Real.log ((128 : ℝ) / 125) = -Real.log ((125 : ℝ) / 128) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have h1δ : Real.log (1 / δ) = 6 * Real.log 10 := by
    rw [show 1 / δ = (10 : ℝ) ^ 6 by dsimp [δ]; norm_num, Real.log_pow]; norm_num
  have hgt : 2064 < algorithmSampleBound ε δ := by
    rw [algorithmSampleBound_def, h1δ]; dsimp [ε]; linarith
  have hle : algorithmSampleBound ε δ ≤ 2065 := by
    rw [algorithmSampleBound_def, h1δ]; dsimp [ε]; linarith
  have hr : algorithmDiscardCount ε 2065 = 51 := by
    rw [algorithmDiscardCount_def]; dsimp [ε]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hbin : ChanceConstrained.binomialCdf 51 2065 ε ≤ δ := by
    rw [← hr]
    exact binomialCdf_le_of_algorithm_rule (by norm_num [ε]) (by norm_num [ε])
      (by norm_num [δ]) (by norm_num [δ]) hle
  exact ⟨hgt, hle, hr, hbin, hle.trans (by norm_num)⟩

/-! ### Candidate Shape: Recentered Sampled-Polytope and Chebyshev Ball Containment -/

/-- Recentered sampled-polytope shape $\mathbb{S}_{N_S} \ominus \theta_c$ obtained from `NS` design
realizations `wDesign : Fin NS → 𝒲`. -/
def recenteredSampledShape {𝒲 : Type*} {nθ nℓ NS : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲)
    (θc : Fin nθ → ℝ) : Set (Fin nθ → ℝ) :=
  (fun θ ↦ θ - θc) '' sampledConstraintSet Θ F g wDesign

/-- Definitional expansion of `recenteredSampledShape`. -/
theorem recenteredSampledShape_def {𝒲 : Type*} {nθ nℓ NS : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲)
    (θc : Fin nθ → ℝ) :
    recenteredSampledShape Θ F g wDesign θc =
      (fun θ ↦ θ - θc) '' sampledConstraintSet Θ F g wDesign := by rfl

/-- Membership characterization for `recenteredSampledShape`. -/
@[simp, grind =]
theorem mem_recenteredSampledShape_iff {𝒲 : Type*} {nθ nℓ NS : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {wDesign : Fin NS → 𝒲}
    {θc s : Fin nθ → ℝ} :
    s ∈ recenteredSampledShape Θ F g wDesign θc ↔
      ∃ θ ∈ sampledConstraintSet Θ F g wDesign, θ - θc = s := by rfl

/-- Convexity of `recenteredSampledShape` whenever `Θ` is convex. -/
theorem convex_recenteredSampledShape {𝒲 : Type*} {nθ nℓ NS : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘ : Convex ℝ Θ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (wDesign : Fin NS → 𝒲) (θc : Fin nθ → ℝ) :
    Convex ℝ (recenteredSampledShape Θ F g wDesign θc) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, convex_sampledConstraintSet hΘ F g wDesign hx hy ha hb hab, ?_⟩
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination θc j * hab

/-- Unit scaling of `recenteredSampledShape` recovers `sampledConstraintSet`
($\theta_c \oplus 1 \cdot (\mathbb{S}_{N_S} \ominus \theta_c) = \mathbb{S}_{N_S}$). -/
@[simp, grind =]
theorem scalableSAS_recenteredSampledShape_one {𝒲 : Type*} {nθ nℓ NS : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (wDesign : Fin NS → 𝒲) (θc : Fin nθ → ℝ) :
    scalableSAS θc (recenteredSampledShape Θ F g wDesign θc) 1 =
      sampledConstraintSet Θ F g wDesign := by
  rw [recenteredSampledShape_def]; exact scalableSAS_one_sub θc _

/-- **Probabilistic scaling for sampled-polytope shapes**: scaling `recenteredSampledShape` around
`θc ∈ chanceConstrainedSet P Θ F g ε` yields an inner approximation of
`chanceConstrainedSet P Θ F g ε` with probability at least `1 - δ` regardless of the design sample
size `NS`. -/
theorem sampledPolytope_probabilistic_scaling {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ NS : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (θc : Fin nθ → ℝ) (wDesign : Fin NS → 𝒲)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hθc : θc ∈ chanceConstrainedSet P Θ F g ε)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ) :
    let r' : Fin Nγ := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    let 𝕊 : Set (Fin nθ → ℝ) := recenteredSampledShape Θ F g wDesign θc
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → 𝒲 |
      extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
        chanceConstrainedSet P Θ F g ε} := by
  exact probabilistic_scaling P Θ (recenteredSampledShape Θ F g wDesign θc) hΘ_closed hΘ_conv θc
    F hF g hg hε0 hε1 hδ1 hθc hBin

/-- Explicit-sample-bound (`algorithmSampleBound`) guarantee for scaling a `recenteredSampledShape`
candidate polytope. -/
theorem sampledPolytope_probabilistic_scaling_algorithm {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ NS : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (θc : Fin nθ → ℝ) (wDesign : Fin NS → 𝒲)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθc : θc ∈ chanceConstrainedSet P Θ F g ε)
    {Nγ : ℕ} (hN : algorithmSampleBound ε δ ≤ Nγ) :
    let r' : Fin Nγ := ⟨algorithmDiscardCount ε Nγ,
      ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1
        (binomialCdf_le_of_algorithm_rule hε0 hε1 hδ0 hδ1 hN)⟩
    let 𝕊 : Set (Fin nθ → ℝ) := recenteredSampledShape Θ F g wDesign θc
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → 𝒲 |
      extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
        chanceConstrainedSet P Θ F g ε} := by
  exact probabilistic_scaling_algorithm P Θ (recenteredSampledShape Θ F g wDesign θc) hΘ_closed
    hΘ_conv θc F hF g hg hε0 hε1 hδ0 hδ1 hθc hN

/-- **Chebyshev inscribed-ball characterization**: the closed Euclidean ball of radius `R` centered
at `θc` is contained in `sampledConstraintSet Θ F g wDesign` if and only if it lies in `Θ` and
every sampled linear inequality satisfies
`F(wDesign j)_ℓ ⬝ᵥ θc + R ‖F(wDesign j)_ℓ‖₂ ≤ g(wDesign j)_ℓ`. -/
theorem chebyshevBall_subset_sampledConstraintSet_iff {𝒲 : Type*} {nθ nℓ NS : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (wDesign : Fin NS → 𝒲) (θc : Fin nθ → ℝ) (R : ℝ≥0) :
    scalableSAS θc (lpUnitBall nθ 2) R ⊆ sampledConstraintSet Θ F g wDesign ↔
      scalableSAS θc (lpUnitBall nθ 2) R ⊆ Θ ∧
        ∀ (j : Fin NS) (ℓ : Fin nℓ),
          dotProduct (F (wDesign j) ℓ) θc + (R : ℝ) * ‖WithLp.toLp 2 (F (wDesign j) ℓ)‖ ≤
            g (wDesign j) ℓ := by
  have hrow : ∀ (j : Fin NS) (ℓ : Fin nℓ),
      (∀ z : Fin nθ → ℝ, ‖WithLp.toLp 2 z‖ ≤ 1 →
          dotProduct (F (wDesign j) ℓ) (θc + (R : ℝ) • z) ≤ g (wDesign j) ℓ) ↔
        dotProduct (F (wDesign j) ℓ) θc + (R : ℝ) * ‖WithLp.toLp 2 (F (wDesign j) ℓ)‖ ≤
          g (wDesign j) ℓ := fun j ℓ ↦ by
    have hstep : (∀ z : Fin nθ → ℝ, ‖WithLp.toLp 2 z‖ ≤ 1 →
          dotProduct (F (wDesign j) ℓ) (θc + (R : ℝ) • z) ≤ g (wDesign j) ℓ) ↔
        (∀ z : Fin nθ → ℝ, ‖WithLp.toLp 2 z‖ ≤ 1 →
          (R : ℝ) * dotProduct (F (wDesign j) ℓ) z ≤
            g (wDesign j) ℓ - dotProduct (F (wDesign j) ℓ) θc) :=
      forall_congr' fun z ↦ imp_congr_right fun _ ↦ by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; constructor <;> intro h <;> linarith
    rw [hstep, ChanceConstrained.forall_unitBall_mul_dotProduct_le_iff (2 : ℝ≥0∞) (2 : ℝ≥0∞)
      (F (wDesign j) ℓ) (NNReal.coe_nonneg R)]
    constructor <;> intro h <;> linarith
  refine ⟨fun hsub ↦ ⟨fun θ hθ ↦ (mem_sampledConstraintSet_iff.mp (hsub hθ)).1,
    fun j ℓ ↦ (hrow j ℓ).mp fun z hz ↦ (mem_sampledConstraintSet_iff.mp
      (hsub (mem_scalableSAS_iff.mpr ⟨z, mem_lpUnitBall_iff.mpr hz, rfl⟩))).2 j ℓ⟩, ?_⟩
  rintro ⟨hΘ, hlin⟩ θ hθ
  rw [mem_sampledConstraintSet_iff]; refine ⟨hΘ hθ, fun j ℓ ↦ ?_⟩
  rcases mem_scalableSAS_iff.mp hθ with ⟨z, hz, rfl⟩
  exact (hrow j ℓ).mpr (hlin j ℓ) z (mem_lpUnitBall_iff.mp hz)

/-- Unconstrained Chebyshev inscribed-ball LP characterization over `Θ = Set.univ`. -/
theorem chebyshevBall_subset_sampledConstraintSet_univ_iff {𝒲 : Type*} {nθ nℓ NS : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (wDesign : Fin NS → 𝒲) (θc : Fin nθ → ℝ) (R : ℝ≥0) :
    scalableSAS θc (lpUnitBall nθ 2) R ⊆ sampledConstraintSet Set.univ F g wDesign ↔
      ∀ (j : Fin NS) (ℓ : Fin nℓ),
        dotProduct (F (wDesign j) ℓ) θc + (R : ℝ) * ‖WithLp.toLp 2 (F (wDesign j) ℓ)‖ ≤
          g (wDesign j) ℓ := by
  simpa using chebyshevBall_subset_sampledConstraintSet_iff Set.univ F g wDesign θc R

/-! ### Binary Performance Indicators and Nonlinear Sublevel Extensions -/

/-- Violation probability $\mathrm{Viol}(\theta) = \mathbb{P}\{w : \phi(\theta, w) = 1\}$ for a
performance indicator $\phi : \mathbb{R}^{n_\theta} \times \mathcal{W} \to \mathbb{R}$. -/
noncomputable def binaryViolationProb {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ : ℕ}
    (φ : (Fin nθ → ℝ) → 𝒲 → ℝ) (θ : Fin nθ → ℝ) : ℝ := P.real {w : 𝒲 | φ θ w = 1}

/-- Definitional expansion of `binaryViolationProb`. -/
theorem binaryViolationProb_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ : ℕ}
    (φ : (Fin nθ → ℝ) → 𝒲 → ℝ) (θ : Fin nθ → ℝ) :
    binaryViolationProb P φ θ = P.real {w : 𝒲 | φ θ w = 1} := by rfl

/-- Expectation identity $\mathrm{Viol}(\theta) = \mathbb{E}[\phi(\theta, w)]$ for a measurable
$\{0, 1\}$-valued performance function under any measure. -/
theorem binaryViolationProb_eq_integral {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ : ℕ} {φ : (Fin nθ → ℝ) → 𝒲 → ℝ} {θ : Fin nθ → ℝ}
    (hφ_bin : ∀ w, φ θ w = 0 ∨ φ θ w = 1) (hφ_meas : Measurable (φ θ)) :
    binaryViolationProb P φ θ = ∫ w, φ θ w ∂P := by
  have hmeas1 : MeasurableSet {w : 𝒲 | φ θ w = 1} := hφ_meas (measurableSet_singleton 1)
  rw [binaryViolationProb_def, ← integral_indicator_one hmeas1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  rcases hφ_bin w with h0 | h1
  · simp [Set.indicator_of_notMem, h0]
  · simp [Set.indicator_of_mem, h1]

/-- Complement identity $\mathrm{Viol}(\theta) = 1 - \mathbb{P}\{w : \phi(\theta, w) = 0\}$ for a
measurable $\{0, 1\}$-valued performance function under a probability measure. -/
theorem binaryViolationProb_eq_one_sub {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {nθ : ℕ} {φ : (Fin nθ → ℝ) → 𝒲 → ℝ} {θ : Fin nθ → ℝ}
    (hφ_bin : ∀ w, φ θ w = 0 ∨ φ θ w = 1) (hφ_meas : Measurable (φ θ)) :
    binaryViolationProb P φ θ = 1 - P.real {w : 𝒲 | φ θ w = 0} := by
  have hmeas0 : MeasurableSet {w : 𝒲 | φ θ w = 0} := hφ_meas (measurableSet_singleton 0)
  have heq : {w : 𝒲 | φ θ w = 1} = {w : 𝒲 | φ θ w = 0}ᶜ := by
    ext w; rcases hφ_bin w with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [binaryViolationProb_def, heq, measureReal_compl₀ hmeas0.nullMeasurableSet, probReal_univ]

/-- Chance-constrained set $\{\theta \in \Theta : \mathrm{Viol}_\phi(\theta) \le \varepsilon\}$ for
a binary performance function. -/
def binaryChanceSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (φ : (Fin nθ → ℝ) → 𝒲 → ℝ) (ε : ℝ) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | binaryViolationProb P φ θ ≤ ε}

/-- Definitional expansion of `binaryChanceSet`. -/
theorem binaryChanceSet_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (φ : (Fin nθ → ℝ) → 𝒲 → ℝ) (ε : ℝ) :
    binaryChanceSet P Θ φ ε = {θ ∈ Θ | binaryViolationProb P φ θ ≤ ε} := by rfl

/-- Membership characterization for `binaryChanceSet`. -/
@[simp, grind =]
theorem mem_binaryChanceSet_iff {𝒲 : Type*} [MeasurableSpace 𝒲] {P : Measure 𝒲} {nθ : ℕ}
    {Θ : Set (Fin nθ → ℝ)} {φ : (Fin nθ → ℝ) → 𝒲 → ℝ} {ε : ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ binaryChanceSet P Θ φ ε ↔ θ ∈ Θ ∧ binaryViolationProb P φ θ ≤ ε := by rfl

/-- Realization specification set $\{\theta \in \Theta : \phi(\theta, w) = 0\}$. -/
def binaryScenarioSet {𝒲 : Type*} {nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nθ → ℝ) → 𝒲 → ℝ) (w : 𝒲) : Set (Fin nθ → ℝ) := {θ ∈ Θ | φ θ w = 0}

/-- Definitional expansion of `binaryScenarioSet`. -/
theorem binaryScenarioSet_def {𝒲 : Type*} {nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nθ → ℝ) → 𝒲 → ℝ) (w : 𝒲) :
    binaryScenarioSet Θ φ w = {θ ∈ Θ | φ θ w = 0} := by rfl

/-- Membership characterization for `binaryScenarioSet`. -/
@[simp, grind =]
theorem mem_binaryScenarioSet_iff {𝒲 : Type*} {nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {φ : (Fin nθ → ℝ) → 𝒲 → ℝ} {w : 𝒲} {θ : Fin nθ → ℝ} :
    θ ∈ binaryScenarioSet Θ φ w ↔ θ ∈ Θ ∧ φ θ w = 0 := by rfl

/-- Binary performance indicator of the linear inequality system $F(w)\theta \le g(w)$, returning
`0` when all rows hold and `1` otherwise. -/
noncomputable def linearPerfSpec {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) : (Fin nθ → ℝ) → 𝒲 → ℝ :=
  fun θ w ↦ if ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1

/-- Definitional expansion of `linearPerfSpec`. -/
theorem linearPerfSpec_def {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) :
    linearPerfSpec F g =
      fun θ w ↦ if ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1 := by rfl

/-- Pointwise evaluation of `linearPerfSpec`. -/
@[simp, grind =]
theorem linearPerfSpec_apply {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) (w : 𝒲) :
    linearPerfSpec F g θ w =
      if ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1 := by rfl

/-- The binary specification set of `linearPerfSpec` coincides with `scenarioSet`. -/
@[simp, grind =]
theorem binaryScenarioSet_linearPerfSpec {𝒲 : Type*} {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    binaryScenarioSet Θ (linearPerfSpec F g) w = scenarioSet Θ F g w := by
  ext θ; simp [mem_binaryScenarioSet_iff, mem_scenarioSet_iff]

/-- The binary violation probability of `linearPerfSpec` coincides with `violationProb`. -/
@[simp, grind =]
theorem binaryViolationProb_linearPerfSpec {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ nℓ : ℕ} (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) :
    binaryViolationProb P (linearPerfSpec F g) θ = violationProb P F g θ := by
  rw [binaryViolationProb_def, violationProb_def]; congr 1; ext w; simp [linearPerfSpec_apply]

/-- The binary chance-constrained set of `linearPerfSpec` coincides with `chanceConstrainedSet`. -/
@[simp, grind =]
theorem binaryChanceSet_linearPerfSpec {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (ε : ℝ) :
    binaryChanceSet P Θ (linearPerfSpec F g) ε = chanceConstrainedSet P Θ F g ε := by
  ext θ; simp [mem_binaryChanceSet_iff, mem_chanceConstrainedSet_iff]

private lemma measurableSet_binaryScenarioSet_mem {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {φ : (Fin nθ → ℝ) → 𝒲 → ℝ}
    (hφ_meas : ∀ θ : Fin nθ → ℝ, Measurable (φ θ)) (θ : Fin nθ → ℝ) :
    MeasurableSet {w : 𝒲 | θ ∈ binaryScenarioSet Θ φ w} := by
  by_cases hθ : θ ∈ Θ
  · have heq : {w : 𝒲 | θ ∈ binaryScenarioSet Θ φ w} = (φ θ) ⁻¹' {0} := by ext w; simp [hθ]
    exact heq ▸ hφ_meas θ (measurableSet_singleton 0)
  · have heq : {w : 𝒲 | θ ∈ binaryScenarioSet Θ φ w} = ∅ := by ext w; simp [hθ]
    exact heq ▸ MeasurableSet.empty

/-- Borel measurability of `w ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ w)` for an
origin-star-shaped set `𝕊`, closed specification sets `binaryScenarioSet Θ φ w`, and pointwise
measurable `φ θ`. -/
theorem measurable_setScalingFactor_binaryScenarioSet {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {𝕊 : Set (Fin nθ → ℝ)} (θc : Fin nθ → ℝ)
    {φ : (Fin nθ → ℝ) → 𝒲 → ℝ} (hφ_meas : ∀ θ : Fin nθ → ℝ, Measurable (φ θ))
    (hX_closed : ∀ w, IsClosed (binaryScenarioSet Θ φ w))
    (h𝕊_star : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊) :
    Measurable fun w ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ w) :=
  measurable_setScalingFactor_starShaped θc hX_closed
    (measurableSet_binaryScenarioSet_mem Θ hφ_meas) h𝕊_star

/-- **Probabilistic scaling for general binary performance specifications**: for a performance
function `φ` with pointwise measurable `w ↦ φ θ w` and closed specification sets
`binaryScenarioSet Θ φ w`, an origin-star-shaped candidate shape `𝕊`, center
`θc ∈ binaryChanceSet P Θ φ ε`, and `binomialCdf r Nγ ε ≤ δ`, the `(r + 1)`-st order statistic
`γBar` satisfies `extScalableSAS θc 𝕊 γBar ⊆ binaryChanceSet P Θ φ ε` with probability at least
`1 - δ`. -/
theorem binary_probabilistic_scaling {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {𝕊 : Set (Fin nθ → ℝ)} (θc : Fin nθ → ℝ)
    {φ : (Fin nθ → ℝ) → 𝒲 → ℝ} (hφ_meas : ∀ θ : Fin nθ → ℝ, Measurable (φ θ))
    (hX_closed : ∀ w, IsClosed (binaryScenarioSet Θ φ w))
    (h𝕊_star : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hθc : θc ∈ binaryChanceSet P Θ φ ε)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ) :
    let r' : Fin Nγ := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    let γ : 𝒲 → ℝ≥0∞ := fun w ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ w)
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real
      {ω : Fin Nγ → 𝒲 |
        extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆
          binaryChanceSet P Θ φ ε} := by
  intro r' γ
  refine inner_approx_of_scale_sets (X := binaryScenarioSet Θ φ) P 𝕊 (binaryChanceSet P Θ φ ε) θc
    (measurable_setScalingFactor_binaryScenarioSet Θ θc hφ_meas hX_closed h𝕊_star)
    (fun w _ hpos hle ↦
      extScalableSAS_subset_of_le_setScalingFactor_starShaped (hX_closed w) h𝕊_star hpos hle)
    hε0 hε1 hδ1 hθc (fun hx₀ hθ hP_le ↦ ?_) hBin r' rfl
  rw [mem_binaryChanceSet_iff, binaryViolationProb_def]
  have hbad : {w : 𝒲 | φ _ w = 1} ⊆
      {w : 𝒲 | ¬ extScalableSAS θc 𝕊 _ ⊆ binaryScenarioSet Θ φ w} := fun w hw hsub ↦ by
    have hzero : φ _ w = 0 := (mem_binaryScenarioSet_iff.mp (hsub hθ)).2
    linarith [show φ _ w = 1 from hw]
  exact ⟨(mem_binaryScenarioSet_iff.mp hx₀).1, (measureReal_mono hbad).trans hP_le⟩

/-- Nonlinear sublevel specification set $\{\theta \in \Theta : \psi(\theta, w) \le 0\}$. -/
def sublevelScenarioSet {𝒲 : Type*} {nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (ψ : (Fin nθ → ℝ) → 𝒲 → ℝ) (w : 𝒲) : Set (Fin nθ → ℝ) := {θ ∈ Θ | ψ θ w ≤ 0}

/-- Definitional expansion of `sublevelScenarioSet`. -/
theorem sublevelScenarioSet_def {𝒲 : Type*} {nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (ψ : (Fin nθ → ℝ) → 𝒲 → ℝ) (w : 𝒲) :
    sublevelScenarioSet Θ ψ w = {θ ∈ Θ | ψ θ w ≤ 0} := by rfl

/-- Membership characterization for `sublevelScenarioSet`. -/
@[simp, grind =]
theorem mem_sublevelScenarioSet_iff {𝒲 : Type*} {nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ} {w : 𝒲} {θ : Fin nθ → ℝ} :
    θ ∈ sublevelScenarioSet Θ ψ w ↔ θ ∈ Θ ∧ ψ θ w ≤ 0 := by rfl

/-- Chance-constrained set $\{\theta \in \Theta : \mathbb{P}\{w : 0 < \psi(\theta, w)\} \le
\varepsilon\}$ for a real-valued specification function $\psi(\theta, w) \le 0$. -/
def sublevelChanceSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (ψ : (Fin nθ → ℝ) → 𝒲 → ℝ) (ε : ℝ) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | P.real {w : 𝒲 | 0 < ψ θ w} ≤ ε}

/-- Definitional expansion of `sublevelChanceSet`. -/
theorem sublevelChanceSet_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (ψ : (Fin nθ → ℝ) → 𝒲 → ℝ) (ε : ℝ) :
    sublevelChanceSet P Θ ψ ε = {θ ∈ Θ | P.real {w : 𝒲 | 0 < ψ θ w} ≤ ε} := by rfl

/-- Membership characterization for `sublevelChanceSet`. -/
@[simp, grind =]
theorem mem_sublevelChanceSet_iff {𝒲 : Type*} [MeasurableSpace 𝒲] {P : Measure 𝒲} {nθ : ℕ}
    {Θ : Set (Fin nθ → ℝ)} {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ} {ε : ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ sublevelChanceSet P Θ ψ ε ↔ θ ∈ Θ ∧ P.real {w : 𝒲 | 0 < ψ θ w} ≤ ε := by rfl

private lemma isClosed_sublevelScenarioSet {𝒲 : Type*} {nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘ_closed : IsClosed Θ) {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ}
    (hψ_cont : ∀ w, ContinuousOn (fun θ ↦ ψ θ w) Θ) (w : 𝒲) :
    IsClosed (sublevelScenarioSet Θ ψ w) := by
  have heq : sublevelScenarioSet Θ ψ w = Θ ∩ (fun θ ↦ ψ θ w) ⁻¹' Set.Iic 0 := by ext θ; simp
  exact heq ▸ (hψ_cont w).preimage_isClosed_of_isClosed hΘ_closed isClosed_Iic

private lemma convex_sublevelScenarioSet {𝒲 : Type*} {nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘ_conv : Convex ℝ Θ) {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ}
    (hψ_conv : ∀ w, ConvexOn ℝ Θ (fun θ ↦ ψ θ w)) (w : 𝒲) :
    Convex ℝ (sublevelScenarioSet Θ ψ w) := by
  intro x hx y hy a b ha hb hab; rw [mem_sublevelScenarioSet_iff] at hx hy ⊢
  exact ⟨hΘ_conv hx.1 hy.1 ha hb hab, ((hψ_conv w).2 hx.1 hy.1 ha hb hab).trans
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.2))⟩

private lemma measurableSet_sublevelScenarioSet_mem {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ}
    (hψ_meas : ∀ θ : Fin nθ → ℝ, Measurable (ψ θ)) (θ : Fin nθ → ℝ) :
    MeasurableSet {w : 𝒲 | θ ∈ sublevelScenarioSet Θ ψ w} := by
  by_cases hθ : θ ∈ Θ
  · have heq : {w : 𝒲 | θ ∈ sublevelScenarioSet Θ ψ w} = {w : 𝒲 | ψ θ w ≤ 0} := by
      ext w; simp [hθ]
    exact heq ▸ measurableSet_le (hψ_meas θ) measurable_const
  · have heq : {w : 𝒲 | θ ∈ sublevelScenarioSet Θ ψ w} = ∅ := by ext w; simp [hθ]
    exact heq ▸ MeasurableSet.empty

/-- Borel measurability of `w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w)` for closed `Θ`,
origin-star-shaped `𝕊`, continuous `θ ↦ ψ θ w` on `Θ`, and measurable `w ↦ ψ θ w`. -/
theorem measurable_setScalingFactor_sublevel_starShaped {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    {Θ 𝕊 : Set (Fin nθ → ℝ)} (hΘ_closed : IsClosed Θ)
    (h𝕊_star : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊) (θc : Fin nθ → ℝ)
    {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ} (hψ_cont : ∀ w, ContinuousOn (fun θ ↦ ψ θ w) Θ)
    (hψ_meas : ∀ θ : Fin nθ → ℝ, Measurable (ψ θ)) :
    Measurable fun w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w) :=
  measurable_setScalingFactor_starShaped θc (isClosed_sublevelScenarioSet hΘ_closed hψ_cont)
    (measurableSet_sublevelScenarioSet_mem Θ hψ_meas) h𝕊_star

/-- Borel measurability of `w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w)` for closed
convex `Θ`, arbitrary `𝕊`, continuous convex `θ ↦ ψ θ w` on `Θ`, and measurable `w ↦ ψ θ w`. -/
theorem measurable_setScalingFactor_sublevel_convex {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ : ℕ}
    {Θ : Set (Fin nθ → ℝ)} (𝕊 : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ)
    (hΘ_conv : Convex ℝ Θ) (θc : Fin nθ → ℝ)
    {ψ : (Fin nθ → ℝ) → 𝒲 → ℝ} (hψ_cont : ∀ w, ContinuousOn (fun θ ↦ ψ θ w) Θ)
    (hψ_conv : ∀ w, ConvexOn ℝ Θ (fun θ ↦ ψ θ w))
    (hψ_meas : ∀ θ : Fin nθ → ℝ, Measurable (ψ θ)) :
    Measurable fun w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w) :=
  measurable_setScalingFactor_convex 𝕊 θc (isClosed_sublevelScenarioSet hΘ_closed hψ_cont)
    (convex_sublevelScenarioSet hΘ_conv hψ_conv)
    (measurableSet_sublevelScenarioSet_mem Θ hψ_meas)

/-- **Probabilistic scaling for continuous (possibly nonconvex) nonlinear sublevel constraints**:
when `Θ` is closed, `𝕊` is star-shaped at the origin, `θ ↦ ψ θ w` is continuous on `Θ`, and
`w ↦ ψ θ w` is measurable, `w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w)` is Borel
measurable and its `(r + 1)`-st order statistic yields an inner approximation of
`sublevelChanceSet P Θ ψ ε` with probability at least `1 - δ`. -/
theorem continuous_sublevel_probabilistic_scaling {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ)
    {𝕊 : Set (Fin nθ → ℝ)} (h𝕊_star : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊)
    (θc : Fin nθ → ℝ)
    (ψ : (Fin nθ → ℝ) → 𝒲 → ℝ) (hψ_cont : ∀ w, ContinuousOn (fun θ ↦ ψ θ w) Θ)
    (hψ_meas : ∀ θ : Fin nθ → ℝ, Measurable (ψ θ))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hθc : θc ∈ sublevelChanceSet P Θ ψ ε)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ) :
    let r' : Fin Nγ := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    let γ : 𝒲 → ℝ≥0∞ := fun w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w)
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real
      {ω : Fin Nγ → 𝒲 |
        extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆
          sublevelChanceSet P Θ ψ ε} := by
  let φ : (Fin nθ → ℝ) → 𝒲 → ℝ := fun θ w ↦ if ψ θ w ≤ 0 then 0 else 1
  have hφ_meas : ∀ θ : Fin nθ → ℝ, Measurable (φ θ) := fun θ ↦
    Measurable.ite (measurableSet_le (hψ_meas θ) measurable_const)
      measurable_const measurable_const
  have hscen : ∀ w, binaryScenarioSet Θ φ w = sublevelScenarioSet Θ ψ w := fun w ↦ by
    ext θ; simp [φ, mem_binaryScenarioSet_iff, mem_sublevelScenarioSet_iff]
  have hv : ∀ θ, binaryViolationProb P φ θ = P.real {w : 𝒲 | 0 < ψ θ w} := fun θ ↦ by
    rw [binaryViolationProb_def]; congr 1; ext w; simp [φ]
  have hchance : binaryChanceSet P Θ φ ε = sublevelChanceSet P Θ ψ ε := by
    ext θ; simp [mem_binaryChanceSet_iff, mem_sublevelChanceSet_iff, hv θ]
  have hX_closed : ∀ w, IsClosed (binaryScenarioSet Θ φ w) := fun w ↦
    (hscen w).symm ▸ isClosed_sublevelScenarioSet hΘ_closed hψ_cont w
  simpa [hscen, hchance] using binary_probabilistic_scaling P Θ θc hφ_meas hX_closed h𝕊_star
    hε0 hε1 hδ1 (hchance.symm ▸ hθc) hBin

/-- **Probabilistic scaling for convex nonlinear sublevel constraints**: when `Θ` is closed and
convex, `θ ↦ ψ θ w` is continuous and convex on `Θ` for each `w`, and `w ↦ ψ θ w` is measurable
for each `θ`, `w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w)` is Borel measurable for
every candidate shape `𝕊` (without requiring star-shapedness) and its `(r + 1)`-st order statistic
yields an inner approximation of `sublevelChanceSet P Θ ψ ε` with probability at least `1 - δ`. -/
theorem convex_sublevel_probabilistic_scaling {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ : ℕ}
    (Θ 𝕊 : Set (Fin nθ → ℝ)) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (θc : Fin nθ → ℝ)
    (ψ : (Fin nθ → ℝ) → 𝒲 → ℝ) (hψ_cont : ∀ w, ContinuousOn (fun θ ↦ ψ θ w) Θ)
    (hψ_conv : ∀ w, ConvexOn ℝ Θ (fun θ ↦ ψ θ w))
    (hψ_meas : ∀ θ : Fin nθ → ℝ, Measurable (ψ θ))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hθc : θc ∈ sublevelChanceSet P Θ ψ ε)
    {Nγ r : ℕ} (hBin : ChanceConstrained.binomialCdf r Nγ ε ≤ δ) :
    let r' : Fin Nγ := ⟨r, ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    let γ : 𝒲 → ℝ≥0∞ := fun w ↦ setScalingFactor θc 𝕊 (sublevelScenarioSet Θ ψ w)
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real
      {ω : Fin Nγ → 𝒲 |
        extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆
          sublevelChanceSet P Θ ψ ε} := by
  intro r' γ
  have hX_closed := isClosed_sublevelScenarioSet hΘ_closed hψ_cont
  have hX_conv := convex_sublevelScenarioSet hΘ_conv hψ_conv
  refine inner_approx_of_scale_sets (X := sublevelScenarioSet Θ ψ) P 𝕊
    (sublevelChanceSet P Θ ψ ε) θc
    (measurable_setScalingFactor_sublevel_convex 𝕊 hΘ_closed hΘ_conv θc hψ_cont hψ_conv hψ_meas)
    (fun w _ hpos hle ↦
      extScalableSAS_subset_of_le_setScalingFactor_convex (hX_closed w) (hX_conv w) hpos hle)
    hε0 hε1 hδ1 hθc (fun hx₀ hθ hP_le ↦ ?_) hBin r' rfl
  rw [mem_sublevelChanceSet_iff]
  have hbad : {w : 𝒲 | 0 < ψ _ w} ⊆
      {w : 𝒲 | ¬ extScalableSAS θc 𝕊 _ ⊆ sublevelScenarioSet Θ ψ w} := fun w hw hsub ↦ by
    have hle0 : ψ _ w ≤ 0 := (mem_sublevelScenarioSet_iff.mp (hsub hθ)).2
    linarith [show 0 < ψ _ w from hw]
  exact ⟨(mem_sublevelScenarioSet_iff.mp hx₀).1, (measureReal_mono hbad).trans hP_le⟩

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for `probabilistic_scaling` on `Fin 2 → ℝ` with Euclidean unit-ball
shape `lpUnitBall 2 2`: on the uniform two-point probability space over `Bool`, nominal center `0`
has exact violation probability `1 / 2`, positive realization scaling factor `≥ 1` at `false`, and
satisfies the `(1 - δ)` order-statistic inner-approximation guarantee. -/
theorem probabilistic_scaling_joint_witness :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let F : Bool → Fin 1 → Fin 2 → ℝ := fun _ _ ↦ ![1, 0]
    let g : Bool → Fin 1 → ℝ := fun b _ ↦ if b then -1 else 1
    let 𝕊 : Set (Fin 2 → ℝ) := lpUnitBall 2 2
    let θc : Fin 2 → ℝ := 0
    let r' : Fin 1 := ⟨0, by decide⟩
    IsProbabilityMeasure P ∧
      violationProb P F g θc = 1 / 2 ∧
      θc ∈ chanceConstrainedSet P Set.univ F g (1 / 2) ∧
      (1 : ℝ≥0∞) ≤ scalingFactor Set.univ 𝕊 θc F g false ∧
      ChanceConstrained.binomialCdf 0 1 (1 / 2) ≤ 1 / 2 ∧
      1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
        extScalableSAS θc 𝕊 (TauCeti.orderStatistic r'
          (fun i ↦ scalingFactor Set.univ 𝕊 θc F g (ω i))) ⊆
            chanceConstrainedSet P Set.univ F g (1 / 2)} := by
  intro P F g 𝕊 θc r'
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hviol : violationProb P F g θc = 1 / 2 := by
    rw [violationProb_def]
    have heq : {b : Bool | ¬ ∀ ℓ : Fin 1, dotProduct (F b ℓ) θc ≤ g b ℓ} = {true} := by
      ext b; cases b <;> simp [F, g, θc]
    rw [heq]; simp [P, measureReal_def]
  have hθc : θc ∈ chanceConstrainedSet P Set.univ F g (1 / 2) :=
    mem_chanceConstrainedSet_iff.mpr ⟨ trivial, hviol.le ⟩
  have hscale : (1 : ℝ≥0∞) ≤ scalingFactor Set.univ 𝕊 θc F g false := by
    have hmem0 : θc ∈ scenarioSet Set.univ F g false := by simp [F, g, θc]
    refine le_scalingFactor_of_subset hmem0 fun θ hθ ↦ ?_
    rcases mem_scalableSAS_iff.mp hθ with ⟨z, hz, rfl⟩
    rw [mem_scenarioSet_iff]; refine ⟨trivial, fun ℓ ↦ ?_⟩
    fin_cases ℓ
    have hz0 : z 0 ≤ 1 := (le_abs_self _).trans ((Real.norm_eq_abs (z 0)).symm ▸
      (PiLp.norm_apply_le (WithLp.toLp 2 z) 0).trans (mem_lpUnitBall_iff.mp hz))
    simpa [F, g, θc, dotProduct, Fin.sum_univ_two] using hz0
  have hBin : ChanceConstrained.binomialCdf 0 1 (1 / 2) ≤ 1 / 2 := by
    rw [ChanceConstrained.binomialCdf_zero_left]; norm_num
  have hprob := probabilistic_scaling_univ P 𝕊 θc F (fun _ _ ↦ measurable_const) g
    (fun _ ↦ .of_discrete) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 / 2 : ℝ) < 1) hθc hBin
  exact ⟨hP, hviol, hθc, hscale, hBin, hprob⟩

end Papers.arxiv_2101_06052
