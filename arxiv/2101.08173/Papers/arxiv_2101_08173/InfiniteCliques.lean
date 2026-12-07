module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira and Mykhaylo Tyomkyn,
"Quasirandom Graphs and the Pantograph Equation", arXiv:2101.08173 (v2),
https://arxiv.org/abs/2101.08173. Original paper copyright (c) 2021 Asaf Shapira and
Mykhaylo Tyomkyn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2101_08173.InfiniteGraphon

import TauCeti.Combinatorics.DenseGraphLimits.Counting
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.PointSampling
import TauCeti.Probability.Moments.Pi

/-!
# The Infinite Family of All Cliques Is Not Forcing

This module formalizes the random sampling, deterministic extraction of `G_{k, p, ε}(n)`, and
diagonalization proof of Theorem 3 (``) from Section 2 and Section 3.2 of Shapira
and Tyomkyn (*Quasirandom Graphs and the Pantograph Equation*, `arXiv:2101.08173v2`, lines
172–176 and 299–308): the infinite family `𝓚 = {K₂, K₃, …}` of all finite cliques is not forcing
at any density `0 < p < 1`.

## Main declarations

- `Papers.arxiv_2101_08173.pantographSampledGraph`,
  `Papers.arxiv_2101_08173.pantographSampledGraph_def`,
  `Papers.arxiv_2101_08173.pantographSampledGraph_adj`,
  `Papers.arxiv_2101_08173.eventually_prob_gt_half_clique_counts_pantographSampledGraph`,
  `Papers.arxiv_2101_08173.eventually_prob_gt_half_indepSet_pantographSampledGraph`,
  `Papers.arxiv_2101_08173.exists_deterministic_graph_clique_bounds_and_indepSet`,
  `Papers.arxiv_2101_08173.le_card_of_labelledCopyCount_top_pos`: sampled graphs `G_p(n)`,
  concentration of `K_j` counts and independent sets, and deterministic witnesses `G_{k, p, ε}(n)`.
- `Papers.arxiv_2101_08173.exists_seq_all_cliques_and_indepSet`,
  `Papers.arxiv_2101_08173.not_isForcingAt_allCliquesFamily`,
  `Papers.arxiv_2101_08173.not_isForcing_allCliquesFamily`: diagonal counterexample sequence and
  non-forcing of `𝓚` for all `0 < p < 1`.

## Source correspondence

- Section 2 (`Quasirandom graphs and forcing families`, `main.tex`,
  `arXiv:2101.08173v2`, lines 172–176):
  - `` (Theorem 3 and Footnote 2): `not_isForcingAt_allCliquesFamily`,
    `not_isForcing_allCliquesFamily`.
- Section 3.2 (`The general case`, `main.tex`, lines 299–308):
  - Proof of `` via random sampling from `W_p` and diagonalization:
    `pantographSampledGraph`, `pantographSampledGraph_def`, `pantographSampledGraph_adj`,
    `eventually_prob_gt_half_clique_counts_pantographSampledGraph`,
    `eventually_prob_gt_half_indepSet_pantographSampledGraph`,
    `exists_deterministic_graph_clique_bounds_and_indepSet`,
    `le_card_of_labelledCopyCount_top_pos`, `exists_seq_all_cliques_and_indepSet`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped ENNReal Finset Topology unitInterval

namespace Papers.arxiv_2101_08173

/-! ### 1. Random vertex sampling from `W_p` and deterministic `G_{k, p, ε}(n)` witnesses -/

section SampledGraphs

/-- **Induced `n`-vertex sampled graph `G_p(n)`:** given `n` sampled points `v : Fin n → I`, two
vertices `a, b : Fin n` are adjacent in `pantographSampledGraph p hp0 hp1 v` if and only if `v a`
and `v b` are adjacent in `pantographInfiniteGraph p hp0 hp1`. -/
def pantographSampledGraph (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (v : Fin n → I) : SimpleGraph (Fin n) :=
  (pantographInfiniteGraph p hp0 hp1).comap v

/-- Defining equation of `pantographSampledGraph`. -/
theorem pantographSampledGraph_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (v : Fin n → I) :
    pantographSampledGraph p hp0 hp1 v = (pantographInfiniteGraph p hp0 hp1).comap v := by rfl

@[simp, grind =] theorem pantographSampledGraph_adj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (v : Fin n → I) (a b : Fin n) :
    (pantographSampledGraph p hp0 hp1 v).Adj a b ↔
      (pantographInfiniteGraph p hp0 hp1).Adj (v a) (v b) := by
  rw [pantographSampledGraph_def, SimpleGraph.comap_adj]

private lemma measurableSet_sampledGraph_prop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (Q : SimpleGraph (Fin n) → Prop) :
    MeasurableSet {v : Fin n → I | Q (pantographSampledGraph p hp0 hp1 v)} := by
  let partVec : (Fin n → I) → (Fin n → ℕ) := fun v a ↦ pantographInfinitePartOf p hp0 hp1 (v a)
  have hmeas_vec : Measurable partVec := measurable_pi_iff.mpr fun a ↦
    (measurable_pantographInfinitePartOf hp0 hp1).comp (measurable_pi_apply a)
  have hgraph_eq : ∀ v : Fin n → I,
      pantographSampledGraph p hp0 hp1 v = SimpleGraph.completeMultipartite (partVec v) :=
    fun v ↦ by
      ext a b
      rw [pantographSampledGraph_adj, pantographInfiniteGraph_adj,
        SimpleGraph.completeMultipartite_adj]
  have heq : {v : Fin n → I | Q (pantographSampledGraph p hp0 hp1 v)} =
      partVec ⁻¹' {u : Fin n → ℕ | Q (SimpleGraph.completeMultipartite u)} := by
    ext v; simp [hgraph_eq v]
  rw [heq]; exact hmeas_vec (Set.to_countable _).measurableSet

private lemma one_sub_toReal_le_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Set Ω) : 1 - (μ E).toReal ≤ (μ Eᶜ).toReal := by
  have huniv : (1 : ℝ) = (μ (E ∪ Eᶜ)).toReal := by rw [Set.union_compl_self, measure_univ]; rfl
  have hle : (μ (E ∪ Eᶜ)).toReal ≤ (μ E + μ Eᶜ).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_union_le E Eᶜ)
  rw [← huniv, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hle; linarith

private lemma finiteGraphGraphonOnFin_pantographSampledGraph {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} [NeZero n] (v : Fin n → I) :
    finiteGraphGraphonOnFin (pantographSampledGraph p hp0 hp1 v) =
      (pantographGraphon p hp0 hp1).comap v (measurable_of_finite v) (uniformOn Set.univ) := by
  ext a b; rw [finiteGraphGraphonOnFin_apply, Graphon.comap_apply, pantographGraphon_apply]
  by_cases h : (pantographSampledGraph p hp0 hp1 v).Adj a b
  · rw [ite_eq_left h, ite_eq_left ((pantographInfiniteGraph_adj hp0 hp1 (v a) (v b)).mp
      ((pantographSampledGraph_adj hp0 hp1 v a b).mp h))]
  · rw [ite_eq_right h, ite_eq_right fun hne ↦ h ((pantographSampledGraph_adj hp0 hp1 v a b).mpr
      ((pantographInfiniteGraph_adj hp0 hp1 (v a) (v b)).mpr hne))]

private lemma homDensity_comap_pantographGraphon_eq_labelledCopyCount_div {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {n : ℕ} [NeZero n] (v : Fin n → I) (j : ℕ) :
    homDensity (⊤ : SimpleGraph (Fin j))
        ((pantographGraphon p hp0 hp1).comap v (measurable_of_finite v) (uniformOn Set.univ)) =
      ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount (⊤ : SimpleGraph (Fin j)) : ℝ) /
        (n : ℝ) ^ j := by
  set G := pantographSampledGraph p hp0 hp1 v
  have hcomap_cell : homDensity (⊤ : SimpleGraph (Fin j)) (finiteGraphGraphon G) =
      homDensity (⊤ : SimpleGraph (Fin j)) (finiteGraphGraphonOnFin G) := by
    rw [finiteGraphGraphon_eq_comap]
    exact homDensity_comap (⊤ : SimpleGraph (Fin j)) (finiteGraphGraphonOnFin G)
      TauCeti.unitInterval.measurePreserving_cellFin
  rw [← finiteGraphGraphonOnFin_pantographSampledGraph hp0 hp1 v, ← hcomap_cell,
    homDensity_finiteGraphGraphon (⊤ : SimpleGraph (Fin j)) (NeZero.pos n) G,
    homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
    ← G.card_injective_top_hom, SimpleGraph.card_injective_hom_eq_labelledCopyCount]

/-- **High-probability clique counts in `pantographSampledGraph`:** for `0 < p < 1`, `k ≥ 2`, and
`ε > 0`, for all sufficiently large `n`, with probability greater than `1 / 2` over `n` independent
uniform vertices `v : Fin n → unitInterval`, the sampled graph `pantographSampledGraph p hp0 hp1 v`
contains between `(1 - ε) n^j p^{\binom{j}{2}}` and `(1 + ε) n^j p^{\binom{j}{2}}` labeled copies of
`K_j` for all `2 ≤ j ≤ k`. -/
theorem eventually_prob_gt_half_clique_counts_pantographSampledGraph {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 / 2 < ((Measure.pi fun _ : Fin n ↦ (volume : Measure I))
        {v : Fin n → I | ∀ j ∈ Set.Icc 2 k,
          (1 - ε) * (n : ℝ) ^ j * p ^ j.choose 2 ≤
            ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
              (⊤ : SimpleGraph (Fin j)) : ℝ) ∧
          ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
            (⊤ : SimpleGraph (Fin j)) : ℝ) ≤
            (1 + ε) * (n : ℝ) ^ j * p ^ j.choose 2}).toReal := by
  set W := pantographGraphon p hp0 hp1
  have hk_choose_pos : 0 < (k.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  let η : ℝ := ε * p ^ k.choose 2 / (2 * (k.choose 2 : ℝ))
  have hη : 0 < η := div_pos (mul_pos hε (pow_pos hp0 _)) (by positivity)
  have hev_m : ∀ᶠ m : ℕ in atTop,
      (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)).real
        {v | η ≤ cutDist (W.comap v (measurable_of_finite v) (uniformOn Set.univ)) W} < 1 / 4 :=
    (cutDist_comap_tendsto_inProbability W hη).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev_m
  refine eventually_atTop.mpr ⟨M + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : M ≤ m := by omega
  have hn_pos : 0 < m + 1 := Nat.succ_pos m
  let bad : Set (Fin (m + 1) → I) :=
    {v | η ≤ cutDist (W.comap v (measurable_of_finite v) (uniformOn Set.univ)) W}
  let good : Set (Fin (m + 1) → I) :=
    {v : Fin (m + 1) → I | ∀ j ∈ Set.Icc 2 k,
      (1 - ε) * ((m + 1 : ℕ) : ℝ) ^ j * p ^ j.choose 2 ≤
        ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
          (⊤ : SimpleGraph (Fin j)) : ℝ) ∧
      ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
        (⊤ : SimpleGraph (Fin j)) : ℝ) ≤
        (1 + ε) * ((m + 1 : ℕ) : ℝ) ^ j * p ^ j.choose 2}
  have hsub : badᶜ ⊆ good := by
    intro v hv j hj
    have hcut_lt : cutDist (W.comap v (measurable_of_finite v) (uniformOn Set.univ)) W < η :=
      not_le.mp hv
    have hcount := abs_homDensity_sub_le_cutDist (⊤ : SimpleGraph (Fin j))
      (W.comap v (measurable_of_finite v) (uniformOn Set.univ)) W
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      homDensity_comap_pantographGraphon_eq_labelledCopyCount_div hp0 hp1 v j,
      homDensity_top_pantographGraphon hp0 hp1 j] at hcount
    have hj_choose_le : (j.choose 2 : ℝ) ≤ (k.choose 2 : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose 2 hj.2)
    have hp_pow_le : p ^ k.choose 2 ≤ p ^ j.choose 2 :=
      pow_le_pow_of_le_one hp0.le hp1.le (Nat.choose_le_choose 2 hj.2)
    have herr : |((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
          (⊤ : SimpleGraph (Fin j)) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ j - p ^ j.choose 2| ≤
        ε * p ^ j.choose 2 := by
      calc |((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
              (⊤ : SimpleGraph (Fin j)) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ j - p ^ j.choose 2|
          ≤ (j.choose 2 : ℝ) *
              cutDist (W.comap v (measurable_of_finite v) (uniformOn Set.univ)) W := hcount
        _ ≤ (k.choose 2 : ℝ) * η :=
            mul_le_mul hj_choose_le hcut_lt.le (cutDist_nonneg _ _) hk_choose_pos.le
        _ = (ε / 2) * p ^ k.choose 2 := by dsimp [η]; field_simp [hk_choose_pos.ne']
        _ ≤ ε * p ^ j.choose 2 := by nlinarith [pow_pos hp0 (k.choose 2)]
    have hn_pow_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr hn_pos) j
    rw [abs_le] at herr
    have hlo : (1 - ε) * p ^ j.choose 2 ≤
        ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
          (⊤ : SimpleGraph (Fin j)) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ j := by linarith [herr.1]
    have hhi : ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
          (⊤ : SimpleGraph (Fin j)) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ j ≤
        (1 + ε) * p ^ j.choose 2 := by linarith [herr.2]
    have hlo' := (le_div_iff₀ hn_pow_pos).mp hlo
    have hhi' := (div_le_iff₀ hn_pow_pos).mp hhi
    exact ⟨by linarith, by linarith⟩
  have hbad_lt : ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)) bad).toReal < 1 / 4 := by
    simpa [measureReal_def, bad] using hM m hm
  have hcompl_le : ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)) badᶜ).toReal ≤
      ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)) good).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  linarith [one_sub_toReal_le_compl (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)) bad]

/-- **High-probability linear-sized independent set in `pantographSampledGraph`:** for `0 < p < 1`,
for all sufficiently large `n`, with probability greater than `1 / 2` over `n` independent uniform
vertices `v : Fin n → unitInterval`, `pantographSampledGraph p hp0 hp1 v` contains an independent
set of size at least `(1 - p) * n / 2`. -/
theorem eventually_prob_gt_half_indepSet_pantographSampledGraph {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      1 / 2 < ((Measure.pi fun _ : Fin n ↦ (volume : Measure I))
        {v : Fin n → I | ∃ S : Finset (Fin n),
          (pantographSampledGraph p hp0 hp1 v).IsIndepSet (S : Set (Fin n)) ∧
            (1 - p) * (n : ℝ) / 2 ≤ (S.card : ℝ)}).toReal := by
  let b : I := ⟨1 - p, by linarith, by linarith⟩
  let J : Set I := Set.Icc (0 : I) b
  have hindJ := pantographInfiniteGraph_indep_interval hp0 hp1
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  let f : I → ℝ := J.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hJ_meas
  have hf01 : ∀ x : I, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ J <;> simp [f, hx]
  have hf_int : ∫ x : I, f x ∂(volume : Measure I) = 1 - p := by
    rw [integral_indicator_one hJ_meas, hindJ.2.2.2.1]
  let δ : ℝ := (1 - p) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ ^ 2)
  refine eventually_atTop.mpr ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnN : N ≤ n := le_of_max_le_right hn
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let bad : Set (Fin n → I) :=
    {v | δ ≤ |(∑ a : Fin n, f (v a)) / (n : ℝ) - ∫ x : I, f x ∂(volume : Measure I)|}
  let good : Set (Fin n → I) :=
    {v : Fin n → I | ∃ S : Finset (Fin n),
      (pantographSampledGraph p hp0 hp1 v).IsIndepSet (S : Set (Fin n)) ∧
        (1 - p) * (n : ℝ) / 2 ≤ (S.card : ℝ)}
  have hsub : badᶜ ⊆ good := by
    classical
    intro v hv
    let S : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ v a ∈ J
    have hS_ind : (pantographSampledGraph p hp0 hp1 v).IsIndepSet (S : Set (Fin n)) :=
      fun a ha b hb _ hadj ↦ hindJ.2.2.2.2.2 (v a) (Finset.mem_filter.mp ha).2
        (v b) (Finset.mem_filter.mp hb).2 ((pantographSampledGraph_adj hp0 hp1 v a b).mp hadj)
    have hsum_eq : (∑ a : Fin n, f (v a)) = (S.card : ℝ) := by
      have hterm : ∀ a : Fin n, f (v a) = if v a ∈ J then (1 : ℝ) else 0 := fun a ↦ by
        by_cases ha : v a ∈ J <;> simp [f, ha]
      simp_rw [hterm]; rw [Finset.sum_boole]
    have hlt : |(S.card : ℝ) / (n : ℝ) - (1 - p)| < (1 - p) / 2 := by
      have hv' : ¬ (δ ≤ |(∑ a : Fin n, f (v a)) / (n : ℝ) -
          ∫ x : I, f x ∂(volume : Measure I)|) := hv
      rw [hsum_eq, hf_int] at hv'; exact not_le.mp hv'
    have hdiv_gt : (1 - p) / 2 < (S.card : ℝ) / (n : ℝ) := by linarith [(abs_lt.mp hlt).1]
    have hm := (lt_div_iff₀ hnR_pos).mp hdiv_gt
    exact ⟨S, hS_ind, by linarith⟩
  have hdev := TauCeti.measureReal_pi_deviation_le (ν := (volume : Measure I)) (ι := Fin n)
    hf_meas.aemeasurable (ae_of_all _ hf01) hδ
  rw [Fintype.card_fin] at hdev
  have hbad_lt : ((Measure.pi fun _ : Fin n ↦ (volume : Measure I)) bad).toReal < 1 / 4 := by
    rw [← measureReal_def]
    have h1 : 1 < (n : ℝ) * δ ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (hN.trans_le (Nat.cast_le.mpr hnN))
    exact hdev.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hcompl_le : ((Measure.pi fun _ : Fin n ↦ (volume : Measure I)) badᶜ).toReal ≤
      ((Measure.pi fun _ : Fin n ↦ (volume : Measure I)) good).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  linarith [one_sub_toReal_le_compl (Measure.pi fun _ : Fin n ↦ (volume : Measure I)) bad]

/-- If a finite graph `G` on `Fin n` contains at least one labeled copy of `K_k`, then `k ≤ n`. -/
theorem le_card_of_labelledCopyCount_top_pos {k n : ℕ} {G : SimpleGraph (Fin n)}
    (hpos : 0 < G.labelledCopyCount (⊤ : SimpleGraph (Fin k))) : k ≤ n := by
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount] at hpos
  obtain ⟨⟨φ⟩, -⟩ := Nat.card_pos_iff.mp hpos
  simpa using Fintype.card_le_of_injective φ.1 φ.2

/-- **Deterministic finite witness graphs `G_{k, p, ε}(n)`:** for every `0 < p < 1`, `k ≥ 2`, and
`ε > 0`, there exist `n ≥ k` and a deterministic graph `G : SimpleGraph (Fin n)` containing between
`(1 - ε) n^j p^{\binom{j}{2}}` and `(1 + ε) n^j p^{\binom{j}{2}}` labeled copies of `K_j` for every
`2 ≤ j ≤ k` while possessing an independent set of size at least `(1 - p) * n / 2`. -/
theorem exists_deterministic_graph_clique_bounds_and_indepSet {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, k ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ j ∈ Set.Icc 2 k,
        (1 - ε) * (n : ℝ) ^ j * p ^ j.choose 2 ≤
          (G.labelledCopyCount (⊤ : SimpleGraph (Fin j)) : ℝ) ∧
        (G.labelledCopyCount (⊤ : SimpleGraph (Fin j)) : ℝ) ≤
          (1 + ε) * (n : ℝ) ^ j * p ^ j.choose 2) ∧
      ∃ S : Finset (Fin n),
        G.IsIndepSet (S : Set (Fin n)) ∧ (1 - p) * (n : ℝ) / 2 ≤ (S.card : ℝ) := by
  have hevA := eventually_prob_gt_half_clique_counts_pantographSampledGraph hp0 hp1 hk hε
  have hevB := eventually_prob_gt_half_indepSet_pantographSampledGraph hp0 hp1
  obtain ⟨n, ⟨hA, hB⟩, hkn⟩ := ((hevA.and hevB).and (eventually_ge_atTop k)).exists
  set μ := Measure.pi fun _ : Fin n ↦ (volume : Measure I)
  let A : Set (Fin n → I) :=
    {v : Fin n → I | ∀ j ∈ Set.Icc 2 k,
      (1 - ε) * (n : ℝ) ^ j * p ^ j.choose 2 ≤
        ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
          (⊤ : SimpleGraph (Fin j)) : ℝ) ∧
      ((pantographSampledGraph p hp0 hp1 v).labelledCopyCount
        (⊤ : SimpleGraph (Fin j)) : ℝ) ≤
        (1 + ε) * (n : ℝ) ^ j * p ^ j.choose 2}
  let B : Set (Fin n → I) :=
    {v : Fin n → I | ∃ S : Finset (Fin n),
      (pantographSampledGraph p hp0 hp1 v).IsIndepSet (S : Set (Fin n)) ∧
        (1 - p) * (n : ℝ) / 2 ≤ (S.card : ℝ)}
  have hB_meas : MeasurableSet B := measurableSet_sampledGraph_prop hp0 hp1
    (fun G ↦ ∃ S : Finset (Fin n),
      G.IsIndepSet (S : Set (Fin n)) ∧ (1 - p) * (n : ℝ) / 2 ≤ (S.card : ℝ))
  have hsum_eq : (μ (A ∪ B)).toReal + (μ (A ∩ B)).toReal = (μ A).toReal + (μ B).toReal := by
    have h1 := congrArg ENNReal.toReal (measure_union_add_inter A hB_meas (μ := μ))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
  have hunion_le : (μ (A ∪ B)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (measure_ne_top μ Set.univ)
      (measure_mono (Set.subset_univ (A ∪ B)))
  have hinter_pos : 0 < (μ (A ∩ B)).toReal := by linarith
  have hinter_ne : μ (A ∩ B) ≠ 0 := fun h0 ↦ by simp [h0] at hinter_pos
  obtain ⟨v, hvA, hvB⟩ := nonempty_of_measure_ne_zero hinter_ne
  exact ⟨n, hkn, pantographSampledGraph p hp0 hp1 v, hvA, hvB⟩

end SampledGraphs

/-! ### 2. Diagonalization and non-forcing of the family of all cliques -/

section AllCliquesNonForcing

/-- **Simultaneous clique-count and independent-set counterexample sequence:** for every
`0 < p < 1`, there exist a vertex-count sequence `n : ℕ → ℕ` tending to `∞` and a sequence of
graphs `G : ∀ r, SimpleGraph (Fin (n r))` such that `G` has asymptotic labeled copy count
`(1 + o(1)) p ^ j.choose 2 (n r) ^ j` for every clique `K_j` (`j ≥ 2`), every `G r` contains an
independent set of size at least `(1 - p) * (n r) / 2`, and `G` fails `QuasirandomP3` and
`IsPQuasirandomSeq` at density `p`. -/
theorem exists_seq_all_cliques_and_indepSet {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (n : ℕ → ℕ) (G : ∀ r : ℕ, SimpleGraph (Fin (n r))),
      Tendsto n atTop atTop ∧
      (∀ j : ℕ, 2 ≤ j → HasAsymptoticLabelledCopyCount p G (⊤ : SimpleGraph (Fin j))) ∧
      (∀ r : ℕ, ∃ S : Finset (Fin (n r)),
        (G r).IsIndepSet (S : Set (Fin (n r))) ∧
          (1 - p) * (n r : ℝ) / 2 ≤ (S.card : ℝ)) ∧
      ¬ QuasirandomP3 p G ∧
      ¬ IsPQuasirandomSeq p G := by
  have hex := fun r : ℕ ↦ exists_deterministic_graph_clique_bounds_and_indepSet hp0 hp1
    (k := r + 2) (by omega) (ε := 1 / ((r + 2 : ℕ) : ℝ)) (by positivity)
  let n : ℕ → ℕ := fun r ↦ Classical.choose (hex r)
  have hn_ge : ∀ r : ℕ, r + 2 ≤ n r := fun r ↦ (Classical.choose_spec (hex r)).1
  let G : ∀ r : ℕ, SimpleGraph (Fin (n r)) :=
    fun r ↦ Classical.choose (Classical.choose_spec (hex r)).2
  have hG_spec := fun r : ℕ ↦ Classical.choose_spec (Classical.choose_spec (hex r)).2
  have hn_tendsto : Tendsto n atTop atTop := tendsto_atTop_mono hn_ge (tendsto_add_atTop_nat 2)
  have hinv_zero : Tendsto (fun r : ℕ ↦ 1 / ((r + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hcliques : ∀ j : ℕ, 2 ≤ j →
      HasAsymptoticLabelledCopyCount p G (⊤ : SimpleGraph (Fin j)) := by
    intro j hj
    rw [hasAsymptoticLabelledCopyCount_iff, natCard_edgeSet_top_fin, Fintype.card_fin]
    simp only [Fintype.card_fin]
    have hlow : Tendsto (fun r : ℕ ↦ (1 - 1 / ((r + 2 : ℕ) : ℝ)) * p ^ j.choose 2)
        atTop (𝓝 (p ^ j.choose 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_zero).mul_const (p ^ j.choose 2)
    have hhigh : Tendsto (fun r : ℕ ↦ (1 + 1 / ((r + 2 : ℕ) : ℝ)) * p ^ j.choose 2)
        atTop (𝓝 (p ^ j.choose 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero).mul_const (p ^ j.choose 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop j] with r hr
      have hnr_pos : (0 : ℝ) < (n r : ℝ) ^ j :=
        pow_pos (Nat.cast_pos.mpr (by have := hn_ge r; omega)) j
      rw [le_div_iff₀ hnr_pos]
      linarith [((hG_spec r).1 j ⟨hj, by omega⟩).1]
    · filter_upwards [eventually_ge_atTop j] with r hr
      have hnr_pos : (0 : ℝ) < (n r : ℝ) ^ j :=
        pow_pos (Nat.cast_pos.mpr (by have := hn_ge r; omega)) j
      rw [div_le_iff₀ hnr_pos]
      linarith [((hG_spec r).1 j ⟨hj, by omega⟩).2]
  have hind_freq : ∃ᶠ r in atTop, ∃ S : Finset (Fin (n r)),
      (G r).IsIndepSet (S : Set (Fin (n r))) ∧
        ((1 - p) / 2) * (Fintype.card (Fin (n r)) : ℝ) ≤ (S.card : ℝ) := by
    refine Filter.Eventually.frequently (Eventually.of_forall fun r ↦ ?_)
    obtain ⟨S, hS_ind, hS_card⟩ := (hG_spec r).2
    exact ⟨S, hS_ind, by rw [Fintype.card_fin]; linarith⟩
  have hc_pos : 0 < (1 - p) / 2 := by linarith
  have hcard_tendsto : Tendsto (fun r ↦ Fintype.card (Fin (n r))) atTop atTop := by
    simpa using hn_tendsto
  exact ⟨n, G, hn_tendsto, hcliques, fun r ↦ (hG_spec r).2,
    not_quasirandomP3_of_frequently_indepSet hp0 hc_pos hcard_tendsto hind_freq,
    not_isPQuasirandomSeq_of_frequently_indepSet hp0 hp1 hc_pos hind_freq⟩

/-- **The infinite family of all cliques is not forcing at any density `0 < p < 1`:** for every
`0 < p < 1`, `¬ IsForcingAt p allCliquesFamily`. -/
theorem not_isForcingAt_allCliquesFamily {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ IsForcingAt p allCliquesFamily := fun hforc ↦ by
  obtain ⟨n, G, hn, hcliques, -, -, hnotQR⟩ := exists_seq_all_cliques_and_indepSet hp0 hp1
  refine hnotQR (isForcingAt_iff.mp hforc hn G fun F hF ↦ ?_)
  rcases mem_allCliquesFamily_iff.mp hF with ⟨j, hj, rfl⟩
  exact hcliques j hj

/-- **The infinite family of all cliques `𝓚 = {K₂, K₃, …}` is not forcing.** -/
theorem not_isForcing_allCliquesFamily : ¬ IsForcing allCliquesFamily := fun h ↦
  not_isForcingAt_allCliquesFamily (p := 1 / 2) (by norm_num) (by norm_num)
    (isForcing_iff.mp h (1 / 2) (by norm_num) (by norm_num))

end AllCliquesNonForcing

end Papers.arxiv_2101_08173
