module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 Lyuben Lichev, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.LinearCells
public import Papers.arxiv_2103_07325.SprinklingMerger

import Papers.arxiv_2103_07325.ExplorationDomination

/-!
# Quadratic-Sized Open Cells and Two-Round Cell Growth in `piBoxProd`

Formalization of the $k$-th order cell predicates, unified two-round cell-growth engine, and
Lemma 4.6 (`main.tex` lines 405–435) of
Lyuben Lichev, *The giant component after percolation of product graphs* (`arXiv:2103.07325v3`),
proved under standard Lean axioms:

- `HasLargeComponentNeighbors`, `HasPropertyPpk`, `HasPropertyPpkBar`: $k$-th order polynomial
  component-neighbor and disjoint-cell properties ($P_{p,k}$ and $\overline{P}_{p,k}$).
- `bondMeasure_twoRound_bad_le`, `bondMeasure_twoRound_good_ge`, `one_sub_pow_ge_of_prob_ge`,
  `twoRound_hasLargeComponentNeighbors_of_ppkBar`: two-round sprinkling conditioning and
  inductive cell-order boost.
- `bondMeasure_real_hasLargeComponentNeighbors_aksLem3`,
  `bondMeasure_real_hasLargeComponentNeighbors_aksLem3_asymptotic`: Lemma 4.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Finset ENNReal unitInterval

/-! ### 1. Polynomial Neighbor-Component and Disjoint-Cell Predicates -/

section PolynomialCellPredicates

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

/-- Vertex `v` in `piBoxProd G` is adjacent (in `piBoxProd G`) to at least `cNbr * n` vertices
whose open clusters in `(piBoxProd G).bondOpenGraph ω` have cardinality at least `sMin`
(`main.tex` lines 408–409, 440–441). -/
@[nolint defsWithUnderscore]
def HasLargeComponentNeighbors {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (cNbr sMin : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) : Prop :=
  cNbr * (n : ℝ) ≤
    (({u ∈ (piBoxProd G).neighborSet v |
      sMin ≤ (((piBoxProd G).bondCluster ω u).ncard : ℝ)}).ncard : ℝ)

theorem HasLargeComponentNeighbors_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (cNbr sMin : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) :
    HasLargeComponentNeighbors G cNbr sMin ω v =
      (cNbr * (n : ℝ) ≤ (({u ∈ (piBoxProd G).neighborSet v |
        sMin ≤ (((piBoxProd G).bondCluster ω u).ncard : ℝ)}).ncard : ℝ)) := by rfl

/-- `HasLargeComponentNeighbors` is an upper-set event on bond configurations. -/
theorem isUpperSet_hasLargeComponentNeighbors {n : ℕ} {V : Fin n → Type*} [∀ j, Finite (V j)]
    (G : ∀ j, SimpleGraph (V j)) (cNbr sMin : ℝ) (v : ∀ j, V j) :
    IsUpperSet {ω : (piBoxProd G).edgeSet → Bool |
      HasLargeComponentNeighbors G cNbr sMin ω v} := by
  intro ω₁ ω₂ hle h₁; simp only [Set.mem_ofPred_eq, HasLargeComponentNeighbors_def] at h₁ ⊢
  refine h₁.trans (Nat.cast_le.mpr (Set.ncard_le_ncard (fun u ⟨hu, hsz⟩ ↦ ⟨hu, hsz.trans ?_⟩)
    (Set.toFinite _)))
  exact Nat.cast_le.mpr (Set.ncard_le_ncard ((piBoxProd G).bondCluster_mono u hle) (Set.toFinite _))

/-- Downward parameter monotonicity of `HasLargeComponentNeighbors`. -/
theorem hasLargeComponentNeighbors_mono {n : ℕ} {V : Fin n → Type*} [∀ j, Finite (V j)]
    (G : ∀ j, SimpleGraph (V j)) {cNbr cNbr' sMin sMin' : ℝ} (hc : cNbr' ≤ cNbr)
    (hs : sMin' ≤ sMin) {ω : (piBoxProd G).edgeSet → Bool} {v : ∀ j, V j}
    (h : HasLargeComponentNeighbors G cNbr sMin ω v) :
    HasLargeComponentNeighbors G cNbr' sMin' ω v := by
  rw [HasLargeComponentNeighbors_def] at h ⊢
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans
    (h.trans (Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ ⟨hu, hsz⟩ ↦ ⟨hu, hs.trans hsz⟩)
      (Set.toFinite _))))

/-- Property $P_{p, k}$ (`main.tex` lines 449–451): `v` is adjacent in `piBoxProd G` to at least
`a * n` pairwise disjoint connected open cells, each of order at least `b * n ^ k`. -/
@[nolint defsWithUnderscore]
def HasPropertyPpk {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (a b : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) : Prop :=
  ∃ t : ℕ, a * (n : ℝ) ≤ (t : ℝ) ∧
    ∃ cell : Fin t → Set (∀ j, V j),
      (∀ r, (((piBoxProd G).bondOpenGraph ω).induce (cell r)).Connected) ∧
      (Set.univ : Set (Fin t)).PairwiseDisjoint cell ∧
      (∀ r, ∃ u ∈ cell r, (piBoxProd G).Adj v u) ∧
      (∀ r, b * (n : ℝ) ^ k ≤ ((cell r).ncard : ℝ))

theorem HasPropertyPpk_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (a b : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) :
    HasPropertyPpk G k a b ω v = (∃ t : ℕ, a * (n : ℝ) ≤ (t : ℝ) ∧
      ∃ cell : Fin t → Set (∀ j, V j),
        (∀ r, (((piBoxProd G).bondOpenGraph ω).induce (cell r)).Connected) ∧
        (Set.univ : Set (Fin t)).PairwiseDisjoint cell ∧
        (∀ r, ∃ u ∈ cell r, (piBoxProd G).Adj v u) ∧
        (∀ r, b * (n : ℝ) ^ k ≤ ((cell r).ncard : ℝ))) := by rfl

/-- `HasPropertyPpk` is an upper-set event on bond configurations. -/
theorem isUpperSet_hasPropertyPpk {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (a b : ℝ) (v : ∀ j, V j) :
    IsUpperSet {ω : (piBoxProd G).edgeSet → Bool | HasPropertyPpk G k a b ω v} := by
  rintro _ _ hle ⟨t, ht, cell, hconn, hdisj, hadj, hcard⟩
  exact ⟨t, ht, cell, fun r ↦ (hconn r).mono fun _ _ hxy ↦
    (piBoxProd G).bondOpenGraph_mono hle hxy, hdisj, hadj, hcard⟩

/-- Downward parameter monotonicity of `HasPropertyPpk`. -/
theorem hasPropertyPpk_mono {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    {k : ℕ} {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b)
    {ω : (piBoxProd G).edgeSet → Bool} {v : ∀ j, V j}
    (h : HasPropertyPpk G k a b ω v) : HasPropertyPpk G k a' b' ω v := by
  rcases h with ⟨t, ht, cell, hconn, hdisj, hadj, hcard⟩
  exact ⟨t, (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)).trans ht, cell, hconn, hdisj, hadj,
    fun r ↦ (mul_le_mul_of_nonneg_right hb (by positivity)).trans (hcard r)⟩

/-- Equivalence of `HasPropertyPp` with the `k = 1` specialization of `HasPropertyPpk`. -/
theorem hasPropertyPp_iff_hasPropertyPpk_one {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (C : ℕ) (ε c₁ : ℝ) (ω : (piBoxProd G).edgeSet → Bool)
    (v : ∀ j, V j) :
    HasPropertyPp G C ε c₁ ω v ↔
      HasPropertyPpk G 1 (c₁ * ε / (64 * (C : ℝ))) (ε / (8 * (C : ℝ))) ω v := by
  simp only [HasPropertyPp_def, HasPropertyPpk_def, pow_one, div_mul_eq_mul_div]

private lemma cell_subset_bondCluster {W : Type*} {H : SimpleGraph W}
    {ω : H.edgeSet → Bool} {S : Set W} (hconn : ((H.bondOpenGraph ω).induce S).Connected)
    {u : W} (hu : u ∈ S) : S ⊆ H.bondCluster ω u := fun x hx ↦
  (H.mem_bondCluster ω u x).mpr
    ((hconn.preconnected ⟨u, hu⟩ ⟨x, hx⟩).map (Embedding.induce S).toHom)

/-- `HasPropertyPpk` implies `HasLargeComponentNeighbors` with the same neighbor density and
cluster threshold `b * n ^ k`. -/
theorem hasLargeComponentNeighbors_of_hasPropertyPpk {n : ℕ} {V : Fin n → Type*}
    [∀ j, Finite (V j)] (G : ∀ j, SimpleGraph (V j)) {k : ℕ} {a b : ℝ}
    {ω : (piBoxProd G).edgeSet → Bool} {v : ∀ j, V j} (h : HasPropertyPpk G k a b ω v) :
    HasLargeComponentNeighbors G a (b * (n : ℝ) ^ k) ω v := by
  rcases h with ⟨t, ht, cell, hconn, hdisj, hadj, hcard⟩
  choose u hu_mem hu_adj using hadj
  have hu_inj : Function.Injective u := fun r₁ r₂ heq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj (Set.mem_univ r₁) (Set.mem_univ r₂) hne) (hu_mem r₁)
      (heq ▸ hu_mem r₂)
  have hsub : Set.range u ⊆ {w ∈ (piBoxProd G).neighborSet v |
      b * (n : ℝ) ^ k ≤ (((piBoxProd G).bondCluster ω w).ncard : ℝ)} := by
    rintro _ ⟨r, rfl⟩
    exact ⟨((piBoxProd G).mem_neighborSet v (u r)).mpr (hu_adj r), (hcard r).trans (Nat.cast_le.mpr
      (Set.ncard_le_ncard (cell_subset_bondCluster (hconn r) (hu_mem r)) (Set.toFinite _)))⟩
  rw [HasLargeComponentNeighbors_def]
  refine ht.trans (Nat.cast_le.mpr ?_)
  have hrng : (Set.range u).ncard = t := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hu_inj, Set.ncard_univ, Nat.card_fin]
  exact hrng.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- Property $\overline{P}_{p, k}$ (`main.tex` lines 469–471): `v` is adjacent in `piBoxProd G` to
at least `aBar * n` pairwise disjoint connected open cells, each containing at least `mCoef * n`
vertices satisfying `HasPropertyPpk G k aInner bInner ω`. -/
@[nolint defsWithUnderscore]
def HasPropertyPpkBar {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (aBar mCoef aInner bInner : ℝ) (ω : (piBoxProd G).edgeSet → Bool)
    (v : ∀ j, V j) : Prop :=
  ∃ t : ℕ, aBar * (n : ℝ) ≤ (t : ℝ) ∧
    ∃ cell : Fin t → Set (∀ j, V j),
      (∀ r, (((piBoxProd G).bondOpenGraph ω).induce (cell r)).Connected) ∧
      (Set.univ : Set (Fin t)).PairwiseDisjoint cell ∧
      (∀ r, ∃ u ∈ cell r, (piBoxProd G).Adj v u) ∧
      (∀ r, mCoef * (n : ℝ) ≤
        (({u ∈ cell r | HasPropertyPpk G k aInner bInner ω u}).ncard : ℝ))

theorem HasPropertyPpkBar_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (aBar mCoef aInner bInner : ℝ) (ω : (piBoxProd G).edgeSet → Bool)
    (v : ∀ j, V j) :
    HasPropertyPpkBar G k aBar mCoef aInner bInner ω v =
      (∃ t : ℕ, aBar * (n : ℝ) ≤ (t : ℝ) ∧
        ∃ cell : Fin t → Set (∀ j, V j),
          (∀ r, (((piBoxProd G).bondOpenGraph ω).induce (cell r)).Connected) ∧
          (Set.univ : Set (Fin t)).PairwiseDisjoint cell ∧
          (∀ r, ∃ u ∈ cell r, (piBoxProd G).Adj v u) ∧
          (∀ r, mCoef * (n : ℝ) ≤
            (({u ∈ cell r | HasPropertyPpk G k aInner bInner ω u}).ncard : ℝ))) := by rfl

/-- Equivalence of `HasPropertyPpBar` with the `k = 1` specialization of `HasPropertyPpkBar`. -/
theorem hasPropertyPpBar_iff_hasPropertyPpkBar_one {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (C : ℕ) (ε c₁ : ℝ) (ω : (piBoxProd G).edgeSet → Bool)
    (v : ∀ j, V j) :
    HasPropertyPpBar G C ε c₁ ω v ↔
      HasPropertyPpkBar G 1 (c₁ * ε / (64 * (C : ℝ))) (ε / (17 * (C : ℝ)))
        (c₁ * ε / (64 * (C : ℝ))) (ε / (8 * (C : ℝ))) ω v := by
  simp only [HasPropertyPpBar_def, HasPropertyPpkBar_def, hasPropertyPp_iff_hasPropertyPpk_one,
    div_mul_eq_mul_div]

end PolynomialCellPredicates

/-! ### 2. Unified Two-Round Cell-Growth Step and Lemma 4.6 -/

section TwoRoundCellGrowthAndLemma46

universe u

private lemma discreteMeasurableSpace_prod_pi_bool (α β : Type*) [Finite α] [Finite β] :
    DiscreteMeasurableSpace ((α → Bool) × (β → Bool)) := by
  let _ : MeasurableSpace α := ⊤; let _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; let _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (α → Bool) :=
    ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩
  have _ : DiscreteMeasurableSpace (β → Bool) :=
    ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := β) ▸ trivial⟩
  infer_instance

/-- Upper bound on a two-round sprinkling bad event conditioning on `Good₁` in round 1. -/
theorem bondMeasure_twoRound_bad_le {W : Type*} [Finite W] (H : SimpleGraph W)
    {p₁ p : unitInterval} (hp₁p : p₁ ≤ p) (hp₁_lt : (p₁ : ℝ) < 1)
    (Good₁ Bad : Set (H.edgeSet → Bool)) {b₁ b₂ : ℝ} (hb₂ : 0 ≤ b₂)
    (h1 : (H.bondMeasure p₁).real Good₁ᶜ ≤ b₁)
    (h2 : ∀ ω₁ ∈ Good₁, (H.bondMeasure (sprinklingProb p₁ p)).real
      {ω₂ | bondUnion ω₁ ω₂ ∈ Bad} ≤ b₂) :
    (H.bondMeasure p).real Bad ≤ b₁ + b₂ := by
  classical
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  have _ := discreteMeasurableSpace_prod_pi_bool H.edgeSet H.edgeSet
  let P₁ := H.bondMeasure p₁
  rw [← map_bondUnion_bondMeasure (G := H) hp₁p hp₁_lt,
    map_measureReal_apply measurable_bondUnion .of_discrete, measureReal_def,
    Measure.prod_apply .of_discrete]
  have hsec : ∀ ω₁ : H.edgeSet → Bool,
      (H.bondMeasure (sprinklingProb p₁ p))
        (Prod.mk ω₁ ⁻¹' ((fun z : (H.edgeSet → Bool) × (H.edgeSet → Bool) ↦
          bondUnion z.1 z.2) ⁻¹' Bad)) =
        ENNReal.ofReal ((H.bondMeasure (sprinklingProb p₁ p)).real
          {ω₂ | bondUnion ω₁ ω₂ ∈ Bad}) := fun ω₁ ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hpt : ∀ ω₁ : H.edgeSet → Bool,
      (H.bondMeasure (sprinklingProb p₁ p)).real {ω₂ | bondUnion ω₁ ω₂ ∈ Bad} ≤
        Good₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω₁ + b₂ := fun ω₁ ↦ by
    by_cases hω₁ : ω₁ ∈ Good₁
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω₁), zero_add]; exact h2 ω₁ hω₁
    · rw [Set.indicator_of_mem hω₁]
      exact ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        probReal_univ).trans (le_add_of_nonneg_right hb₂)
  have hint := integral_mono (μ := P₁) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite (integrable_const _),
    integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul] at hint
  linarith only [hint, h1]

/-- Lower bound on a two-round sprinkling good event conditioning on `Good₁` in round 1. -/
theorem bondMeasure_twoRound_good_ge {W : Type*} [Finite W] (H : SimpleGraph W)
    {p₁ p : unitInterval} (hp₁p : p₁ ≤ p) (hp₁_lt : (p₁ : ℝ) < 1)
    (Good₁ Good : Set (H.edgeSet → Bool)) {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (h1 : q₁ ≤ (H.bondMeasure p₁).real Good₁)
    (h2 : ∀ ω₁ ∈ Good₁, q₂ ≤ (H.bondMeasure (sprinklingProb p₁ p)).real
      {ω₂ | bondUnion ω₁ ω₂ ∈ Good}) :
    q₁ * q₂ ≤ (H.bondMeasure p).real Good := by
  classical
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  have _ := discreteMeasurableSpace_prod_pi_bool H.edgeSet H.edgeSet
  let P₁ := H.bondMeasure p₁
  rw [← map_bondUnion_bondMeasure (G := H) hp₁p hp₁_lt,
    map_measureReal_apply measurable_bondUnion .of_discrete, measureReal_def,
    Measure.prod_apply .of_discrete]
  have hsec : ∀ ω₁ : H.edgeSet → Bool,
      (H.bondMeasure (sprinklingProb p₁ p))
        (Prod.mk ω₁ ⁻¹' ((fun z : (H.edgeSet → Bool) × (H.edgeSet → Bool) ↦
          bondUnion z.1 z.2) ⁻¹' Good)) =
        ENNReal.ofReal ((H.bondMeasure (sprinklingProb p₁ p)).real
          {ω₂ | bondUnion ω₁ ω₂ ∈ Good}) := fun ω₁ ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hpt : ∀ ω₁ : H.edgeSet → Bool,
      Good₁.indicator (fun _ ↦ q₂) ω₁ ≤
        (H.bondMeasure (sprinklingProb p₁ p)).real {ω₂ | bondUnion ω₁ ω₂ ∈ Good} := fun ω₁ ↦ by
    by_cases hω₁ : ω₁ ∈ Good₁
    · rw [Set.indicator_of_mem hω₁]; exact h2 ω₁ hω₁
    · rw [Set.indicator_of_notMem hω₁]; exact measureReal_nonneg
  have hint := integral_mono (μ := P₁) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_indicator_const _ .of_discrete, smul_eq_mul] at hint
  exact (mul_le_mul_of_nonneg_right h1 hq₂).trans hint

private lemma exists_inj_mem_of_le_ncard {α : Type*} [Finite α] {S : Set α} {m : ℕ}
    (hm : m ≤ S.ncard) : ∃ f : Fin m → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  classical
  let _ := Fintype.ofFinite α
  have hcard : m ≤ S.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  let emb : Fin m ↪ S.toFinset := (Fin.castLEEmb hcard).trans S.toFinset.equivFin.symm.toEmbedding
  exact ⟨fun i ↦ (emb i).1, fun _ _ h ↦ emb.injective (Subtype.ext h),
    fun i ↦ Set.mem_toFinset.mp (emb i).2⟩

private lemma exp_add_linear_exp_le {c B : ℝ} (hc : 0 < c) (hB : 1 ≤ B) {n : ℕ}
    (hn1 : ⌈2 / c⌉₊ ≤ n) (hn2 : ⌈8 * B / c ^ 2⌉₊ ≤ n) :
    Real.exp (-2 * c * (n : ℝ)) + B * (n : ℝ) * Real.exp (-2 * c * (n : ℝ)) ≤
      Real.exp (-c * (n : ℝ)) := by
  have h2c : 2 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) h2c
  have hcn : 2 ≤ c * (n : ℝ) := (div_le_iff₀' hc).mp h2c
  have hc2n : 8 * B ≤ c ^ 2 * (n : ℝ) :=
    (div_le_iff₀' (sq_pos_of_pos hc)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn2))
  have hexp_ge2 : (c * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (n : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) 2
    simpa [Nat.factorial] using h
  have hexp_le : Real.exp (-c * (n : ℝ)) ≤ 2 / (c ^ 2 * (n : ℝ) ^ 2) := by
    have hge : c ^ 2 * (n : ℝ) ^ 2 / 2 ≤ Real.exp (c * (n : ℝ)) := by
      linarith only [hexp_ge2, show (c * (n : ℝ)) ^ 2 / 2 = c ^ 2 * (n : ℝ) ^ 2 / 2 by ring]
    calc Real.exp (-c * (n : ℝ))
        = (Real.exp (c * (n : ℝ)))⁻¹ := by
          rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
      _ ≤ (c ^ 2 * (n : ℝ) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hge
      _ = 2 / (c ^ 2 * (n : ℝ) ^ 2) := by field_simp [hc.ne', hn_pos.ne']
  have h1_2 : Real.exp (-c * (n : ℝ)) ≤ 1 / 2 := by
    have hexp1 := Real.add_one_le_exp (c * (n : ℝ))
    calc Real.exp (-c * (n : ℝ))
        = (Real.exp (c * (n : ℝ)))⁻¹ := by
          rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hcn, hexp1])
      _ = 1 / 2 := by norm_num
  have hBn : B * (n : ℝ) * Real.exp (-c * (n : ℝ)) ≤ 1 / 2 := calc
    B * (n : ℝ) * Real.exp (-c * (n : ℝ))
      ≤ B * (n : ℝ) * (2 / (c ^ 2 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 2 * B / (c ^ 2 * (n : ℝ)) := by field_simp [hc.ne', hn_pos.ne']
    _ ≤ 2 * B / (8 * B) := div_le_div_of_nonneg_left (by positivity) (by positivity) hc2n
    _ = 1 / 4 := by field_simp [(zero_lt_one.trans_le hB).ne']; norm_num
    _ ≤ 1 / 2 := by norm_num
  have hsplit : Real.exp (-2 * c * (n : ℝ)) =
      Real.exp (-c * (n : ℝ)) * Real.exp (-c * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have ht1 : Real.exp (-c * (n : ℝ)) * Real.exp (-c * (n : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (-c * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right h1_2 (Real.exp_pos _).le
  have ht2 : B * (n : ℝ) * (Real.exp (-c * (n : ℝ)) * Real.exp (-c * (n : ℝ))) ≤
      (1 / 2 : ℝ) * Real.exp (-c * (n : ℝ)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBn (Real.exp_pos _).le
  linarith only [ht1, ht2]

/-- Elementary star-opening lower bound `p₀ * a / 2 ≤ 1 - (1 - p)^K` for `p₀ ≤ p`, `a ≤ K`. -/
theorem one_sub_pow_ge_of_prob_ge {p : unitInterval} {p₀ a : ℝ} {K : ℕ}
    (hp₀_nn : 0 ≤ p₀) (hp₀_le1 : p₀ ≤ 1) (hp₀_p : p₀ ≤ (p : ℝ))
    (ha0 : 0 ≤ a) (ha_le : p₀ * (a + 1) ≤ 1) (haK : a ≤ (K : ℝ)) :
    p₀ * a / 2 ≤ 1 - (1 - (p : ℝ)) ^ K := by
  let p_lo : unitInterval := clampedUnitProb p₀
  have hp_lo_coe : (p_lo : ℝ) = p₀ := coe_clampedUnitProb_of_mem ⟨hp₀_nn, hp₀_le1⟩
  let K' : ℕ := ⌈a⌉₊
  have hK'_le : K' ≤ K := Nat.ceil_le.mpr haK
  have hK'_lt : (K' : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
  have hpK' : (p_lo : ℝ) * (K' : ℝ) ≤ 1 := by
    rw [hp_lo_coe]
    exact (mul_le_mul_of_nonneg_left hK'_lt.le hp₀_nn).trans ha_le
  have hlin := mul_div_two_le_one_sub_pow_one_sub p_lo hpK'
  rw [hp_lo_coe] at hlin
  have hpow1 : (1 - (p : ℝ)) ^ K ≤ (1 - (p : ℝ)) ^ K' :=
    pow_le_pow_of_le_one (unitInterval.one_sub_nonneg p) (by linarith [unitInterval.nonneg p])
      hK'_le
  have hpow2 : (1 - (p : ℝ)) ^ K' ≤ (1 - p₀) ^ K' :=
    pow_le_pow_left₀ (unitInterval.one_sub_nonneg p) (by linarith [hp₀_p]) K'
  have hmul_a : p₀ * a / 2 ≤ p₀ * (K' : ℝ) / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil a) hp₀_nn) (by norm_num)
  linarith only [hmul_a, hlin, hpow1, hpow2]

private lemma ncard_neighborSet_piBoxProd_le {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) (v : ∀ j, V j) :
    ((piBoxProd G).neighborSet v).ncard ≤ C * n := by
  rw [ncard_neighborSet_piBoxProd]
  calc ∑ i : Fin n, ((G i).neighborSet (v i)).ncard
      = ∑ i : Fin n, (G i).degree (v i) := by simp only [ncard_neighborSet]
    _ ≤ ∑ _i : Fin n, C :=
        Finset.sum_le_sum fun i _ ↦ ((G i).degree_le_maxDegree (v i)).trans (hmax i)
    _ = C * n := by simp [mul_comm]

private lemma sprinkling_cell_fail_of_ppkBar {n : ℕ} (hn2 : 2 ≤ n) {V : Fin n → Type u}
    [∀ j, Finite (V j)] (G : ∀ j, SimpleGraph (V j))
    {k : ℕ} {mCoef aInner bInner α₀ q_val : ℝ} (hq_pos : 0 < q_val) (hbIn : 0 < bInner)
    (hi₀_ge : α₀ / 2 * (n : ℝ) ≤ ((⌊α₀ * (n : ℝ)⌋₊ : ℕ) : ℝ))
    (him : ⌊α₀ * (n : ℝ)⌋₊ ≤ ⌈mCoef * (n : ℝ)⌉₊)
    (ω₁ : (piBoxProd G).edgeSet → Bool) (p₂ q : unitInterval) (hq_coe : (q : ℝ) = q_val)
    (hq_pow : (q : ℝ) ≤ 1 - (1 - (p₂ : ℝ)) ^ (⌈aInner * (n : ℝ)⌉₊ - 3 * ⌊α₀ * (n : ℝ)⌋₊))
    {vr₀ : ∀ j, V j} {S₀ : Set (∀ j, V j)} (hvr_mem : vr₀ ∈ S₀)
    (hconn_S₀ : (((piBoxProd G).bondOpenGraph ω₁).induce S₀).Connected)
    (hbar_S₀ : mCoef * (n : ℝ) ≤
      (({u ∈ S₀ | HasPropertyPpk G k aInner bInner ω₁ u}).ncard : ℝ)) :
    (((piBoxProd G).bondMeasure p₂).real
      {ω₂ | ((((piBoxProd G).bondCluster (bondUnion ω₁ ω₂) vr₀).ncard : ℝ) <
        (q_val * α₀ * bInner / 8) * (n : ℝ) ^ (k + 1))} ≤
      Real.exp (-(q_val * α₀ / 16) * (n : ℝ))) := by
  let H := piBoxProd G
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℕ := ⌈mCoef * (n : ℝ)⌉₊
  let i₀ : ℕ := ⌊α₀ * (n : ℝ)⌋₊
  let K : ℕ := ⌈aInner * (n : ℝ)⌉₊
  let L : ℕ := ⌈bInner * (n : ℝ) ^ k⌉₊
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨u_r, hu_inj, hu_mem⟩ := exists_inj_mem_of_le_ncard (Nat.ceil_le.mpr hbar_S₀)
  have hu_cell : ∀ i : Fin m, u_r i ∈ S₀ := fun i ↦ (hu_mem i).1
  have hu_ppk : ∀ i : Fin m, HasPropertyPpk G k aInner bInner ω₁ (u_r i) :=
    fun i ↦ (hu_mem i).2
  choose tu htu cellu hconnu hdisju hadju hcardu using hu_ppk
  let idxK : ∀ i : Fin m, Fin K → Fin (tu i) :=
    fun i j ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.ceil_le.mpr (htu i))⟩
  let cells_r : Fin m → Fin K → Set (∀ j, V j) := fun i j ↦ cellu i (idxK i j)
  choose w_r hw_mem hw_adj using fun i j ↦ hadju i (idxK i j)
  have hgr := sprinklingCellGrowth_ge H ω₁ p₂ vr₀ S₀ hvr_mem hconn_S₀ hL_pos him
    u_r hu_inj hu_cell cells_r w_r
    (fun i j₁ _ j₂ _ hne ↦ hdisju i (Set.mem_univ _) (Set.mem_univ _)
      (fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin (tu i) → ℕ) h))))
    (fun i j ↦ ⟨hconnu i (idxK i j), Nat.ceil_le.mpr (hcardu i (idxK i j))⟩)
    (fun i j ↦ ⟨hw_mem i j, hw_adj i j⟩) q hq_pow
  let bNext := q_val * α₀ * bInner / 8
  have hthr : bNext * (n : ℝ) ^ (k + 1) ≤
      (1 / 2 : ℝ) * ((q : ℝ) * (i₀ : ℝ)) * ((L : ℝ) / 2) := by
    rw [hq_coe]
    have hL_ge : bInner * (n : ℝ) ^ k ≤ (L : ℝ) := Nat.le_ceil _
    have hprod1 : (α₀ / 2 * (n : ℝ)) * (bInner * (n : ℝ) ^ k) ≤ (i₀ : ℝ) * (L : ℝ) :=
      mul_le_mul hi₀_ge hL_ge (by positivity) (Nat.cast_nonneg i₀)
    have hprod2 := mul_le_mul_of_nonneg_left hprod1 (show 0 ≤ (1 / 4 : ℝ) * q_val by positivity)
    linarith only [hprod2, show bNext * (n : ℝ) ^ (k + 1) =
      (1 / 4 : ℝ) * q_val * ((α₀ / 2 * (n : ℝ)) * (bInner * (n : ℝ) ^ k)) by
        dsimp [bNext]; rw [pow_succ']; ring,
      show (1 / 2 : ℝ) * (q_val * (i₀ : ℝ)) * ((L : ℝ) / 2) =
        (1 / 4 : ℝ) * q_val * ((i₀ : ℝ) * (L : ℝ)) by ring]
  have hsub_ev : {ω₂ : H.edgeSet → Bool |
      ((H.bondCluster (bondUnion ω₁ ω₂) vr₀).ncard : ℝ) < bNext * (n : ℝ) ^ (k + 1)} ⊆
      ({ω₂ | (1 / 2 : ℝ) * ((q : ℝ) * (i₀ : ℝ)) * ((L : ℝ) / 2) ≤
        ((H.bondCluster (bondUnion ω₁ ω₂) vr₀).ncard : ℝ)})ᶜ :=
    fun _ hlt hge ↦ not_le_of_gt (lt_of_lt_of_le hlt hthr) hge
  have hcompl := measureReal_compl (μ := H.bondMeasure p₂) (s := {ω₂ |
    (1 / 2 : ℝ) * ((q : ℝ) * (i₀ : ℝ)) * ((L : ℝ) / 2) ≤
      ((H.bondCluster (bondUnion ω₁ ω₂) vr₀).ncard : ℝ)}) .of_discrete
  rw [probReal_univ] at hcompl
  have hfail1 : (H.bondMeasure p₂).real
      ({ω₂ | (1 / 2 : ℝ) * ((q : ℝ) * (i₀ : ℝ)) * ((L : ℝ) / 2) ≤
        ((H.bondCluster (bondUnion ω₁ ω₂) vr₀).ncard : ℝ)})ᶜ ≤
      Real.exp (-((q : ℝ) * (i₀ : ℝ)) / 8) := by linarith only [hgr, hcompl]
  have hexp_le : Real.exp (-((q : ℝ) * (i₀ : ℝ)) / 8) ≤
      Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) := Real.exp_le_exp.mpr (by
    rw [hq_coe]
    have hm := mul_le_mul_of_nonneg_left hi₀_ge hq_pos.le
    linarith only [hm])
  exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans (hfail1.trans hexp_le)

private lemma sprinkling_bad_of_hasPropertyPpkBar {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty)
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) (hC1 : 1 ≤ C)
    {k : ℕ} {ε aBar mCoef aInner bInner : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hmCoef : 0 < mCoef)
    (haIn0 : 0 < aInner) (haIn1 : aInner ≤ 1) (hbIn : 0 < bInner)
    (hn2 : 2 ≤ n) (hn_α : ⌈2 / min mCoef (aInner / 6)⌉₊ ≤ n)
    (v : ∀ j, V j) {ω₁ : (piBoxProd G).edgeSet → Bool}
    (hω₁ : HasPropertyPpkBar G k aBar mCoef aInner bInner ω₁ v) :
    let dbar := (piBoxProd G).averageDegree
    let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
    let p := clampedUnitProb ((1 + ε) / dbar)
    let α₀ := min mCoef (aInner / 6)
    let q_val := ε * aInner / (8 * (C : ℝ))
    let bNext := q_val * α₀ * bInner / 8
    ((piBoxProd G).bondMeasure (sprinklingProb p₁ p)).real
      {ω₂ | ¬ HasLargeComponentNeighbors G aBar (bNext * (n : ℝ) ^ (k + 1))
        (bondUnion ω₁ ω₂) v} ≤
      (C : ℝ) * (n : ℝ) * Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) := by
  dsimp only
  let H := piBoxProd G
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let dbar := H.averageDegree
  have hdbar_ge_n : (n : ℝ) ≤ dbar := natCast_le_averageDegree_piBoxProd G hconn hedge
  have hdbar_le_Cn : dbar ≤ (C : ℝ) * (n : ℝ) := averageDegree_piBoxProd_le_mul G hconn hmax
  have hdbar_ge : 1 + ε ≤ dbar := (by linarith only [hε1, hn2_r] : 1 + ε ≤ (n : ℝ)).trans hdbar_ge_n
  let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
  let p := clampedUnitProb ((1 + ε) / dbar)
  let p₂ := sprinklingProb p₁ p
  have hp₁_coe : (p₁ : ℝ) = (1 + ε / 2) / dbar :=
    coe_clampedUnitProb_add_div H (by positivity) (by linarith)
  have hp_coe : (p : ℝ) = (1 + ε) / dbar := coe_clampedUnitProb_add_div H hε0.le hdbar_ge
  have hp₁p : p₁ ≤ p :=
    clampedUnitProb_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hp₁_lt : (p₁ : ℝ) < 1 := by rw [hp₁_coe, div_lt_one (by linarith)]; linarith
  have hp₂_ge : ε / (2 * (C : ℝ) * (n : ℝ)) ≤ (p₂ : ℝ) := by
    have hdiff : ε / (2 * dbar) = (p : ℝ) - (p₁ : ℝ) := by
      rw [hp_coe, hp₁_coe]; field_simp [(by linarith : (0 : ℝ) < dbar).ne']; ring
    exact (div_le_div_of_nonneg_left hε0.le (by linarith) (by linarith only [hdbar_le_Cn])).trans
      (hdiff.trans_le (sub_le_coe_sprinklingProb hp₁p hp₁_lt))
  let α₀ := min mCoef (aInner / 6)
  have hα₀_pos : 0 < α₀ := lt_min hmCoef (by positivity)
  let q_val := ε * aInner / (8 * (C : ℝ))
  have hq_pos : 0 < q_val := by positivity
  have hq_le1 : q_val ≤ 1 := by
    dsimp [q_val]; rw [div_le_one (by positivity)]; nlinarith only [hε0, hε1, haIn0, haIn1, hC1_r]
  let q : unitInterval := clampedUnitProb q_val
  have hq_coe : (q : ℝ) = q_val := coe_clampedUnitProb_of_mem ⟨hq_pos.le, hq_le1⟩
  let bNext := q_val * α₀ * bInner / 8
  rcases hω₁ with ⟨t, ht, cell, hconn_c, hdisj_c, hadj_c, hbar_c⟩
  let t₀ : ℕ := ⌈aBar * (n : ℝ)⌉₊
  have ht₀_le_t : t₀ ≤ t := Nat.ceil_le.mpr ht
  let idx : Fin t₀ → Fin t := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 ht₀_le_t⟩
  choose vr hvr_mem hvr_adj using fun r : Fin t₀ ↦ hadj_c (idx r)
  have hvr_inj : Function.Injective vr := fun r₁ r₂ heq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj_c (Set.mem_univ (idx r₁)) (Set.mem_univ (idx r₂))
      (fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))))
      (hvr_mem r₁) (heq ▸ hvr_mem r₂)
  have ht₀_le_Cn : t₀ ≤ C * n := by
    have hsub : Set.range vr ⊆ H.neighborSet v := by
      rintro _ ⟨r, rfl⟩; exact (H.mem_neighborSet v (vr r)).mpr (hvr_adj r)
    have hrng : (Set.range vr).ncard = t₀ := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hvr_inj, Set.ncard_univ, Nat.card_fin]
    exact (hrng.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))).trans
      (ncard_neighborSet_piBoxProd_le G hmax v)
  have him : ⌊α₀ * (n : ℝ)⌋₊ ≤ ⌈mCoef * (n : ℝ)⌉₊ := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le).trans (Nat.le_ceil _))
  have hi₀_ge : α₀ / 2 * (n : ℝ) ≤ ((⌊α₀ * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
    have h2 : 2 ≤ α₀ * (n : ℝ) := (div_le_iff₀' hα₀_pos).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn_α))
    linarith only [Nat.lt_floor_add_one (α₀ * (n : ℝ)), h2]
  have hK_sub_ge : aInner / 2 * (n : ℝ) ≤
      ((⌈aInner * (n : ℝ)⌉₊ - 3 * ⌊α₀ * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
    have hi₀_le : ((⌊α₀ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ aInner / 6 * (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
    have h3 : 3 * ⌊α₀ * (n : ℝ)⌋₊ ≤ ⌈aInner * (n : ℝ)⌉₊ := by
      exact_mod_cast (show (3 : ℝ) * ((⌊α₀ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (⌈aInner * (n : ℝ)⌉₊ : ℝ) by
        linarith only [hi₀_le, Nat.le_ceil (aInner * (n : ℝ))])
    rw [Nat.cast_sub h3, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hi₀_le, Nat.le_ceil (aInner * (n : ℝ))]
  have hq_pow : (q : ℝ) ≤
      1 - (1 - (p₂ : ℝ)) ^ (⌈aInner * (n : ℝ)⌉₊ - 3 * ⌊α₀ * (n : ℝ)⌋₊) := by
    rw [hq_coe]
    have h1 := one_sub_pow_ge_of_prob_ge (p := p₂) (p₀ := ε / (2 * (C : ℝ) * (n : ℝ)))
      (a := aInner / 2 * (n : ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith only [hε1, hC1_r, hn2_r])) hp₂_ge
      (by positivity) ((by
        have hle : aInner / 2 * (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by nlinarith only [haIn1, hn2_r]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
          ((by field_simp [hn_pos.ne'] : ε / (2 * (C : ℝ) * (n : ℝ)) * (2 * (n : ℝ)) =
            ε / (C : ℝ)).trans_le ((div_le_one hC_pos).mpr (by linarith only [hε1, hC1_r])))))
      hK_sub_ge
    exact (by dsimp [q_val]; field_simp [hC_pos.ne', hn_pos.ne']; ring :
      q_val = ε / (2 * (C : ℝ) * (n : ℝ)) * (aInner / 2 * (n : ℝ)) / 2).trans_le h1
  have hr_fail : ∀ r : Fin t₀, (H.bondMeasure p₂).real
      {ω₂ | (((H.bondCluster (bondUnion ω₁ ω₂) (vr r)).ncard : ℝ) <
        bNext * (n : ℝ) ^ (k + 1))} ≤
      Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) := fun r ↦
    sprinkling_cell_fail_of_ppkBar hn2 G hq_pos hbIn hi₀_ge him ω₁ p₂ q hq_coe hq_pow
      (hvr_mem r) (hconn_c (idx r)) (hbar_c (idx r))
  have hbad_sub : {ω₂ : H.edgeSet → Bool |
      ¬ HasLargeComponentNeighbors G aBar (bNext * (n : ℝ) ^ (k + 1)) (bondUnion ω₁ ω₂) v} ⊆
      ⋃ r ∈ (Finset.univ : Finset (Fin t₀)),
        {ω₂ | ((H.bondCluster (bondUnion ω₁ ω₂) (vr r)).ncard : ℝ) <
          bNext * (n : ℝ) ^ (k + 1)} := by
    intro ω₂ hnot; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
    by_contra hall; push Not at hall; apply hnot
    rw [HasLargeComponentNeighbors_def]
    have hsub_vr : Set.range vr ⊆ {u ∈ H.neighborSet v |
        bNext * (n : ℝ) ^ (k + 1) ≤ ((H.bondCluster (bondUnion ω₁ ω₂) u).ncard : ℝ)} := by
      rintro _ ⟨r, rfl⟩; exact ⟨(H.mem_neighborSet v (vr r)).mpr (hvr_adj r), hall r⟩
    have hrng : (Set.range vr).ncard = t₀ := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hvr_inj, Set.ncard_univ, Nat.card_fin]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hrng.symm.trans_le (Set.ncard_le_ncard hsub_vr
      (Set.toFinite _))))
  calc (H.bondMeasure p₂).real
        {ω₂ | ¬ HasLargeComponentNeighbors G aBar (bNext * (n : ℝ) ^ (k + 1))
          (bondUnion ω₁ ω₂) v}
      ≤ (H.bondMeasure p₂).real (⋃ r ∈ (Finset.univ : Finset (Fin t₀)),
          {ω₂ | ((H.bondCluster (bondUnion ω₁ ω₂) (vr r)).ncard : ℝ) <
            bNext * (n : ℝ) ^ (k + 1)}) := measureReal_mono hbad_sub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ (Finset.univ : Finset (Fin t₀)), (H.bondMeasure p₂).real
          {ω₂ | ((H.bondCluster (bondUnion ω₁ ω₂) (vr r)).ncard : ℝ) <
            bNext * (n : ℝ) ^ (k + 1)} := measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin t₀)), Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) :=
          Finset.sum_le_sum fun r _ ↦ hr_fail r
    _ = (t₀ : ℝ) * Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (C : ℝ) * (n : ℝ) * Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ht₀_le_Cn) (Real.exp_pos _).le

/-- **Unified two-round cell-growth theorem**: if `HasPropertyPpkBar` holds at
`p₁ = (1 + ε / 2) / d̄` with failure probability `≤ exp (-cRate * n)` on a vertex predicate `P_v`,
then `HasLargeComponentNeighbors` of order `(k + 1)` holds for all `p ≥ (1 + ε) / d̄` with
exponentially small failure probability. -/
theorem twoRound_hasLargeComponentNeighbors_of_ppkBar (C k : ℕ)
    {ε aBar mCoef aInner bInner cRate : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (haBar : 0 < aBar) (hmCoef : 0 < mCoef)
    (haIn0 : 0 < aInner) (haIn1 : aInner ≤ 1) (hbIn : 0 < bInner) (hcRate : 0 < cRate)
    {N₁ : ℕ} {δ_deg : ℝ}
    (hbar : ∀ n ≥ N₁, ∀ {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
      (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
      (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
      ∀ (v : ∀ j, V j), (1 - δ_deg) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
        1 - Real.exp (-cRate * (n : ℝ)) ≤
          ((piBoxProd G).bondMeasure
            (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
            {ω₁ | HasPropertyPpkBar G k aBar mCoef aInner bInner ω₁ v}) :
    ∃ cOrd > 0, ∃ cNbr > 0, cNbr ≤ 1 ∧ ∃ cOut > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (p : unitInterval), (1 + ε) / (piBoxProd G).averageDegree ≤ (p : ℝ) →
        ∀ (v : ∀ j, V j),
          (1 - δ_deg) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-cOut * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure p).real
              {ω | HasLargeComponentNeighbors G cNbr (cOrd * (n : ℝ) ^ (k + 1)) ω v} := by
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨1, zero_lt_one, 1, zero_lt_one, le_rfl, 1, zero_lt_one, 1,
      fun n hn _ _ _ G _ _ hedge hmax _ _ _ _ ↦
        False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  let α₀ := min mCoef (aInner / 6)
  have hα₀_pos : 0 < α₀ := lt_min hmCoef (by positivity)
  let q_val := ε * aInner / (8 * (C : ℝ))
  have hq_pos : 0 < q_val := by positivity
  let bNext := q_val * α₀ * bInner / 8
  have hbNext_pos : 0 < bNext := by positivity
  let cNbr := min aBar 1
  have hcNbr_pos : 0 < cNbr := lt_min haBar zero_lt_one
  let cOut := min (cRate / 2) (q_val * α₀ / 32)
  have hcOut_pos : 0 < cOut := lt_min (by positivity) (by positivity)
  let N₀ : ℕ := max N₁ (max 2 (max ⌈2 / α₀⌉₊ (max ⌈2 / cOut⌉₊ ⌈8 * (C : ℝ) / cOut ^ 2⌉₊)))
  refine ⟨bNext, hbNext_pos, cNbr, hcNbr_pos, min_le_right _ _, cOut, hcOut_pos, N₀,
    fun n hn _ _ _ G _ hconn hedge hmax p hp v hv ↦ ?_⟩
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hr1 := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hr1
  have hr2 := (le_max_right _ _).trans hr1
  have hn_α : ⌈2 / α₀⌉₊ ≤ n := (le_max_left _ _).trans hr2
  have hr3 := (le_max_right _ _).trans hr2
  have hn_c1 : ⌈2 / cOut⌉₊ ≤ n := (le_max_left _ _).trans hr3
  have hn_c2 : ⌈8 * (C : ℝ) / cOut ^ 2⌉₊ ≤ n := (le_max_right _ _).trans hr3
  let H := piBoxProd G
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  let dbar := H.averageDegree
  have hdbar_ge_n : (n : ℝ) ≤ dbar := natCast_le_averageDegree_piBoxProd G hconn hedge
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hdbar_ge : 1 + ε ≤ dbar := (by linarith only [hε1, hn2_r] : 1 + ε ≤ (n : ℝ)).trans hdbar_ge_n
  let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
  let p₀ := clampedUnitProb ((1 + ε) / dbar)
  have hp₁_coe : (p₁ : ℝ) = (1 + ε / 2) / dbar :=
    coe_clampedUnitProb_add_div H (by positivity) (by linarith)
  have hp₁p₀ : p₁ ≤ p₀ :=
    clampedUnitProb_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hp₁_lt : (p₁ : ℝ) < 1 := by rw [hp₁_coe, div_lt_one (by linarith)]; linarith
  have hp₀p : p₀ ≤ p := by rw [← clampedUnitProb_coe p]; exact clampedUnitProb_mono hp
  let Good₁ : Set (H.edgeSet → Bool) := {ω₁ | HasPropertyPpkBar G k aBar mCoef aInner bInner ω₁ v}
  let Good₀ : Set (H.edgeSet → Bool) :=
    {ω | HasLargeComponentNeighbors G aBar (bNext * (n : ℝ) ^ (k + 1)) ω v}
  have h1_good := hbar n hn_N₁ G hconn hedge hmax v hv
  have h1_compl : (H.bondMeasure p₁).real Good₁ᶜ ≤ Real.exp (-cRate * (n : ℝ)) := by
    have hc := measureReal_compl (μ := H.bondMeasure p₁) (s := Good₁) .of_discrete
    rw [probReal_univ] at hc; linarith only [h1_good, hc]
  have hbad₀ := bondMeasure_twoRound_bad_le H hp₁p₀ hp₁_lt Good₁ Good₀ᶜ (by positivity) h1_compl
    (fun ω₁ hω₁ ↦ sprinkling_bad_of_hasPropertyPpkBar G hconn hedge hmax hC1 hε0 hε1 hmCoef
      haIn0 haIn1 hbIn hn2 hn_α v hω₁)
  have hcRate_ge : 2 * cOut ≤ cRate := by
    have := min_le_left (cRate / 2) (q_val * α₀ / 32); linarith
  have hqα_ge : 2 * cOut ≤ q_val * α₀ / 16 := by
    have := min_le_right (cRate / 2) (q_val * α₀ / 32); linarith
  have hsum_le : Real.exp (-cRate * (n : ℝ)) +
      (C : ℝ) * (n : ℝ) * Real.exp (-(q_val * α₀ / 16) * (n : ℝ)) ≤
      Real.exp (-cOut * (n : ℝ)) :=
    (add_le_add
      (Real.exp_le_exp.mpr (by nlinarith [hcRate_ge, Nat.cast_nonneg (α := ℝ) n]))
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hqα_ge, Nat.cast_nonneg (α := ℝ) n]))
        (by positivity))).trans (exp_add_linear_exp_le hcOut_pos hC1_r hn_c1 hn_c2)
  have hbad_le := hbad₀.trans hsum_le
  have hcompl₀ := measureReal_compl (μ := H.bondMeasure p₀) (s := Good₀) .of_discrete
  rw [probReal_univ] at hcompl₀
  have hgood₀ : 1 - Real.exp (-cOut * (n : ℝ)) ≤ (H.bondMeasure p₀).real Good₀ := by
    linarith only [hbad_le, hcompl₀]
  have hmono_cNbr : (H.bondMeasure p₀).real Good₀ ≤
      (H.bondMeasure p₀).real
        {ω | HasLargeComponentNeighbors G cNbr (bNext * (n : ℝ) ^ (k + 1)) ω v} :=
    measureReal_mono (fun _ hω ↦ hasLargeComponentNeighbors_mono G (min_le_left aBar 1) le_rfl hω)
      (measure_ne_top _ _)
  exact (hgood₀.trans hmono_cNbr).trans (bondMeasure_real_mono_of_isUpperSet H hp₀p
    (isUpperSet_hasLargeComponentNeighbors G cNbr (bNext * (n : ℝ) ^ (k + 1)) v))

/-- **Lemma 4.6 (`main.tex` lines 407–435)**: for `0 < ε < 1 / 10`, there exist
`c₃ > 0`, `c₄ > 0`, and `N₀` such that for all `n ≥ N₀`, every `p ≥ (1 + ε) / d̄`, and every vertex
`v` with `(1 - ε / 32) d̄ ≤ deg(v)`, `v` has at least `c₃ n` neighbors in open components of order
at least `c₃ ε n^2 / (32 C)` with probability at least `1 - exp (-c₄ n)`. -/
theorem bondMeasure_real_hasLargeComponentNeighbors_aksLem3 (C : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ c₃ > 0, c₃ ≤ 1 ∧ ∃ c₄ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (p : unitInterval), (1 + ε) / (piBoxProd G).averageDegree ≤ (p : ℝ) →
        ∀ (v : ∀ j, V j),
          (1 - ε / 32) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-c₄ * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure p).real
              {ω | HasLargeComponentNeighbors G c₃
                (c₃ * ε * (n : ℝ) ^ 2 / (32 * (C : ℝ))) ω v} := by
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨1, zero_lt_one, le_rfl, 1, zero_lt_one, 1,
      fun n hn _ _ _ G _ _ hedge hmax _ _ _ _ ↦
        False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hε2_pos : 0 < ε / 2 := by positivity
  have hε2_lt : ε / 2 < 1 / 10 := by linarith
  obtain ⟨N₁, hN₁⟩ := bondMeasure_real_hasPropertyPpBar_akmCor2Bar C hε2_pos hε2_lt
  let aBar := aksLem1Const (ε / 2) * (ε / 2) / (64 * (C : ℝ))
  let mCoef := (ε / 2) / (17 * (C : ℝ))
  let bInner := (ε / 2) / (8 * (C : ℝ))
  have haBar_pos : 0 < aBar := by have := aksLem1Const_pos hε2_pos; positivity
  have haBar_le1 : aBar ≤ 1 := by
    dsimp [aBar]; rw [aksLem1Const_def, div_le_one (by positivity)]
    have hε_sq : ε * ε ≤ 1 := by nlinarith only [hε0, hε1]
    nlinarith only [hε_sq, hC1_r]
  obtain ⟨cOrd, hcOrd, cNbr, hcNbr, hcNbr1, c₄, hc₄, N₀, hN₀⟩ :=
    twoRound_hasLargeComponentNeighbors_of_ppkBar C 1 (mCoef := mCoef) (bInner := bInner)
      hε0 hε1 haBar_pos (by positivity) haBar_pos haBar_le1 (by positivity)
      (aksLem2Const_pos hε2_pos hC1)
      (δ_deg := ε / 32) fun n hn _ _ _ G _ hconn hedge hmax v hv ↦ by
        have hv' : (1 - (ε / 2) / 16) * (piBoxProd G).averageDegree ≤
            ((piBoxProd G).degree v : ℝ) := by convert hv using 2; ring
        simpa only [hasPropertyPpBar_iff_hasPropertyPpkBar_one] using
          hN₁ n hn G hconn hedge hmax v hv'
  let c₃ := min cNbr (32 * (C : ℝ) * cOrd / ε)
  have hc₃_pos : 0 < c₃ := lt_min hcNbr (by positivity)
  refine ⟨c₃, hc₃_pos, (min_le_left _ _).trans hcNbr1, c₄, hc₄, N₀,
    fun n hn _ _ _ G _ hconn hedge hmax p hp v hv ↦ ?_⟩
  refine (hN₀ n hn G hconn hedge hmax p hp v hv).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  refine hasLargeComponentNeighbors_mono G (min_le_left _ _) ?_ hω
  have hc₃_ord : c₃ * ε / (32 * (C : ℝ)) ≤ cOrd := by
    rw [div_le_iff₀ (by positivity)]
    have hle : c₃ ≤ 32 * (C : ℝ) * cOrd / ε := min_le_right _ _
    calc c₃ * ε ≤ (32 * (C : ℝ) * cOrd / ε) * ε := mul_le_mul_of_nonneg_right hle hε0.le
      _ = cOrd * (32 * (C : ℝ)) := by field_simp [hε0.ne']
  simpa only [show c₃ * ε * (n : ℝ) ^ 2 / (32 * (C : ℝ)) =
    (c₃ * ε / (32 * (C : ℝ))) * (n : ℝ) ^ 2 by ring] using
    mul_le_mul_of_nonneg_right hc₃_ord (by positivity)

/-- Asymptotic `(c₄ + o(1))` equality-density form of Lemma 4.6. -/
theorem bondMeasure_real_hasLargeComponentNeighbors_aksLem3_asymptotic (C : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ c₃ > 0, ∃ c₄ > 0, ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
          (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
          (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
          ∀ (v : ∀ j, V j),
            (1 - ε / 32) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
            1 - Real.exp (-(c₄ + r n) * (n : ℝ)) ≤
              ((piBoxProd G).bondMeasure
                (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
                {ω | HasLargeComponentNeighbors G c₃
                  (c₃ * ε * (n : ℝ) ^ 2 / (32 * (C : ℝ))) ω v} := by
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ 0, tendsto_const_nhds, 1,
      fun n hn _ _ _ G _ _ hedge hmax _ _ ↦
        False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  obtain ⟨c₃, hc₃, _, c₄, hc₄, N₀, hN₀⟩ :=
    bondMeasure_real_hasLargeComponentNeighbors_aksLem3 C hε0 hε1
  refine ⟨c₃, hc₃, c₄, hc₄, fun _ ↦ 0, tendsto_const_nhds, max N₀ 2,
    fun n hn _ _ _ G _ hconn hedge hmax v hv ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 2).trans hn
  have hdbar_ge : 1 + ε ≤ (piBoxProd G).averageDegree :=
    (by linarith only [hε1, hn2] : 1 + ε ≤ (n : ℝ)).trans
      (natCast_le_averageDegree_piBoxProd G hconn hedge)
  have hp := (coe_clampedUnitProb_add_div (piBoxProd G) hε0.le hdbar_ge).symm.le
  simpa using hN₀ n ((le_max_left N₀ 2).trans hn) G hconn hedge hmax _ hp v hv

end TwoRoundCellGrowthAndLemma46

end Papers.arxiv_2103_07325

end
