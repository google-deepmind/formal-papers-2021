module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.Defs
public import Papers.arxiv_2103_07325.SlicePercolation

import Papers.arxiv_2103_07325.ExplorationDomination

/-!
# Two-Round Adaptive Cell-Growth and Balanced-Cut Sprinkling Merger

Bond-measure stochastic monotonicity, disjoint-edge-block independent factorization, the adaptive
two-round cell-growth engine, and balanced-partition connection bounds for Lyuben Lichev, *The
giant component after percolation of product graphs* (`arXiv:2103.07325v3`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `bondMeasure_real_mono_of_isUpperSet`, `isUpperSet_largestComponentOrder_ge`,
  `largestComponentOrder_bondMeasure_mono`, `bondMeasure_real_biInter_eq_prod`,
  `bondMeasure_real_iInter_eq_prod`, `bondMeasure_real_iInter_compl_eq_prod`,
  `bondMeasure_real_iInter_compl_le_pow`
- `sprinklingCellGrowth`, `exists_disjoint_trimmed_cells`, `sprinklingCellGrowth_ge`
- `bondMeasure_real_not_reachable_case1_le`, `bondMeasure_real_not_reachable_case2_le`

## Source correspondence

`main.tex` (`arXiv:2103.07325v3`), Section 4: Lemma 4.6
and Lemma 4.7 use `sprinklingCellGrowth` and `sprinklingCellGrowth_ge`;
Theorem 1.1(b) uses `bondMeasure_real_not_reachable_case1_le` and
`bondMeasure_real_not_reachable_case2_le`.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Finset ENNReal unitInterval

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (s : Set α) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

/-! ### 1. Bond-Measure Monotonicity -/

/-- Stochastic monotonicity of `H.bondMeasure` for upper sets on finite graphs. -/
theorem bondMeasure_real_mono_of_isUpperSet {W : Type*} [Finite W] (H : SimpleGraph W)
    {q p : unitInterval} (hqp : q ≤ p) {A : Set (H.edgeSet → Bool)} (hA : IsUpperSet A) :
    (H.bondMeasure q).real A ≤ (H.bondMeasure p).real A := by
  rw [bondMeasure_def]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hqp hA (Set.to_countable A).measurableSet

/-- On a finite graph `H`, `{ω | t ≤ (H.bondOpenGraph ω).largestComponentOrder}` is an upper set.
-/
theorem isUpperSet_largestComponentOrder_ge {W : Type*} [Finite W] (H : SimpleGraph W)
    (t : ℝ) :
    IsUpperSet {ω : H.edgeSet → Bool |
      t ≤ ((H.bondOpenGraph ω).largestComponentOrder : ℝ)} := by
  intro _ _ hle hω; simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (Nat.cast_le.mpr (largestComponentOrder_mono (H.bondOpenGraph_mono hle)))

/-- Monotonicity of tail probabilities of `largestComponentOrder` under `H.bondMeasure`. -/
theorem largestComponentOrder_bondMeasure_mono {W : Type*} [Finite W] (H : SimpleGraph W)
    {q p : unitInterval} (hqp : q ≤ p) (t : ℝ) :
    (H.bondMeasure q).real {ω | t ≤ ((H.bondOpenGraph ω).largestComponentOrder : ℝ)} ≤
      (H.bondMeasure p).real {ω | t ≤ ((H.bondOpenGraph ω).largestComponentOrder : ℝ)} :=
  bondMeasure_real_mono_of_isUpperSet H hqp (isUpperSet_largestComponentOrder_ge H t)

/-! ### 2. Disjoint-Edge-Block Independent Factorization -/

/-- Finite intersection of events depending on pairwise disjoint edge blocks `T i` factors as
the product of their probabilities under `H.bondMeasure p`. -/
theorem bondMeasure_real_biInter_eq_prod {W ι : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (T : ι → Set H.edgeSet) (hT : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (Ev : ι → Set (H.edgeSet → Bool))
    (hEv : ∀ i ω₁ ω₂, (T i).domRestrict ω₁ = (T i).domRestrict ω₂ →
      (ω₁ ∈ Ev i ↔ ω₂ ∈ Ev i))
    (s : Finset ι) :
    (H.bondMeasure p).real (⋂ i ∈ s, Ev i) = ∏ i ∈ s, (H.bondMeasure p).real (Ev i) := by
  classical
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    let Ta : Set H.edgeSet := T a; let Ts : Set H.edgeSet := ⋃ i ∈ s, T i
    have _ := discreteMeasurableSpace_pi_bool Ta; have _ := discreteMeasurableSpace_pi_bool Ts
    have hind : IndepFun (fun ω : H.edgeSet → Bool ↦ Ta.domRestrict ω)
        (fun ω : H.edgeSet → Bool ↦ Ts.domRestrict ω) (H.bondMeasure p) := by
      rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact indepFun_domRestrict_bernoulliProdMeasure _
        (Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hT fun h ↦ has (h ▸ hi))
    let ga : (Ta → Bool) → H.edgeSet → Bool := fun z e ↦ if he : e ∈ Ta then z ⟨e, he⟩ else false
    let gs : (Ts → Bool) → H.edgeSet → Bool := fun z e ↦ if he : e ∈ Ts then z ⟨e, he⟩ else false
    let B : Set (H.edgeSet → Bool) := ⋂ i ∈ s, Ev i
    have hA : Ev a = (ga ∘ Ta.domRestrict) ⁻¹' Ev a := by
      ext ω; exact hEv a ω _ (by ext ⟨e, he⟩; simp [ga, show e ∈ Ta from he])
    have hB : B = (gs ∘ Ts.domRestrict) ⁻¹' B := by
      ext ω; simp only [B, Set.mem_preimage, Set.mem_iInter, Function.comp_apply]
      exact forall₂_congr fun i hi ↦ hEv i ω _
        (by ext ⟨e, he⟩; simp [gs, show e ∈ Ts from Set.mem_iUnion₂.mpr ⟨i, hi, he⟩])
    have hmul := (hind.comp (Measurable.of_discrete : Measurable ga)
      (Measurable.of_discrete : Measurable gs)).measure_inter_preimage_eq_mul
      (Ev a) B MeasurableSet.of_discrete MeasurableSet.of_discrete
    rw [← hA, ← hB] at hmul
    rw [Finset.set_biInter_insert, Finset.prod_insert has, ← ih,
      measureReal_def, measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul]

/-- Indexed intersection of events depending on pairwise disjoint edge blocks `T i` factors as
the product of their probabilities under `H.bondMeasure p`. -/
theorem bondMeasure_real_iInter_eq_prod {W ι : Type*} [Finite W] [Fintype ι] (H : SimpleGraph W)
    (p : unitInterval) (T : ι → Set H.edgeSet) (hT : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (Ev : ι → Set (H.edgeSet → Bool))
    (hEv : ∀ i ω₁ ω₂, (T i).domRestrict ω₁ = (T i).domRestrict ω₂ →
      (ω₁ ∈ Ev i ↔ ω₂ ∈ Ev i)) :
    (H.bondMeasure p).real (⋂ i : ι, Ev i) = ∏ i : ι, (H.bondMeasure p).real (Ev i) := by
  simpa only [Finset.mem_univ, iInter_true] using
    bondMeasure_real_biInter_eq_prod H p T hT Ev hEv Finset.univ

/-- Independent failure product: the probability that none of the edge-block events `Ev i` occur
equals `∏ i, (1 - (H.bondMeasure p).real (Ev i))`. -/
theorem bondMeasure_real_iInter_compl_eq_prod {W ι : Type*} [Finite W] [Fintype ι]
    (H : SimpleGraph W) (p : unitInterval) (T : ι → Set H.edgeSet)
    (hT : Pairwise fun i j ↦ Disjoint (T i) (T j)) (Ev : ι → Set (H.edgeSet → Bool))
    (hEv : ∀ i ω₁ ω₂, (T i).domRestrict ω₁ = (T i).domRestrict ω₂ →
      (ω₁ ∈ Ev i ↔ ω₂ ∈ Ev i)) :
    (H.bondMeasure p).real (⋂ i : ι, (Ev i)ᶜ) = ∏ i : ι, (1 - (H.bondMeasure p).real (Ev i)) := by
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  exact (bondMeasure_real_iInter_eq_prod H p T hT (fun i ↦ (Ev i)ᶜ)
    (fun i ω₁ ω₂ h ↦ not_congr (hEv i ω₁ ω₂ h))).trans
    (Finset.prod_congr rfl fun _ _ ↦ probReal_compl_eq_one_sub MeasurableSet.of_discrete)

/-- Uniform exponential failure bound for pairwise disjoint edge-block events. -/
theorem bondMeasure_real_iInter_compl_le_pow {W ι : Type*} [Finite W] [Fintype ι]
    (H : SimpleGraph W) (p : unitInterval) (T : ι → Set H.edgeSet)
    (hT : Pairwise fun i j ↦ Disjoint (T i) (T j)) (Ev : ι → Set (H.edgeSet → Bool))
    (hEv : ∀ i ω₁ ω₂, (T i).domRestrict ω₁ = (T i).domRestrict ω₂ →
      (ω₁ ∈ Ev i ↔ ω₂ ∈ Ev i))
    {q : ℝ} (hq : ∀ i, q ≤ (H.bondMeasure p).real (Ev i)) :
    (H.bondMeasure p).real (⋂ i : ι, (Ev i)ᶜ) ≤ (1 - q) ^ Fintype.card ι := by
  rw [bondMeasure_real_iInter_compl_eq_prod H p T hT Ev hEv]
  exact (Finset.prod_le_prod₀
    (fun i _ ↦ sub_nonneg.mpr (measureReal_le_one_of_prob (H.bondMeasure p) (Ev i)))
    (fun i _ ↦ sub_le_sub_left (hq i) 1)).trans_eq (by simp)

private lemma bondMeasure_real_exists_star_open {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (u : W) {S : Set W} (hS : ∀ x ∈ S, H.Adj u x) :
    (H.bondMeasure p).real
        {ω : H.edgeSet → Bool | ∃ x : W, ∃ hx : x ∈ S,
          ω ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true} =
      1 - (1 - (p : ℝ)) ^ S.ncard := by
  classical
  let _ := Fintype.ofFinite W; have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  let edgeFn : S → H.edgeSet := fun x ↦ ⟨s(u, x.1), H.mem_edgeSet.mpr (hS x.1 x.2)⟩
  have hedgeFn_inj : Function.Injective edgeFn := fun ⟨x₁, _⟩ ⟨x₂, hx₂⟩ heq ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun h ↦ Subtype.ext h.2)
      fun h ↦ False.elim ((hS x₂ hx₂).ne h.1)
  let F : Finset H.edgeSet := Finset.univ.image edgeFn
  let Ev : Set (H.edgeSet → Bool) :=
    {ω | ∃ x : W, ∃ hx : x ∈ S, ω ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true}
  have hEv_compl : Evᶜ = {ω : H.edgeSet → Bool | ∀ e ∈ F, ω e = false} := by
    ext ω; simp only [Ev, F, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_image,
      Finset.mem_univ, true_and, Subtype.exists, not_exists, Bool.not_eq_true]
    exact ⟨fun h _ ⟨x, hx, he⟩ ↦ he ▸ h x hx, fun h x hx ↦ h _ ⟨x, hx, rfl⟩⟩
  rw [show (H.bondMeasure p).real Ev = 1 - (H.bondMeasure p).real Evᶜ by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring,
    hEv_compl, bondMeasure_def, bernoulliHomMeasure_real_forall_false,
    Finset.card_image_of_injective _ hedgeFn_inj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-! ### 3. Adaptive Two-Round Cell-Growth Engine -/

/-- **Adaptive two-round cell-growth engine**: given a seed vertex `v₀` in a connected `ω₁`-cell
`C₀`, `m` vertices `u : Fin m → C₀`, and for each `u i` a disjoint family of `K` connected
`ω₁`-cells of size `L ≥ 1` each adjacent to `u i` in `H`, performing `i₀ ≤ m` sequential adaptive
queries in round 2 yields `(1 / 2) * q * i₀ * (L / 2)` vertices in the `(ω₁ ∪ ω₂)`-cluster of
`v₀` with probability at least `1 - exp (-q * i₀ / 8)`. -/
theorem sprinklingCellGrowth {W : Type*} [Finite W] (H : SimpleGraph W)
    (ω₁ : H.edgeSet → Bool) (p₂ : unitInterval) (v₀ : W) (C₀ : Set W)
    (hv₀ : v₀ ∈ C₀) (hC₀ : ((H.bondOpenGraph ω₁).induce C₀).Connected)
    {m K L i₀ : ℕ} (hL : 1 ≤ L) (him : i₀ ≤ m)
    (u : Fin m → W) (hu_inj : Function.Injective u) (hu_mem : ∀ i, u i ∈ C₀)
    (cells : Fin m → Fin K → Set W) (w : Fin m → Fin K → W)
    (hdisj : ∀ i, (Set.univ : Set (Fin K)).PairwiseDisjoint (cells i))
    (hcells : ∀ i r, ((H.bondOpenGraph ω₁).induce (cells i r)).Connected ∧ (cells i r).ncard = L)
    (hw : ∀ i r, w i r ∈ cells i r ∧ H.Adj (u i) (w i r))
    (q : unitInterval) (hq : (q : ℝ) ≤ 1 - (1 - (p₂ : ℝ)) ^ (K - 3 * i₀)) :
    1 - Real.exp (-((q : ℝ) * (i₀ : ℝ)) / 8) ≤
      (H.bondMeasure p₂).real
        {ω₂ | (1 / 2 : ℝ) * ((q : ℝ) * (i₀ : ℝ)) * ((L : ℝ) / 2) ≤
          ((H.bondCluster (bondUnion ω₁ ω₂) v₀).ncard : ℝ)} := by
  classical
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite H.edgeSet
  let edgeOf (i : Fin m) (r : Fin K) : H.edgeSet := ⟨s(u i, w i r), H.mem_edgeSet.mpr (hw i r).2⟩
  have hedgeOf_inj : ∀ i : Fin m, Function.Injective (edgeOf i) := fun i r₁ r₂ heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, hww⟩ | ⟨huw, _⟩
    · exact by_contra fun hne ↦ Set.disjoint_left.mp
        (hdisj i (Set.mem_univ r₁) (Set.mem_univ r₂) hne) (hw i r₁).1 (hww ▸ (hw i r₂).1)
    · exact False.elim ((hw i r₂).2.ne huw)
  let freshIndices (i : ℕ) (U : Finset W) : Finset (Fin K) :=
    if hi : i < i₀ then
      let i' : Fin m := ⟨i, Nat.lt_of_lt_of_le hi him⟩
      Finset.univ.filter fun r : Fin K ↦
        ((cells i' r).toFinset ∩ U).card < (L + 1) / 2 ∧
          ¬ ∃ j : Fin i, u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_of_lt_of_le hi him).le⟩ ∈
            cells i' r
    else ∅
  let queryBlock (i : ℕ) (U : Finset W) : Finset H.edgeSet :=
    if hi : i < i₀ then (freshIndices i U).image (edgeOf ⟨i, Nat.lt_of_lt_of_le hi him⟩) else ∅
  let step (i : ℕ) (U : Finset W) (ω₂ : H.edgeSet → Bool) : Finset W :=
    if hi : i < i₀ then
      let i' : Fin m := ⟨i, Nat.lt_of_lt_of_le hi him⟩
      let hits := (freshIndices i U).filter fun r ↦ ω₂ (edgeOf i' r) = true
      if hne : hits.Nonempty then U ∪ (cells i' (hits.min' hne)).toFinset else U
    else U
  have hloc : ∀ i < i₀, ∀ U (ωa ωb : H.edgeSet → Bool),
      (∀ e ∈ queryBlock i U, ωa e = ωb e) → step i U ωa = step i U ωb := by
    intro i hi U ωa ωb heq; let i' : Fin m := ⟨i, Nat.lt_of_lt_of_le hi him⟩
    let hitsA := (freshIndices i U).filter fun r ↦ ωa (edgeOf i' r) = true
    let hitsB := (freshIndices i U).filter fun r ↦ ωb (edgeOf i' r) = true
    have hfilt : hitsA = hitsB := Finset.filter_congr fun r hr ↦ by
      rw [heq _ (by dsimp only [queryBlock]; simp only [hi, ↓reduceDIte]
                    exact Finset.mem_image_of_mem _ hr)]
    dsimp only [step]; simp only [hi, ↓reduceDIte]
    change (if h1 : hitsA.Nonempty then U ∪ (cells i' (hitsA.min' h1)).toFinset else U) =
      (if h2 : hitsB.Nonempty then U ∪ (cells i' (hitsB.min' h2)).toFinset else U)
    by_cases h1 : hitsA.Nonempty
    · have h2 : hitsB.Nonempty := hfilt ▸ h1
      simp only [h1, h2, ↓reduceDIte, show hitsA.min' h1 = hitsB.min' h2 by congr 1]
    · have h2 : ¬ hitsB.Nonempty := by rwa [← hfilt]
      simp only [h1, h2, ↓reduceDIte]
  have hrun_inv : ∀ ω₂ i, i ≤ i₀ →
      (adaptiveRun step ∅ i ω₂).card ≤ i * L ∧
      (↑(adaptiveRun step ∅ i ω₂) : Set W) ⊆ H.bondCluster (bondUnion ω₁ ω₂) v₀ ∧
      ((L : ℝ) / 2) * (adaptiveHits step queryBlock ∅ i ω₂ : ℝ) ≤
        ((adaptiveRun step ∅ i ω₂).card : ℝ) := by
    intro ω₂ i hi_le; induction i with
    | zero => simp
    | succ i ih =>
      have hi : i < i₀ := Nat.lt_of_succ_le hi_le
      obtain ⟨ih_card, ih_sub, ih_hits⟩ := ih hi.le
      let U := adaptiveRun step ∅ i ω₂; let i' : Fin m := ⟨i, Nat.lt_of_lt_of_le hi him⟩
      let hits := (freshIndices i U).filter fun r ↦ ω₂ (edgeOf i' r) = true
      have hhit_iff : (∃ e ∈ queryBlock i U, ω₂ e = true) ↔ hits.Nonempty := by
        dsimp only [queryBlock, hits]
        simp only [hi, ↓reduceDIte, Finset.mem_image, Finset.Nonempty, Finset.mem_filter]
        exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hω⟩ ↦ ⟨r, hr, hω⟩, fun ⟨r, hr, hω⟩ ↦ ⟨_, ⟨r, hr, rfl⟩, hω⟩⟩
      rw [adaptiveRun_succ, adaptiveHits_succ]
      have hstep_eq : step i U ω₂ =
          if hne : hits.Nonempty then U ∪ (cells i' (hits.min' hne)).toFinset else U := by
        dsimp only [step, hits, i']; simp only [hi, ↓reduceDIte]
      change (step i U ω₂).card ≤ (i + 1) * L ∧
        (↑(step i U ω₂) : Set W) ⊆ H.bondCluster (bondUnion ω₁ ω₂) v₀ ∧
        ((L : ℝ) / 2) * ((adaptiveHits step queryBlock ∅ i ω₂ +
          if ∃ e ∈ queryBlock i U, ω₂ e = true then 1 else 0 : ℕ) : ℝ) ≤
          ((step i U ω₂).card : ℝ)
      rw [hstep_eq]; by_cases hne : hits.Nonempty
      · have hhit_pos : ∃ e ∈ queryBlock i U, ω₂ e = true := hhit_iff.mpr hne
        simp only [hne, hhit_pos, ↓reduceDIte, ↓reduceIte]
        let r₀ := hits.min' hne; have hr₀_mem : r₀ ∈ hits := Finset.min'_mem hits hne
        have hr₀_open : ω₂ (edgeOf i' r₀) = true := (Finset.mem_filter.mp hr₀_mem).2
        have hC_card : (cells i' r₀).toFinset.card = L := by
          rw [← Set.ncard_eq_toFinset_card', (hcells i' r₀).2]
        have hinter_lt : ((cells i' r₀).toFinset ∩ U).card < (L + 1) / 2 := by
          have hr₀_fresh := (Finset.mem_filter.mp hr₀_mem).1
          dsimp only [freshIndices] at hr₀_fresh; simp only [hi, ↓reduceDIte] at hr₀_fresh
          exact (Finset.mem_filter.mp hr₀_fresh).2.1
        have hU_card : U.card ≤ i * L := ih_card
        refine ⟨(Finset.card_union_le U _).trans (by rw [hC_card, Nat.add_mul, one_mul]; omega),
          ?_, ?_⟩
        · rw [Finset.coe_union, Set.union_subset_iff]
          refine ⟨ih_sub, fun z hz ↦ ?_⟩; rw [Finset.mem_coe, Set.mem_toFinset] at hz
          have huw : (H.bondOpenGraph (bondUnion ω₁ ω₂)).Adj (u i') (w i' r₀) := by
            rw [bondOpenGraph_adj]; refine ⟨(hw i' r₀).2, ?_⟩
            change bondUnion ω₁ ω₂ (edgeOf i' r₀) = true; simp [bondUnion_apply, hr₀_open]
          exact ((((hC₀.preconnected ⟨v₀, hv₀⟩ ⟨u i', hu_mem i'⟩).map
            (Embedding.induce C₀).toHom).mono (H.bondOpenGraph_mono
            (le_bondUnion_left ω₁ ω₂))).trans huw.reachable).trans
            ((((hcells i' r₀).1.preconnected ⟨w i' r₀, (hw i' r₀).1⟩ ⟨z, hz⟩).map
              (Embedding.induce (cells i' r₀)).toHom).mono
              (H.bondOpenGraph_mono (le_bondUnion_left ω₁ ω₂)))
        · have hadd_inter := Finset.card_union_add_card_inter U (cells i' r₀).toFinset
          rw [Finset.inter_comm, hC_card] at hadd_inter
          have hmul_nat : L + 2 * U.card ≤ 2 * (U ∪ (cells i' r₀).toFinset).card := by omega
          have hmul_R : (L : ℝ) + 2 * (U.card : ℝ) ≤
              2 * ((U ∪ (cells i' r₀).toFinset).card : ℝ) := by exact_mod_cast hmul_nat
          push_cast; linarith
      · have hhit_neg : ¬ ∃ e ∈ queryBlock i U, ω₂ e = true := mt hhit_iff.mp hne
        simp only [hne, hhit_neg, ↓reduceDIte, ↓reduceIte]
        exact ⟨ih_card.trans (Nat.mul_le_mul_right L (Nat.le_succ i)), ih_sub,
          by simpa using ih_hits⟩
  have hcard : ∀ i < i₀, ∀ ω₂,
      K - 3 * i₀ ≤ (queryBlock i (adaptiveRun step ∅ i ω₂)).card := by
    intro i hi ω₂
    let U := adaptiveRun step ∅ i ω₂; let i' : Fin m := ⟨i, Nat.lt_of_lt_of_le hi him⟩
    dsimp only [queryBlock]; simp only [hi, ↓reduceDIte]
    rw [Finset.card_image_of_injective _ (hedgeOf_inj i')]
    let bad₁ : Finset (Fin K) :=
      Finset.univ.filter fun r : Fin K ↦ (L + 1) / 2 ≤ ((cells i' r).toFinset ∩ U).card
    let bad₂ : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦
      ∃ j : Fin i, u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_of_lt_of_le hi him).le⟩ ∈ cells i' r
    have hU_card : U.card ≤ i * L := (hrun_inv ω₂ i hi.le).1
    have hsum : bad₁.card * ((L + 1) / 2) ≤ i * L := calc
      bad₁.card * ((L + 1) / 2) = ∑ _r ∈ bad₁, ((L + 1) / 2) := by simp
      _ ≤ ∑ r ∈ bad₁, ((cells i' r).toFinset ∩ U).card :=
        Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2
      _ = (bad₁.biUnion fun r ↦ (cells i' r).toFinset ∩ U).card :=
        (Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          rw [Finset.mem_inter, Set.mem_toFinset] at hx₁ hx₂
          exact Set.disjoint_left.mp (hdisj i' (Set.mem_univ r₁) (Set.mem_univ r₂) hne)
            hx₁.1 hx₂.1).symm
      _ ≤ U.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
      _ ≤ i * L := hU_card
    have hbad₁_le : bad₁.card ≤ 2 * i := Nat.le_of_mul_le_mul_right
      (hsum.trans ((Nat.mul_le_mul_left i (by omega : L ≤ 2 * ((L + 1) / 2))).trans_eq
        (by ring))) (by omega)
    have hbad₂_le : bad₂.card ≤ i := by
      have hex : ∀ r : bad₂, ∃ j : Fin i,
          u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_of_lt_of_le hi him).le⟩ ∈ cells i' r.1 :=
        fun r ↦ (Finset.mem_filter.mp r.2).2
      let jOf : bad₂ → Fin i := fun r ↦ Classical.choose (hex r)
      have hjOf : ∀ r : bad₂,
          u ⟨(jOf r).1, Nat.lt_of_lt_of_le (jOf r).2 (Nat.lt_of_lt_of_le hi him).le⟩ ∈
            cells i' r.1 := fun r ↦ Classical.choose_spec (hex r)
      have hinj : Function.Injective jOf := fun r₁ r₂ heq ↦ Subtype.ext <| by_contra fun hne ↦
        Set.disjoint_left.mp (hdisj i' (Set.mem_univ r₁.1) (Set.mem_univ r₂.1) hne)
          (congrArg (fun j : Fin i ↦ u ⟨j.1, Nat.lt_of_lt_of_le j.2
            (Nat.lt_of_lt_of_le hi him).le⟩) heq ▸ hjOf r₁) (hjOf r₂)
      exact (Fintype.card_coe bad₂).symm.trans_le
        ((Fintype.card_le_of_injective jOf hinj).trans_eq (Fintype.card_fin i))
    have hcompl_sub : Finset.univ \ (bad₁ ∪ bad₂) ⊆ freshIndices i U := fun r hr ↦ by
      simp only [bad₁, bad₂, freshIndices, hi, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_union, Finset.mem_filter, not_or, not_le] at hr ⊢; exact hr
    have hsub_u : (Finset.univ \ (bad₁ ∪ bad₂)).card = K - (bad₁ ∪ bad₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    exact (Nat.sub_le_sub_left ((Finset.card_union_le bad₁ bad₂).trans (by omega)) K).trans
      (hsub_u ▸ Finset.card_le_card hcompl_sub)
  have hdisj_q : ∀ i < i₀, ∀ j < i, ∀ ω₂,
      Disjoint (queryBlock i (adaptiveRun step ∅ i ω₂) : Set H.edgeSet)
        (queryBlock j (adaptiveRun step ∅ j ω₂) : Set H.edgeSet) := by
    intro i hi j hj ω₂; rw [Finset.disjoint_coe, Finset.disjoint_left]; intro e hei hej
    dsimp only [queryBlock] at hei hej
    simp only [hi, hj.trans hi, ↓reduceDIte, Finset.mem_image] at hei hej
    rcases hei with ⟨rᵢ, hrᵢ, rfl⟩; rcases hej with ⟨rⱼ, _, he_eq⟩
    let i' : Fin m := ⟨i, Nat.lt_of_lt_of_le hi him⟩
    let j' : Fin m := ⟨j, Nat.lt_of_lt_of_le (hj.trans hi) him⟩
    have hu_in_e : u j' ∈ (edgeOf i' rᵢ : Sym2 W) := by rw [← he_eq]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hu_in_e with hu_eq | hw_eq
    · exact (fun h ↦ by have : j = i := congrArg Fin.val h; omega) (hu_inj hu_eq)
    · dsimp only [freshIndices] at hrᵢ; simp only [hi, ↓reduceDIte, Finset.mem_filter] at hrᵢ
      exact hrᵢ.2.2 ⟨⟨j, hj⟩, hw_eq ▸ (hw i' rᵢ).1⟩
  have hdom := one_sub_exp_div_two_mul_le_bernoulliHomMeasure_adaptiveHits_gt
    queryBlock queryBlock step ∅ p₂ q hq (fun _ _ _ ↦ Finset.Subset.refl _) hcard hdisj_q hloc
  rw [← bondMeasure_def] at hdom
  refine hdom.trans (measureReal_mono fun ω₂ hω₂ ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω₂ ⊢
  obtain ⟨_, hsub_c, hhits_c⟩ := hrun_inv ω₂ i₀ le_rfl
  have hncard_ge : ((adaptiveRun step ∅ i₀ ω₂).card : ℝ) ≤
      ((H.bondCluster (bondUnion ω₁ ω₂) v₀).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub_c (Set.toFinite _))
  have hmul := mul_le_mul_of_nonneg_right hω₂.le (by positivity : 0 ≤ (L : ℝ) / 2)
  rw [mul_comm ((adaptiveHits step queryBlock ∅ i₀ ω₂ : ℝ)) ((L : ℝ) / 2)] at hmul
  exact hmul.trans (hhits_c.trans hncard_ge)

/-- Trims each connected cell of size `≥ L ≥ 1` down to size `L` containing `w i r`. -/
theorem exists_disjoint_trimmed_cells {W : Type*} [Finite W] (H : SimpleGraph W)
    {m K L : ℕ} (hL : 1 ≤ L) (cells : Fin m → Fin K → Set W) (w : Fin m → Fin K → W)
    (hdisj : ∀ i, (Set.univ : Set (Fin K)).PairwiseDisjoint (cells i))
    (hcells : ∀ i r, (H.induce (cells i r)).Connected ∧ L ≤ (cells i r).ncard)
    (hw : ∀ i r, w i r ∈ cells i r) :
    ∃ cells' : Fin m → Fin K → Set W,
      (∀ i r, cells' i r ⊆ cells i r) ∧
      (∀ i, (Set.univ : Set (Fin K)).PairwiseDisjoint (cells' i)) ∧
      (∀ i r, (H.induce (cells' i r)).Connected ∧ (cells' i r).ncard = L) ∧
      (∀ i r, w i r ∈ cells' i r) := by
  have hex : ∀ i r, ∃ S' : Set W, S' ⊆ cells i r ∧ w i r ∈ S' ∧ S'.ncard = L ∧
      (H.induce S').Connected := fun i r ↦
    let ⟨S', h1, h2, h3, h4, _⟩ :=
      exists_connected_subset_ncard_eq_and_dist_le H (hcells i r).1 (hw i r) hL (hcells i r).2
    ⟨S', h1, h2, h3, h4⟩
  exact ⟨fun i r ↦ (hex i r).choose, fun i r ↦ (hex i r).choose_spec.1,
    fun i r₁ hr₁ r₂ hr₂ hne ↦
      (hdisj i hr₁ hr₂ hne).mono (hex i r₁).choose_spec.1 (hex i r₂).choose_spec.1,
    fun i r ↦ ⟨(hex i r).choose_spec.2.2.2, (hex i r).choose_spec.2.2.1⟩,
    fun i r ↦ (hex i r).choose_spec.2.1⟩

/-- Trimmed version of `sprinklingCellGrowth` assuming only `L ≤ (cells i r).ncard`. -/
theorem sprinklingCellGrowth_ge {W : Type*} [Finite W] (H : SimpleGraph W)
    (ω₁ : H.edgeSet → Bool) (p₂ : unitInterval) (v₀ : W) (C₀ : Set W)
    (hv₀ : v₀ ∈ C₀) (hC₀ : ((H.bondOpenGraph ω₁).induce C₀).Connected)
    {m K L i₀ : ℕ} (hL : 1 ≤ L) (him : i₀ ≤ m)
    (u : Fin m → W) (hu_inj : Function.Injective u) (hu_mem : ∀ i, u i ∈ C₀)
    (cells : Fin m → Fin K → Set W) (w : Fin m → Fin K → W)
    (hdisj : ∀ i, (Set.univ : Set (Fin K)).PairwiseDisjoint (cells i))
    (hcells : ∀ i r, ((H.bondOpenGraph ω₁).induce (cells i r)).Connected ∧ L ≤ (cells i r).ncard)
    (hw : ∀ i r, w i r ∈ cells i r ∧ H.Adj (u i) (w i r))
    (q : unitInterval) (hq : (q : ℝ) ≤ 1 - (1 - (p₂ : ℝ)) ^ (K - 3 * i₀)) :
    1 - Real.exp (-((q : ℝ) * (i₀ : ℝ)) / 8) ≤
      (H.bondMeasure p₂).real
        {ω₂ | (1 / 2 : ℝ) * ((q : ℝ) * (i₀ : ℝ)) * ((L : ℝ) / 2) ≤
          ((H.bondCluster (bondUnion ω₁ ω₂) v₀).ncard : ℝ)} := by
  obtain ⟨cells', _, hdisj', hcells', hw'⟩ := exists_disjoint_trimmed_cells
    (H.bondOpenGraph ω₁) hL cells w hdisj hcells (fun i r ↦ (hw i r).1)
  exact sprinklingCellGrowth H ω₁ p₂ v₀ C₀ hv₀ hC₀ hL him u hu_inj hu_mem cells' w
    hdisj' hcells' (fun i r ↦ ⟨hw' i r, (hw i r).2⟩) q hq

/-! ### 4. Two-Round Balanced-Partition Connection Bounds -/

private lemma reachable_via_open_edge {W : Type*} {H : SimpleGraph W}
    (ω₁ ω₂ : H.edgeSet → Bool) {u v : W} (huv : H.Adj u v)
    (hopen : ω₂ ⟨s(u, v), H.mem_edgeSet.mpr huv⟩ = true) :
    (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable u v :=
  Adj.reachable ⟨huv, by simp [bondUnion_apply, hopen]⟩

private lemma one_sub_pow_mono (p : unitInterval) {a b : ℕ} (hab : a ≤ b) :
    1 - (1 - (p : ℝ)) ^ a ≤ 1 - (1 - (p : ℝ)) ^ b :=
  sub_le_sub_left (pow_le_pow_of_le_one (unitInterval.one_sub_nonneg p)
    (by linarith [unitInterval.nonneg p]) hab) 1

private lemma neighborSet_inter_union_eq_right {W : Type*} {H : SimpleGraph W}
    {u : W} {A B : Set W} (hu : u ∉ H.setClosedNeighborSet A) :
    H.neighborSet u ∩ (A ∪ B) = H.neighborSet u ∩ B := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_union, H.mem_neighborSet]
  exact ⟨fun ⟨h, hy⟩ ↦ ⟨h, hy.elim (fun ha ↦ False.elim (hu
    ((H.mem_setClosedNeighborSet A u).mpr (Or.inr ⟨y, ha, h.symm⟩)))) id⟩,
    fun ⟨h, hb⟩ ↦ ⟨h, Or.inr hb⟩⟩

private lemma domRestrict_singleton_iff {W : Type*} {H : SimpleGraph W} (e : H.edgeSet)
    {ωa ωb : H.edgeSet → Bool}
    (h : ({e} : Set H.edgeSet).domRestrict ωa = ({e} : Set H.edgeSet).domRestrict ωb) :
    ωa e = true ↔ ωb e = true := by
  simpa [Set.domRestrict_apply] using congrArg (· = true) (congrFun h ⟨e, Set.mem_singleton e⟩)

private lemma domRestrict_star_iff {W : Type*} {H : SimpleGraph W} (u : W) {S : Set W}
    (hS : ∀ x ∈ S, H.Adj u x) {ωa ωb : H.edgeSet → Bool}
    (h : ({e : H.edgeSet | ∃ x ∈ S, (e : Sym2 W) = s(u, x)}).domRestrict ωa =
      ({e : H.edgeSet | ∃ x ∈ S, (e : Sym2 W) = s(u, x)}).domRestrict ωb) :
    (∃ x : W, ∃ hx : x ∈ S, ωa ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true) ↔
      (∃ x : W, ∃ hx : x ∈ S, ωb ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true) :=
  exists_congr fun x ↦ exists_congr fun hx ↦ by
    have heq := congrFun h ⟨⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩, ⟨x, hx, rfl⟩⟩
    simpa [Set.domRestrict_apply] using congrArg (· = true) heq

private lemma disjoint_singleton_star {W : Type*} {H : SimpleGraph W} {u v : W}
    (huv : H.Adj u v) {S : Set W} (hv : v ∉ S) :
    Disjoint ({⟨s(u, v), H.mem_edgeSet.mpr huv⟩} : Set H.edgeSet)
      {e : H.edgeSet | ∃ x ∈ S, (e : Sym2 W) = s(u, x)} := by
  rw [Set.disjoint_singleton_left]; rintro ⟨x, hx, heq⟩
  exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hv (h.2 ▸ hx)) fun h ↦ huv.ne h.2.symm

private lemma bondMeasure_real_bridge_one_star {W : Type*} [Finite W] (H : SimpleGraph W)
    (p₂ : unitInterval) (u y : W) (hy_adj : H.Adj u y) {S : Set W}
    (hS : ∀ x ∈ S, H.Adj u x) (hy_not : y ∉ S) :
    (H.bondMeasure p₂).real
        {ω₂ | ω₂ ⟨s(u, y), H.mem_edgeSet.mpr hy_adj⟩ = true ∧
          ∃ x : W, ∃ hx : x ∈ S, ω₂ ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true} =
      (1 - (1 - (p₂ : ℝ)) ^ S.ncard) * (p₂ : ℝ) := by
  let B₁ : Set H.edgeSet := {⟨s(u, y), H.mem_edgeSet.mpr hy_adj⟩}
  let B₂ : Set H.edgeSet := {e | ∃ x ∈ S, (e : Sym2 W) = s(u, x)}
  let A₁ : Set (H.edgeSet → Bool) := {ω₂ | ω₂ ⟨s(u, y), H.mem_edgeSet.mpr hy_adj⟩ = true}
  let A₂ : Set (H.edgeSet → Bool) :=
    {ω₂ | ∃ x : W, ∃ hx : x ∈ S, ω₂ ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true}
  have hB : Disjoint B₁ B₂ := disjoint_singleton_star hy_adj hy_not
  have hprod := bondMeasure_real_iInter_eq_prod H p₂ (fun b : Bool ↦ if b then B₁ else B₂)
    (fun b₁ b₂ hne ↦ by
      cases b₁ <;> cases b₂ <;> first | exact absurd rfl hne | exact hB | exact hB.symm)
    (fun b : Bool ↦ if b then A₁ else A₂) fun b ↦ by
      cases b
      · exact fun _ _ h ↦ domRestrict_star_iff u hS h
      · exact fun _ _ h ↦ domRestrict_singleton_iff _ h
  rw [show (⋂ b : Bool, if b then A₁ else A₂) = A₁ ∩ A₂ by
      ext ω; simp only [Set.mem_iInter, Bool.forall_bool, ite_true, ite_false, Bool.false_eq_true,
        Set.mem_inter_iff]; exact and_comm,
    Fintype.prod_bool] at hprod
  simp only [ite_true, ite_false, Bool.false_eq_true] at hprod
  change (H.bondMeasure p₂).real (A₁ ∩ A₂) = _
  rw [hprod, show (H.bondMeasure p₂).real A₁ = (p₂ : ℝ) by
      rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true],
    bondMeasure_real_exists_star_open H p₂ u hS, mul_comm]

private lemma bondMeasure_real_bridge_two_stars {W : Type*} [Finite W] (H : SimpleGraph W)
    (p₂ : unitInterval) {u v : W} (huv : H.Adj u v) {S₂ S₁ : Set W}
    (hS₂ : ∀ y ∈ S₂, H.Adj u y) (hS₁ : ∀ x ∈ S₁, H.Adj v x)
    (hu_not : u ∉ S₁) (hv_not : v ∉ S₂) :
    (H.bondMeasure p₂).real
        {ω₂ | ω₂ ⟨s(u, v), H.mem_edgeSet.mpr huv⟩ = true ∧
          (∃ y : W, ∃ hy : y ∈ S₂, ω₂ ⟨s(u, y), H.mem_edgeSet.mpr (hS₂ y hy)⟩ = true) ∧
          (∃ x : W, ∃ hx : x ∈ S₁, ω₂ ⟨s(v, x), H.mem_edgeSet.mpr (hS₁ x hx)⟩ = true)} =
      (p₂ : ℝ) * ((1 - (1 - (p₂ : ℝ)) ^ S₂.ncard) * (1 - (1 - (p₂ : ℝ)) ^ S₁.ncard)) := by
  let B₀ : Set H.edgeSet := {⟨s(u, v), H.mem_edgeSet.mpr huv⟩}
  let B₂ : Set H.edgeSet := {e | ∃ y ∈ S₂, (e : Sym2 W) = s(u, y)}
  let B₁ : Set H.edgeSet := {e | ∃ x ∈ S₁, (e : Sym2 W) = s(v, x)}
  let A₀ : Set (H.edgeSet → Bool) := {ω₂ | ω₂ ⟨s(u, v), H.mem_edgeSet.mpr huv⟩ = true}
  let A₂ : Set (H.edgeSet → Bool) :=
    {ω₂ | ∃ y : W, ∃ hy : y ∈ S₂, ω₂ ⟨s(u, y), H.mem_edgeSet.mpr (hS₂ y hy)⟩ = true}
  let A₁ : Set (H.edgeSet → Bool) :=
    {ω₂ | ∃ x : W, ∃ hx : x ∈ S₁, ω₂ ⟨s(v, x), H.mem_edgeSet.mpr (hS₁ x hx)⟩ = true}
  have h02 : Disjoint B₀ B₂ := disjoint_singleton_star huv hv_not
  have h01 : Disjoint B₀ B₁ := by
    rw [show B₀ = {⟨s(v, u), H.mem_edgeSet.mpr huv.symm⟩} by simp [B₀, Sym2.eq_swap]]
    exact disjoint_singleton_star huv.symm hu_not
  have h21 : Disjoint B₂ B₁ := by
    rw [Set.disjoint_left]; rintro f ⟨y, _, hfy⟩ ⟨x, hx, hfx⟩
    exact (Sym2.eq_iff.mp (hfy.symm.trans hfx)).elim
      (fun h ↦ huv.ne h.1) fun h ↦ hu_not (h.1 ▸ hx)
  let Ts : Fin 3 → Set H.edgeSet := ![B₀, B₂, B₁]
  let As : Fin 3 → Set (H.edgeSet → Bool) := ![A₀, A₂, A₁]
  have hprod := bondMeasure_real_iInter_eq_prod H p₂ Ts (fun i j hne ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hne | exact h02 | exact h01 | exact h02.symm
      | exact h21 | exact h01.symm | exact h21.symm) As fun i _ _ h ↦ by
    fin_cases i
    · exact domRestrict_singleton_iff _ h
    · exact domRestrict_star_iff u hS₂ h
    · exact domRestrict_star_iff v hS₁ h
  rw [show (⋂ i : Fin 3, As i) = A₀ ∩ (A₂ ∩ A₁) by
      ext ω; simp only [Set.mem_iInter, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Set.mem_inter_iff, As],
    Fin.prod_univ_three] at hprod
  change (H.bondMeasure p₂).real (A₀ ∩ (A₂ ∩ A₁)) = _
  rw [hprod, show As 0 = A₀ from rfl, show As 1 = A₂ from rfl, show As 2 = A₁ from rfl,
    mul_assoc, show (H.bondMeasure p₂).real A₀ = (p₂ : ℝ) by
      rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true],
    bondMeasure_real_exists_star_open H p₂ u hS₂,
    bondMeasure_real_exists_star_open H p₂ v hS₁]

private lemma not_reachable_case1_side {W : Type*} [Finite W] (H : SimpleGraph W)
    (ω₁ : H.edgeSet → Bool) (p₂ : unitInterval) {A B T_sub : Set W}
    (hdisj : Disjoint A B) (hsub : T_sub ⊆ A ∩ H.setClosedNeighborSet B) (q₀ : ℝ)
    (hq₀ : q₀ ≤ (p₂ : ℝ)) :
    (H.bondMeasure p₂).real
        {ω₂ | ¬ ∃ x ∈ A, ∃ y ∈ B, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ≤
      (1 - q₀) ^ T_sub.ncard := by
  classical
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite H.edgeSet
  have hex : ∀ w : T_sub, ∃ y ∈ B, H.Adj w.1 y := fun ⟨w, hw⟩ ↦
    ((H.mem_setClosedNeighborSet B w).mp (hsub hw).2).elim
      (fun h ↦ False.elim (Set.disjoint_left.mp hdisj (hsub hw).1 h))
      fun ⟨y, hy, hyw⟩ ↦ ⟨y, hy, hyw.symm⟩
  let yOf : T_sub → W := fun w ↦ Classical.choose (hex w)
  have hyOf : ∀ w : T_sub, yOf w ∈ B ∧ H.Adj w.1 (yOf w) := fun w ↦ Classical.choose_spec (hex w)
  let eOf : T_sub → H.edgeSet := fun w ↦ ⟨s(w.1, yOf w), H.mem_edgeSet.mpr (hyOf w).2⟩
  let Ev : T_sub → Set (H.edgeSet → Bool) := fun w ↦ {ω₂ | ω₂ (eOf w) = true}
  have hT : Pairwise fun w₁ w₂ ↦ Disjoint ({eOf w₁} : Set H.edgeSet) {eOf w₂} := fun w₁ w₂ hne ↦
    Set.disjoint_singleton.mpr fun heq ↦ hne <| Subtype.ext <|
      (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun h ↦ h.1)
        fun h ↦ False.elim (Set.disjoint_left.mp hdisj (hsub w₁.2).1 (h.1 ▸ (hyOf w₂).1))
  have hsub_fail : {ω₂ | ¬ ∃ x ∈ A, ∃ y ∈ B, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ⊆
      ⋂ w : T_sub, (Ev w)ᶜ := fun ω₂ hω₂ ↦ Set.mem_iInter.mpr fun w hopen ↦
    hω₂ ⟨w.1, (hsub w.2).1, yOf w, (hyOf w).1, reachable_via_open_edge ω₁ ω₂ (hyOf w).2 hopen⟩
  exact ((measureReal_mono hsub_fail).trans
    (bondMeasure_real_iInter_compl_le_pow H p₂ (fun w ↦ {eOf w}) hT Ev
      (fun w _ _ h ↦ domRestrict_singleton_iff (eOf w) h) fun w ↦ by
        change q₀ ≤ (H.bondMeasure p₂).real {ω₂ | ω₂ (eOf w) = true}
        rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
        exact hq₀)).trans_eq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])

private lemma not_reachable_case1_outside {W : Type*} [Finite W] (H : SimpleGraph W)
    (ω₁ : H.edgeSet → Bool) (p₂ : unitInterval) {V₁ V₂ S : Set W}
    (hdisj : Disjoint V₁ V₂) (hS : S ⊆ H.setClosedNeighborSet V₁ ∩ H.setClosedNeighborSet V₂)
    {M : ℕ} (hS_deg : ∀ w ∈ S \ (V₁ ∪ V₂), M ≤ (H.neighborSet w ∩ (V₁ ∪ V₂)).ncard) :
    (H.bondMeasure p₂).real
        {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ≤
      (1 - (1 - (1 - (p₂ : ℝ)) ^ (M / 2)) * (p₂ : ℝ)) ^ (S \ (V₁ ∪ V₂)).ncard := by
  classical
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite H.edgeSet
  set q₀ : ℝ := (1 - (1 - (p₂ : ℝ)) ^ (M / 2)) * (p₂ : ℝ)
  have hp0 : 0 ≤ (p₂ : ℝ) := unitInterval.nonneg p₂
  let S₃ := S \ (V₁ ∪ V₂)
  have hex₁ : ∀ w : S₃, ∃ x ∈ V₁, H.Adj w.1 x := fun w ↦
    ((H.mem_setClosedNeighborSet V₁ w.1).mp (hS w.2.1).1).elim
      (fun h ↦ False.elim (w.2.2 (Or.inl h))) fun ⟨x, hx, hxw⟩ ↦ ⟨x, hx, hxw.symm⟩
  have hex₂ : ∀ w : S₃, ∃ y ∈ V₂, H.Adj w.1 y := fun w ↦
    ((H.mem_setClosedNeighborSet V₂ w.1).mp (hS w.2.1).2).elim
      (fun h ↦ False.elim (w.2.2 (Or.inr h))) fun ⟨y, hy, hyw⟩ ↦ ⟨y, hy, hyw.symm⟩
  let hasHalf : S₃ → Prop := fun w ↦ M / 2 ≤ (H.neighborSet w.1 ∩ V₁).ncard
  let xOf : S₃ → W := fun w ↦ Classical.choose (hex₁ w)
  let yOf : S₃ → W := fun w ↦ Classical.choose (hex₂ w)
  have hxOf : ∀ w : S₃, xOf w ∈ V₁ ∧ H.Adj w.1 (xOf w) := fun w ↦ Classical.choose_spec (hex₁ w)
  have hyOf : ∀ w : S₃, yOf w ∈ V₂ ∧ H.Adj w.1 (yOf w) := fun w ↦ Classical.choose_spec (hex₂ w)
  let T : S₃ → Set H.edgeSet := fun w ↦ {e | ∃ z ∈ V₁ ∪ V₂, (e : Sym2 W) = s(w.1, z)}
  let Ev : S₃ → Set (H.edgeSet → Bool) := fun w ↦
    if hasHalf w then
      {ω₂ | ω₂ ⟨s(w.1, yOf w), H.mem_edgeSet.mpr (hyOf w).2⟩ = true ∧
        ∃ x : W, ∃ hx : x ∈ H.neighborSet w.1 ∩ V₁,
          ω₂ ⟨s(w.1, x), H.mem_edgeSet.mpr ((H.mem_neighborSet w.1 x).mp hx.1)⟩ = true}
    else
      {ω₂ | ω₂ ⟨s(w.1, xOf w), H.mem_edgeSet.mpr (hxOf w).2⟩ = true ∧
        ∃ y : W, ∃ hy : y ∈ H.neighborSet w.1 ∩ V₂,
          ω₂ ⟨s(w.1, y), H.mem_edgeSet.mpr ((H.mem_neighborSet w.1 y).mp hy.1)⟩ = true}
  have hT : Pairwise fun w₁ w₂ ↦ Disjoint (T w₁) (T w₂) := fun w₁ w₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro e ⟨z₁, _, he₁⟩ ⟨z₂, hz₂, he₂⟩
    exact (Sym2.eq_iff.mp (he₁.symm.trans he₂)).elim
      (fun h ↦ hne (Subtype.ext h.1)) fun h ↦ w₁.2.2 (h.1 ▸ hz₂)
  have hEv : ∀ w ωa ωb, (T w).domRestrict ωa = (T w).domRestrict ωb →
      (ωa ∈ Ev w ↔ ωb ∈ Ev w) := fun w ωa ωb h ↦ by
    have hpt : ∀ (z : W) (hz : z ∈ V₁ ∪ V₂) (hadj : H.Adj w.1 z),
        ωa ⟨s(w.1, z), H.mem_edgeSet.mpr hadj⟩ = ωb ⟨s(w.1, z), H.mem_edgeSet.mpr hadj⟩ :=
      fun z hz hadj ↦ congrFun h ⟨⟨s(w.1, z), H.mem_edgeSet.mpr hadj⟩, ⟨z, hz, rfl⟩⟩
    dsimp only [Ev]; split_ifs
    · exact and_congr (by rw [hpt _ (Or.inr (hyOf w).1) (hyOf w).2]) (exists_congr fun x ↦
        exists_congr fun hx ↦ by rw [hpt x (Or.inl hx.2) ((H.mem_neighborSet w.1 x).mp hx.1)])
    · exact and_congr (by rw [hpt _ (Or.inl (hxOf w).1) (hxOf w).2]) (exists_congr fun y ↦
        exists_congr fun hy ↦ by rw [hpt y (Or.inr hy.2) ((H.mem_neighborSet w.1 y).mp hy.1)])
  have hsub_fail :
      {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ⊆
        ⋂ w : S₃, (Ev w)ᶜ := fun ω₂ hω₂ ↦ Set.mem_iInter.mpr fun w hωw ↦ by
    dsimp only [Ev] at hωw; split_ifs at hωw
    · rcases hωw with ⟨hopen_y, x, hx, hopen_x⟩
      exact hω₂ ⟨x, hx.2, yOf w, (hyOf w).1, (reachable_via_open_edge ω₁ ω₂
        ((H.mem_neighborSet w.1 x).mp hx.1) hopen_x).symm.trans
        (reachable_via_open_edge ω₁ ω₂ (hyOf w).2 hopen_y)⟩
    · rcases hωw with ⟨hopen_x, y, hy, hopen_y⟩
      exact hω₂ ⟨xOf w, (hxOf w).1, y, hy.2, (reachable_via_open_edge ω₁ ω₂ (hxOf w).2
        hopen_x).symm.trans (reachable_via_open_edge ω₁ ω₂
          ((H.mem_neighborSet w.1 y).mp hy.1) hopen_y)⟩
  have hprob_ev : ∀ w : S₃, q₀ ≤ (H.bondMeasure p₂).real (Ev w) := fun w ↦ by
    have hsum_deg : M ≤ (H.neighborSet w.1 ∩ V₁).ncard + (H.neighborSet w.1 ∩ V₂).ncard := by
      rw [← Set.ncard_union_eq (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left]
      exact hS_deg w.1 w.2
    dsimp only [Ev]; split_ifs with hhalf
    · rw [bondMeasure_real_bridge_one_star H p₂ w.1 (yOf w) (hyOf w).2
        (S := H.neighborSet w.1 ∩ V₁) (fun x hx ↦ (H.mem_neighborSet w.1 x).mp hx.1)
        (fun hy ↦ Set.disjoint_right.mp hdisj (hyOf w).1 hy.2)]
      exact mul_le_mul_of_nonneg_right (one_sub_pow_mono p₂ hhalf) hp0
    · rw [bondMeasure_real_bridge_one_star H p₂ w.1 (xOf w) (hxOf w).2
        (S := H.neighborSet w.1 ∩ V₂) (fun y hy ↦ (H.mem_neighborSet w.1 y).mp hy.1)
        (fun hx ↦ Set.disjoint_left.mp hdisj (hxOf w).1 hx.2)]
      exact mul_le_mul_of_nonneg_right (one_sub_pow_mono p₂ (by omega)) hp0
  exact ((measureReal_mono hsub_fail).trans
    (bondMeasure_real_iInter_compl_le_pow H p₂ T hT Ev hEv hprob_ev)).trans_eq
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])

/-- **Balanced-partition connection bound (Case 1)**: when `S ⊆ N_H[V₁] ∩ N_H[V₂]` consists of
vertices outside `V₁ ∪ V₂` having at least `M` neighbors in `V₁ ∪ V₂` (together with vertices in
`S ∩ V₁` and `S ∩ V₂`), failing to connect `V₁` to `V₂` under `ω₁ ∪ ω₂` has probability at most
`(1 - (1 - (1 - p₂)^(M / 2)) * p₂)^(S.ncard / 3)`. -/
theorem bondMeasure_real_not_reachable_case1_le {W : Type*} [Finite W] (H : SimpleGraph W)
    (ω₁ : H.edgeSet → Bool) (p₂ : unitInterval) {V₁ V₂ S : Set W}
    (hdisj : Disjoint V₁ V₂)
    (hS : S ⊆ H.setClosedNeighborSet V₁ ∩ H.setClosedNeighborSet V₂)
    {M : ℕ} (hS_deg : ∀ w ∈ S \ (V₁ ∪ V₂), M ≤ (H.neighborSet w ∩ (V₁ ∪ V₂)).ncard) :
    (H.bondMeasure p₂).real
        {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ≤
      (1 - (1 - (1 - (p₂ : ℝ)) ^ (M / 2)) * (p₂ : ℝ)) ^ (S.ncard / 3) := by
  classical
  set q₀ : ℝ := (1 - (1 - (p₂ : ℝ)) ^ (M / 2)) * (p₂ : ℝ)
  have hp0 : 0 ≤ (p₂ : ℝ) := unitInterval.nonneg p₂
  have hpow_le : (1 - (p₂ : ℝ)) ^ (M / 2) ≤ 1 :=
    pow_le_one₀ (unitInterval.one_sub_nonneg p₂) (by linarith)
  have hpow_nn : 0 ≤ (1 - (p₂ : ℝ)) ^ (M / 2) := pow_nonneg (unitInterval.one_sub_nonneg p₂) _
  have hq₀_le_p : q₀ ≤ (p₂ : ℝ) := mul_le_of_le_one_left hp0 (by linarith)
  have h1q₀_nn : 0 ≤ 1 - q₀ := by nlinarith [unitInterval.le_one p₂]
  have h1q₀_le : 1 - q₀ ≤ 1 := by nlinarith
  let S₁ : Set W := S ∩ V₁; let S₂ : Set W := S ∩ V₂; let S₃ : Set W := S \ (V₁ ∪ V₂)
  have hS_card_le : S.ncard ≤ S₁.ncard + S₂.ncard + S₃.ncard :=
    (Set.ncard_le_ncard (fun w hw ↦ if hw1 : w ∈ V₁ then Or.inl (Or.inl ⟨hw, hw1⟩) else
      if hw2 : w ∈ V₂ then Or.inl (Or.inr ⟨hw, hw2⟩) else Or.inr ⟨hw, (·.elim hw1 hw2)⟩)
      (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le S₁ S₂) _))
  have hpiece₁ := not_reachable_case1_side H ω₁ p₂ (T_sub := S₁)
    hdisj (fun _ hw ↦ ⟨hw.2, (hS hw.1).2⟩) q₀ hq₀_le_p
  have hpiece₂ : (H.bondMeasure p₂).real
      {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ≤
      (1 - q₀) ^ S₂.ncard := by
    rw [show {ω₂ : H.edgeSet → Bool |
        ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} =
      {ω₂ : H.edgeSet → Bool |
        ¬ ∃ y ∈ V₂, ∃ x ∈ V₁, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable y x} by
      ext ω₂; simp only [Set.mem_ofPred_eq, not_iff_not]
      exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, hxy.symm⟩,
        fun ⟨y, hy, x, hx, hyx⟩ ↦ ⟨x, hx, y, hy, hyx.symm⟩⟩]
    exact not_reachable_case1_side H ω₁ p₂ (T_sub := S₂)
      hdisj.symm (fun _ hw ↦ ⟨hw.2, (hS hw.1).1⟩) q₀ hq₀_le_p
  have hpiece₃ := not_reachable_case1_outside H ω₁ p₂ hdisj hS hS_deg
  rcases (by omega : S.ncard / 3 ≤ S₁.ncard ∨ S.ncard / 3 ≤ S₂.ncard ∨
      S.ncard / 3 ≤ S₃.ncard) with h1 | h2 | h3
  exacts [hpiece₁.trans (pow_le_pow_of_le_one h1q₀_nn h1q₀_le h1),
    hpiece₂.trans (pow_le_pow_of_le_one h1q₀_nn h1q₀_le h2),
    hpiece₃.trans (pow_le_pow_of_le_one h1q₀_nn h1q₀_le h3)]

/-- **Balanced-partition connection bound (Case 2)**: given a pairwise vertex-disjoint matching
`E₀` of edges `s(u, v)` with `u ∈ extNeighborSet H V₂ \ N_H[V₁]` and `v ∉ N_H[V₂]`, each having
at least `M` neighbors in `V₁ ∪ V₂`, failing to connect `V₁` to `V₂` under `ω₁ ∪ ω₂` has
probability at most `(1 - (1 - (1 - p₂)^M)^2 * p₂)^E₀.ncard`. -/
theorem bondMeasure_real_not_reachable_case2_le {W : Type*} [Finite W] (H : SimpleGraph W)
    (ω₁ : H.edgeSet → Bool) (p₂ : unitInterval) {V₁ V₂ : Set W}
    {M : ℕ} {E₀ : Set H.edgeSet}
    (hE₀_disj : ∀ e₁ ∈ E₀, ∀ e₂ ∈ E₀, e₁ ≠ e₂ →
      ∀ z : W, z ∈ (e₁ : Sym2 W) → z ∉ (e₂ : Sym2 W))
    (hE₀ : ∀ e ∈ E₀, ∃ u v : W, (e : Sym2 W) = s(u, v) ∧
      u ∈ extNeighborSet H V₂ ∧ u ∉ H.setClosedNeighborSet V₁ ∧
      v ∉ H.setClosedNeighborSet V₂ ∧
      M ≤ (H.neighborSet u ∩ (V₁ ∪ V₂)).ncard ∧
      M ≤ (H.neighborSet v ∩ (V₁ ∪ V₂)).ncard) :
    (H.bondMeasure p₂).real
        {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ≤
      (1 - (1 - (1 - (p₂ : ℝ)) ^ M) ^ 2 * (p₂ : ℝ)) ^ E₀.ncard := by
  classical
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite H.edgeSet
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · rw [pow_zero, sub_self, sq, mul_zero, zero_mul, sub_zero, one_pow]
    exact measureReal_le_one_of_prob _ _
  set r₀ : ℝ := 1 - (1 - (p₂ : ℝ)) ^ M; set q₀ : ℝ := r₀ ^ 2 * (p₂ : ℝ)
  have hp0 : 0 ≤ (p₂ : ℝ) := unitInterval.nonneg p₂
  have hpow_nn : 0 ≤ (1 - (p₂ : ℝ)) ^ M := pow_nonneg (unitInterval.one_sub_nonneg p₂) M
  have hr₀_nn : 0 ≤ r₀ :=
    sub_nonneg.mpr (pow_le_one₀ (unitInterval.one_sub_nonneg p₂) (by linarith))
  have hr₀_sq_le : r₀ ^ 2 ≤ r₀ := by nlinarith [show r₀ ≤ 1 by dsimp [r₀]; linarith]
  let uOf : E₀ → W := fun e ↦ Classical.choose (hE₀ e.1 e.2)
  let vOf : E₀ → W := fun e ↦ Classical.choose (Classical.choose_spec (hE₀ e.1 e.2))
  have hspec : ∀ e : E₀, (e.1 : Sym2 W) = s(uOf e, vOf e) ∧
      uOf e ∈ extNeighborSet H V₂ ∧ uOf e ∉ H.setClosedNeighborSet V₁ ∧
      vOf e ∉ H.setClosedNeighborSet V₂ ∧
      M ≤ (H.neighborSet (uOf e) ∩ (V₁ ∪ V₂)).ncard ∧
      M ≤ (H.neighborSet (vOf e) ∩ (V₁ ∪ V₂)).ncard :=
    fun e ↦ Classical.choose_spec (Classical.choose_spec (hE₀ e.1 e.2))
  have hu_not_V1 : ∀ e : E₀, uOf e ∉ V₁ :=
    fun e h ↦ (hspec e).2.2.1 (subset_setClosedNeighborSet H V₁ h)
  have hv_not_V2 : ∀ e : E₀, vOf e ∉ V₂ :=
    fun e h ↦ (hspec e).2.2.2.1 (subset_setClosedNeighborSet H V₂ h)
  have huv_adj : ∀ e : E₀, H.Adj (uOf e) (vOf e) :=
    fun e ↦ H.mem_edgeSet.mp ((hspec e).1 ▸ e.1.2)
  let Eu : E₀ → Set H.edgeSet :=
    fun e ↦ {f | ∃ y ∈ H.neighborSet (uOf e) ∩ V₂, (f : Sym2 W) = s(uOf e, y)}
  let Ev_side : E₀ → Set H.edgeSet := fun e ↦ if vOf e ∈ V₁ then ∅
    else {f | ∃ x ∈ H.neighborSet (vOf e) ∩ V₁, (f : Sym2 W) = s(vOf e, x)}
  have hEv_side_mem : ∀ {e f}, f ∈ Ev_side e →
      vOf e ∉ V₁ ∧ ∃ x ∈ H.neighborSet (vOf e) ∩ V₁, (f : Sym2 W) = s(vOf e, x) := by
    intro e f hf; dsimp only [Ev_side] at hf
    split_ifs at hf with hv; exacts [False.elim hf, ⟨hv, hf⟩]
  let T : E₀ → Set H.edgeSet := fun e ↦ insert e.1 (Eu e ∪ Ev_side e)
  have hT_form : ∀ e f, f ∈ T e → (f : Sym2 W) = (e.1 : Sym2 W) ∨ ∃ a b : W,
      (f : Sym2 W) = s(a, b) ∧ a ∈ (e.1 : Sym2 W) ∧ a ∉ V₁ ∪ V₂ ∧ b ∈ V₁ ∪ V₂ := by
    intro e f hf; rcases Set.mem_insert_iff.mp hf with rfl | (⟨y, hy, hfy⟩ | hfv)
    · exact Or.inl rfl
    · exact Or.inr ⟨uOf e, y, hfy, (hspec e).1 ▸ Sym2.mem_mk_left _ _,
        fun h ↦ h.elim (hu_not_V1 e) ((mem_extNeighborSet H V₂ (uOf e)).mp (hspec e).2.1).1,
        Or.inr hy.2⟩
    · obtain ⟨hv₁, x, hx, hfx⟩ := hEv_side_mem hfv
      exact Or.inr ⟨vOf e, x, hfx, (hspec e).1 ▸ Sym2.mem_mk_right _ _,
        fun h ↦ h.elim hv₁ (hv_not_V2 e), Or.inl hx.2⟩
  have hT : Pairwise fun e₁ e₂ ↦ Disjoint (T e₁) (T e₂) := fun e₁ e₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro f hf₁ hf₂
    have hdisj_e : ∀ z : W, z ∈ (e₁.1 : Sym2 W) → z ∉ (e₂.1 : Sym2 W) :=
      hE₀_disj e₁.1 e₁.2 e₂.1 e₂.2 (fun h ↦ hne (Subtype.ext h))
    rcases hT_form e₁ f hf₁ with hf₁_eq | ⟨a₁, b₁, hf₁_s, ha₁e, ha₁_out, _⟩
    · rcases hT_form e₂ f hf₂ with hf₂_eq | ⟨a₂, _, hf₂_s, ha₂e, _, _⟩
      · exact hdisj_e (uOf e₁) ((hspec e₁).1 ▸ Sym2.mem_mk_left _ _)
          (hf₂_eq ▸ hf₁_eq ▸ (hspec e₁).1 ▸ Sym2.mem_mk_left _ _)
      · exact hdisj_e a₂ (hf₁_eq ▸ hf₂_s ▸ Sym2.mem_mk_left _ _) ha₂e
    · rcases hT_form e₂ f hf₂ with hf₂_eq | ⟨a₂, b₂, hf₂_s, ha₂e, _, hb₂_in⟩
      · exact hdisj_e a₁ ha₁e (hf₂_eq ▸ hf₁_s ▸ Sym2.mem_mk_left _ _)
      · exact (Sym2.eq_iff.mp (hf₁_s.symm.trans hf₂_s)).elim
          (fun h ↦ hdisj_e a₁ ha₁e (h.1 ▸ ha₂e)) fun h ↦ ha₁_out (h.1 ▸ hb₂_in)
  let A₀ (e : E₀) : Set (H.edgeSet → Bool) := {ω₂ | ω₂ e.1 = true}
  let Au (e : E₀) : Set (H.edgeSet → Bool) :=
    {ω₂ | ∃ y : W, ∃ hy : y ∈ H.neighborSet (uOf e) ∩ V₂,
      ω₂ ⟨s(uOf e, y), H.mem_edgeSet.mpr ((H.mem_neighborSet _ _).mp hy.1)⟩ = true}
  let Av (e : E₀) : Set (H.edgeSet → Bool) :=
    {ω₂ | ∃ x : W, ∃ hx : x ∈ H.neighborSet (vOf e) ∩ V₁,
      ω₂ ⟨s(vOf e, x), H.mem_edgeSet.mpr ((H.mem_neighborSet _ _).mp hx.1)⟩ = true}
  let Ev : E₀ → Set (H.edgeSet → Bool) := fun e ↦
    if vOf e ∈ V₁ then A₀ e ∩ Au e else A₀ e ∩ (Au e ∩ Av e)
  have hEv : ∀ e ωa ωb, (T e).domRestrict ωa = (T e).domRestrict ωb →
      (ωa ∈ Ev e ↔ ωb ∈ Ev e) := fun e ωa ωb h ↦ by
    have hpt : ∀ f ∈ T e, ωa f = ωb f := fun f hf ↦ congrFun h ⟨f, hf⟩
    have hA₀ : ωa ∈ A₀ e ↔ ωb ∈ A₀ e :=
      Iff.of_eq (congrArg (· = true) (hpt e.1 (Set.mem_insert _ _)))
    have hAu : ωa ∈ Au e ↔ ωb ∈ Au e := exists_congr fun y ↦ exists_congr fun hy ↦
      Iff.of_eq (congrArg (· = true) (hpt _ (Set.mem_insert_of_mem _ (Or.inl ⟨y, hy, rfl⟩))))
    dsimp only [Ev]; split_ifs with hv₁
    · exact and_congr hA₀ hAu
    · exact and_congr hA₀ (and_congr hAu (exists_congr fun x ↦ exists_congr fun hx ↦
        Iff.of_eq (congrArg (· = true) (hpt _ (Set.mem_insert_of_mem _ (Or.inr (by
          dsimp only [Ev_side]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv₁]
          exact ⟨x, hx, rfl⟩)))))))
  let Fail : Set (H.edgeSet → Bool) :=
    {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y}
  have hsub_fail : Fail ⊆ ⋂ e : E₀, (Ev e)ᶜ := fun ω₂ hω₂ ↦ Set.mem_iInter.mpr fun e hωe ↦ by
    have hvu_open : ∀ hopen : ω₂ e.1 = true,
        (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable (vOf e) (uOf e) := fun hopen ↦
      Adj.reachable ⟨(huv_adj e).symm, by
        have hs : (⟨s(vOf e, uOf e), H.mem_edgeSet.mpr (huv_adj e).symm⟩ : H.edgeSet) = e.1 :=
          Subtype.ext (Sym2.eq_swap.trans (hspec e).1.symm)
        simp [bondUnion_apply, hs, hopen]⟩
    dsimp only [Ev, A₀, Au, Av] at hωe; split_ifs at hωe with hv₁
    · rcases hωe with ⟨hopen_e, y, hy, hopen_y⟩
      exact hω₂ ⟨vOf e, hv₁, y, hy.2, (hvu_open hopen_e).trans
        (reachable_via_open_edge ω₁ ω₂ ((H.mem_neighborSet (uOf e) y).mp hy.1) hopen_y)⟩
    · rcases hωe with ⟨hopen_e, ⟨y, hy, hopen_y⟩, ⟨x, hx, hopen_x⟩⟩
      exact hω₂ ⟨x, hx.2, y, hy.2, ((reachable_via_open_edge ω₁ ω₂
        ((H.mem_neighborSet (vOf e) x).mp hx.1) hopen_x).symm.trans (hvu_open hopen_e)).trans
        (reachable_via_open_edge ω₁ ω₂ ((H.mem_neighborSet (uOf e) y).mp hy.1) hopen_y)⟩
  have hprob_ev : ∀ e : E₀, q₀ ≤ (H.bondMeasure p₂).real (Ev e) := fun e ↦ by
    have he_eq : (⟨s(uOf e, vOf e), H.mem_edgeSet.mpr (huv_adj e)⟩ : H.edgeSet) = e.1 :=
      Subtype.ext (hspec e).1.symm
    have hu_ge : r₀ ≤ 1 - (1 - (p₂ : ℝ)) ^ (H.neighborSet (uOf e) ∩ V₂).ncard :=
      one_sub_pow_mono p₂ (by
        rw [← neighborSet_inter_union_eq_right (hspec e).2.2.1]; exact (hspec e).2.2.2.2.1)
    dsimp only [Ev]; split_ifs with hv₁
    · have hbridge : (H.bondMeasure p₂).real (A₀ e ∩ Au e) =
          (1 - (1 - (p₂ : ℝ)) ^ (H.neighborSet (uOf e) ∩ V₂).ncard) * (p₂ : ℝ) := by
        have h := bondMeasure_real_bridge_one_star H p₂ (uOf e) (vOf e) (huv_adj e)
          (S := H.neighborSet (uOf e) ∩ V₂)
          (fun y hy ↦ (H.mem_neighborSet (uOf e) y).mp hy.1) (fun hv ↦ hv_not_V2 e hv.2)
        simp_rw [he_eq] at h; exact h
      rw [hbridge]
      exact (mul_le_mul_of_nonneg_right hr₀_sq_le hp0).trans
        (mul_le_mul_of_nonneg_right hu_ge hp0)
    · have hv_ge : r₀ ≤ 1 - (1 - (p₂ : ℝ)) ^ (H.neighborSet (vOf e) ∩ V₁).ncard :=
        one_sub_pow_mono p₂ (by
          rw [← neighborSet_inter_union_eq_right (hspec e).2.2.2.1, Set.union_comm]
          exact (hspec e).2.2.2.2.2)
      have hbridge : (H.bondMeasure p₂).real (A₀ e ∩ (Au e ∩ Av e)) =
          (p₂ : ℝ) * ((1 - (1 - (p₂ : ℝ)) ^ (H.neighborSet (uOf e) ∩ V₂).ncard) *
            (1 - (1 - (p₂ : ℝ)) ^ (H.neighborSet (vOf e) ∩ V₁).ncard)) := by
        have h := bondMeasure_real_bridge_two_stars H p₂ (huv_adj e)
          (S₂ := H.neighborSet (uOf e) ∩ V₂) (S₁ := H.neighborSet (vOf e) ∩ V₁)
          (fun y hy ↦ (H.mem_neighborSet (uOf e) y).mp hy.1)
          (fun x hx ↦ (H.mem_neighborSet (vOf e) x).mp hx.1)
          (fun hu ↦ hu_not_V1 e hu.2) (fun hv ↦ hv_not_V2 e hv.2)
        simp_rw [he_eq] at h; exact h
      rw [hbridge, mul_comm (p₂ : ℝ)]
      exact mul_le_mul_of_nonneg_right (by
        rw [sq]; exact mul_le_mul hu_ge hv_ge hr₀_nn (by linarith [hpow_nn])) hp0
  exact ((measureReal_mono hsub_fail).trans
    (bondMeasure_real_iInter_compl_le_pow H p₂ T hT Ev hEv hprob_ev)).trans_eq
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])

end Papers.arxiv_2103_07325

end
