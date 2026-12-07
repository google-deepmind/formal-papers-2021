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

public import Papers.arxiv_2103_07325.BranchingBounds
public import PaperLib.Probability.Percolation.GraphPercolation

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Percolation-to-BGW and Adaptive Fresh-Coordinate Exploration Domination

Formalization of the graph-exploration couplings to Bienaymé–Galton–Watson (BGW) trees and
sequential adaptive fresh-coordinate Bernoulli trial bounds used in
Lyuben Lichev, *The giant component after percolation of product graphs* (`arXiv:2103.07325v3`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Upper BGW cluster domination**: `bondMeasure_real_ncard_bondCluster_le_gwTreeMeasure`,
  `bondMeasure_real_disjoint_ncard_bondCluster_le_gwTreeMeasure`,
  `bondMeasure_real_exists_disjoint_ncard_bondCluster_le`.
- **Lower BGW cluster & survival domination**:
  `gwSurvivalProb_le_gwTreeMeasure_real_le_gwTotalProgeny`,
  `one_sub_inv_le_gwSurvivalProb_binomial`,
  `bondMeasure_real_ncard_bondCluster_ge_gwTreeMeasure`,
  `bondMeasure_real_ncard_bondCluster_ge_gwSurvivalProb`.
- **Adaptive fresh-coordinate exploration**: `adaptiveRun`, `adaptiveRun_zero`, `adaptiveRun_succ`,
  `adaptiveHits`, `adaptiveHits_zero`, `adaptiveHits_succ`,
  `bernoulliHomMeasure_real_adaptiveHits_le_binomial`,
  `bernoulliHomMeasure_real_adaptiveHits_le_exp`,
  `one_sub_exp_div_two_mul_le_bernoulliHomMeasure_adaptiveHits_gt`,
  `mul_div_two_le_one_sub_pow_one_sub`.

## Source correspondence

- Graph-exploration BGW couplings and adaptive fresh-coordinate Bernoulli domination supporting the
  subcritical and supercritical arguments of `main.tex`.
-/

public section

namespace Papers.arxiv_2103_07325

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (s : Set α) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma integral_binomial_mono_trials {a b : ℕ} (hab : a ≤ b) (p : unitInterval) {f : ℕ → ℝ}
    (hf_mono : Monotone f) : ∫ r : ℕ, f r ∂Bin(a, p) ≤ ∫ r : ℕ, f r ∂Bin(b, p) := by
  have hconv : Bin(b, p) = (Bin(a, p).prod Bin(b - a, p)).map (fun x ↦ x.1 + x.2) := by
    simpa [Nat.add_sub_of_le hab, Measure.conv] using
      (TauCeti.Probability.binomial_conv_binomial a (b - a) p).symm
  have hadd : AEMeasurable (fun x : ℕ × ℕ ↦ x.1 + x.2) (Bin(a, p).prod Bin(b - a, p)) :=
    (measurable_fst.add measurable_snd).aemeasurable
  have hf_ae : AEStronglyMeasurable f ((Bin(a, p).prod Bin(b - a, p)).map (fun x ↦ x.1 + x.2)) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [hconv, integral_map hadd hf_ae]
  have hint_prod : Integrable (fun z : ℕ × ℕ ↦ f (z.1 + z.2)) (Bin(a, p).prod Bin(b - a, p)) :=
    (integrable_map_measure hf_ae hadd).mp (hconv ▸ integrable_binomial f)
  have hmap_fst : (Bin(a, p).prod Bin(b - a, p)).map Prod.fst = Bin(a, p) := by simp
  have hint_fst : Integrable (fun z : ℕ × ℕ ↦ f z.1) (Bin(a, p).prod Bin(b - a, p)) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hmap_fst.symm ▸ integrable_binomial f)
  have hlhs : ∫ z : ℕ × ℕ, f z.1 ∂(Bin(a, p).prod Bin(b - a, p)) = ∫ r, f r ∂Bin(a, p) := by
    nth_rw 2 [← hmap_fst]
    exact (integral_map measurable_fst.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
  rw [← hlhs]; exact integral_mono hint_fst hint_prod fun z ↦ hf_mono (Nat.le_add_right z.1 z.2)

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

private lemma bernoulliHomMeasure_real_splitSet {ι : Type*} [Finite ι] (p : unitInterval)
    (S : Set ι) (Ev : Set (ι → Bool)) :
    (bernoulliHomMeasure ι p).real Ev = ∫ η : S → Bool, (bernoulliHomMeasure (Sᶜ : Set ι) p).real
      {ω' | (splitSetMeasurableEquiv S).symm (η, ω') ∈ Ev} ∂bernoulliHomMeasure S p := by
  classical
  let _ := Fintype.ofFinite ι; have _ := discreteMeasurableSpace_pi_bool ι
  have _ := discreteMeasurableSpace_pi_bool S; let eqv := splitSetMeasurableEquiv S
  have hmp := (measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) S).symm
  rw [bernoulliHomMeasure_def, ← hmp.map_eq, map_measureReal_apply eqv.symm.measurable
    .of_discrete, measureReal_def, Measure.prod_apply (eqv.symm.measurable .of_discrete)]
  have hsec : ∀ η : S → Bool,
      (bernoulliProdMeasure fun _ : (Sᶜ : Set ι) ↦ p) (Prod.mk η ⁻¹' (eqv.symm ⁻¹' Ev)) =
        ENNReal.ofReal ((bernoulliHomMeasure (Sᶜ : Set ι) p).real {ω' | eqv.symm (η, ω') ∈ Ev}) :=
    fun η ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      bernoulliHomMeasure_def]; rfl
  simp_rw [hsec]
  rw [← bernoulliHomMeasure_def S p, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-! ### 1. Percolation-to-BGW Cluster Exploration Domination -/

section PercolationBGWDomination

private def avoidOpenGraph {V : Type*} (G : SimpleGraph V) (E : Set V) (ω : G.edgeSet → Bool) :
    SimpleGraph V :=
  ⟨fun u v ↦ u ∉ E ∧ v ∉ E ∧ (G.bondOpenGraph ω).Adj u v,
    ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩, ⟨fun v h ↦ (G.bondOpenGraph ω).loopless.irrefl v h.2.2⟩⟩

private def reachOut {V : Type*} (G : SimpleGraph V) (E A : Set V) (ω : G.edgeSet → Bool) :
    Set V := {u : V | u ∉ E ∧ ∃ a ∈ A, (avoidOpenGraph G E ω).Reachable a u}

private lemma reachOut_empty_left {V : Type*} (G : SimpleGraph V) (v₀ : V) (ω : G.edgeSet → Bool) :
    reachOut G ∅ {v₀} ω = G.bondCluster ω v₀ := by
  have heq : avoidOpenGraph G ∅ ω = G.bondOpenGraph ω := by ext x y; simp [avoidOpenGraph]
  ext u; simp [reachOut, heq, SimpleGraph.bondCluster_def]

private lemma reachOut_empty_right {V : Type*} (G : SimpleGraph V) (E : Set V)
    (ω : G.edgeSet → Bool) : reachOut G E ∅ ω = ∅ := by ext; simp [reachOut]

private lemma subset_reachOut {V : Type*} (G : SimpleGraph V) {E A : Set V} (hd : Disjoint A E)
    (ω : G.edgeSet → Bool) : A ⊆ reachOut G E A ω :=
  fun a ha ↦ ⟨Set.disjoint_left.mp hd ha, a, ha, SimpleGraph.Reachable.refl a⟩

private lemma walk_peel_vertex {V : Type*} {G : SimpleGraph V} {E : Set V} {ω : G.edgeSet → Bool}
    {w b u : V} (hb : b ∉ E) (huw : u ≠ w) (P : (avoidOpenGraph G E ω).Walk b u) :
    (b ≠ w ∧ (avoidOpenGraph G (insert w E) ω).Reachable b u) ∨ ∃ z, z ≠ w ∧
      (avoidOpenGraph G E ω).Adj w z ∧ (avoidOpenGraph G (insert w E) ω).Reachable z u := by
  induction P with
  | nil => exact Or.inl ⟨huw, SimpleGraph.Reachable.refl _⟩
  | @cons x y z hxy Q ih =>
    rcases ih hxy.2.1 huw with ⟨hyw, hry⟩ | ⟨z₀, hz₀, hwz₀, hrz₀⟩
    · by_cases hxw : x = w
      · subst hxw; exact Or.inr ⟨y, hyw, hxy, hry⟩
      · have hadj : (avoidOpenGraph G (insert w E) ω).Adj x y :=
          ⟨by simp [hxw, hb], by simp [hyw, hxy.2.1], hxy.2.2⟩
        exact Or.inl ⟨hxw, hadj.reachable.trans hry⟩
    · exact Or.inr ⟨z₀, hz₀, hwz₀, hrz₀⟩

private lemma reachOut_peel {V : Type*} (G : SimpleGraph V) {E A : Set V} (hd : Disjoint A E)
    {w : V} (hw : w ∈ A) (ω : G.edgeSet → Bool) :
    reachOut G E A ω = insert w (reachOut G (insert w E)
      ((A \ {w}) ∪ {z : V | z ∉ E ∪ A ∧ (G.bondOpenGraph ω).Adj w z}) ω) := by
  have hwE : w ∉ E := Set.disjoint_left.mp hd hw; ext u; by_cases huw : u = w
  · subst huw; simp [subset_reachOut G hd ω hw]
  · simp only [mem_insert_iff, huw, false_or, reachOut, mem_ofPred_eq]
    refine ⟨fun ⟨huE, a, ha, ⟨P⟩⟩ ↦ ⟨huE, ?_⟩, fun ⟨huE, a', ha', hr⟩ ↦ ⟨huE, ?_⟩⟩
    · rcases walk_peel_vertex (Set.disjoint_left.mp hd ha) huw P with
        ⟨haw, hr⟩ | ⟨z, hzw, hwz, hrz⟩
      · exact ⟨a, Or.inl ⟨ha, haw⟩, hr⟩
      · by_cases hzA : z ∈ A
        · exact ⟨z, Or.inl ⟨hzA, hzw⟩, hrz⟩
        · exact ⟨z, Or.inr ⟨by simp [hwz.2.1, hzA], hwz.2.2⟩, hrz⟩
    · have hmono : avoidOpenGraph G (insert w E) ω ≤ avoidOpenGraph G E ω := fun _ _ h ↦
        ⟨fun hx ↦ h.1 (mem_insert_of_mem w hx), fun hy ↦ h.2.1 (mem_insert_of_mem w hy), h.2.2⟩
      rcases ha' with ⟨haA, _⟩ | ⟨hzEA, hwz⟩
      · exact ⟨a', haA, hr.mono hmono⟩
      · have hadj : (avoidOpenGraph G E ω).Adj w a' := ⟨hwE, fun h ↦ hzEA (Or.inl h), hwz⟩
        exact ⟨w, hw, hadj.reachable.trans (hr.mono hmono)⟩

private def starEdges {V : Type*} (G : SimpleGraph V) (w : V) (U : Set V) : Set G.edgeSet :=
  {e | ∃ z ∈ U, (e : Sym2 V) = s(w, z)}

private lemma reachOut_step_disintegration {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) {E A : Set V} (hd : Disjoint A E) {w : V} (hw : w ∈ A) (m : ℕ) :
    let U : Set V := (G.neighborSet w) \ (E ∪ A)
    let Star : Set G.edgeSet := starEdges G w U
    ∃ (nextA : (Star → Bool) → Set V) (deg : (Star → Bool) → ℕ),
      HasLaw deg Bin(U.ncard, p) (bernoulliHomMeasure Star p) ∧
      (∀ η, nextA η ⊆ (A \ {w}) ∪ U ∧ Disjoint (nextA η) (insert w E) ∧
        (nextA η).ncard = (A.ncard - 1) + deg η) ∧
      (G.bondMeasure p).real {ω | m + 1 ≤ (reachOut G E A ω).ncard} = ∫ η : Star → Bool,
        (G.bondMeasure p).real {ω | m ≤ (reachOut G (insert w E) (nextA η) ω).ncard}
        ∂bernoulliHomMeasure Star p := by
  classical
  let _ := Fintype.ofFinite V; intro U Star; let Uf : Finset V := U.toFinset
  have hUf_sub : Uf ⊆ G.neighborFinset w := fun z hz ↦ by
    rw [G.mem_neighborFinset]; exact (Set.mem_toFinset.mp hz).1
  let N_of : (Star → Bool) → Finset V := fun η ↦ Uf.filter fun z ↦
    ∃ (hz : G.Adj w z) (hs : (⟨s(w, z), G.mem_edgeSet.mpr hz⟩ : G.edgeSet) ∈ Star),
      η ⟨⟨s(w, z), G.mem_edgeSet.mpr hz⟩, hs⟩ = true
  let nextA : (Star → Bool) → Set V := fun η ↦ (A \ {w}) ∪ (N_of η : Set V)
  let deg : (Star → Bool) → ℕ := fun η ↦ (N_of η).card; refine ⟨nextA, deg, ?_, ?_, ?_⟩
  · let bij : Uf ≃ Star :=
      { toFun := fun z ↦ ⟨⟨s(w, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset w z.1).mp
          (hUf_sub z.2))⟩, ⟨z.1, Set.mem_toFinset.mp z.2, rfl⟩⟩
        invFun := fun e ↦ ⟨Classical.choose e.2, Set.mem_toFinset.mpr (Classical.choose_spec e.2).1⟩
        left_inv := fun z ↦ by
          ext; dsimp
          have hspec := (Classical.choose_spec
            (⟨z.1, Set.mem_toFinset.mp z.2, rfl⟩ : ∃ y ∈ U, s(w, z.1) = s(w, y))).2
          have hw_ne : w ≠ z.1 := ((G.mem_neighborFinset w z.1).mp (hUf_sub z.2)).ne
          exact (Sym2.eq_iff.mp hspec).elim (fun h ↦ h.2.symm) (fun h ↦ (hw_ne h.2.symm).elim)
        right_inv := fun e ↦ by ext1; ext1; exact (Classical.choose_spec e.2).2.symm }
    have hindep : iIndepFun (fun (e : Star) (η : Star → Bool) ↦ (η e).toNat)
        (bernoulliHomMeasure Star p) := by
      rw [bernoulliHomMeasure_def]
      exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : Star ↦ p)).comp (fun _ ↦ Bool.toNat)
        (fun _ ↦ Measurable.of_discrete)
    have hcoord : ∀ e : Star, HasLaw (fun η : Star → Bool ↦ (η e).toNat)
        (bernoulliMeasure (1 : ℕ) 0 p) (bernoulliHomMeasure Star p) := fun e ↦
      (⟨Measurable.of_discrete.aemeasurable, map_bernoulliMeasure' true false
        Measurable.of_discrete p⟩ : HasLaw Bool.toNat _ _).fun_comp
        ⟨(measurable_pi_apply e).aemeasurable, by
          rw [bernoulliHomMeasure_def]; exact map_eval_bernoulliProdMeasure _ e⟩
    have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hcoord
    rw [show Fintype.card Star = U.ncard by
      rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe Uf]; exact Fintype.card_congr bij.symm]
      at hsum
    refine hsum.congr (Filter.Eventually.of_forall fun η ↦ ?_); dsimp only [deg, N_of]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_coe_sort Uf,
      ← bij.sum_comp (fun e : Star ↦ (η e).toNat)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz : G.Adj w z.1 := (G.mem_neighborFinset w z.1).mp (hUf_sub z.2)
    have hs : (⟨s(w, z.1), G.mem_edgeSet.mpr hz⟩ : G.edgeSet) ∈ Star :=
      ⟨z.1, Set.mem_toFinset.mp z.2, rfl⟩
    have hbij : bij z = ⟨⟨s(w, z.1), G.mem_edgeSet.mpr hz⟩, hs⟩ := rfl
    rw [hbij]; cases hval : η ⟨⟨s(w, z.1), G.mem_edgeSet.mpr hz⟩, hs⟩ <;> simp [hval, hz, hs]
  · intro η
    have hN_sub : (N_of η : Set V) ⊆ U := fun z hz ↦
      Set.mem_toFinset.mp (Finset.filter_subset _ _ (Finset.mem_coe.mp hz))
    refine ⟨union_subset_union_right _ hN_sub, ?_, ?_⟩
    · rw [Set.disjoint_union_left]
      refine ⟨Set.disjoint_insert_right.mpr ⟨by simp, hd.mono_left Set.sdiff_subset⟩,
        Set.disjoint_insert_right.mpr ⟨fun hwN ↦ (hN_sub hwN).2 (Or.inr hw),
          Set.disjoint_left.mpr fun _ hzN hzE ↦ (hN_sub hzN).2 (Or.inl hzE)⟩⟩
    · have hd_AN : Disjoint (A \ {w}) (N_of η : Set V) :=
        Set.disjoint_left.mpr fun _ hzA hzN ↦ (hN_sub hzN).2 (Or.inr hzA.1)
      rw [Set.ncard_union_eq hd_AN (Set.toFinite _) (Set.toFinite _),
        Set.ncard_sdiff_singleton_of_mem hw, Set.ncard_coe_finset]
  · let eqv := splitSetMeasurableEquiv Star
    have hcard_peel : ∀ ω : G.edgeSet → Bool, (reachOut G E A ω).ncard =
        1 + (reachOut G (insert w E) (nextA (Star.domRestrict ω)) ω).ncard := fun ω ↦ by
      have hN_mem : ∀ z : V, z ∈ (N_of (Star.domRestrict ω) : Set V) ↔
          z ∉ E ∪ A ∧ (G.bondOpenGraph ω).Adj w z := fun z ↦ by
        rw [Finset.mem_coe, Finset.mem_filter]
        simp only [Uf, Set.mem_toFinset, U, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
          SimpleGraph.bondOpenGraph_adj, Set.domRestrict_apply]
        exact ⟨fun ⟨⟨_, hzEA⟩, hz_adj, _, ht⟩ ↦ ⟨hzEA, hz_adj, ht⟩,
          fun ⟨hzEA, hz_adj, ht⟩ ↦ ⟨⟨hz_adj, hzEA⟩, hz_adj, ⟨z, ⟨hz_adj, hzEA⟩, rfl⟩, ht⟩⟩
      have hN_eq : nextA (Star.domRestrict ω) =
          (A \ {w}) ∪ {z : V | z ∉ E ∪ A ∧ (G.bondOpenGraph ω).Adj w z} := by
        ext z; simp only [nextA, mem_union, hN_mem, mem_ofPred_eq]
      have hw_not : w ∉ reachOut G (insert w E) (nextA (Star.domRestrict ω)) ω :=
        fun h ↦ h.1 (mem_insert w E)
      rw [reachOut_peel G hd hw ω, ← hN_eq, Set.ncard_insert_of_notMem hw_not (Set.toFinite _),
        add_comm]
    have hloc : ∀ (ω₁ ω₂ : G.edgeSet → Bool) (B : Set V),
        Starᶜ.domRestrict ω₁ = Starᶜ.domRestrict ω₂ →
          reachOut G (insert w E) B ω₁ = reachOut G (insert w E) B ω₂ := by
      intro ω₁ ω₂ B hrest
      have hgraph : avoidOpenGraph G (insert w E) ω₁ = avoidOpenGraph G (insert w E) ω₂ := by
        ext x y; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); simp only [SimpleGraph.bondOpenGraph_adj]
        refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ exists_congr fun hxy ↦ ?_
        have hns : (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) ∉ Star := fun ⟨_, _, heq⟩ ↦
          (Sym2.eq_iff.mp heq).elim (fun h ↦ hx (h.1 ▸ mem_insert w E))
            (fun h ↦ hy (h.2 ▸ mem_insert w E))
        exact eq_iff_iff.mp (congrArg (· = true) (congrFun hrest ⟨_, hns⟩))
      simp only [reachOut, hgraph]
    rw [SimpleGraph.bondMeasure_def, bernoulliHomMeasure_real_splitSet p Star]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [bernoulliHomMeasure_real_splitSet p Star]
    have hconst : ∀ η' : Star → Bool, {ω' : (Starᶜ : Set G.edgeSet) → Bool |
        (splitSetMeasurableEquiv Star).symm (η', ω') ∈
          {ω | m ≤ (reachOut G (insert w E) (nextA η) ω).ncard}} =
        {ω' | (splitSetMeasurableEquiv Star).symm (η, ω') ∈
          {ω | m + 1 ≤ (reachOut G E A ω).ncard}} := fun η' ↦ by
      ext ω'; simp only [mem_ofPred_eq]; have h1 := hcard_peel (eqv.symm (η, ω'))
      have hst : Star.domRestrict (eqv.symm (η, ω')) = η := by
        ext e; exact splitSetMeasurableEquiv_symm_apply_of_mem Star (η, ω') e.2
      have hco : Starᶜ.domRestrict (eqv.symm (η', ω')) = Starᶜ.domRestrict (eqv.symm (η, ω')) := by
        ext e; exact (splitSetMeasurableEquiv_symm_apply_of_notMem Star (η', ω') e.2).trans
          (splitSetMeasurableEquiv_symm_apply_of_notMem Star (η, ω') e.2).symm
      dsimp only [eqv] at h1 hst hco; rw [hst] at h1; rw [hloc _ _ _ hco, h1]; omega
    simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]

private lemma bondMeasure_real_ncard_reachOut_le_bgwForestTail {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {D : ℕ} {E₀ : Set V}
    (hdeg : ∀ v ∉ E₀, G.degree v ≤ D) : ∀ (m : ℕ) (E A : Set V), E₀ ⊆ E → Disjoint A E →
      (G.bondMeasure p).real {ω | m ≤ (reachOut G E A ω).ncard} ≤
        bgwForestTail Bin(D, p) m A.ncard := by
  classical
  intro m; induction m with
  | zero => intros; rw [bgwForestTail_zero_left]; exact measureReal_le_one_of_prob _ _
  | succ m ih =>
    intro E A hE₀ hd; rcases A.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp [reachOut_empty_right]
    · obtain ⟨q, hAq⟩ : ∃ q, A.ncard = q + 1 :=
        ⟨A.ncard - 1, by have := (Set.ncard_pos (Set.toFinite A)).mpr ⟨w, hw⟩; omega⟩
      obtain ⟨nextA, deg, hhl, hprops, hdisint⟩ := reachOut_step_disintegration G p hd hw m
      let U : Set V := (G.neighborSet w) \ (E ∪ A); let Star : Set G.edgeSet := starEdges G w U
      have _ := discreteMeasurableSpace_pi_bool Star; rw [hdisint, hAq, bgwForestTail_succ_succ]
      have hpt : ∀ η : Star → Bool, (G.bondMeasure p).real
          {ω | m ≤ (reachOut G (insert w E) (nextA η) ω).ncard} ≤
            bgwForestTail Bin(D, p) m (q + deg η) := fun η ↦ by
        obtain ⟨_, hd_next, hcard_next⟩ := hprops η; rw [hAq, Nat.add_sub_cancel] at hcard_next
        exact hcard_next ▸ ih (insert w E) (nextA η) (hE₀.trans (subset_insert w E)) hd_next
      have hint_eq : ∫ η : Star → Bool, bgwForestTail Bin(D, p) m (q + deg η)
          ∂bernoulliHomMeasure Star p =
            ∫ r : ℕ, bgwForestTail Bin(D, p) m (q + r) ∂Bin(U.ncard, p) := by
        rw [← hhl.map_eq, integral_map hhl.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      have hU_le : U.ncard ≤ D := (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans
        (((congrArg Set.ncard (G.coe_neighborFinset w)).symm.trans
          ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree w))).trans_le
            (hdeg w fun h ↦ Set.disjoint_left.mp hd hw (hE₀ h)))
      exact (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans (hint_eq.trans_le
        (integral_binomial_mono_trials hU_le p fun _ _ hr ↦
          bgwForestTail_mono_right _ m (by omega)))

/-- Upper BGW cluster domination on a finite simple graph `G` with `∀ v, G.degree v ≤ D`. -/
theorem bondMeasure_real_ncard_bondCluster_le_gwTreeMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {D : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ D) (v₀ : V) (k : ℕ) :
    (G.bondMeasure p).real {ω | k ≤ (G.bondCluster ω v₀).ncard} ≤
      (gwTreeMeasure Bin(D, p)).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} := by
  rw [gwTreeMeasure_real_le_gwTotalProgeny_eq_bgwForestTail]
  simpa only [reachOut_empty_left, Set.ncard_singleton] using
    bondMeasure_real_ncard_reachOut_le_bgwForestTail G p (E₀ := ∅) (fun v _ ↦ hdeg v) k ∅ {v₀}
      (empty_subset _) (Set.disjoint_empty _)

/-- Upper BGW cluster domination outside `U` when `∀ v ∉ U, G.degree v ≤ D`. -/
theorem bondMeasure_real_disjoint_ncard_bondCluster_le_gwTreeMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {U : Set V} {D : ℕ}
    (hdeg : ∀ v ∉ U, G.degree v ≤ D) {v₀ : V} (hv₀ : v₀ ∉ U) (k : ℕ) :
    (G.bondMeasure p).real {ω | Disjoint (G.bondCluster ω v₀) U ∧ k ≤ (G.bondCluster ω v₀).ncard} ≤
      (gwTreeMeasure Bin(D, p)).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} := by
  classical
  rw [gwTreeMeasure_real_le_gwTotalProgeny_eq_bgwForestTail]
  have hmain := bondMeasure_real_ncard_reachOut_le_bgwForestTail G p (E₀ := U) hdeg k U {v₀}
    Subset.rfl (Set.disjoint_singleton_left.mpr hv₀)
  rw [Set.ncard_singleton] at hmain
  refine (measureReal_mono fun ω hω ↦ ?_).trans hmain; rcases hω with ⟨hdisj, hk⟩
  refine hk.trans (Set.ncard_le_ncard (fun u hu ↦ ?_) (Set.toFinite _))
  refine ⟨Set.disjoint_left.mp hdisj hu, v₀, mem_singleton v₀, ?_⟩
  rw [G.mem_bondCluster ω v₀ u] at hu; rcases hu with ⟨P⟩
  have hwalk : ∀ {a b : V} (Q : (G.bondOpenGraph ω).Walk a b), (∀ x ∈ Q.support, x ∉ U) →
      (avoidOpenGraph G U ω).Reachable a b := fun Q hQ ↦ by
    induction Q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy R ih =>
      have hadj : (avoidOpenGraph G U ω).Adj x y := ⟨hQ x (by simp), hQ y (by simp), hxy⟩
      exact hadj.reachable.trans (ih fun z hz ↦ hQ z (by simp [hz]))
  exact hwalk P fun x hx ↦ Set.disjoint_left.mp hdisj
    ((G.mem_bondCluster ω v₀ x).mpr ⟨P.takeUntil x hx⟩)

/-- Union-bound BGW cluster domination outside `U` when `∀ v ∉ U, G.degree v ≤ D`. -/
theorem bondMeasure_real_exists_disjoint_ncard_bondCluster_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {U : Set V} {D : ℕ}
    (hdeg : ∀ v ∉ U, G.degree v ≤ D) (k : ℕ) :
    (G.bondMeasure p).real
        {ω | ∃ v ∉ U, Disjoint (G.bondCluster ω v) U ∧ k ≤ (G.bondCluster ω v).ncard} ≤
      (Uᶜ.ncard : ℝ) * (gwTreeMeasure Bin(D, p)).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} := by
  classical
  let F : Finset V := Uᶜ.toFinset
  rw [show {ω : G.edgeSet → Bool |
      ∃ v ∉ U, Disjoint (G.bondCluster ω v) U ∧ k ≤ (G.bondCluster ω v).ncard} =
      ⋃ v ∈ F, {ω | Disjoint (G.bondCluster ω v) U ∧ k ≤ (G.bondCluster ω v).ncard} by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, F, Set.mem_toFinset, mem_compl_iff]; tauto]
  exact (measureReal_biUnion_finset_le F _).trans ((Finset.sum_le_sum fun v hv ↦
    bondMeasure_real_disjoint_ncard_bondCluster_le_gwTreeMeasure G p hdeg (by simpa [F] using hv)
      k).trans_eq (by simp [F, Set.ncard_eq_toFinset_card']))

/-- Survival of a BGW tree implies `(M : ℕ∞) ≤ gwTotalProgeny ω` for every finite `M : ℕ`. -/
theorem gwSurvivalProb_le_gwTreeMeasure_real_le_gwTotalProgeny (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (M : ℕ) :
    gwSurvivalProb ν ≤ (gwTreeMeasure ν).real {ω | (M : ℕ∞) ≤ gwTotalProgeny ω} := by
  rw [← gwTreeMeasure_real_hasInfiniteUlamHarrisRay ν]
  exact measureReal_mono fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢; rw [(gwTotalProgeny_eq_top_iff ω).mpr hω]; exact le_top

/-- Uniform quantitative survival lower bound for supercritical binomial BGW trees. -/
theorem one_sub_inv_le_gwSurvivalProb_binomial {D' : ℕ} {p : unitInterval}
    (hsuper : 1 < (p : ℝ) * (D' : ℝ)) : 1 - ((p : ℝ) * (D' : ℝ))⁻¹ ≤ gwSurvivalProb Bin(D', p) := by
  have hm_eq : offspringMean Bin(D', p) = (p : ℝ) * (D' : ℝ) := by
    rw [offspringMean_def]
    exact integral_of_hasLaw_binomial (hasLaw_cast_binomial (HasLaw.id (μ := Bin(D', p))))
  set m : ℝ := (p : ℝ) * (D' : ℝ); have hm_pos : 0 < m := zero_lt_one.trans hsuper
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hsuper
  have hpz := gwSurvivalProb_ge_second_moment Bin(D', p) (integrable_binomial _)
    (hm_eq.symm ▸ hsuper)
  have hvar_eq : (∫ k : ℕ, ((k : ℝ) - m) ^ 2 ∂Bin(D', p)) =
      (p : ℝ) * (1 - (p : ℝ)) * (D' : ℝ) := by
    rw [← TauCeti.Probability.variance_id_map_cast_binomial,
      variance_eq_integral measurable_id.aemeasurable,
      integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, D', p))),
      integral_map Measurable.of_discrete.aemeasurable
        (integrable_map_cast_binomial _).aestronglyMeasurable]
    dsimp only [id_eq, m]
  rw [hm_eq, hvar_eq] at hpz
  have hvar_le : (p : ℝ) * (1 - (p : ℝ)) * (D' : ℝ) ≤ m :=
    (by dsimp [m]; ring : (p : ℝ) * (1 - (p : ℝ)) * (D' : ℝ) = m * (1 - (p : ℝ))).trans_le
      ((mul_le_mul_of_nonneg_left (by linarith [unitInterval.nonneg p]) hm_pos.le).trans_eq
        (mul_one _))
  have hvar_nn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) * (D' : ℝ) :=
    mul_nonneg (mul_nonneg (unitInterval.nonneg p) (unitInterval.one_sub_nonneg p))
      (Nat.cast_nonneg D')
  refine (le_of_eq (by field_simp [hm_pos.ne'] : 1 - m⁻¹ = m * (m - 1) / m ^ 2)).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)).trans hpz

private lemma bondMeasure_real_ncard_reachOut_ge_bgwForestTail {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {v₀ : V} {M D' : ℕ}
    (hdeg : ∀ u : V, G.Reachable v₀ u → G.dist v₀ u < M → D' + (M - 1) ≤ G.degree u) :
    ∀ (m : ℕ) (E A : Set V), E.ncard + m ≤ M → Disjoint A E →
      (∀ a ∈ A, ∃ P : G.Walk v₀ a, P.length ≤ E.ncard) → bgwForestTail Bin(D', p) m A.ncard ≤
        (G.bondMeasure p).real {ω | m ≤ (reachOut G E A ω).ncard} := by
  classical
  intro m; induction m with
  | zero =>
    intros; rw [bgwForestTail_zero_left,
      show {ω : G.edgeSet → Bool | 0 ≤ (reachOut G _ _ ω).ncard} = Set.univ by ext; simp,
      probReal_univ]
  | succ m ih =>
    intro E A hEm hd hwalk; rcases A.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    · by_cases hmA : m + 1 ≤ A.ncard
      · rw [bgwForestTail_eq_one_of_le Bin(D', p) hmA,
          show {ω : G.edgeSet → Bool | m + 1 ≤ (reachOut G E A ω).ncard} = Set.univ by
            ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
            exact hmA.trans (Set.ncard_le_ncard (subset_reachOut G hd ω) (Set.toFinite _)),
          probReal_univ]
      · push Not at hmA
        obtain ⟨q, hAq⟩ : ∃ q, A.ncard = q + 1 :=
          ⟨A.ncard - 1, by have := (Set.ncard_pos (Set.toFinite A)).mpr ⟨w, hw⟩; omega⟩
        obtain ⟨nextA, deg, hhl, hprops, hdisint⟩ := reachOut_step_disintegration G p hd hw m
        let U : Set V := (G.neighborSet w) \ (E ∪ A); let Star : Set G.edgeSet := starEdges G w U
        have _ := discreteMeasurableSpace_pi_bool Star; rw [hdisint, hAq, bgwForestTail_succ_succ]
        have hE_next : (insert w E).ncard = E.ncard + 1 :=
          Set.ncard_insert_of_notMem (Set.disjoint_left.mp hd hw) (Set.toFinite E)
        have hpt : ∀ η : Star → Bool, bgwForestTail Bin(D', p) m (q + deg η) ≤
            (G.bondMeasure p).real {ω | m ≤ (reachOut G (insert w E) (nextA η) ω).ncard} :=
          fun η ↦ by
            obtain ⟨hsub_η, hd_next, hcard_next⟩ := hprops η
            rw [hAq, Nat.add_sub_cancel] at hcard_next
            have hwalk_next : ∀ a ∈ nextA η, ∃ P : G.Walk v₀ a, P.length ≤ (insert w E).ncard :=
              fun a ha ↦ by
                rw [hE_next]; rcases hsub_η ha with ⟨haA, _⟩ | ⟨hadj, _⟩
                · obtain ⟨Pa, hPa⟩ := hwalk a haA; exact ⟨Pa, hPa.trans (Nat.le_succ _)⟩
                · obtain ⟨Pw, hPw⟩ := hwalk w hw
                  exact ⟨Pw.concat ((G.mem_neighborSet w a).mp hadj), by simp; omega⟩
            exact hcard_next ▸ ih (insert w E) (nextA η) (by rw [hE_next]; omega) hd_next hwalk_next
        have hU_ge : D' ≤ U.ncard := by
          obtain ⟨Pw, hPw⟩ := hwalk w hw
          have hdw : G.dist v₀ w ≤ E.ncard := (G.dist_le Pw).trans hPw
          have hdeg_w := hdeg w ⟨Pw⟩ (by omega)
          have hEA_w : ((E ∪ A) \ {w}).ncard ≤ M - 1 := by
            rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_union_right E hw),
              Set.ncard_union_eq hd.symm (Set.toFinite _) (Set.toFinite _)]; omega
          have hpart : U.ncard + (G.neighborSet w ∩ (E ∪ A)).ncard = G.degree w := by
            have hd_u : Disjoint U (G.neighborSet w ∩ (E ∪ A)) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
            rw [← Set.ncard_union_eq hd_u (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]
            exact (congrArg Set.ncard (G.coe_neighborFinset w)).symm.trans
              ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree w))
          have hle_i : (G.neighborSet w ∩ (E ∪ A)).ncard ≤ M - 1 := (Set.ncard_le_ncard
            (show G.neighborSet w ∩ (E ∪ A) ⊆ (E ∪ A) \ {w} from fun z hz ↦ ⟨hz.2, hz.1.ne'⟩)
            (Set.toFinite _)).trans hEA_w
          omega
        have hint_eq : ∫ η : Star → Bool, bgwForestTail Bin(D', p) m (q + deg η)
            ∂bernoulliHomMeasure Star p =
              ∫ r : ℕ, bgwForestTail Bin(D', p) m (q + r) ∂Bin(U.ncard, p) := by
          rw [← hhl.map_eq, integral_map hhl.aemeasurable]
          exact Measurable.of_discrete.aestronglyMeasurable
        exact (integral_binomial_mono_trials hU_ge p fun _ _ hr ↦
          bgwForestTail_mono_right Bin(D', p) m (by omega)).trans
            (hint_eq.symm.trans_le (integral_mono Integrable.of_finite Integrable.of_finite hpt))

/-- Lower BGW cluster domination when `D' + (M - 1) ≤ G.degree u` on the radius-`M` ball. -/
theorem bondMeasure_real_ncard_bondCluster_ge_gwTreeMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {v₀ : V} {M D' : ℕ}
    (hdeg : ∀ u : V, G.Reachable v₀ u → G.dist v₀ u < M → D' + (M - 1) ≤ G.degree u) :
    (gwTreeMeasure Bin(D', p)).real {ω | (M : ℕ∞) ≤ gwTotalProgeny ω} ≤
      (G.bondMeasure p).real {ω | M ≤ (G.bondCluster ω v₀).ncard} := by
  rw [gwTreeMeasure_real_le_gwTotalProgeny_eq_bgwForestTail]
  simpa only [reachOut_empty_left, Set.ncard_singleton] using
    bondMeasure_real_ncard_reachOut_ge_bgwForestTail G p hdeg M ∅ {v₀} (by simp)
      (Set.disjoint_empty _) (fun a ha ↦ by
        rw [mem_singleton_iff] at ha; subst ha; exact ⟨SimpleGraph.Walk.nil, by simp⟩)

/-- Supercritical BGW survival cluster lower bound on a finite simple graph `G`. -/
theorem bondMeasure_real_ncard_bondCluster_ge_gwSurvivalProb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) {v₀ : V} {M D' : ℕ}
    (hdeg : ∀ u : V, G.Reachable v₀ u → G.dist v₀ u < M → D' + (M - 1) ≤ G.degree u)
    (hsuper : 1 < (p : ℝ) * (D' : ℝ)) :
    1 - ((p : ℝ) * (D' : ℝ))⁻¹ ≤ gwSurvivalProb Bin(D', p) ∧
      gwSurvivalProb Bin(D', p) ≤ (G.bondMeasure p).real {ω | M ≤ (G.bondCluster ω v₀).ncard} :=
  ⟨one_sub_inv_le_gwSurvivalProb_binomial hsuper,
    (gwSurvivalProb_le_gwTreeMeasure_real_le_gwTotalProgeny Bin(D', p) M).trans
      (bondMeasure_real_ncard_bondCluster_ge_gwTreeMeasure G p hdeg)⟩

end PercolationBGWDomination

/-! ### 2. Adaptive Fresh-Coordinate Bernoulli Exploration Domination -/

section AdaptiveExplorationDomination

/-- State trajectory `adaptiveRun step s₀ i ω` of an adaptive sequential exploration. -/
@[nolint defsWithUnderscore]
def adaptiveRun {ι State : Type*} (step : ℕ → State → (ι → Bool) → State) (s₀ : State) :
    ℕ → (ι → Bool) → State
  | 0, _ => s₀
  | i + 1, ω => step i (adaptiveRun step s₀ i ω) ω

@[simp, grind =] theorem adaptiveRun_zero {ι State : Type*}
    (step : ℕ → State → (ι → Bool) → State) (s₀ : State) (ω : ι → Bool) :
    adaptiveRun step s₀ 0 ω = s₀ := by rw [adaptiveRun]

@[simp, grind =] theorem adaptiveRun_succ {ι State : Type*}
    (step : ℕ → State → (ι → Bool) → State) (s₀ : State) (i : ℕ) (ω : ι → Bool) :
    adaptiveRun step s₀ (i + 1) ω = step i (adaptiveRun step s₀ i ω) ω := by rw [adaptiveRun]

/-- Cumulative number `adaptiveHits step targetSet s₀ m ω` of hit steps `i < m`. -/
@[nolint defsWithUnderscore]
def adaptiveHits {ι State : Type*} (step : ℕ → State → (ι → Bool) → State)
    (targetSet : ℕ → State → Finset ι) (s₀ : State) : ℕ → (ι → Bool) → ℕ
  | 0, _ => 0
  | i + 1, ω => adaptiveHits step targetSet s₀ i ω +
      if ∃ e ∈ targetSet i (adaptiveRun step s₀ i ω), ω e = true then 1 else 0

@[simp, grind =] theorem adaptiveHits_zero {ι State : Type*}
    (step : ℕ → State → (ι → Bool) → State) (targetSet : ℕ → State → Finset ι)
    (s₀ : State) (ω : ι → Bool) : adaptiveHits step targetSet s₀ 0 ω = 0 := by rw [adaptiveHits]

@[simp, grind =] theorem adaptiveHits_succ {ι State : Type*}
    (step : ℕ → State → (ι → Bool) → State) (targetSet : ℕ → State → Finset ι)
    (s₀ : State) (i : ℕ) (ω : ι → Bool) :
    adaptiveHits step targetSet s₀ (i + 1) ω = adaptiveHits step targetSet s₀ i ω +
      if ∃ e ∈ targetSet i (adaptiveRun step s₀ i ω), ω e = true then 1 else 0 := by
  rw [adaptiveHits]

private lemma binomial_real_Iic_succ (m : ℕ) (q : unitInterval) (t : ℕ) :
    let g : Bool → ℝ := fun b ↦
      if b then (if t = 0 then 0 else Bin(m, q).real (Iic (t - 1))) else Bin(m, q).real (Iic t)
    (1 - (q : ℝ)) * g false + (q : ℝ) * g true = Bin(m + 1, q).real (Iic t) := by
  intro g
  have hconv : Bin(m + 1, q) = Bin(1, q) ∗ Bin(m, q) := by
    simpa [add_comm 1 m] using (TauCeti.Probability.binomial_conv_binomial 1 m q).symm
  have hadd : Measurable (fun x : ℕ × ℕ ↦ x.1 + x.2) := measurable_fst.add measurable_snd
  rw [hconv, Measure.conv, map_measureReal_apply hadd measurableSet_Iic, measureReal_def,
    Measure.prod_apply (hadd measurableSet_Iic), binomial_one_eq_bernoulliMeasure]
  have hber_sum : ∀ f : ℕ → ℝ≥0∞, ∫⁻ b, f b ∂bernoulliMeasure (1 : ℕ) 0 q =
      (unitInterval.toNNReal q : ℝ≥0∞) * f 1 + (unitInterval.toNNReal (σ q) : ℝ≥0∞) * f 0 :=
    fun f ↦ by rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; rfl
  rw [hber_sum, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; rcases t with _ | t'
  · simp only [g, Bool.false_eq_true, ↓reduceIte, ← measureReal_def]
    rw [show Prod.mk 1 ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' Iic 0) = ∅ by ext; simp,
      show Prod.mk 0 ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' Iic 0) = Iic 0 by ext; simp,
      measureReal_empty]; ring
  · simp only [g, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
      ← measureReal_def]
    rw [show Prod.mk 1 ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' Iic (t' + 1)) = Iic t' by
        ext; simp; omega,
      show Prod.mk 0 ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' Iic (t' + 1)) = Iic (t' + 1) by
        ext; simp]; ring

/-- Sequential adaptive fresh-coordinate Bernoulli trial domination by `Bin(m, q)`. -/
theorem bernoulliHomMeasure_real_adaptiveHits_le_binomial {ι State : Type*} [Finite ι]
    (queryBlock targetSet : ℕ → State → Finset ι)
    (step : ℕ → State → (ι → Bool) → State) (s₀ : State) (p q : unitInterval) {L m : ℕ}
    (hq : (q : ℝ) ≤ 1 - (1 - (p : ℝ)) ^ L)
    (hsub : ∀ i < m, ∀ ω, targetSet i (adaptiveRun step s₀ i ω) ⊆
      queryBlock i (adaptiveRun step s₀ i ω))
    (hcard : ∀ i < m, ∀ ω, L ≤ (targetSet i (adaptiveRun step s₀ i ω)).card)
    (hdisj : ∀ i < m, ∀ j < i, ∀ ω, Disjoint (queryBlock i (adaptiveRun step s₀ i ω) : Set ι)
      (queryBlock j (adaptiveRun step s₀ j ω) : Set ι))
    (hloc : ∀ i < m, ∀ s (ω₁ ω₂ : ι → Bool),
      (∀ e ∈ queryBlock i s, ω₁ e = ω₂ e) → step i s ω₁ = step i s ω₂) (t : ℕ) :
    (bernoulliHomMeasure ι p).real {ω | adaptiveHits step targetSet s₀ m ω ≤ t} ≤
      Bin(m, q).real (Iic t) := by
  induction m generalizing queryBlock targetSet step s₀ t with
  | zero =>
    rw [binomial_zero, show {ω : ι → Bool | adaptiveHits step targetSet s₀ 0 ω ≤ t} = Set.univ by
      ext; simp, probReal_univ]; simp [measureReal_def]
  | succ m ih =>
    classical
    let _ := Fintype.ofFinite ι; let S₀ : Set ι := queryBlock 0 s₀
    let eqv := splitSetMeasurableEquiv S₀
    let ow : (S₀ → Bool) → (ι → Bool) → (ι → Bool) := fun η₀ ω ↦ eqv.symm (η₀, (eqv ω).2)
    have how_mem : ∀ η₀ ω {e} (he : e ∈ S₀), ow η₀ ω e = η₀ ⟨e, he⟩ := fun η₀ ω _ he ↦
      splitSetMeasurableEquiv_symm_apply_of_mem S₀ (η₀, (eqv ω).2) he
    have how_not : ∀ η₀ ω {e} (he : e ∉ S₀), ow η₀ ω e = ω e := fun η₀ ω e he ↦
      (splitSetMeasurableEquiv_symm_apply_of_notMem S₀ (η₀, (eqv ω).2) he).trans
        ((splitSetMeasurableEquiv_symm_apply_of_notMem S₀ (eqv ω) he).symm.trans
          (congrFun (eqv.symm_apply_apply ω) e))
    let s₁ : (S₀ → Bool) → State := fun η₀ ↦ step 0 s₀ (ow η₀ (fun _ ↦ false))
    let step' : (S₀ → Bool) → ℕ → State → (ι → Bool) → State :=
      fun η₀ k s ω ↦ step (k + 1) s (ow η₀ ω)
    let qB' : ℕ → State → Finset ι := fun k ↦ queryBlock (k + 1)
    let tS' : ℕ → State → Finset ι := fun k ↦ targetSet (k + 1)
    have _ := discreteMeasurableSpace_pi_bool S₀
    have hrun : ∀ η₀ k, k ≤ m → ∀ ω,
        adaptiveRun (step' η₀) (s₁ η₀) k ω = adaptiveRun step s₀ (k + 1) (ow η₀ ω) := by
      intro η₀ k hk ω; induction k with
      | zero => exact hloc 0 (Nat.zero_lt_succ m) s₀ _ _ fun e he ↦
          (how_mem η₀ _ (Finset.mem_coe.mpr he)).trans (how_mem η₀ _ (Finset.mem_coe.mpr he)).symm
      | succ k ihk =>
        rw [adaptiveRun_succ]; dsimp only [step']; rw [ihk (by omega), ← adaptiveRun_succ step]
    let T₀' : Finset S₀ := (targetSet 0 s₀).subtype (· ∈ S₀)
    have hhits : ∀ η₀ k, k ≤ m → ∀ ω, adaptiveHits step targetSet s₀ (k + 1) (ow η₀ ω) =
        (if ∃ e ∈ T₀', η₀ e = true then 1 else 0) +
          adaptiveHits (step' η₀) tS' (s₁ η₀) k ω := by
      intro η₀ k hk ω; induction k with
      | zero =>
        simp only [adaptiveHits_succ, adaptiveHits_zero, zero_add, add_zero, adaptiveRun_zero]
        have hT₀ : targetSet 0 s₀ ⊆ queryBlock 0 s₀ := hsub 0 (Nat.zero_lt_succ m) (ow η₀ ω)
        refine if_congr ⟨fun ⟨e, heT, ht⟩ ↦ ⟨⟨e, Finset.mem_coe.mpr (hT₀ heT)⟩,
          Finset.mem_subtype.mpr heT, (how_mem η₀ ω (Finset.mem_coe.mpr (hT₀ heT))).symm.trans ht⟩,
          fun ⟨⟨e, heQ⟩, heT, ht⟩ ↦ ⟨e, Finset.mem_subtype.mp heT, (how_mem η₀ ω heQ).trans ht⟩⟩
          rfl rfl
      | succ k ihk =>
        rw [adaptiveHits_succ, ihk (by omega), adaptiveHits_succ, add_assoc, hrun η₀ k (by omega) ω]
        have hsub_k := hsub (k + 1) (by omega) (ow η₀ ω)
        have hdisj_k := hdisj (k + 1) (by omega) 0 (by omega) (ow η₀ ω)
        simp only [adaptiveRun_zero] at hdisj_k
        refine congrArg (_ + ·) (congrArg (_ + ·) (if_congr ?_ rfl rfl))
        exact ⟨fun ⟨e, heT, ht⟩ ↦ ⟨e, heT,
          (how_not η₀ ω (Set.disjoint_left.mp hdisj_k (hsub_k heT))).symm.trans ht⟩,
          fun ⟨e, heT, ht⟩ ↦ ⟨e, heT,
            (how_not η₀ ω (Set.disjoint_left.mp hdisj_k (hsub_k heT))).trans ht⟩⟩
    let rem : (S₀ → Bool) → ((S₀ᶜ : Set ι) → Bool) → ℕ :=
      fun η₀ ω' ↦ adaptiveHits (step' η₀) tS' (s₁ η₀) m (eqv.symm (η₀, ω'))
    have hih : ∀ η₀ t', (bernoulliHomMeasure (S₀ᶜ : Set ι) p).real {ω' | rem η₀ ω' ≤ t'} ≤
        Bin(m, q).real (Iic t') := fun η₀ t' ↦ by
      have hconst : ∀ η' : S₀ → Bool, {ω' : (S₀ᶜ : Set ι) → Bool |
          (splitSetMeasurableEquiv S₀).symm (η', ω') ∈
            {ω | adaptiveHits (step' η₀) tS' (s₁ η₀) m ω ≤ t'}} =
          {ω' | rem η₀ ω' ≤ t'} := fun η' ↦ by
        ext ω'; simp only [mem_ofPred_eq, rem]
        have h1 := hhits η₀ m le_rfl (eqv.symm (η', ω'))
        have h2 := hhits η₀ m le_rfl (eqv.symm (η₀, ω'))
        dsimp only [ow] at h1 h2; simp only [eqv.apply_symm_apply] at h1 h2
        dsimp only [eqv] at h1 ⊢; rw [Nat.add_left_cancel (h1.symm.trans h2)]
      have hsp := bernoulliHomMeasure_real_splitSet p S₀
        {ω | adaptiveHits (step' η₀) tS' (s₁ η₀) m ω ≤ t'}
      simp_rw [hconst] at hsp; rw [integral_const, probReal_univ, one_smul] at hsp
      exact hsp.symm.trans_le (ih qB' tS' (step' η₀) (s₁ η₀)
        (fun k hk ω ↦ hrun η₀ k hk.le ω ▸ hsub (k + 1) (by omega) (ow η₀ ω))
        (fun k hk ω ↦ hrun η₀ k hk.le ω ▸ hcard (k + 1) (by omega) (ow η₀ ω))
        (fun k hk j hj ω ↦ by rw [hrun η₀ k hk.le ω, hrun η₀ j (hj.trans hk).le ω]
                              exact hdisj (k + 1) (by omega) (j + 1) (by omega) (ow η₀ ω))
        (fun k hk s ω₁ ω₂ heq ↦ hloc (k + 1) (by omega) s _ _ fun e he ↦ by
          by_cases heS : e ∈ S₀
          · exact (how_mem η₀ ω₁ heS).trans (how_mem η₀ ω₂ heS).symm
          · exact (how_not η₀ ω₁ heS).trans ((heq e he).trans (how_not η₀ ω₂ heS).symm)) t')
    let P₁ := bernoulliHomMeasure S₀ p; let P₂ := bernoulliHomMeasure (S₀ᶜ : Set ι) p
    rw [bernoulliHomMeasure_real_splitSet p S₀]
    let g : Bool → ℝ := fun b ↦
      if b then (if t = 0 then 0 else Bin(m, q).real (Iic (t - 1))) else Bin(m, q).real (Iic t)
    have hbranch_le : ∀ η₀ : S₀ → Bool, P₂.real {ω' | adaptiveHits step targetSet s₀ (m + 1)
        (eqv.symm (η₀, ω')) ≤ t} ≤ g (decide (∃ e ∈ T₀', η₀ e = true)) := fun η₀ ↦ by
      rw [show {ω' : (S₀ᶜ : Set ι) → Bool |
            adaptiveHits step targetSet s₀ (m + 1) (eqv.symm (η₀, ω')) ≤ t} =
          {ω' | (if ∃ e ∈ T₀', η₀ e = true then 1 else 0) + rem η₀ ω' ≤ t} by
        ext ω'; simp only [mem_ofPred_eq, rem]
        have heq := hhits η₀ m le_rfl (eqv.symm (η₀, ω'))
        dsimp only [ow] at heq; simp only [eqv.apply_symm_apply] at heq; rw [heq]]
      by_cases hb : ∃ e ∈ T₀', η₀ e = true
      · simp only [hb, ↓reduceIte, decide_true, g]; rcases t with _ | t'
        · rw [show {ω' | 1 + rem η₀ ω' ≤ 0} = ∅ by ext; simp, measureReal_empty]; simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [show {ω' | 1 + rem η₀ ω' ≤ t' + 1} = {ω' | rem η₀ ω' ≤ t'} by ext; simp; omega]
          exact hih η₀ t'
      · simp only [hb, ↓reduceIte, zero_add, decide_false, g, Bool.false_eq_true]; exact hih η₀ t
    refine (integral_mono Integrable.of_finite Integrable.of_finite hbranch_le).trans ?_
    have hg_anti : g true ≤ g false := by
      rcases t with _ | t'
      · simp [g, measureReal_nonneg]
      · simp only [g, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact measureReal_mono (Iic_subset_Iic.mpr (Nat.le_succ t'))
    let Fail := {η₀ : S₀ → Bool | ¬ ∃ e ∈ T₀', η₀ e = true}
    have hFail_prob : P₁.real Fail = (1 - (p : ℝ)) ^ T₀'.card := by
      dsimp only [P₁]
      rw [show Fail = (↑T₀' : Set S₀).pi fun _ ↦ ({false} : Set Bool) by ext η₀; simp [Fail],
        bernoulliHomMeasure_def, bernoulliProdMeasure_def, measureReal_def,
        Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton false)]
      have h0 : bernoulliMeasure true false p {false} = (unitInterval.toNNReal (σ p) : ℝ≥0∞) :=
        bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
          (by decide : true ∉ ({false} : Set Bool)) (Set.mem_singleton false)
      simp [h0, ENNReal.toReal_pow]
    have hT₀'_card : L ≤ T₀'.card := by
      have hsub0 : targetSet 0 s₀ ⊆ queryBlock 0 s₀ := hsub 0 (Nat.zero_lt_succ m) (fun _ ↦ false)
      rw [show T₀'.card = (targetSet 0 s₀).card by
        dsimp only [T₀']; rw [Finset.card_subtype,
          Finset.filter_true_of_mem (fun e he ↦ Finset.mem_coe.mpr (hsub0 he))]]
      exact hcard 0 (Nat.zero_lt_succ m) (fun _ ↦ false)
    have hFail_le : P₁.real Fail ≤ 1 - (q : ℝ) := by
      rw [hFail_prob]
      exact (pow_le_pow_of_le_one (unitInterval.one_sub_nonneg p)
        (by linarith [unitInterval.nonneg p]) hT₀'_card).trans (by linarith)
    have hint_g : ∫ η₀ : S₀ → Bool, g (decide (∃ e ∈ T₀', η₀ e = true)) ∂P₁ =
        P₁.real Fail * g false + (1 - P₁.real Fail) * g true := by
      have hsplit : ∀ η₀ : S₀ → Bool, g (decide (∃ e ∈ T₀', η₀ e = true)) =
          g true + (g false - g true) * Fail.indicator (fun _ ↦ (1 : ℝ)) η₀ := fun η₀ ↦ by
        by_cases h : ∃ e ∈ T₀', η₀ e = true
        · rw [Set.indicator_of_notMem (fun hf : η₀ ∈ Fail ↦ hf h), decide_eq_true h]; ring
        · rw [Set.indicator_of_mem (h : η₀ ∈ Fail), decide_eq_false h]; ring
      simp_rw [hsplit]
      have hFi : Integrable (Fail.indicator fun _ : S₀ → Bool ↦ (1 : ℝ)) P₁ := Integrable.of_finite
      rw [integral_add (integrable_const _) (hFi.const_mul _), integral_const, integral_const_mul,
        integral_indicator_const _ .of_discrete]
      simp [P₁]; ring
    dsimp only [P₁] at hint_g; rw [hint_g, ← binomial_real_Iic_succ m q t]
    nlinarith [hg_anti, hFail_le]

/-- Multiplicative Chernoff lower-tail bound for sequential adaptive Bernoulli trials. -/
theorem bernoulliHomMeasure_real_adaptiveHits_le_exp {ι State : Type*} [Finite ι]
    (queryBlock targetSet : ℕ → State → Finset ι)
    (step : ℕ → State → (ι → Bool) → State) (s₀ : State) (p q : unitInterval) {L m : ℕ}
    (hq : (q : ℝ) ≤ 1 - (1 - (p : ℝ)) ^ L)
    (hsub : ∀ i < m, ∀ ω, targetSet i (adaptiveRun step s₀ i ω) ⊆
      queryBlock i (adaptiveRun step s₀ i ω))
    (hcard : ∀ i < m, ∀ ω, L ≤ (targetSet i (adaptiveRun step s₀ i ω)).card)
    (hdisj : ∀ i < m, ∀ j < i, ∀ ω, Disjoint (queryBlock i (adaptiveRun step s₀ i ω) : Set ι)
      (queryBlock j (adaptiveRun step s₀ j ω) : Set ι))
    (hloc : ∀ i < m, ∀ s (ω₁ ω₂ : ι → Bool),
      (∀ e ∈ queryBlock i s, ω₁ e = ω₂ e) → step i s ω₁ = step i s ω₂)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliHomMeasure ι p).real
        {ω | (adaptiveHits step targetSet s₀ m ω : ℝ) ≤ (1 - δ) * ((q : ℝ) * (m : ℝ))} ≤
      Real.exp (-((q : ℝ) * (m : ℝ)) * δ ^ 2 / 2) := by
  set B : ℝ := (1 - δ) * ((q : ℝ) * (m : ℝ)); rcases lt_or_ge B 0 with hB_neg | hB_nn
  · rw [show {ω : ι → Bool | (adaptiveHits step targetSet s₀ m ω : ℝ) ≤ B} = ∅ by
      ext ω; simp [not_le_of_gt (hB_neg.trans_le (Nat.cast_nonneg _))], measureReal_empty]
    exact (Real.exp_pos _).le
  · let t : ℕ := ⌊B⌋₊
    have hnat_iff : ∀ k : ℕ, (k : ℝ) ≤ B ↔ k ≤ t := fun k ↦
      ⟨Nat.le_floor, fun hk ↦ (Nat.cast_le.mpr hk).trans (Nat.floor_le hB_nn)⟩
    rw [show {ω : ι → Bool | (adaptiveHits step targetSet s₀ m ω : ℝ) ≤ B} =
        {ω | adaptiveHits step targetSet s₀ m ω ≤ t} by ext; simp [hnat_iff]]
    refine (bernoulliHomMeasure_real_adaptiveHits_le_binomial queryBlock targetSet step s₀ p q hq
      hsub hcard hdisj hloc t).trans ?_
    rw [show Bin(m, q).real (Iic t) = Bin(m, q).real {k : ℕ | (k : ℝ) ≤ B} by
      congr 1; ext k; simp [hnat_iff]]
    exact binomial_real_le_one_sub_mul_le_exp m q hδ

/-- Lower-tail complement bound at `δ = 1 / 2` for sequential adaptive Bernoulli trials. -/
theorem one_sub_exp_div_two_mul_le_bernoulliHomMeasure_adaptiveHits_gt {ι State : Type*} [Finite ι]
    (queryBlock targetSet : ℕ → State → Finset ι)
    (step : ℕ → State → (ι → Bool) → State) (s₀ : State) (p q : unitInterval) {L m : ℕ}
    (hq : (q : ℝ) ≤ 1 - (1 - (p : ℝ)) ^ L)
    (hsub : ∀ i < m, ∀ ω, targetSet i (adaptiveRun step s₀ i ω) ⊆
      queryBlock i (adaptiveRun step s₀ i ω))
    (hcard : ∀ i < m, ∀ ω, L ≤ (targetSet i (adaptiveRun step s₀ i ω)).card)
    (hdisj : ∀ i < m, ∀ j < i, ∀ ω, Disjoint (queryBlock i (adaptiveRun step s₀ i ω) : Set ι)
      (queryBlock j (adaptiveRun step s₀ j ω) : Set ι))
    (hloc : ∀ i < m, ∀ s (ω₁ ω₂ : ι → Bool),
      (∀ e ∈ queryBlock i s, ω₁ e = ω₂ e) → step i s ω₁ = step i s ω₂) :
    1 - Real.exp (-((q : ℝ) * (m : ℝ)) / 8) ≤ (bernoulliHomMeasure ι p).real
      {ω | (1 / 2 : ℝ) * ((q : ℝ) * (m : ℝ)) < (adaptiveHits step targetSet s₀ m ω : ℝ)} := by
  have _ := discreteMeasurableSpace_pi_bool ι
  have hle := bernoulliHomMeasure_real_adaptiveHits_le_exp queryBlock targetSet step s₀ p q hq
    hsub hcard hdisj hloc (δ := 1 / 2) (by norm_num)
  have hexp : -((q : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 = -((q : ℝ) * (m : ℝ)) / 8 := by ring
  have hset : ({ω : ι → Bool | (1 / 2 : ℝ) * ((q : ℝ) * (m : ℝ)) <
      (adaptiveHits step targetSet s₀ m ω : ℝ)})ᶜ = {ω : ι → Bool |
        (adaptiveHits step targetSet s₀ m ω : ℝ) ≤ (1 - 1 / 2) * ((q : ℝ) * (m : ℝ))} := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; norm_num
  have hcomp : (bernoulliHomMeasure ι p).real ({ω : ι → Bool | (1 / 2 : ℝ) * ((q : ℝ) * (m : ℝ)) <
      (adaptiveHits step targetSet s₀ m ω : ℝ)})ᶜ = 1 - (bernoulliHomMeasure ι p).real
      {ω : ι → Bool | (1 / 2 : ℝ) * ((q : ℝ) * (m : ℝ)) <
        (adaptiveHits step targetSet s₀ m ω : ℝ)} := by
    rw [measureReal_compl .of_discrete, probReal_univ]
  rw [hset] at hcomp; rw [hexp] at hle; linarith

/-- Elementary linear lower bound `(p : ℝ) * L / 2 ≤ 1 - (1 - (p : ℝ)) ^ L` whenever
`(p : ℝ) * (L : ℝ) ≤ 1`. -/
theorem mul_div_two_le_one_sub_pow_one_sub (p : unitInterval) {L : ℕ}
    (hpL : (p : ℝ) * (L : ℝ) ≤ 1) :
    (p : ℝ) * (L : ℝ) / 2 ≤ 1 - (1 - (p : ℝ)) ^ L := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have h1p : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    have := Real.add_one_le_exp (-(p : ℝ)); linarith
  have hpow_exp : (1 - (p : ℝ)) ^ L ≤ Real.exp (-((p : ℝ) * (L : ℝ))) :=
    (pow_le_pow_left₀ hp1 h1p L).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  set x : ℝ := (p : ℝ) * (L : ℝ); have hx0 : 0 ≤ x := mul_nonneg hp0 (Nat.cast_nonneg L)
  have hexp_inv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hdiv : 1 / (1 + x) ≤ 1 - x / 2 := by rw [div_le_iff₀ (by linarith : 0 < 1 + x)]; nlinarith
  linarith

end AdaptiveExplorationDomination

end Papers.arxiv_2103_07325

end
