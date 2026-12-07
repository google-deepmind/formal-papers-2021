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
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# $\rho$-Noised Graph Renditions and Correlated Erdős–Rényi Equivalence

This module formalizes $\rho$-noised graph renditions on finite vertex sets `V` and their
equivalence with correlated Erdős–Rényi random graphs (under standard Lean axioms):

- `Papers.«arxiv-2103.00624».noisedEdgeParam`, `Papers.«arxiv-2103.00624».coe_noisedEdgeParam`:
  per-edge probability assignment for a $\rho$-noised rendition with noise density `q`.
- `Papers.«arxiv-2103.00624».noisedRenditionWithParam`,
  `Papers.«arxiv-2103.00624».noisedRenditionWithParam_zero`,
  `Papers.«arxiv-2103.00624».noisedRenditionWithParam_one`,
  `Papers.«arxiv-2103.00624».noisedRenditionWithParam_eq_map_prod_binomialRandom`,
  `Papers.«arxiv-2103.00624».noisedRenditionWithParam_eq_bind_binomialRandom`:
  parameterized $\rho$-noised rendition measure, boundary cases, and two-stage mixture bridges.
- `Papers.«arxiv-2103.00624».noisedRendition`,
  `Papers.«arxiv-2103.00624».noisedRendition_eq_noisedRenditionWithParam`:
  empirical-density $\rho$-noised rendition of a fixed graph `G`.
- `Papers.«arxiv-2103.00624».bind_binomialRandom_noisedRenditionWithParam`,
  `Papers.«arxiv-2103.00624».isCorrelatedBernoulliPair_bind_noisedRenditionWithParam`:
  correlated Erdős–Rényi equivalence for drawing $G_1 \sim G(V, q)$ and $G_2$ as a $\rho$-noised
  rendition of $G_1$.

## Source correspondence

- `\label{sec:noisy}`: `noisedEdgeParam`, `noisedRenditionWithParam`,
  `noisedRenditionWithParam_eq_map_prod_binomialRandom`,
  `noisedRenditionWithParam_eq_bind_binomialRandom`, `noisedRendition`,
  `bind_binomialRandom_noisedRenditionWithParam`,
  `isCorrelatedBernoulliPair_bind_noisedRenditionWithParam`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

section NoisedRendition

private lemma sum_bool_prod (f : Bool × Bool → ℝ) :
    (∑ b : Bool × Bool, f b) = (f (true, true) + f (true, false)) +
      (f (false, true) + f (false, false)) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]

private lemma measure_ext_singleton {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  ext A
  have hfin : A.Finite := Set.toFinite A
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measure_ext_real_singleton {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν :=
  measure_ext_singleton fun x ↦ by rw [← ofReal_measureReal, h x, ofReal_measureReal]

private lemma measureReal_eq_sum_indicator_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    μ.real A = ∑ x : α, A.indicator (fun x ↦ μ.real {x}) x := by
  rw [← integral_indicator_one (Set.toFinite A).measurableSet,
    integral_fintype (f := _) Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

private lemma exists_nonDiag_edge_diff {V : Type*} {G₁ G₂ : SimpleGraph V} (hne : G₁ ≠ G₂) :
    ∃ e : Sym2 V, ¬ e.IsDiag ∧
      ((e ∈ G₁.edgeSet ∧ e ∉ G₂.edgeSet) ∨ (e ∉ G₁.edgeSet ∧ e ∈ G₂.edgeSet)) := by
  have hne_edge : G₁.edgeSet ≠ G₂.edgeSet := fun h ↦ hne (edgeSet_inj.mp h)
  have hex : ∃ e, (e ∈ G₁.edgeSet ∧ e ∉ G₂.edgeSet) ∨ (e ∉ G₁.edgeSet ∧ e ∈ G₂.edgeSet) := by
    by_contra hall; apply hne_edge; ext e; by_contra hiff; exact hall ⟨e, by tauto⟩
  obtain ⟨e, hdiff⟩ := hex
  refine ⟨e, ?_, hdiff⟩
  rcases hdiff with ⟨hm, _⟩ | ⟨_, hm⟩
  · exact G₁.not_isDiag_of_mem_edgeSet hm
  · exact G₂.not_isDiag_of_mem_edgeSet hm

private noncomputable def simpleGraphEquivNonDiagBool {V : Type*} [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V → Bool) where
  toFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  invFun f := fromEdgeSet {e : Sym2 V | ∃ he : e ∈ nonDiagSym2Finset V, f ⟨e, he⟩ = true}
  left_inv G := by
    ext u v; simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_nonDiagSym2Finset_iff,
      Sym2.mk_isDiag_iff, mem_edgeSet, decide_eq_true_eq, exists_prop]
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
  right_inv f := by
    funext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using mem_nonDiagSym2Finset_iff.mp he
    have hmem : s(u, v) ∈ (fromEdgeSet
        {e' : Sym2 V | ∃ he' : e' ∈ nonDiagSym2Finset V, f ⟨e', he'⟩ = true}).edgeSet ↔
        f ⟨s(u, v), he⟩ = true := by
      simp only [mem_edgeSet, fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨fun hm ↦ hm.1.choose_spec, fun hf ↦ ⟨⟨he, hf⟩, hne⟩⟩
    change @decide _ (Classical.propDecidable _) = f ⟨s(u, v), he⟩
    cases Classical.propDecidable (s(u, v) ∈ (fromEdgeSet
        {e' : Sym2 V | ∃ he' : e' ∈ nonDiagSym2Finset V, f ⟨e', he'⟩ = true}).edgeSet) with
    | isFalse hnot => exact (Bool.eq_false_iff.mpr (mt hmem.mpr hnot)).symm
    | isTrue hyes => exact (hmem.mp hyes).symm

private lemma sum_prod_edgeBool {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → Bool → ℝ) :
    ∑ G : SimpleGraph V, (∏ e ∈ nonDiagSym2Finset V,
      w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _))) =
      ∏ e ∈ nonDiagSym2Finset V, ∑ b : Bool, w e b := by
  simp_rw [← Finset.prod_coe_sort (nonDiagSym2Finset V)]
  refine (Fintype.sum_equiv (simpleGraphEquivNonDiagBool (V := V)) _
    (fun f : (nonDiagSym2Finset V → Bool) ↦ ∏ e : nonDiagSym2Finset V, w e.1 (f e))
    fun _ ↦ rfl).trans (Fintype.prod_sum fun (e : nonDiagSym2Finset V) (b : Bool) ↦ w e.1 b).symm

private lemma sum_prod_edgePair {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → Bool → Bool → ℝ) :
    ∑ x : SimpleGraph V × SimpleGraph V, (∏ e ∈ nonDiagSym2Finset V,
      w e (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _))
        (@decide (e ∈ x.2.edgeSet) (Classical.propDecidable _))) =
      ∏ e ∈ nonDiagSym2Finset V, ∑ b : Bool × Bool, w e b.1 b.2 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V, (∏ e ∈ nonDiagSym2Finset V,
        w e (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _))
          (@decide (e ∈ G₂.edgeSet) (Classical.propDecidable _))) =
      ∏ e ∈ nonDiagSym2Finset V, ∑ b₂ : Bool,
        w e (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _)) b₂ :=
    fun G₁ ↦ sum_prod_edgeBool (fun e b₂ ↦
      w e (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _)) b₂)
  simp_rw [h1]; rw [sum_prod_edgeBool (fun e b₁ ↦ ∑ b₂ : Bool, w e b₁ b₂)]
  exact Finset.prod_congr rfl fun e _ ↦
    (Fintype.sum_prod_type fun b : Bool × Bool ↦ w e b.1 b.2).symm

private lemma bool_beq_of_eq {a b : Bool} (h : a = b) : a.beq b = true := by
  subst h; cases a <;> rfl

private lemma bool_beq_of_ne {a b : Bool} (h : a ≠ b) : a.beq b = false := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

/-- Edge-probability assignment for a `ρ`-noised rendition of `G` with noise parameter `q`. -/
noncomputable def noisedEdgeParam {V : Type*} (q ρ : unitInterval) (G : SimpleGraph V)
    (e : Sym2 V) : unitInterval :=
  ⟨@ite ℝ (e ∈ G.edgeSet) (Classical.propDecidable _)
      ((ρ : ℝ) + (1 - (ρ : ℝ)) * (q : ℝ)) ((1 - (ρ : ℝ)) * (q : ℝ)),
    by split_ifs; exacts [add_nonneg ρ.2.1 (mul_nonneg (sub_nonneg.mpr ρ.2.2) q.2.1),
      mul_nonneg (sub_nonneg.mpr ρ.2.2) q.2.1],
    by split_ifs; exacts [by linarith [mul_nonneg (sub_nonneg.mpr ρ.2.2) (sub_nonneg.mpr q.2.2),
        show (ρ : ℝ) + (1 - (ρ : ℝ)) * (q : ℝ) = 1 - (1 - (ρ : ℝ)) * (1 - (q : ℝ)) by ring],
      by nlinarith [ρ.2.1, ρ.2.2, q.2.1, q.2.2]]⟩

@[simp, grind =]
theorem coe_noisedEdgeParam {V : Type*} (q ρ : unitInterval) (G : SimpleGraph V) (e : Sym2 V)
    [Decidable (e ∈ G.edgeSet)] :
    (noisedEdgeParam q ρ G e : ℝ) =
      if e ∈ G.edgeSet then (ρ : ℝ) + (1 - (ρ : ℝ)) * (q : ℝ) else (1 - (ρ : ℝ)) * (q : ℝ) := by
  unfold noisedEdgeParam; dsimp only; split_ifs <;> rfl

/-- Parameterized `ρ`-noised rendition probability measure of `G : SimpleGraph V` with explicit
noise-graph Bernoulli parameter `q : unitInterval`. -/
noncomputable def noisedRenditionWithParam (V : Type*) [Fintype V] (q ρ : unitInterval)
    (G : SimpleGraph V) : Measure (SimpleGraph V) :=
  inhomogeneousRandomMeasure V (noisedEdgeParam q ρ G)

theorem noisedRenditionWithParam_def (V : Type*) [Fintype V] (q ρ : unitInterval)
    (G : SimpleGraph V) :
    noisedRenditionWithParam V q ρ G = inhomogeneousRandomMeasure V (noisedEdgeParam q ρ G) := rfl

/-- `noisedRenditionWithParam V q ρ G` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureNoisedRenditionWithParam (V : Type*) [Fintype V]
    (q ρ : unitInterval) (G : SimpleGraph V) :
    IsProbabilityMeasure (noisedRenditionWithParam V q ρ G) := by
  rw [noisedRenditionWithParam_def]; infer_instance

@[simp]
theorem noisedRenditionWithParam_zero (V : Type*) [Fintype V] (q : unitInterval)
    (G : SimpleGraph V) : noisedRenditionWithParam V q 0 G = G(V, q) := by
  classical have hp : noisedEdgeParam q 0 G = fun _ ↦ q := by ext e; simp
  rw [noisedRenditionWithParam_def, hp, inhomogeneousRandomMeasure_const_eq_binomialRandom]

@[simp]
theorem noisedRenditionWithParam_one (V : Type*) [Fintype V] (q : unitInterval)
    (G : SimpleGraph V) : noisedRenditionWithParam V q 1 G = Measure.dirac G := by
  classical
  refine measure_ext_singleton fun H ↦ ?_
  rw [noisedRenditionWithParam_def, inhomogeneousRandomMeasure_singleton,
    Measure.dirac_apply' G (measurableSet_singleton H)]
  by_cases hGH : G = H
  · subst hGH
    rw [Set.indicator_of_mem (Set.mem_singleton G), Pi.one_apply, inhomogeneousWeight_def,
      Finset.prod_eq_one fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he], ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hGH, inhomogeneousWeight_def]
    obtain ⟨e, hnd, he_diff⟩ := exists_nonDiag_edge_diff hGH
    rw [Finset.prod_eq_zero (mem_nonDiagSym2Finset_iff.mpr hnd)
      (by rcases he_diff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]), ENNReal.ofReal_zero]

private lemma measurable_noisedGraphMix {V : Type*} (G : SimpleGraph V) :
    Measurable (fun HS : SimpleGraph V × SimpleGraph V ↦ (G ⊓ HS.2) ⊔ (HS.1 \ HS.2)) :=
  measurable_iff_adj.mpr fun u v ↦ by
    simp only [sup_adj, inf_adj, sdiff_adj]
    exact (measurable_const.and (measurable_iff_adj.mp measurable_snd u v)).or
      ((measurable_iff_adj.mp measurable_fst u v).and
        (measurable_iff_adj.mp measurable_snd u v).not)

private lemma sum_noised_bool (q ρ : unitInterval) (bG bK : Bool) :
    (∑ b : Bool × Bool,
      if ((bG && b.2) || (b.1 && !b.2)).beq bK then
        (if b.1 then (q : ℝ) else 1 - (q : ℝ)) * (if b.2 then (ρ : ℝ) else 1 - (ρ : ℝ))
      else 0) =
      if bK then
        (if bG then (ρ : ℝ) + (1 - (ρ : ℝ)) * (q : ℝ) else (1 - (ρ : ℝ)) * (q : ℝ))
      else
        1 - (if bG then (ρ : ℝ) + (1 - (ρ : ℝ)) * (q : ℝ) else (1 - (ρ : ℝ)) * (q : ℝ)) := by
  cases bG <;> cases bK <;> (rw [sum_bool_prod]; simp [Bool.beq]; ring)

private lemma mem_noisedGraphMix_iff {V : Type*} (G H S K : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ H.edgeSet)]
    [DecidablePred (· ∈ S.edgeSet)] [DecidablePred (· ∈ K.edgeSet)] {e : Sym2 V} :
    (e ∈ ((G ⊓ S) ⊔ (H \ S)).edgeSet ↔ e ∈ K.edgeSet) ↔
      ((decide (e ∈ G.edgeSet) && decide (e ∈ S.edgeSet)) ||
        (decide (e ∈ H.edgeSet) && !decide (e ∈ S.edgeSet))) = decide (e ∈ K.edgeSet) := by
  simp only [edgeSet_sup, edgeSet_inf, edgeSet_sdiff, Set.mem_union, Set.mem_inter_iff,
    Set.mem_sdiff]
  by_cases hG : e ∈ G.edgeSet <;> by_cases hH : e ∈ H.edgeSet <;>
    by_cases hS : e ∈ S.edgeSet <;> by_cases hK : e ∈ K.edgeSet <;> simp [hG, hH, hS, hK]

/-- **Two-stage mixture representation (product form)**: `noisedRenditionWithParam V q ρ G` equals
the pushforward of `G(V, q) × G(V, ρ)` under `(H, S) ↦ (G ⊓ S) ⊔ (H \ S)`. -/
theorem noisedRenditionWithParam_eq_map_prod_binomialRandom (V : Type*) [Fintype V]
    (q ρ : unitInterval) (G : SimpleGraph V) :
    noisedRenditionWithParam V q ρ G =
      ((G(V, q)).prod (G(V, ρ))).map (fun HS ↦ (G ⊓ HS.2) ⊔ (HS.1 \ HS.2)) := by
  classical
  have : IsProbabilityMeasure
      (((G(V, q)).prod (G(V, ρ))).map (fun HS ↦ (G ⊓ HS.2) ⊔ (HS.1 \ HS.2))) :=
    ⟨by rw [Measure.map_apply (measurable_noisedGraphMix G) .univ, Set.preimage_univ, measure_univ]⟩
  refine measure_ext_real_singleton fun K ↦ ?_
  rw [noisedRenditionWithParam_def, inhomogeneousRandomMeasure_real_singleton,
    map_measureReal_apply (measurable_noisedGraphMix G) (measurableSet_singleton K),
    ← inhomogeneousRandomMeasure_const_eq_binomialRandom V q,
    ← inhomogeneousRandomMeasure_const_eq_binomialRandom V ρ,
    measureReal_eq_sum_indicator_singleton]
  set M : Set (SimpleGraph V × SimpleGraph V) :=
    (fun HS : SimpleGraph V × SimpleGraph V ↦ (G ⊓ HS.2) ⊔ (HS.1 \ HS.2)) ⁻¹' {K}
  have hprod_sing : ∀ x : SimpleGraph V × SimpleGraph V,
      ((inhomogeneousRandomMeasure V (fun _ ↦ q)).prod
        (inhomogeneousRandomMeasure V (fun _ ↦ ρ))).real {x} =
      inhomogeneousWeight (fun _ ↦ q) x.1 * inhomogeneousWeight (fun _ ↦ ρ) x.2 := fun ⟨H, S⟩ ↦ by
    have hp : ({(H, S)} : Set (SimpleGraph V × SimpleGraph V)) = {H} ×ˢ {S} := by
      ext y; simp [Prod.ext_iff]
    rw [measureReal_def, hp, Measure.prod_prod, inhomogeneousRandomMeasure_singleton,
      inhomogeneousRandomMeasure_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inhomogeneousWeight_nonneg _ H),
      ENNReal.toReal_ofReal (inhomogeneousWeight_nonneg _ S)]
  simp_rw [hprod_sing]
  let w : Sym2 V → Bool → Bool → ℝ := fun e bH bS ↦
    if ((decide (e ∈ G.edgeSet) && bS) || (bH && !bS)).beq (decide (e ∈ K.edgeSet)) then
      (if bH then (q : ℝ) else 1 - (q : ℝ)) * (if bS then (ρ : ℝ) else 1 - (ρ : ℝ))
    else 0
  have hterm : ∀ x : SimpleGraph V × SimpleGraph V,
      M.indicator
        (fun x ↦ inhomogeneousWeight (fun _ ↦ q) x.1 * inhomogeneousWeight (fun _ ↦ ρ) x.2) x =
      ∏ e ∈ nonDiagSym2Finset V, w e (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _))
        (@decide (e ∈ x.2.edgeSet) (Classical.propDecidable _)) := fun ⟨H, S⟩ ↦ by
    have hmem_iff : (H, S) ∈ M ↔ ∀ e ∈ nonDiagSym2Finset V,
        ((decide (e ∈ G.edgeSet) && decide (e ∈ S.edgeSet)) ||
          (decide (e ∈ H.edgeSet) && !decide (e ∈ S.edgeSet))) = decide (e ∈ K.edgeSet) := by
      simp only [M, Set.mem_preimage, Set.mem_singleton_iff, ← edgeSet_inj, Set.ext_iff,
        mem_nonDiagSym2Finset_iff]
      refine ⟨fun hall e _ ↦ (mem_noisedGraphMix_iff G H S K).mp (hall e), fun hall e ↦ ?_⟩
      by_cases hnd : ¬ e.IsDiag
      · exact (mem_noisedGraphMix_iff G H S K).mpr (hall e hnd)
      · push Not at hnd
        exact iff_of_false (fun hm ↦ ((G ⊓ S) ⊔ (H \ S)).not_isDiag_of_mem_edgeSet hm hnd)
          (fun hm ↦ K.not_isDiag_of_mem_edgeSet hm hnd)
    have hdH : ∀ e : Sym2 V,
        @decide (e ∈ H.edgeSet) (Classical.propDecidable _) = decide (e ∈ H.edgeSet) := fun e ↦ by
      by_cases h : e ∈ H.edgeSet <;> simp [h]
    have hdS : ∀ e : Sym2 V,
        @decide (e ∈ S.edgeSet) (Classical.propDecidable _) = decide (e ∈ S.edgeSet) := fun e ↦ by
      by_cases h : e ∈ S.edgeSet <;> simp [h]
    by_cases hx : (H, S) ∈ M
    · rw [Set.indicator_of_mem hx, inhomogeneousWeight_def, inhomogeneousWeight_def,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e heU ↦ ?_
      dsimp only [w]; rw [hdH e, hdS e, bool_beq_of_eq (hmem_iff.mp hx e heU), ite_eq_left rfl]
      by_cases hH : e ∈ H.edgeSet <;> by_cases hS : e ∈ S.edgeSet <;> simp [hH, hS]
    · rw [Set.indicator_of_notMem hx]
      have hfail : ∃ e ∈ nonDiagSym2Finset V,
          ((decide (e ∈ G.edgeSet) && decide (e ∈ S.edgeSet)) ||
            (decide (e ∈ H.edgeSet) && !decide (e ∈ S.edgeSet))) ≠ decide (e ∈ K.edgeSet) := by
        by_contra hall; push Not at hall; exact hx (hmem_iff.mpr hall)
      obtain ⟨e, heU, hne⟩ := hfail; refine (Finset.prod_eq_zero heU ?_).symm
      dsimp only [w]; rw [hdH e, hdS e, bool_beq_of_ne hne]; rfl
  simp_rw [hterm]; rw [sum_prod_edgePair, inhomogeneousWeight_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_; dsimp only [w]; rw [sum_noised_bool]
  by_cases hG : e ∈ G.edgeSet <;> by_cases hK : e ∈ K.edgeSet <;> simp [hG, hK]

/-- **Two-stage mixture representation (`bind` form)**: sampling `H ~ G(V, q)` and independent
`Ber(ρ)` trials `S ~ G(V, ρ)` recovers `noisedRenditionWithParam V q ρ G`. -/
theorem noisedRenditionWithParam_eq_bind_binomialRandom (V : Type*) [Fintype V]
    (q ρ : unitInterval) (G : SimpleGraph V) :
    noisedRenditionWithParam V q ρ G =
      (G(V, q)).bind (fun H ↦ (G(V, ρ)).map (fun S ↦ (G ⊓ S) ⊔ (H \ S))) := by
  rw [noisedRenditionWithParam_eq_map_prod_binomialRandom]
  have hm_ker : Measurable (fun H : SimpleGraph V ↦
      (G(V, ρ)).map (fun S ↦ (G ⊓ S) ⊔ (H \ S))) := measurable_of_countable _
  refine measure_ext_singleton fun K ↦ ?_
  have hmK : MeasurableSet ({K} : Set (SimpleGraph V)) := measurableSet_singleton K
  rw [Measure.map_apply (measurable_noisedGraphMix G) hmK,
    Measure.prod_apply ((measurable_noisedGraphMix G) hmK),
    Measure.bind_apply hmK hm_ker.aemeasurable]
  refine lintegral_congr fun H ↦ ?_
  rw [Measure.map_apply (measurable_of_countable (fun S : SimpleGraph V ↦ (G ⊓ S) ⊔ (H \ S))) hmK]
  rfl

/-- The `ρ`-noised rendition law of `G : SimpleGraph V`, instantiated at `G`'s empirical edge
density `G.edgeSet.ncard / (Fintype.card V).choose 2 ∈ [0, 1]`. -/
noncomputable def noisedRendition (V : Type*) [Fintype V] (ρ : unitInterval)
    (G : SimpleGraph V) : Measure (SimpleGraph V) :=
  noisedRenditionWithParam V ⟨(G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      classical
      have htop : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (htop ▸ Set.ncard_le_ncard
        G.edgeSet_subset_compl_diagSet (Set.toFinite _))) (Nat.cast_nonneg _)⟩ ρ G

theorem noisedRendition_def (V : Type*) [Fintype V] (ρ : unitInterval) (G : SimpleGraph V) :
    ∃ hmem : (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ) ∈ I,
      noisedRendition V ρ G = noisedRenditionWithParam V
        ⟨(G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ), hmem⟩ ρ G := ⟨_, rfl⟩

/-- Rewriting `noisedRendition V ρ G` to `noisedRenditionWithParam V q ρ G` for any `q` matching
`G`'s empirical edge density. -/
theorem noisedRendition_eq_noisedRenditionWithParam {V : Type*} [Fintype V] (ρ : unitInterval)
    (G : SimpleGraph V) {q : unitInterval}
    (hq : (q : ℝ) = (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ)) :
    noisedRendition V ρ G = noisedRenditionWithParam V q ρ G := by
  obtain ⟨_, hdef⟩ := noisedRendition_def V ρ G; rw [hdef]; congr 1; exact Subtype.ext hq.symm

/-- `noisedRendition V ρ G` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureNoisedRendition (V : Type*) [Fintype V] (ρ : unitInterval)
    (G : SimpleGraph V) : IsProbabilityMeasure (noisedRendition V ρ G) := by
  obtain ⟨_, hdef⟩ := noisedRendition_def V ρ G; rw [hdef]; infer_instance

/-- **Correlated Erdős–Rényi equivalence for $\rho$-noised renditions**: drawing `G₁ ~ G(V, q)` and
`G₂ ~ noisedRenditionWithParam V q ρ G₁` yields `correlatedBernoulliMeasure V (fun _ ↦ q) ρ`. -/
theorem bind_binomialRandom_noisedRenditionWithParam (V : Type*) [Fintype V] (q ρ : unitInterval) :
    (G(V, q)).bind (fun G₁ ↦ (noisedRenditionWithParam V q ρ G₁).map (fun G₂ ↦ (G₁, G₂))) =
      correlatedBernoulliMeasure V (fun _ ↦ q) ρ := by
  classical
  have hm_ker : Measurable (fun G₁ : SimpleGraph V ↦
      (noisedRenditionWithParam V q ρ G₁).map (fun G₂ ↦ (G₁, G₂))) := measurable_of_countable _
  refine measure_ext_singleton fun ⟨H₁, H₂⟩ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton (H₁, H₂)) hm_ker.aemeasurable,
    correlatedBernoulliMeasure_singleton, lintegral_fintype]
  have hterm : ∀ G₁ : SimpleGraph V,
      ((noisedRenditionWithParam V q ρ G₁).map (fun G₂ ↦ (G₁, G₂))) {(H₁, H₂)} * G(V, q) {G₁} =
      if G₁ = H₁ then noisedRenditionWithParam V q ρ H₁ {H₂} * G(V, q) {H₁} else 0 := fun G₁ ↦ by
    rw [Measure.map_apply (measurable_of_countable (fun G₂ : SimpleGraph V ↦ (G₁, G₂)))
      (measurableSet_singleton (H₁, H₂))]
    by_cases hG₁ : G₁ = H₁
    · subst hG₁; rw [ite_eq_left rfl, show (fun G₂ : SimpleGraph V ↦ (G₁, G₂)) ⁻¹' {(G₁, H₂)} =
        {H₂} by ext G₂; simp]
    · rw [ite_eq_right hG₁, show (fun G₂ : SimpleGraph V ↦ (G₁, G₂)) ⁻¹' {(H₁, H₂)} = ∅ by
        ext G₂; simp [hG₁], measure_empty, zero_mul]
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ H₁, ite_eq_left (Finset.mem_univ H₁),
    ← inhomogeneousRandomMeasure_const_eq_binomialRandom V q, noisedRenditionWithParam_def,
    inhomogeneousRandomMeasure_singleton, inhomogeneousRandomMeasure_singleton,
    ← ENNReal.ofReal_mul (inhomogeneousWeight_nonneg _ H₂)]
  congr 1; rw [inhomogeneousWeight_def, inhomogeneousWeight_def, correlatedBernoulliWeight_def,
    ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases h1 : e ∈ H₁.edgeSet <;> by_cases h2 : e ∈ H₂.edgeSet <;>
    simp only [coe_noisedEdgeParam, h1, h2, decide_true, decide_false, ↓reduceIte,
      correlatedEdgeProb_true_true, correlatedEdgeProb_true_false,
      correlatedEdgeProb_false_true, correlatedEdgeProb_false_false] <;> ring

/-- **Correlated Erdős–Rényi pair characterization for $\rho$-noised renditions**: drawing
`G₁ ~ G(V, q)` and `G₂ ~ noisedRenditionWithParam V q ρ G₁` yields a correlated Bernoulli random
graph pair with edge correlation `ρ` and total correlation `graphTotalCorr (fun _ ↦ q) ρ = ρ`. -/
theorem isCorrelatedBernoulliPair_bind_noisedRenditionWithParam (V : Type*) [Fintype V]
    (q ρ : unitInterval) :
    IsCorrelatedBernoulliPair
        ((G(V, q)).bind (fun G₁ ↦ (noisedRenditionWithParam V q ρ G₁).map (fun G₂ ↦ (G₁, G₂))))
        (fun _ : Sym2 V ↦ q) ρ Prod.fst Prod.snd ∧
      graphTotalCorr (fun _ : Sym2 V ↦ q) ρ = (ρ : ℝ) := by
  refine ⟨?_, graphTotalCorr_const q ρ⟩
  rw [bind_binomialRandom_noisedRenditionWithParam]
  exact isCorrelatedBernoulliPair_fst_snd (fun _ : Sym2 V ↦ q) ρ

end NoisedRendition
end Papers.arxiv_2103_00624
