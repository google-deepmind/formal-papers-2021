module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2106_01875.Model

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cliques in Geometric Inhomogeneous Random Graphs: Clique Counts & Moments (`arxiv-2106.01875`)

This module formalizes $k$-clique events, the total $k$-clique count $N(\mathcal{K}_k)$, attribute
exchangeability across injective $k$-tuples, restricted $k$-clique counts $N(\mathcal{K}_k, S)$, and
their exact first-moment and overlapping-pair second-moment formulas for `arXiv:2106.01875v3`
(*Cliques in geometric inhomogeneous random graphs*, R. Michielan, C. Stegehuis).

## Main declarations

* **Clique events and total count**: `girgCliqueEvent`, `girgCliqueEvent_def`,
  `mem_girgCliqueEvent`, `measurableSet_girgCliqueEvent`, `girgCliqueCount`, `girgCliqueCount_def`,
  `girgCliqueCount_nonneg`, `girgCliqueCount_eq_sum_orderEmb`, `girgOffDiagPairs`,
  `girgOffDiagPairs_def`, `mem_girgOffDiagPairs`.
* **Conditional clique expectations and exchangeability**: `girgMeasure_real_inter_cliqueEvent`,
  `girgTupleProj`, `girgTupleProj_def`, `girgTupleProj_fst`, `girgTupleProj_snd`,
  `measurable_girgTupleProj`, `measurePreserving_girgTupleProj`, `measurable_girgTupleProd`,
  `girgMeasure_real_tuple_cliqueEvent_eq`.
* **Restricted clique counts, expectation, and variance**: `girgTupleCliqueCount`,
  `girgTupleCliqueCount_def`, `girgTupleCliqueCount_nonneg`, `girgTupleCliqueCount_mono`,
  `girgTupleCliqueCount_le_girgCliqueCount`, `girgCliqueCount_eq_add_girgTupleCliqueCount`,
  `measurable_girgTupleCliqueCount`, `memLp_girgTupleCliqueCount`, `integral_girgTupleCliqueCount`,
  `variance_girgTupleCliqueCount_le`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- Section 2 (`N(\mathcal{K}_k)`), ``: `girgCliqueCount`,
  `girgCliqueCount_eq_sum_orderEmb`, `girgTupleCliqueCount`, `integral_girgTupleCliqueCount`.
- `` (variance decomposition into overlapping pairs):
  `variance_girgTupleCliqueCount_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-- Event that an injective $k$-tuple `v : Fin k ↪ Fin n` induces a $k$-clique in `ω.2`. -/
def girgCliqueEvent {d n k : ℕ} (v : Fin k ↪ Fin n) : Set (GirgSampleSpace d n) :=
  {ω | ∀ i j : Fin k, i ≠ j → ω.2.Adj (v i) (v j)}

/-- Definitional unfolding of `girgCliqueEvent`. -/
theorem girgCliqueEvent_def {d n k : ℕ} (v : Fin k ↪ Fin n) :
    girgCliqueEvent (d := d) v = {ω | ∀ i j : Fin k, i ≠ j → ω.2.Adj (v i) (v j)} := by rfl

@[simp, grind =]
theorem mem_girgCliqueEvent {d n k : ℕ} {v : Fin k ↪ Fin n} {ω : GirgSampleSpace d n} :
    ω ∈ girgCliqueEvent v ↔ ∀ i j : Fin k, i ≠ j → ω.2.Adj (v i) (v j) := by rfl

/-- `girgCliqueEvent v` is measurable in `GirgSampleSpace d n`. -/
theorem measurableSet_girgCliqueEvent {d n k : ℕ} (v : Fin k ↪ Fin n) :
    MeasurableSet (girgCliqueEvent (d := d) v) :=
  (Set.toFinite {G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)}).measurableSet
    |>.preimage measurable_snd

/-- Total number $N(\mathcal{K}_k)$ of $k$-cliques in `ω.2`, valued in `ℝ`. -/
def girgCliqueCount {d n : ℕ} (k : ℕ) (ω : GirgSampleSpace d n) : ℝ :=
  let _ := Classical.decRel ω.2.Adj; ((ω.2.cliqueFinset k).card : ℝ)

/-- Formula for `girgCliqueCount` via `SimpleGraph.cliqueFinset`. -/
theorem girgCliqueCount_def {d n : ℕ} (k : ℕ) (ω : GirgSampleSpace d n) [DecidableRel ω.2.Adj] :
    girgCliqueCount k ω = ((ω.2.cliqueFinset k).card : ℝ) := by
  have hfin : @SimpleGraph.cliqueFinset (Fin n) ω.2 _ _ (Classical.decRel ω.2.Adj) k =
      ω.2.cliqueFinset k := by ext s; simp
  unfold girgCliqueCount; dsimp only; rw [hfin]

/-- `girgCliqueCount k ω` is nonnegative. -/
theorem girgCliqueCount_nonneg {d n : ℕ} (k : ℕ) (ω : GirgSampleSpace d n) :
    0 ≤ girgCliqueCount k ω := by classical rw [girgCliqueCount_def]; exact Nat.cast_nonneg _

private def orderEmbEquivPowersetCard (n k : ℕ) :
    (Fin k ↪o Fin n) ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun v := ⟨Finset.univ.map v.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun s := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  left_inv v := (Finset.orderEmbOfFin_unique' (by simp) fun i ↦
    Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩).symm
  right_inv s := Subtype.ext <| Finset.map_orderEmbOfFin_univ s.1 _

private lemma card_orderEmb_fin (n k : ℕ) : Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  rw [Fintype.card_congr (orderEmbEquivPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Decomposition of $N(\mathcal{K}_k)$ as the sum of clique indicators over `Fin k ↪o Fin n`. -/
theorem girgCliqueCount_eq_sum_orderEmb {d n : ℕ} (k : ℕ) (ω : GirgSampleSpace d n) :
    girgCliqueCount k ω =
      ∑ v : Fin k ↪o Fin n, (girgCliqueEvent (d := d) v.toEmbedding).indicator 1 ω := by
  classical
  rw [girgCliqueCount_def]
  have hsub : ω.2.cliqueFinset k = ((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun s : Finset (Fin n) ↦ ω.2.IsClique (s : Set (Fin n))) := by
    ext s; simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      Finset.mem_powersetCard, and_comm]
  rw [hsub, Finset.card_filter, Nat.cast_sum]
  refine (Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun s ↦ ((if ω.2.IsClique (s : Set (Fin n)) then 1 else 0 : ℕ) : ℝ))).symm.trans ?_
  refine (Fintype.sum_equiv (orderEmbEquivPowersetCard n k)
    (fun v : Fin k ↪o Fin n ↦ (girgCliqueEvent (d := d) v.toEmbedding).indicator 1 ω)
    (fun s : (Finset.univ : Finset (Fin n)).powersetCard k ↦
      ((if ω.2.IsClique (s.1 : Set (Fin n)) then 1 else 0 : ℕ) : ℝ)) fun v ↦ ?_).symm
  have hiff : ω ∈ girgCliqueEvent v.toEmbedding ↔
      ω.2.IsClique ((orderEmbEquivPowersetCard n k v).1 : Set (Fin n)) := by
    simp only [mem_girgCliqueEvent, orderEmbEquivPowersetCard, Equiv.coe_fn_mk, Finset.coe_map,
      Finset.coe_univ, Set.image_univ, SimpleGraph.IsClique, Set.Pairwise, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h i j hij ↦ h i j (fun hEq ↦ hij (congrArg v hEq)),
      fun h i j hij ↦ h i j (v.injective.ne hij)⟩
  by_cases h : ω ∈ girgCliqueEvent v.toEmbedding
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Finset of strictly ordered index pairs $(i, j) \in \mathrm{Fin}\,k \times \mathrm{Fin}\,k$. -/
def girgOffDiagPairs (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.1 < p.2)

/-- Definitional unfolding of `girgOffDiagPairs`. -/
theorem girgOffDiagPairs_def (k : ℕ) :
    girgOffDiagPairs k = Finset.univ.filter (fun p ↦ p.1 < p.2) := by rfl

@[simp, grind =]
theorem mem_girgOffDiagPairs {k : ℕ} {p : Fin k × Fin k} : p ∈ girgOffDiagPairs k ↔ p.1 < p.2 := by
  simp [girgOffDiagPairs_def]

private lemma injOn_mk_girgOffDiagPairs {n k : ℕ} (v : Fin k ↪ Fin n) :
    Set.InjOn (fun p : Fin k × Fin k ↦ s(v p.1, v p.2)) (girgOffDiagPairs k) := by
  intro p hp q hq hEq
  rw [Finset.mem_coe, mem_girgOffDiagPairs] at hp hq
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (v.injective h1) (v.injective h2)
  · exact (lt_asymm hp (v.injective h1 ▸ v.injective h2 ▸ hq)).elim

private lemma cliqueSet_eq_edgeCylinder {n k : ℕ} (v : Fin k ↪ Fin n) :
    {G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)} =
      {G : SimpleGraph (Fin n) |
        (∀ e ∈ (girgOffDiagPairs k).image (fun p ↦ s(v p.1, v p.2)), e ∈ G.edgeSet) ∧
          (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∉ G.edgeSet)} := by
  ext G
  simp only [Set.mem_ofPred_eq, Finset.mem_image, mem_girgOffDiagPairs, Prod.exists,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · rintro h _ ⟨i, j, hij, rfl⟩; exact G.mem_edgeSet.mpr (h i j hij.ne)
  · intro h i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact G.mem_edgeSet.mp (h s(v i, v j) ⟨i, j, hlt, rfl⟩)
    · exact (G.mem_edgeSet.mp (h s(v j, v i) ⟨j, i, hgt, rfl⟩)).symm

private lemma girgGraphKernel_clique {d : ℕ} (w₀ τ γ : ℝ) {n k : ℕ} (v : Fin k ↪ Fin n)
    (wx : GirgAttrSpace d n) :
    girgGraphKernel d w₀ τ γ n wx
        {G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)} =
      ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) := by
  rw [girgGraphKernel_apply, cliqueSet_eq_edgeCylinder v]
  have hnd : ∀ e ∈ (girgOffDiagPairs k).image (fun p ↦ s(v p.1, v p.2)), ¬ e.IsDiag := by
    intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Sym2.mk_isDiag_iff.not.mpr (v.injective.ne (mem_girgOffDiagPairs.mp hp).ne)
  rw [SimpleGraph.inhomogeneousRandomMeasure_cylinder _ hnd (by simp)
    (Finset.disjoint_empty_right _)]
  simp only [Finset.prod_empty, mul_one]; rw [Finset.prod_image (injOn_mk_girgOffDiagPairs v)]

/-- Exact conditional clique expectation over measurable `B : Set (GirgAttrSpace d n)`. -/
theorem girgMeasure_real_inter_cliqueEvent {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    (γ : ℝ) {n k : ℕ} (v : Fin k ↪ Fin n) {B : Set (GirgAttrSpace d n)} (hB : MeasurableSet B) :
    (girgMeasure d w₀ τ γ n).real ({ω | ω.1 ∈ B} ∩ girgCliqueEvent v) =
      ∫ wx in B, (∏ p ∈ girgOffDiagPairs k,
        (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) ∂(girgAttrMeasure d w₀ τ n) := by
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ n
  let C : Set (SimpleGraph (Fin n)) := {G | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)}
  have hprod : {ω : GirgSampleSpace d n | ω.1 ∈ B} ∩ girgCliqueEvent v = B ×ˢ C := rfl
  have hker := girgGraphKernel_clique (d := d) w₀ τ γ v
  rw [hprod, measureReal_def, girgMeasure_def,
    Measure.compProd_apply_prod hB (Set.toFinite C).measurableSet]
  simp_rw [C, hker]
  have hf_meas : Measurable (fun wx : GirgAttrSpace d n ↦
      ∏ p ∈ girgOffDiagPairs k, (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) :=
    Finset.measurable_prod _ fun p _ ↦ measurable_girgEdgeProb_coe d w₀ τ γ n s(v p.1, v p.2)
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun wx ↦ Finset.prod_nonneg fun p _ ↦
      (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2)).2.1)
    hf_meas.aestronglyMeasurable).symm

/-- Coordinate projection of `GirgAttrSpace d n` onto a $k$-tuple `v : Fin k ↪ Fin n`. -/
def girgTupleProj {d n k : ℕ} (v : Fin k ↪ Fin n) (wx : GirgAttrSpace d n) : GirgAttrSpace d k :=
  (fun i ↦ wx.1 (v i), fun i ↦ wx.2 (v i))

/-- Definitional unfolding of `girgTupleProj`. -/
theorem girgTupleProj_def {d n k : ℕ} (v : Fin k ↪ Fin n) (wx : GirgAttrSpace d n) :
    girgTupleProj v wx = (fun i ↦ wx.1 (v i), fun i ↦ wx.2 (v i)) := by rfl

@[simp, grind =]
theorem girgTupleProj_fst {d n k : ℕ} (v : Fin k ↪ Fin n) (wx : GirgAttrSpace d n) (i : Fin k) :
    (girgTupleProj v wx).1 i = wx.1 (v i) := by rfl

@[simp, grind =]
theorem girgTupleProj_snd {d n k : ℕ} (v : Fin k ↪ Fin n) (wx : GirgAttrSpace d n) (i : Fin k) :
    (girgTupleProj v wx).2 i = wx.2 (v i) := by rfl

/-- `girgTupleProj v` is measurable. -/
@[fun_prop]
theorem measurable_girgTupleProj {d n k : ℕ} (v : Fin k ↪ Fin n) :
    Measurable (girgTupleProj (d := d) v) :=
  (Measurable.of_eval fun i ↦ (measurable_pi_apply (v i)).comp measurable_fst).prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (v i)).comp measurable_snd)

private lemma measurePreserving_pi_comp_embedding {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {n k : ℕ} (v : Fin k ↪ Fin n) :
    MeasurePreserving (fun (x : Fin n → α) (i : Fin k) ↦ x (v i))
      (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin k ↦ ν) := by
  classical
  have hf : Measurable (fun (x : Fin n → α) (i : Fin k) ↦ x (v i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (v i)
  refine ⟨hf, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set α := fun j ↦ if h : ∃ i : Fin k, v i = j then s h.choose else Set.univ
  have hpre : (fun (x : Fin n → α) (i : Fin k) ↦ x (v i)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, t]
    refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
    · split_ifs with h
      · simpa only [h.choose_spec] using hx h.choose
      · trivial
    · have hxi := hx (v i); split_ifs at hxi with h
      · rwa [v.injective h.choose_spec] at hxi
      · exact (h ⟨i, rfl⟩).elim
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map v))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [t]; split_ifs with h
    · rw [v.injective h.choose_spec]
    · exact (h ⟨i, rfl⟩).elim
  · intro j _ hj; dsimp only [t]; split_ifs with h
    · rcases h with ⟨i, rfl⟩; exact (hj (Finset.mem_map_of_mem v (Finset.mem_univ i))).elim
    · exact measure_univ

/-- Exchangeability of i.i.d. vertex attributes: projecting onto `v : Fin k ↪ Fin n` preserves
`girgAttrMeasure`. -/
theorem measurePreserving_girgTupleProj {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    {n k : ℕ} (v : Fin k ↪ Fin n) :
    MeasurePreserving (girgTupleProj v) (girgAttrMeasure d w₀ τ n) (girgAttrMeasure d w₀ τ k) := by
  let _ : IsProbabilityMeasure (paretoMeasure w₀ (τ - 1)) :=
    isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  rw [girgAttrMeasure_def, girgAttrMeasure_def]
  exact (measurePreserving_pi_comp_embedding (paretoMeasure w₀ (τ - 1)) v).prod
    (measurePreserving_pi_comp_embedding (volume : Measure (UnitAddTorus (Fin d))) v)

/-- Measurability of the $k$-tuple connection probability product on `GirgAttrSpace d k`. -/
@[fun_prop]
theorem measurable_girgTupleProd {d k : ℕ} (γ scale : ℝ) :
    Measurable (fun wx : GirgAttrSpace d k ↦ ∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ scale (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖) := by
  refine Finset.measurable_prod _ fun p _ ↦ ?_
  have hw1 : Measurable (fun wx : GirgAttrSpace d k ↦ wx.1 p.1) :=
    (measurable_pi_apply p.1).comp measurable_fst
  have hw2 : Measurable (fun wx : GirgAttrSpace d k ↦ wx.1 p.2) :=
    (measurable_pi_apply p.2).comp measurable_fst
  have hnorm : Measurable (fun wx : GirgAttrSpace d k ↦ ‖wx.2 p.1 - wx.2 p.2‖) := by
    simp_rw [← dist_eq_norm]
    exact continuous_dist.measurable.comp
      (((measurable_pi_apply p.1).comp measurable_snd).prodMk
        ((measurable_pi_apply p.2).comp measurable_snd))
  exact (measurable_girgConnProb d γ scale).comp (hw1.prodMk (hw2.prodMk hnorm))

/-- By exchangeability, the probability of `{ω | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v` is
independent of `v : Fin k ↪ Fin n`. -/
theorem girgMeasure_real_tuple_cliqueEvent_eq {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    (γ : ℝ) {n k : ℕ} (v : Fin k ↪ Fin n) {S : Set (GirgAttrSpace d k)} (hS : MeasurableSet S) :
    (girgMeasure d w₀ τ γ n).real ({ω | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v) =
      ∫ wx in S, (∏ p ∈ girgOffDiagPairs k, girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1)
        (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖) ∂(girgAttrMeasure d w₀ τ k) := by
  have hmp := measurePreserving_girgTupleProj (d := d) hw₀ hτ v
  have hset : {ω : GirgSampleSpace d n | girgTupleProj v ω.1 ∈ S} =
      {ω | ω.1 ∈ girgTupleProj v ⁻¹' S} := rfl
  rw [hset, girgMeasure_real_inter_cliqueEvent hw₀ hτ γ v
    (hS.preimage (measurable_girgTupleProj v))]
  set g : GirgAttrSpace d k → ℝ := fun wx ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖
  have hcomp : ∀ wx : GirgAttrSpace d n, (∏ p ∈ girgOffDiagPairs k,
      (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) = g (girgTupleProj v wx) :=
    fun wx ↦ by simp [g, girgEdgeProb_mk, girgTupleProj_def]
  simp_rw [hcomp]
  rw [← hmp.map_eq, setIntegral_map hS
    (hmp.map_eq ▸ (measurable_girgTupleProd γ ((n : ℝ) * girgMean w₀ τ)).aestronglyMeasurable)
    (measurable_girgTupleProj v).aemeasurable]

/-- Count of $k$-cliques whose ordered vertex tuple attributes lie in `S`. -/
def girgTupleCliqueCount {d n k : ℕ} (S : Set (GirgAttrSpace d k)) (ω : GirgSampleSpace d n) : ℝ :=
  ∑ v : Fin k ↪o Fin n, ({ω' : GirgSampleSpace d n | girgTupleProj v.toEmbedding ω'.1 ∈ S} ∩
    girgCliqueEvent v.toEmbedding).indicator 1 ω

/-- Definitional unfolding of `girgTupleCliqueCount`. -/
theorem girgTupleCliqueCount_def {d n k : ℕ} (S : Set (GirgAttrSpace d k))
    (ω : GirgSampleSpace d n) :
    girgTupleCliqueCount S ω = ∑ v : Fin k ↪o Fin n,
      ({ω' : GirgSampleSpace d n | girgTupleProj v.toEmbedding ω'.1 ∈ S} ∩
        girgCliqueEvent v.toEmbedding).indicator 1 ω := by rfl

/-- `girgTupleCliqueCount S ω` is nonnegative. -/
theorem girgTupleCliqueCount_nonneg {d n k : ℕ} (S : Set (GirgAttrSpace d k))
    (ω : GirgSampleSpace d n) : 0 ≤ girgTupleCliqueCount S ω := by
  rw [girgTupleCliqueCount_def]
  exact Finset.sum_nonneg fun v _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- `girgTupleCliqueCount` is monotone in `S`. -/
theorem girgTupleCliqueCount_mono {d n k : ℕ} {S T : Set (GirgAttrSpace d k)} (hST : S ⊆ T)
    (ω : GirgSampleSpace d n) : girgTupleCliqueCount S ω ≤ girgTupleCliqueCount T ω := by
  rw [girgTupleCliqueCount_def, girgTupleCliqueCount_def]
  refine Finset.sum_le_sum fun v _ ↦ Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le_one) ω
  exact fun _ h ↦ ⟨hST h.1, h.2⟩

/-- `girgTupleCliqueCount S ω` never exceeds `girgCliqueCount k ω`. -/
theorem girgTupleCliqueCount_le_girgCliqueCount {d n k : ℕ} (S : Set (GirgAttrSpace d k))
    (ω : GirgSampleSpace d n) : girgTupleCliqueCount S ω ≤ girgCliqueCount k ω := by
  rw [girgTupleCliqueCount_def, girgCliqueCount_eq_sum_orderEmb]
  exact Finset.sum_le_sum fun v _ ↦
    Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun _ ↦ zero_le_one) ω

/-- Partition of `girgCliqueCount` along `S` and `Sᶜ`. -/
theorem girgCliqueCount_eq_add_girgTupleCliqueCount {d n k : ℕ} (S : Set (GirgAttrSpace d k))
    (ω : GirgSampleSpace d n) :
    girgCliqueCount k ω = girgTupleCliqueCount S ω + girgTupleCliqueCount Sᶜ ω := by
  rw [girgCliqueCount_eq_sum_orderEmb, girgTupleCliqueCount_def, girgTupleCliqueCount_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hS : girgTupleProj v.toEmbedding ω.1 ∈ S <;>
    by_cases hC : ω ∈ girgCliqueEvent v.toEmbedding <;> simp [hS, hC]

private lemma measurableSet_girgTupleCliqueTerm {d n k : ℕ} {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) (v : Fin k ↪ Fin n) :
    MeasurableSet ({ω : GirgSampleSpace d n | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v) :=
  ((hS.preimage (measurable_girgTupleProj v)).preimage measurable_fst).inter
    (measurableSet_girgCliqueEvent v)

/-- For measurable `S`, `girgTupleCliqueCount S` is measurable. -/
theorem measurable_girgTupleCliqueCount {d n k : ℕ} {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) :
    Measurable (girgTupleCliqueCount S : GirgSampleSpace d n → ℝ) := by
  have hEq : (girgTupleCliqueCount S : GirgSampleSpace d n → ℝ) = fun ω ↦ ∑ v : Fin k ↪o Fin n,
      ({ω' : GirgSampleSpace d n | girgTupleProj v.toEmbedding ω'.1 ∈ S} ∩
        girgCliqueEvent v.toEmbedding).indicator (fun _ ↦ (1 : ℝ)) ω :=
    funext (girgTupleCliqueCount_def S)
  rw [hEq]
  exact Finset.measurable_sum Finset.univ fun v _ ↦
    (measurable_const : Measurable fun _ : GirgSampleSpace d n ↦ (1 : ℝ)).indicator
      (measurableSet_girgTupleCliqueTerm hS v.toEmbedding)

/-- For measurable `S`, `girgTupleCliqueCount S` belongs to $L^2(\mu)$ for any finite `μ`. -/
theorem memLp_girgTupleCliqueCount {d n k : ℕ} {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) (μ : Measure (GirgSampleSpace d n)) [IsFiniteMeasure μ] :
    MemLp (girgTupleCliqueCount S) 2 μ := by
  have hEq : girgTupleCliqueCount S = ∑ v : Fin k ↪o Fin n,
      ({ω' : GirgSampleSpace d n | girgTupleProj v.toEmbedding ω'.1 ∈ S} ∩
        girgCliqueEvent v.toEmbedding).indicator (1 : GirgSampleSpace d n → ℝ) := by
    ext ω; simp [girgTupleCliqueCount_def]
  rw [hEq]
  exact memLp_finsetSum' Finset.univ fun v _ ↦
    memLp_indicator_const 2 (measurableSet_girgTupleCliqueTerm hS v.toEmbedding).nullMeasurableSet 1
      (Or.inr (measure_ne_top μ _))

/-- Exact expectation of `girgTupleCliqueCount S`: $\binom{n}{k}$ times the single-tuple
conditional clique integral over `S`. -/
theorem integral_girgTupleCliqueCount {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    (γ : ℝ) {n k : ℕ} {S : Set (GirgAttrSpace d k)} (hS : MeasurableSet S) :
    ∫ ω, girgTupleCliqueCount S ω ∂(girgMeasure d w₀ τ γ n) =
      (n.choose k : ℝ) * ∫ wx in S, (∏ p ∈ girgOffDiagPairs k, girgConnProb d γ
        ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖)
        ∂(girgAttrMeasure d w₀ τ k) := by
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ γ n
  simp_rw [girgTupleCliqueCount_def]
  rw [integral_finsetSum Finset.univ fun v _ ↦ (memLp_indicator_const 2
    (measurableSet_girgTupleCliqueTerm hS v.toEmbedding).nullMeasurableSet (1 : ℝ)
    (Or.inr (measure_ne_top _ _))).integrable one_le_two]
  have hterm : ∀ v : Fin k ↪o Fin n, (∫ ω, ({ω' : GirgSampleSpace d n |
        girgTupleProj v.toEmbedding ω'.1 ∈ S} ∩ girgCliqueEvent v.toEmbedding).indicator
          (1 : GirgSampleSpace d n → ℝ) ω ∂(girgMeasure d w₀ τ γ n)) =
      ∫ wx in S, (∏ p ∈ girgOffDiagPairs k, girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1)
        (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖) ∂(girgAttrMeasure d w₀ τ k) := fun v ↦ by
    rw [integral_indicator_one (measurableSet_girgTupleCliqueTerm hS v.toEmbedding),
      girgMeasure_real_tuple_cliqueEvent_eq hw₀ hτ γ v.toEmbedding hS]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_orderEmb_fin, nsmul_eq_mul]

private lemma measurePreserving_pi_prod_of_disjoint {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n k : ℕ} {v u : Fin k ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.map v) (Finset.univ.map u)) :
    MeasurePreserving (fun x : Fin n → α ↦ (fun i ↦ x (v i), fun i ↦ x (u i)))
      (Measure.pi fun _ : Fin n ↦ ν)
      ((Measure.pi fun _ : Fin k ↦ ν).prod (Measure.pi fun _ : Fin k ↦ ν)) := by
  have hinj : Function.Injective (Sum.elim v u) := by
    rintro (i | i) (j | j) hEq
    · exact congrArg Sum.inl (v.injective hEq)
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at hEq
      exact (Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem v (Finset.mem_univ i))
        (hEq ▸ Finset.mem_map_of_mem u (Finset.mem_univ j))).elim
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at hEq
      exact (Finset.disjoint_left.mp hdisj (hEq.symm ▸ Finset.mem_map_of_mem v (Finset.mem_univ j))
        (Finset.mem_map_of_mem u (Finset.mem_univ i))).elim
    · exact congrArg Sum.inr (u.injective hEq)
  let w : Fin (k + k) ↪ Fin n := finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim v u, hinj⟩
  have h1 := measurePreserving_pi_comp_embedding ν w
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin k ↦ α)
    (fun _ : Fin k ⊕ Fin k ↦ ν) finSumFinEquiv.symm
  have h3 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin k ↦ α) (fun _ ↦ ν)
  convert (h3.comp h2).comp h1 using 1
  ext x i <;> simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi_apply]
  · rw [← finSumFinEquiv.symm_apply_apply (Sum.inl i), MeasurableEquiv.piCongrLeft_apply_apply,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]; rfl
  · rw [← finSumFinEquiv.symm_apply_apply (Sum.inr i), MeasurableEquiv.piCongrLeft_apply_apply,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]; rfl

private lemma measurePreserving_prodProdProdComm {A B C D : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A) (μB : Measure B)
    (μC : Measure C) (μD : Measure D) [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod
    (MeasureTheory.measurePreserving_prodAssoc μB μC μD).symm
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (MeasureTheory.measurePreserving_prodAssoc μC μB μD)
  have h5 := (MeasureTheory.measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  convert ((((h5.comp h4).comp h3).comp h2).comp h1) using 1
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl

private lemma measurePreserving_girgTupleProj_prod_of_disjoint {d : ℕ} {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ : 1 < τ) {n k : ℕ} {v u : Fin k ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.map v) (Finset.univ.map u)) :
    MeasurePreserving (fun wx : GirgAttrSpace d n ↦ (girgTupleProj v wx, girgTupleProj u wx))
      (girgAttrMeasure d w₀ τ n)
      ((girgAttrMeasure d w₀ τ k).prod (girgAttrMeasure d w₀ τ k)) := by
  let _ : IsProbabilityMeasure (paretoMeasure w₀ (τ - 1)) :=
    isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have hw := measurePreserving_pi_prod_of_disjoint (paretoMeasure w₀ (τ - 1)) hdisj
  have hx := measurePreserving_pi_prod_of_disjoint (volume : Measure (UnitAddTorus (Fin d))) hdisj
  have hswap := measurePreserving_prodProdProdComm
    (Measure.pi fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1))
    (Measure.pi fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1))
    (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))
    (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))
  rw [girgAttrMeasure_def, girgAttrMeasure_def]
  convert hswap.comp (hw.prod hx) using 1; ext ⟨w, x⟩ i <;> rfl

private lemma girgGraphKernel_clique_inter_of_disjoint {d : ℕ} (w₀ τ γ : ℝ) {n k : ℕ}
    {v u : Fin k ↪ Fin n} (hdisj : Disjoint (Finset.univ.map v) (Finset.univ.map u))
    (wx : GirgAttrSpace d n) :
    girgGraphKernel d w₀ τ γ n wx
        ({G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)} ∩
          {G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (u i) (u j)}) =
      ENNReal.ofReal ((∏ p ∈ girgOffDiagPairs k,
          (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) *
        (∏ p ∈ girgOffDiagPairs k,
          (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(u p.1, u p.2) : ℝ))) := by
  let Av : Finset (Sym2 (Fin n)) := (girgOffDiagPairs k).image (fun p ↦ s(v p.1, v p.2))
  let Au : Finset (Sym2 (Fin n)) := (girgOffDiagPairs k).image (fun p ↦ s(u p.1, u p.2))
  have hdisjA : Disjoint Av Au := by
    rw [Finset.disjoint_left]; intro e hpA hqA
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨q, _, hEq⟩ := Finset.mem_image.mp hqA
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem v (Finset.mem_univ p.1))
        (h1 ▸ Finset.mem_map_of_mem u (Finset.mem_univ q.1))
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem v (Finset.mem_univ p.2))
        (h1 ▸ Finset.mem_map_of_mem u (Finset.mem_univ q.1))
  have hnd : ∀ e ∈ Av ∪ Au, ¬ e.IsDiag := by
    intro e he; rcases Finset.mem_union.mp he with hev | heu
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hev
      exact Sym2.mk_isDiag_iff.not.mpr (v.injective.ne (mem_girgOffDiagPairs.mp hp).ne)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp heu
      exact Sym2.mk_isDiag_iff.not.mpr (u.injective.ne (mem_girgOffDiagPairs.mp hp).ne)
  have hset : {G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)} ∩
      {G : SimpleGraph (Fin n) | ∀ i j : Fin k, i ≠ j → G.Adj (u i) (u j)} =
      {G : SimpleGraph (Fin n) | (∀ e ∈ Av ∪ Au, e ∈ G.edgeSet) ∧
        (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∉ G.edgeSet)} := by
    rw [cliqueSet_eq_edgeCylinder v, cliqueSet_eq_edgeCylinder u]; ext G
    simp only [Av, Au, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun ⟨h1, h2⟩ e he ↦ he.elim (h1 e) (h2 e),
      fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩
  rw [girgGraphKernel_apply, hset,
    SimpleGraph.inhomogeneousRandomMeasure_cylinder _ hnd (by simp) (Finset.disjoint_empty_right _)]
  simp only [Finset.prod_empty, mul_one]
  rw [Finset.prod_union hdisjA, Finset.prod_image (injOn_mk_girgOffDiagPairs v),
    Finset.prod_image (injOn_mk_girgOffDiagPairs u)]

private lemma girgMeasure_real_tuple_cliqueEvent_inter_of_disjoint {d : ℕ} {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ : 1 < τ) (γ : ℝ) {n k : ℕ} {v u : Fin k ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.map v) (Finset.univ.map u))
    {S : Set (GirgAttrSpace d k)} (hS : MeasurableSet S) :
    (girgMeasure d w₀ τ γ n).real (({ω | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v) ∩
        ({ω | girgTupleProj u ω.1 ∈ S} ∩ girgCliqueEvent u)) =
      (girgMeasure d w₀ τ γ n).real ({ω | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v) *
        (girgMeasure d w₀ τ γ n).real ({ω | girgTupleProj u ω.1 ∈ S} ∩ girgCliqueEvent u) := by
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ n
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ k
  set B : Set (GirgAttrSpace d n) := {wx | girgTupleProj v wx ∈ S ∧ girgTupleProj u wx ∈ S}
  have hB : MeasurableSet B :=
    (hS.preimage (measurable_girgTupleProj v)).inter (hS.preimage (measurable_girgTupleProj u))
  let C : Set (SimpleGraph (Fin n)) :=
    {G | ∀ i j : Fin k, i ≠ j → G.Adj (v i) (v j)} ∩ {G | ∀ i j : Fin k, i ≠ j → G.Adj (u i) (u j)}
  have hprod : (({ω : GirgSampleSpace d n | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v) ∩
      ({ω | girgTupleProj u ω.1 ∈ S} ∩ girgCliqueEvent u)) = B ×ˢ C := by
    ext ω; simp only [B, C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      mem_girgCliqueEvent]; tauto
  rw [hprod]; nth_rw 1 [measureReal_def]; nth_rw 1 [girgMeasure_def]
  rw [Measure.compProd_apply_prod hB (Set.toFinite C).measurableSet]
  simp_rw [C, girgGraphKernel_clique_inter_of_disjoint (d := d) w₀ τ γ hdisj]
  set g : GirgAttrSpace d k → ℝ := S.indicator fun wx ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖
  have hg_meas : Measurable g :=
    (measurable_girgTupleProd γ ((n : ℝ) * girgMean w₀ τ)).indicator hS
  have hg_nn : ∀ yz, 0 ≤ g yz := fun yz ↦
    Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..) yz
  have hlhs : (∫⁻ wx in B, ENNReal.ofReal
        ((∏ p ∈ girgOffDiagPairs k, (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) *
          (∏ p ∈ girgOffDiagPairs k, (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(u p.1, u p.2) : ℝ)))
        ∂girgAttrMeasure d w₀ τ n).toReal =
      ∫ wx, g (girgTupleProj v wx) * g (girgTupleProj u wx) ∂girgAttrMeasure d w₀ τ n := by
    rw [← lintegral_indicator hB]
    have hind : B.indicator (fun wx : GirgAttrSpace d n ↦ ENNReal.ofReal
          ((∏ p ∈ girgOffDiagPairs k, (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(v p.1, v p.2) : ℝ)) *
            (∏ p ∈ girgOffDiagPairs k, (girgEdgeProb d w₀ τ γ n wx.1 wx.2 s(u p.1, u p.2) : ℝ)))) =
        fun wx ↦ ENNReal.ofReal (g (girgTupleProj v wx) * g (girgTupleProj u wx)) := by
      ext wx; by_cases hvS : girgTupleProj v wx ∈ S <;> by_cases huS : girgTupleProj u wx ∈ S <;>
        simp only [B, g, Set.mem_ofPred_eq, hvS, huS, and_self, and_false, false_and,
          not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, girgEdgeProb_mk,
          girgTupleProj_fst, girgTupleProj_snd, mul_zero, zero_mul, ENNReal.ofReal_zero]
    rw [hind, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun wx ↦ mul_nonneg (hg_nn _) (hg_nn _))
      ((hg_meas.comp (measurable_girgTupleProj v)).mul
        (hg_meas.comp (measurable_girgTupleProj u))).aestronglyMeasurable]
  rw [hlhs]
  have hmp := measurePreserving_girgTupleProj_prod_of_disjoint (d := d) hw₀ hτ hdisj
  have hmap : ∫ wx, g (girgTupleProj v wx) * g (girgTupleProj u wx) ∂girgAttrMeasure d w₀ τ n =
      ∫ pq : GirgAttrSpace d k × GirgAttrSpace d k, g pq.1 * g pq.2
        ∂((girgAttrMeasure d w₀ τ k).prod (girgAttrMeasure d w₀ τ k)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]; rw [hmp.map_eq]
    exact ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable
  rw [hmap, integral_prod_mul, girgMeasure_real_tuple_cliqueEvent_eq hw₀ hτ γ v hS,
    girgMeasure_real_tuple_cliqueEvent_eq hw₀ hτ γ u hS, integral_indicator hS]

/-- Variance bound for `girgTupleCliqueCount S`: vertex-disjoint pairs have zero covariance,
while overlapping pairs are bounded by their joint attribute probability. -/
theorem variance_girgTupleCliqueCount_le {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    (γ : ℝ) {n k : ℕ} {S : Set (GirgAttrSpace d k)} (hS : MeasurableSet S) :
    variance (girgTupleCliqueCount S) (girgMeasure d w₀ τ γ n) ≤
      ∑ v : Fin k ↪o Fin n, ∑ u : Fin k ↪o Fin n,
        if Disjoint (Finset.univ.map v.toEmbedding) (Finset.univ.map u.toEmbedding) then 0
        else (girgAttrMeasure d w₀ τ n).real
          {wx | girgTupleProj v.toEmbedding wx ∈ S ∧ girgTupleProj u.toEmbedding wx ∈ S} := by
  let μ := girgMeasure d w₀ τ γ n
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_girgMeasure hw₀ hτ γ n
  let E : (Fin k ↪o Fin n) → Set (GirgSampleSpace d n) := fun v ↦
    {ω | girgTupleProj v.toEmbedding ω.1 ∈ S} ∩ girgCliqueEvent v.toEmbedding
  let I : (Fin k ↪o Fin n) → GirgSampleSpace d n → ℝ := fun v ↦ (E v).indicator 1
  have hE : ∀ v, MeasurableSet (E v) := fun v ↦ measurableSet_girgTupleCliqueTerm hS v.toEmbedding
  have hI : ∀ v, MemLp (I v) 2 μ := fun v ↦
    memLp_indicator_const 2 (hE v).nullMeasurableSet 1 (Or.inr (measure_ne_top μ _))
  rw [show girgTupleCliqueCount S = fun ω ↦ ∑ v : Fin k ↪o Fin n, I v ω from
    funext (girgTupleCliqueCount_def S), variance_fun_sum hI]
  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  rw [covariance_eq_sub (hI v) (hI u)]
  have hmul : I v * I u = (E v ∩ E u).indicator 1 := by
    ext ω; by_cases hv : ω ∈ E v <;> by_cases hu : ω ∈ E u <;> simp [I, hv, hu]
  rw [hmul, integral_indicator_one ((hE v).inter (hE u)), integral_indicator_one (hE v),
    integral_indicator_one (hE u)]
  split_ifs with hdisj
  · rw [girgMeasure_real_tuple_cliqueEvent_inter_of_disjoint hw₀ hτ γ hdisj hS, sub_self]
  · refine (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans ?_
    set Bvu : Set (GirgAttrSpace d n) :=
      {wx | girgTupleProj v.toEmbedding wx ∈ S ∧ girgTupleProj u.toEmbedding wx ∈ S}
    have hBvu : MeasurableSet Bvu := (hS.preimage (measurable_girgTupleProj v.toEmbedding)).inter
      (hS.preimage (measurable_girgTupleProj u.toEmbedding))
    calc μ.real (E v ∩ E u) ≤ μ.real (Prod.fst ⁻¹' Bvu) := measureReal_mono fun _ h ↦ ⟨h.1.1, h.2.1⟩
      _ = μ.fst.real Bvu := (map_measureReal_apply measurable_fst hBvu).symm
      _ = (girgAttrMeasure d w₀ τ n).real Bvu := by rw [girgMeasure_fst hw₀ hτ γ n]

end Papers.arxiv_2106_01875

end

end
