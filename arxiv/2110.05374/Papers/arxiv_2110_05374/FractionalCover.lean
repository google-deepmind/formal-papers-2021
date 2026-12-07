module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2110_05374.Defs

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Fractional Vertex Covers and Forest Decomposability

Formalizes fractional independent and forest vertex covers, the forest-decomposition constant
`D(G, c)`, and forest-decomposable `c`-Lipschitz observables from *When Janson meets McDiarmid:
Bounded difference inequalities under graph-dependence* (`arXiv:2110.05374v2`, Rui-Ray Zhang)
under standard Lean axioms.

## Main declarations

- `IsVertexSetCover`, `IsFinsetVertexCover`, `IsFractionalVertexCover`, `IsFractionalIndepCover`,
  `fractionalChromaticNumber_eq_sInf_isFractionalIndepCover`, `acyclicFinsets`,
  `forestVertexWeight`, `IsFractionalForestCover`.
- `forestVarianceCost`, `forestVarianceCost_eq_compMin_add_edgeFinset`, `forestCoverBound`,
  `forestDecompConst`, `sq_le_forestDecompConst`, `forestDecompConst_eq_zero_iff`,
  `forestDecompConst_le_fractionalChromaticNumber_mul_sum_sq`.
- `IsForestDecomposable`, `isForestDecomposable_sum_coord`, `isForestDecomposable_sum_Icc`,
  `IsForestDecomposable.of_finiteFamily`, `IsForestDecomposable.exists_finiteFamily`.

## Source correspondence & errata

Corresponds to `main1.tex` (`arXiv:2110.05374v2`), Section 2.2
(lines 418--450 and `\label{T}`, lines 460--514).
Source discrepancies: None (minor index typos in prose: line 423 writes `F_k` for `S_k`; line
501 writes
`w_i` for `w_k`).
-/

public section

namespace Papers.arxiv_2110_05374

open scoped Function
open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Vertex Covers, Fractional Independent Covers, and Fractional Forest Covers -/

section VertexCovers
variable {V : Type*}
/-- A family `S : κ → Set V` is a **vertex cover** of `G : SimpleGraph V` if `⋃ k, S k = univ`. -/
def IsVertexSetCover {κ : Type*} (_G : SimpleGraph V) (S : κ → Set V) : Prop :=
  (⋃ k, S k) = Set.univ
theorem isVertexSetCover_def {κ : Type*} (G : SimpleGraph V) (S : κ → Set V) :
    IsVertexSetCover G S ↔ (⋃ k, S k) = Set.univ := by rfl
@[simp, grind =]
theorem isVertexSetCover_iff {κ : Type*} {G : SimpleGraph V} {S : κ → Set V} :
    IsVertexSetCover G S ↔ ∀ v : V, ∃ k, v ∈ S k := by
  simp [isVertexSetCover_def, Set.eq_univ_iff_forall]
/-- Finset formulation of a vertex cover on a finite vertex type `V`. -/
def IsFinsetVertexCover [Fintype V] {κ : Type*} [Fintype κ] (S : κ → Finset V) : Prop :=
  let _ := Classical.decEq V; Finset.univ.biUnion S = Finset.univ
theorem isFinsetVertexCover_def [Fintype V] {κ : Type*} [Fintype κ] (S : κ → Finset V) :
    IsFinsetVertexCover S ↔
      (let _ := Classical.decEq V; Finset.univ.biUnion S = Finset.univ) := by rfl
@[simp, grind =]
theorem isFinsetVertexCover_iff [Fintype V] [DecidableEq V] {κ : Type*} [Fintype κ]
    {S : κ → Finset V} : IsFinsetVertexCover S ↔ Finset.univ.biUnion S = Finset.univ := by
  simp [isFinsetVertexCover_def, Finset.ext_iff]
/-- A weight function `w : Finset V → ℝ` is a **fractional vertex cover** on `V` if every weight
lies in `[0, 1]` and every vertex receives total weight `1` across all subsets containing it. -/
def IsFractionalVertexCover [Fintype V] (w : Finset V → ℝ) : Prop :=
  let _ := Classical.decEq V
  (∀ S, 0 ≤ w S ∧ w S ≤ 1) ∧ ∀ v : V, (∑ S : Finset V, if v ∈ S then w S else 0) = 1
theorem isFractionalVertexCover_def [Fintype V] (w : Finset V → ℝ) :
    IsFractionalVertexCover w ↔ (let _ := Classical.decEq V
      (∀ S, 0 ≤ w S ∧ w S ≤ 1) ∧ ∀ v : V, (∑ S : Finset V, if v ∈ S then w S else 0) = 1) := by
  rfl
@[simp, grind =]
theorem isFractionalVertexCover_iff [Fintype V] [DecidableEq V] {w : Finset V → ℝ} :
    IsFractionalVertexCover w ↔
      (∀ S, 0 ≤ w S ∧ w S ≤ 1) ∧ ∀ v : V, (∑ S : Finset V, if v ∈ S then w S else 0) = 1 := by
  rw [isFractionalVertexCover_def]; refine and_congr_right' (forall_congr' fun v ↦ ?_)
  suffices (let _ := Classical.decEq V; ∑ S : Finset V, if v ∈ S then w S else 0) =
      ∑ S : Finset V, if v ∈ S then w S else 0 by rw [this]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases hv : v ∈ S <;> simp [hv]
end VertexCovers

section FractionalIndepCover
variable {V : Type*} [Fintype V]
/-- A weight function `w : Finset V → ℝ` is a **fractional independent vertex cover** of `G` if
`w S ∈ [0, 1]`, `w` vanishes outside `G.indepSets`, and every vertex has weight `1`. -/
def IsFractionalIndepCover (G : SimpleGraph V) (w : Finset V → ℝ) : Prop :=
  (∀ S, 0 ≤ w S ∧ w S ≤ 1) ∧ (∀ S ∉ G.indepSets, w S = 0) ∧ ∀ v : V, G.vertexWeight w v = 1
theorem isFractionalIndepCover_def (G : SimpleGraph V) (w : Finset V → ℝ) :
    IsFractionalIndepCover G w ↔ (∀ S, 0 ≤ w S ∧ w S ≤ 1) ∧ (∀ S ∉ G.indepSets, w S = 0) ∧
      ∀ v : V, G.vertexWeight w v = 1 := by rfl
private lemma vertexWeight_eq_sum_indepSets_ite [DecidableEq V] (G : SimpleGraph V)
    (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v = ∑ S ∈ G.indepSets, if v ∈ S then γ S else 0 := by
  rw [vertexWeight_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp [mem_indepSets_iff]) fun _ _ ↦ rfl
@[simp, grind =]
theorem isFractionalIndepCover_iff_sum_ite [DecidableEq V] {G : SimpleGraph V}
    {w : Finset V → ℝ} : IsFractionalIndepCover G w ↔
      (∀ S, 0 ≤ w S ∧ w S ≤ 1) ∧ (∀ S ∉ G.indepSets, w S = 0) ∧
        ∀ v : V, ∑ S ∈ G.indepSets, (if v ∈ S then w S else 0) = 1 := by
  simp only [isFractionalIndepCover_def, vertexWeight_eq_sum_indepSets_ite]
/-- Every weight in a fractional independent vertex cover is nonnegative. -/
theorem IsFractionalIndepCover.nonneg {G : SimpleGraph V} {w : Finset V → ℝ}
    (hw : IsFractionalIndepCover G w) (S : Finset V) : 0 ≤ w S := (hw.1 S).1
/-- Every vertex receives unit total weight across independent sets containing it. -/
theorem IsFractionalIndepCover.sum_ite_eq_one [DecidableEq V] {G : SimpleGraph V}
    {w : Finset V → ℝ} (hw : IsFractionalIndepCover G w) (v : V) :
    ∑ S ∈ G.indepSets, (if v ∈ S then w S else 0) = 1 :=
  (isFractionalIndepCover_iff_sum_ite.mp hw).2.2 v
/-- Every fractional independent vertex cover is a fractional vertex cover. -/
theorem IsFractionalIndepCover.isFractionalVertexCover {G : SimpleGraph V} {w : Finset V → ℝ}
    (hw : IsFractionalIndepCover G w) : IsFractionalVertexCover w := by
  classical
  refine isFractionalVertexCover_iff.mpr ⟨hw.1, fun v ↦ (Finset.sum_subset
    (Finset.subset_univ G.indepSets) fun S _ hS ↦ ?_).symm.trans (hw.sum_ite_eq_one v)⟩
  by_cases hv : v ∈ S <;> simp [hv, hw.2.1 S hS]
/-- Every fractional independent vertex cover is a fractional coloring of `G`. -/
theorem IsFractionalIndepCover.isFractionalColoring {G : SimpleGraph V} {w : Finset V → ℝ}
    (hw : IsFractionalIndepCover G w) : G.IsFractionalColoring w :=
  ⟨fun S _ ↦ hw.nonneg S, fun v ↦ (hw.2.2 v).ge⟩
/-- Assigning weight `1` to each singleton `{v}` gives a fractional independent vertex cover. -/
theorem singletonWeight_isFractionalIndepCover (G : SimpleGraph V) :
    IsFractionalIndepCover G singletonWeight :=
  ⟨fun S ↦ ⟨singletonWeight_nonneg S, by rw [singletonWeight_def]; split_ifs <;> norm_num⟩,
   fun S hS ↦ G.isSupportedOnIndepSets_singletonWeight S (hS <| mem_indepSets_iff.mpr ·),
   G.vertexWeight_singletonWeight⟩
omit [Fintype V] in
private lemma sum_powerset_subsampling [DecidableEq V] (S : Finset V) (p : V → ℝ) :
    ∑ T ∈ S.powerset, (∏ u ∈ T, p u) * (∏ u ∈ S \ T, (1 - p u)) = 1 := by
  rw [← Finset.prod_add p (fun u ↦ 1 - p u) S]; exact Finset.prod_eq_one fun u _ ↦ by ring
omit [Fintype V] in
private lemma sum_powerset_ite_mem [DecidableEq V] (S : Finset V) (v : V) (p : V → ℝ) :
    (∑ T ∈ S.powerset, if v ∈ T then (∏ u ∈ T, p u) * (∏ u ∈ S \ T, (1 - p u)) else 0) =
      if v ∈ S then p v else 0 := by
  by_cases hv : v ∈ S
  · let g (u : V) : ℝ := if u = v then 0 else 1 - p u
    refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans ((Finset.prod_add p g S).symm.trans <|
      (Finset.prod_eq_single v (fun u _ huv ↦ by simp [g, huv]) (absurd hv)).trans
        (by simp [g, hv]))
    by_cases hvT : v ∈ T
    · refine (ite_eq_left_iff.mpr (absurd hvT)).trans (congrArg _ <| Finset.prod_congr rfl ?_)
      exact fun u hu ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hvT) (Finset.mem_sdiff.mp hu).2).symm
    · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hvT).trans (mul_eq_zero.mpr <| Or.inr <|
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hv, hvT⟩) (by simp [g])).symm
  · exact (Finset.sum_eq_zero fun T hT ↦ ite_eq_right_iff.mpr fun hvT ↦
      absurd (Finset.mem_powerset.mp hT hvT) hv).trans (by simp [hv])
private lemma sum_indepSets_subset_eq_powerset [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : S ∈ G.indepSets) (f : Finset V → ℝ) :
    (∑ T ∈ G.indepSets, if T ⊆ S then f T else 0) = ∑ T ∈ S.powerset, f T := by
  rw [← Finset.sum_subset (fun T hT ↦ G.mem_indepSets_of_subset (Finset.mem_powerset.mp hT) hS)
    (fun T _ hTn ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_powerset.mpr h) hTn)]
  exact Finset.sum_congr rfl fun T hT ↦ ite_eq_left_iff.mpr (absurd <| Finset.mem_powerset.mp hT)
/-- Subsampling any fractional coloring `γ` of `G` yields a fractional independent vertex cover
with total weight at most `G.totalWeight γ`. -/
theorem exists_isFractionalIndepCover_le_totalWeight {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) :
    ∃ w : Finset V → ℝ, IsFractionalIndepCover G w ∧ G.totalWeight w ≤ G.totalWeight γ := by
  classical
  let p (v : V) : ℝ := 1 / G.vertexWeight γ v
  have hp0 (v : V) : 0 ≤ p v := one_div_nonneg.mpr (zero_le_one.trans (hγ.one_le_vertexWeight v))
  have hp1 (v : V) : 0 ≤ 1 - p v := sub_nonneg.mpr <|
    (div_le_one (zero_lt_one.trans_le (hγ.one_le_vertexWeight v))).mpr (hγ.one_le_vertexWeight v)
  let K (S T : Finset V) : ℝ := (∏ u ∈ T, p u) * (∏ u ∈ S \ T, (1 - p u))
  have hK0 (S T : Finset V) : 0 ≤ K S T :=
    mul_nonneg (Finset.prod_nonneg fun u _ ↦ hp0 u) (Finset.prod_nonneg fun u _ ↦ hp1 u)
  let w (T : Finset V) : ℝ :=
    if T.Nonempty then ∑ S ∈ G.indepSets, if T ⊆ S then γ S * K S T else 0 else 0
  have hw0 (T : Finset V) : 0 ≤ w T := by
    dsimp only [w]; split_ifs
    exacts [Finset.sum_nonneg fun S hS ↦ by
      split_ifs <;> [exact mul_nonneg (hγ.nonneg hS) (hK0 S T); exact le_rfl], le_rfl]
  have hw_supp (T : Finset V) (hT : T ∉ G.indepSets) : w T = 0 := by
    dsimp only [w]; split_ifs
    exacts [Finset.sum_eq_zero fun S hS ↦
      ite_eq_right_iff.mpr fun hTS ↦ absurd (G.mem_indepSets_of_subset hTS hS) hT, rfl]
  have hw_vw (v : V) : G.vertexWeight w v = 1 := by
    rw [vertexWeight_eq_sum_indepSets_ite, show (∑ T ∈ G.indepSets, if v ∈ T then w T else 0) =
        ∑ S ∈ G.indepSets, γ S * ∑ T ∈ G.indepSets,
          if T ⊆ S then (if v ∈ T then K S T else 0) else 0 from by
      trans ∑ T ∈ G.indepSets, ∑ S ∈ G.indepSets, if v ∈ T ∧ T ⊆ S then γ S * K S T else 0
      · exact Finset.sum_congr rfl fun T _ ↦ by
          by_cases hvT : v ∈ T
          · have hne : T.Nonempty := ⟨v, hvT⟩; simp only [hvT, ↓reduceIte, w, hne, true_and]
          · simp [hvT]
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by
            by_cases hvT : v ∈ T <;> by_cases hTS : T ⊆ S <;> simp [hvT, hTS]]
    refine (Finset.sum_congr rfl fun S hS ↦ ?_).trans
      ((Finset.sum_mul G.indepSets (fun S ↦ if v ∈ S then γ S else 0) (p v)).symm.trans <| by
        rw [← vertexWeight_eq_sum_indepSets_ite]
        exact mul_one_div_cancel (zero_lt_one.trans_le (hγ.one_le_vertexWeight v)).ne')
    rw [sum_indepSets_subset_eq_powerset hS, show (∑ T ∈ S.powerset, if v ∈ T then K S T else 0) =
      if v ∈ S then p v else 0 from sum_powerset_ite_mem S v p]
    split_ifs <;> ring
  refine ⟨w, ⟨fun T ↦ ⟨hw0 T, ?_⟩, hw_supp, hw_vw⟩, ?_⟩
  · by_cases h : T ∈ G.indepSets ∧ T.Nonempty
    · obtain ⟨v, hv⟩ := h.2; rw [← hw_vw v, vertexWeight_eq_sum_indepSets_ite]
      exact (Finset.single_le_sum (fun U _ ↦ by split_ifs <;> [exact hw0 U; exact le_rfl])
        h.1).trans_eq' (by simp [hv])
    · rcases not_and_or.mp h with hT | hne
      exacts [(hw_supp T hT).trans_le zero_le_one, by simp only [w, hne, ↓reduceIte, zero_le_one]]
  · rw [totalWeight_def, totalWeight_def]
    refine (Finset.sum_le_sum fun T _ ↦ (show w T ≤
        ∑ S ∈ G.indepSets, if T ⊆ S then γ S * K S T else 0 from by
      dsimp [w]; split_ifs; · exact le_rfl
      exact Finset.sum_nonneg fun S hS ↦ by
        split_ifs <;> [exact mul_nonneg (hγ.nonneg hS) (hK0 S T); exact le_rfl])).trans_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [sum_indepSets_subset_eq_powerset hS, ← Finset.mul_sum, sum_powerset_subsampling, mul_one]
/-- Every finite graph `G` admits a fractional independent vertex cover attaining
`G.fractionalChromaticNumber`. -/
theorem exists_isFractionalIndepCover_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    ∃ w : Finset V → ℝ,
      IsFractionalIndepCover G w ∧ G.totalWeight w = G.fractionalChromaticNumber := by
  obtain ⟨γ, hγ, hγ_eq⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  obtain ⟨w, hw, hwt⟩ := exists_isFractionalIndepCover_le_totalWeight hγ
  exact ⟨w, hw, le_antisymm (hwt.trans hγ_eq.le)
    (G.fractionalChromaticNumber_le_totalWeight hw.isFractionalColoring)⟩
/-- The fractional chromatic number equals the infimum of total weights over fractional
independent vertex covers of `G`. -/
theorem fractionalChromaticNumber_eq_sInf_isFractionalIndepCover (G : SimpleGraph V) :
    G.fractionalChromaticNumber =
      sInf {t : ℝ | ∃ w : Finset V → ℝ, IsFractionalIndepCover G w ∧ G.totalWeight w = t} := by
  refine Eq.symm (IsLeast.csInf_eq ⟨exists_isFractionalIndepCover_eq_fractionalChromaticNumber G,
    ?_⟩)
  rintro _ ⟨w, hw, rfl⟩; exact G.fractionalChromaticNumber_le_totalWeight hw.isFractionalColoring
end FractionalIndepCover

section FractionalForestCover
variable {V : Type*} [Fintype V]
/-- The finset of all vertex subsets of `G` that induce an acyclic subgraph (forest). -/
noncomputable def acyclicFinsets (G : SimpleGraph V) : Finset (Finset V) :=
  (Set.toFinite {F : Finset V | (G.induce (F : Set V)).IsAcyclic}).toFinset
theorem acyclicFinsets_def (G : SimpleGraph V) : acyclicFinsets G =
    (Set.toFinite {F : Finset V | (G.induce (F : Set V)).IsAcyclic}).toFinset := by rfl
@[simp, grind =]
theorem mem_acyclicFinsets_iff {G : SimpleGraph V} {F : Finset V} :
    F ∈ acyclicFinsets G ↔ (G.induce (F : Set V)).IsAcyclic := by simp [acyclicFinsets]
/-- Every singleton vertex subset induces an acyclic subgraph. -/
theorem singleton_mem_acyclicFinsets (G : SimpleGraph V) (v : V) : {v} ∈ acyclicFinsets G :=
  have : Subsingleton (({v} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext (by simp [Finset.mem_singleton.mp a.2, Finset.mem_singleton.mp b.2])⟩
  mem_acyclicFinsets_iff.mpr IsAcyclic.of_subsingleton
private lemma induce_eq_bot_of_isIndepSet {V : Type*} (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : G.induce (S : Set V) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [induce_adj, bot_adj, iff_false]
  exact fun hadj ↦ hS hu hv hadj.ne hadj
/-- Every independent vertex subset induces an edgeless, hence acyclic, subgraph. -/
theorem indepSets_subset_acyclicFinsets (G : SimpleGraph V) : G.indepSets ⊆ acyclicFinsets G :=
  fun _ hS ↦ mem_acyclicFinsets_iff.mpr <|
    (induce_eq_bot_of_isIndepSet G (mem_indepSets_iff.mp hS)).symm ▸ isAcyclic_bot
/-- The total weight assigned by `w` to acyclic vertex subsets of `G` containing `v`. -/
noncomputable def forestVertexWeight (G : SimpleGraph V) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ F ∈ (Set.toFinite {F : Finset V | (G.induce (F : Set V)).IsAcyclic ∧ v ∈ F}).toFinset, w F
theorem forestVertexWeight_def (G : SimpleGraph V) (w : Finset V → ℝ) (v : V) :
    forestVertexWeight G w v = ∑ F ∈
      (Set.toFinite {F : Finset V | (G.induce (F : Set V)).IsAcyclic ∧ v ∈ F}).toFinset, w F := by
  rfl
/-- Expresses `forestVertexWeight G w v` as an indicator sum over `acyclicFinsets G`. -/
theorem forestVertexWeight_eq_sum_acyclicFinsets_ite [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (v : V) :
    forestVertexWeight G w v = ∑ F ∈ acyclicFinsets G, if v ∈ F then w F else 0 := by
  rw [forestVertexWeight_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext F; simp [mem_acyclicFinsets_iff]) fun _ _ ↦ rfl
/-- A weight function `w : Finset V → ℝ` is a **fractional forest vertex cover** of `G` if
`w F ∈ [0, 1]`, `w` vanishes outside `acyclicFinsets G`, and every vertex receives weight `1`. -/
def IsFractionalForestCover (G : SimpleGraph V) (w : Finset V → ℝ) : Prop :=
  (∀ F, 0 ≤ w F ∧ w F ≤ 1) ∧ (∀ F ∉ acyclicFinsets G, w F = 0) ∧
    ∀ v : V, forestVertexWeight G w v = 1
theorem isFractionalForestCover_def (G : SimpleGraph V) (w : Finset V → ℝ) :
    IsFractionalForestCover G w ↔ (∀ F, 0 ≤ w F ∧ w F ≤ 1) ∧
      (∀ F ∉ acyclicFinsets G, w F = 0) ∧ ∀ v : V, forestVertexWeight G w v = 1 := by rfl
@[simp, grind =]
theorem isFractionalForestCover_iff_sum_ite [DecidableEq V] {G : SimpleGraph V}
    {w : Finset V → ℝ} : IsFractionalForestCover G w ↔
      (∀ F, 0 ≤ w F ∧ w F ≤ 1) ∧ (∀ F ∉ acyclicFinsets G, w F = 0) ∧
        ∀ v : V, ∑ F ∈ acyclicFinsets G, (if v ∈ F then w F else 0) = 1 := by
  simp only [isFractionalForestCover_def, forestVertexWeight_eq_sum_acyclicFinsets_ite]
/-- Every weight in a fractional forest vertex cover is nonnegative. -/
theorem IsFractionalForestCover.nonneg {G : SimpleGraph V} {w : Finset V → ℝ}
    (hw : IsFractionalForestCover G w) (F : Finset V) : 0 ≤ w F := (hw.1 F).1
/-- Every vertex receives unit total weight across `acyclicFinsets G` containing it. -/
theorem IsFractionalForestCover.sum_ite_eq_one [DecidableEq V] {G : SimpleGraph V}
    {w : Finset V → ℝ} (hw : IsFractionalForestCover G w) (v : V) :
    ∑ F ∈ acyclicFinsets G, (if v ∈ F then w F else 0) = 1 :=
  (isFractionalForestCover_iff_sum_ite.mp hw).2.2 v
/-- Every fractional forest vertex cover is a fractional vertex cover. -/
theorem IsFractionalForestCover.isFractionalVertexCover {G : SimpleGraph V} {w : Finset V → ℝ}
    (hw : IsFractionalForestCover G w) : IsFractionalVertexCover w := by
  classical
  refine isFractionalVertexCover_iff.mpr ⟨hw.1, fun v ↦ (Finset.sum_subset
    (Finset.subset_univ (acyclicFinsets G)) fun F _ hF ↦ ?_).symm.trans (hw.sum_ite_eq_one v)⟩
  by_cases hv : v ∈ F <;> simp [hv, hw.2.1 F hF]
/-- Every fractional independent vertex cover of `G` is a fractional forest vertex cover. -/
theorem IsFractionalIndepCover.isFractionalForestCover {G : SimpleGraph V} {w : Finset V → ℝ}
    (hw : IsFractionalIndepCover G w) : IsFractionalForestCover G w := by
  classical
  refine isFractionalForestCover_iff_sum_ite.mpr ⟨hw.1,
    fun F hF ↦ hw.2.1 F (hF <| indepSets_subset_acyclicFinsets G ·), fun v ↦
      (Finset.sum_subset (indepSets_subset_acyclicFinsets G) fun F _ hF ↦ ?_).symm.trans
        (hw.sum_ite_eq_one v)⟩
  by_cases hv : v ∈ F <;> simp [hv, hw.2.1 F hF]
/-- Assigning weight `1` to each singleton `{v}` gives a fractional forest vertex cover. -/
theorem singletonWeight_isFractionalForestCover (G : SimpleGraph V) :
    IsFractionalForestCover G singletonWeight :=
  (singletonWeight_isFractionalIndepCover G).isFractionalForestCover
private lemma exists_isFractionalForestCover_min (G : SimpleGraph V)
    {Φ : (Finset V → ℝ) → ℝ} {Ψ : (acyclicFinsets G → ℝ) → ℝ}
    (hΨ : Continuous Ψ) (hΦΨ : ∀ w, Φ w = Ψ (fun F ↦ w F.1)) :
    ∃ w₀ : Finset V → ℝ, IsFractionalForestCover G w₀ ∧
      ∀ w : Finset V → ℝ, IsFractionalForestCover G w → Φ w₀ ≤ Φ w := by
  classical
  let K : Set (acyclicFinsets G → ℝ) := (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
    ⋂ v : V, {u | (∑ F : acyclicFinsets G, if v ∈ F.1 then u F else 0) = 1}
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_iInter fun v ↦ isClosed_eq (continuous_finsetSum Finset.univ fun F _ ↦ by
      by_cases hv : v ∈ F.1 <;> simp only [hv, ↓reduceIte]
      exacts [continuous_apply F, continuous_const]) continuous_const)
  have hmem {w : Finset V → ℝ} (hw : IsFractionalForestCover G w) :
      (fun F : acyclicFinsets G ↦ w F.1) ∈ K :=
    ⟨fun F _ ↦ hw.1 F.1, Set.mem_iInter.mpr fun v ↦ by
      simpa [← Finset.sum_coe_sort (acyclicFinsets G)] using hw.sum_ite_eq_one v⟩
  obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK.exists_isMinOn
    ⟨_, hmem (singletonWeight_isFractionalForestCover G)⟩ hΨ.continuousOn
  let w₀ (F : Finset V) : ℝ := if hF : F ∈ acyclicFinsets G then u₀ ⟨F, hF⟩ else 0
  refine ⟨w₀, isFractionalForestCover_iff_sum_ite.mpr ⟨fun F ↦ ?_,
    fun F hF ↦ by simp only [w₀, hF, ↓reduceDIte], fun v ↦ ?_⟩, fun w hw ↦ ?_⟩
  · by_cases hF : F ∈ acyclicFinsets G
    · simpa only [w₀, hF, ↓reduceDIte] using Set.mem_Icc.mp (hu₀K.1 ⟨F, hF⟩ (Set.mem_univ _))
    · simp only [w₀, hF, ↓reduceDIte, le_rfl, zero_le_one, and_self]
  · rw [← Finset.sum_coe_sort (acyclicFinsets G), ← Set.mem_iInter.mp hu₀K.2 v]
    exact Finset.sum_congr rfl fun F _ ↦ by simp only [w₀, F.2, ↓reduceDIte]
  · rw [hΦΨ w₀, hΦΨ w, show (fun F : acyclicFinsets G ↦ w₀ F.1) = u₀ from
      funext fun F ↦ by simp only [w₀, F.2, ↓reduceDIte]]
    exact hu₀_min (hmem hw)
end FractionalForestCover

/-! ### 2. Forest-Decomposition Constant `D(G, c)` -/

section ForestDecompConst
variable {V : Type*}
/-- Forest variance cost of an induced subgraph `G[F]`: edge sum `∑ (c_i + c_j)^2` plus
component-minimum sum `∑ (min_{i ∈ T} c_i)^2`. -/
noncomputable def forestVarianceCost (G : SimpleGraph V) (c : V → ℝ) (F : Finset V) : ℝ :=
  let _ := Fintype.ofFinite (G.induce (F : Set V)).edgeSet
  let _ := Fintype.ofFinite (G.induce (F : Set V)).ConnectedComponent
  (∑ e ∈ (G.induce (F : Set V)).edgeFinset,
      Sym2.lift ⟨fun u v ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e) +
    ∑ C : (G.induce (F : Set V)).ConnectedComponent, (sInf ((fun u : F ↦ c u.1) '' C.supp)) ^ 2
theorem forestVarianceCost_def (G : SimpleGraph V) (c : V → ℝ) (F : Finset V) :
    forestVarianceCost G c F =
      let _ := Fintype.ofFinite (G.induce (F : Set V)).edgeSet
      let _ := Fintype.ofFinite (G.induce (F : Set V)).ConnectedComponent
      (∑ e ∈ (G.induce (F : Set V)).edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e) +
        ∑ C : (G.induce (F : Set V)).ConnectedComponent,
          (sInf ((fun u : F ↦ c u.1) '' C.supp)) ^ 2 := by rfl
/-- Rewrites `forestVarianceCost G c F` as the component-minimum sum plus the edge sum using any
`Fintype` instances on the induced edges and connected components. -/
theorem forestVarianceCost_eq_compMin_add_edgeFinset (G : SimpleGraph V) (c : V → ℝ)
    (F : Finset V) [instE : Fintype (G.induce (F : Set V)).edgeSet]
    [instC : Fintype (G.induce (F : Set V)).ConnectedComponent] :
    forestVarianceCost G c F =
      (∑ C : (G.induce (F : Set V)).ConnectedComponent,
          (sInf ((fun u : F ↦ c u.1) '' C.supp)) ^ 2) +
        ∑ e ∈ (G.induce (F : Set V)).edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e := by
  rw [forestVarianceCost_def]; dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite _) instE,
    Subsingleton.elim (Fintype.ofFinite _) instC, add_comm]
/-- Rewrites `forestVarianceCost G c F` with finite-set `Finset.inf'` minimums over connected
component supports. -/
theorem forestVarianceCost_eq_edge_sum_add_inf' (G : SimpleGraph V) (c : V → ℝ) (F : Finset V)
    [instE : Fintype (G.induce (F : Set V)).edgeSet]
    [instC : Fintype (G.induce (F : Set V)).ConnectedComponent] :
    forestVarianceCost G c F =
      (∑ e ∈ (G.induce (F : Set V)).edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e) +
        ∑ T : (G.induce (F : Set V)).ConnectedComponent,
          ((Set.toFinite T.supp).toFinset.inf'
            ((Set.Finite.toFinset_nonempty _).mpr T.nonempty_supp) fun v ↦ c v.1) ^ 2 := by
  rw [forestVarianceCost_eq_compMin_add_edgeFinset, add_comm]; congr 1
  refine Fintype.sum_congr _ _ fun C ↦ congrArg (· ^ 2) ?_
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf'
    ((Set.Finite.toFinset_nonempty _).mpr C.nonempty_supp) (fun v : F ↦ c v.1)
  exact IsLeast.csInf_eq ⟨⟨u₀, (Set.Finite.mem_toFinset _).mp hu₀, hmin.symm⟩,
    fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸
      Finset.inf'_le (fun u : F ↦ c u.1) ((Set.Finite.mem_toFinset _).mpr hv)⟩
private lemma sym2_add_sq_nonneg {F : Finset V} (c : V → ℝ) (e : Sym2 F) :
    0 ≤ Sym2.lift ⟨fun u v : F ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e := by
  induction e using Sym2.inductionOn with | _ u v => exact sq_nonneg _
/-- The forest variance cost `forestVarianceCost G c F` is nonnegative for all `c` and `F`. -/
theorem forestVarianceCost_nonneg (G : SimpleGraph V) (c : V → ℝ) (F : Finset V) :
    0 ≤ forestVarianceCost G c F := by
  rw [forestVarianceCost_def]
  exact add_nonneg (Finset.sum_nonneg fun e _ ↦ sym2_add_sq_nonneg c e)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp]
theorem forestVarianceCost_empty (G : SimpleGraph V) (c : V → ℝ) :
    forestVarianceCost G c ∅ = 0 := by
  have _ := Fintype.ofFinite (G.induce ((∅ : Finset V) : Set V)).edgeSet
  have _ := Fintype.ofFinite (G.induce ((∅ : Finset V) : Set V)).ConnectedComponent
  have _ : IsEmpty (G.induce ((∅ : Finset V) : Set V)).ConnectedComponent :=
    @ConnectedComponent.isEmpty _ _ ⟨fun u ↦ by simpa using u.2⟩
  rw [forestVarianceCost_eq_compMin_add_edgeFinset, Fintype.sum_empty,
    edgeFinset_eq_empty.mpr (by ext ⟨u, hu⟩; simp at hu), Finset.sum_empty, add_zero]
/-- On an independent set `F`, `forestVarianceCost G c F` reduces to `∑ i ∈ F, c i ^ 2`. -/
theorem forestVarianceCost_of_isIndepSet (G : SimpleGraph V) (c : V → ℝ) {F : Finset V}
    (hF : G.IsIndepSet (F : Set V)) : forestVarianceCost G c F = ∑ i ∈ F, c i ^ 2 := by
  have _ := Fintype.ofFinite (G.induce (F : Set V)).edgeSet
  have _ := Fintype.ofFinite (G.induce (F : Set V)).ConnectedComponent
  have hbot := induce_eq_bot_of_isIndepSet G hF
  rw [forestVarianceCost_eq_compMin_add_edgeFinset, edgeFinset_eq_empty.mpr hbot,
    Finset.sum_empty, add_zero]
  have mkBij : Function.Bijective (G.induce (F : Set V)).connectedComponentMk :=
    ⟨fun u v heq ↦ by
      have hreach := ConnectedComponent.exact heq; rw [hbot] at hreach
      obtain ⟨p⟩ := hreach; cases p with | nil => rfl | cons hadj _ => exact False.elim hadj,
     Quot.mk_surjective⟩
  let e : F ≃ (G.induce (F : Set V)).ConnectedComponent := Equiv.ofBijective _ mkBij
  refine (Fintype.sum_equiv e (fun u : F ↦ c u.1 ^ 2) _ fun u ↦ ?_).symm.trans
    (Finset.sum_coe_sort F (fun i ↦ c i ^ 2))
  rw [show (e u).supp = {u} by ext v; simp [e, ConnectedComponent.mem_supp_iff, mkBij.1.eq_iff],
    Set.image_singleton, csInf_singleton]
/-- For nonnegative `c` and `v ∈ F`, `c v ^ 2` is bounded above by `forestVarianceCost G c F`. -/
theorem sq_le_forestVarianceCost_of_mem (G : SimpleGraph V) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i)
    {F : Finset V} {v : V} (hv : v ∈ F) : c v ^ 2 ≤ forestVarianceCost G c F := by
  classical
  have _ := Fintype.ofFinite (G.induce (F : Set V)).edgeSet
  have _ := Fintype.ofFinite (G.induce (F : Set V)).ConnectedComponent
  rw [forestVarianceCost_eq_compMin_add_edgeFinset]; let vF : F := ⟨v, hv⟩
  by_cases hadj : ∃ uF : F, (G.induce (F : Set V)).Adj vF uF
  · obtain ⟨uF, huv⟩ := hadj
    have hmem : s(vF, uF) ∈ (G.induce (F : Set V)).edgeFinset :=
      (G.induce (F : Set V)).mem_edgeFinset.mpr huv
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    exact (show c v ^ 2 ≤ (c v + c uF.1) ^ 2 by nlinarith [hc v, hc uF.1]).trans
      ((Finset.single_le_sum (fun e _ ↦ sym2_add_sq_nonneg c e) hmem).trans_eq' rfl)
  · push Not at hadj; let C₀ := (G.induce (F : Set V)).connectedComponentMk vF
    have hC₀ : C₀.supp = {vF} := Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun uF huF ↦ by
      obtain ⟨p⟩ := ConnectedComponent.exact ((C₀.mem_supp_iff uF).mp huF).symm
      cases p with | nil => rfl | cons hstep _ => exact False.elim (hadj _ hstep)⟩
    exact le_add_of_le_of_nonneg ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ C₀)).trans_eq' (by rw [hC₀, Set.image_singleton, csInf_singleton]))
      (Finset.sum_nonneg fun e _ ↦ sym2_add_sq_nonneg c e)

variable [Fintype V]
/-- The variance bound `(∑ F ∈ acyclicFinsets G, w F * √(forestVarianceCost G c F)) ^ 2`. -/
noncomputable def forestCoverBound (G : SimpleGraph V) (c : V → ℝ) (w : Finset V → ℝ) : ℝ :=
  (∑ F ∈ acyclicFinsets G, w F * Real.sqrt (forestVarianceCost G c F)) ^ 2
theorem forestCoverBound_def (G : SimpleGraph V) (c : V → ℝ) (w : Finset V → ℝ) :
    forestCoverBound G c w =
      (∑ F ∈ acyclicFinsets G, w F * Real.sqrt (forestVarianceCost G c F)) ^ 2 := by rfl
/-- The squared weighted forest-cover sum `forestCoverBound G c w` is nonnegative. -/
theorem forestCoverBound_nonneg (G : SimpleGraph V) (c : V → ℝ) (w : Finset V → ℝ) :
    0 ≤ forestCoverBound G c w := sq_nonneg _
/-- Cauchy-Schwarz upper bound on `forestCoverBound G c w` for nonnegative weights `w`. -/
theorem forestCoverBound_le_sum_mul_sum (G : SimpleGraph V) (c : V → ℝ)
    {w : Finset V → ℝ} (hw : ∀ F, 0 ≤ w F) :
    forestCoverBound G c w ≤ (∑ F ∈ acyclicFinsets G, w F) *
      ∑ F ∈ acyclicFinsets G, w F * forestVarianceCost G c F := by
  rw [forestCoverBound_def]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (acyclicFinsets G) (fun F _ ↦ hw F)
    (fun F _ ↦ mul_nonneg (hw F) (forestVarianceCost_nonneg G c F)) fun F _ ↦ by
      rw [mul_pow, Real.sq_sqrt (forestVarianceCost_nonneg G c F)]; ring_nf; exact le_rfl
/-- The forest-decomposition concentration constant `D(G, c)`. -/
noncomputable def forestDecompConst (G : SimpleGraph V) (c : V → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ w : Finset V → ℝ, IsFractionalForestCover G w ∧ forestCoverBound G c w = d}
theorem forestDecompConst_def (G : SimpleGraph V) (c : V → ℝ) : forestDecompConst G c =
    sInf {d : ℝ | ∃ w : Finset V → ℝ, IsFractionalForestCover G w ∧
      forestCoverBound G c w = d} := by rfl
/-- The forest-decomposition constant `forestDecompConst G c` is nonnegative. -/
theorem forestDecompConst_nonneg (G : SimpleGraph V) (c : V → ℝ) : 0 ≤ forestDecompConst G c :=
  le_csInf ⟨_, singletonWeight, singletonWeight_isFractionalForestCover G, rfl⟩
    fun _ ⟨w, _, hw⟩ ↦ hw ▸ forestCoverBound_nonneg G c w
/-- Every fractional forest vertex cover `w` upper-bounds `forestDecompConst G c` by
`forestCoverBound G c w`. -/
theorem forestDecompConst_le_forestCoverBound (G : SimpleGraph V) (c : V → ℝ)
    {w : Finset V → ℝ} (hw : IsFractionalForestCover G w) :
    forestDecompConst G c ≤ forestCoverBound G c w :=
  csInf_le ⟨0, fun _ ⟨w', _, hw'⟩ ↦ hw' ▸ forestCoverBound_nonneg G c w'⟩ ⟨w, hw, rfl⟩
/-- Compactness of the fractional forest cover polytope yields an optimal cover attaining
`forestDecompConst G c`. -/
theorem exists_isFractionalForestCover_eq_forestDecompConst (G : SimpleGraph V) (c : V → ℝ) :
    ∃ w : Finset V → ℝ,
      IsFractionalForestCover G w ∧ forestCoverBound G c w = forestDecompConst G c := by
  obtain ⟨w₀, hw₀, hmin⟩ := exists_isFractionalForestCover_min G (Φ := forestCoverBound G c)
    (Ψ := fun u ↦ (∑ F : acyclicFinsets G, u F * Real.sqrt (forestVarianceCost G c F.1)) ^ 2)
    ((continuous_finsetSum Finset.univ fun F _ ↦ (continuous_apply F).mul continuous_const).pow 2)
    (fun w ↦ by rw [forestCoverBound_def, ← Finset.sum_coe_sort (acyclicFinsets G)])
  refine ⟨w₀, hw₀, Eq.symm (IsLeast.csInf_eq ⟨⟨w₀, hw₀, rfl⟩, ?_⟩)⟩
  rintro _ ⟨w, hw, rfl⟩; exact hmin w hw
/-- For nonnegative `c`, every single-coordinate square `c v ^ 2` is at most
`forestDecompConst G c`. -/
theorem sq_le_forestDecompConst (G : SimpleGraph V) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) (v : V) :
    c v ^ 2 ≤ forestDecompConst G c := by
  classical
  obtain ⟨w, hw, hweq⟩ := exists_isFractionalForestCover_eq_forestDecompConst G c
  rw [← hweq, forestCoverBound_def]; refine pow_le_pow_left₀ (hc v) ?_ 2
  refine (show c v = ∑ F ∈ acyclicFinsets G, if v ∈ F then w F * c v else 0 by
    conv_lhs => rw [← one_mul (c v), ← hw.sum_ite_eq_one v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun F _ ↦ by split_ifs <;> ring).trans_le
    (Finset.sum_le_sum fun F _ ↦ ?_)
  split_ifs with hv
  · exact mul_le_mul_of_nonneg_left ((Real.sqrt_sq (hc v)).symm.trans_le
      (Real.sqrt_le_sqrt (sq_le_forestVarianceCost_of_mem G hc hv))) (hw.nonneg F)
  · exact mul_nonneg (hw.nonneg F) (Real.sqrt_nonneg _)
/-- Any fractional independent vertex cover `w` bounds `forestDecompConst G c` above by
`G.totalWeight w * ∑ i, c i ^ 2`. -/
theorem forestDecompConst_le_totalWeight_mul_sum_sq (G : SimpleGraph V) (c : V → ℝ)
    {w : Finset V → ℝ} (hw : IsFractionalIndepCover G w) :
    forestDecompConst G c ≤ G.totalWeight w * ∑ i : V, c i ^ 2 := by
  classical
  refine ((forestDecompConst_le_forestCoverBound G c hw.isFractionalForestCover).trans
    (forestCoverBound_le_sum_mul_sum G c hw.nonneg)).trans_eq ?_
  rw [← Finset.sum_subset (indepSets_subset_acyclicFinsets G) (fun F _ hF ↦ hw.2.1 F hF),
    ← totalWeight_def, ← Finset.sum_subset (indepSets_subset_acyclicFinsets G) fun F _ hF ↦ by
      simp [hw.2.1 F hF]]
  congr 1; trans ∑ S ∈ G.indepSets, ∑ i : V, (if i ∈ S then w S else 0) * c i ^ 2
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [forestVarianceCost_of_isIndepSet G c (mem_indepSets_iff.mp hS), Finset.mul_sum]
    exact (show ∑ i ∈ S, w S * c i ^ 2 = ∑ i : V, if i ∈ S then w S * c i ^ 2 else 0 by
      simp [Finset.sum_ite_mem]).trans (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring)
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_mul _ _ _).symm.trans (by rw [hw.sum_ite_eq_one i, one_mul])
/-- Fractional-chromatic upper bound:
`forestDecompConst G c ≤ G.fractionalChromaticNumber * ∑ i, c i ^ 2`. -/
theorem forestDecompConst_le_fractionalChromaticNumber_mul_sum_sq (G : SimpleGraph V)
    (c : V → ℝ) : forestDecompConst G c ≤ G.fractionalChromaticNumber * ∑ i : V, c i ^ 2 := by
  obtain ⟨w, hw, hwt⟩ := exists_isFractionalIndepCover_eq_fractionalChromaticNumber G
  simpa only [hwt] using forestDecompConst_le_totalWeight_mul_sum_sq G c hw
/-- If `c` is nonnegative and strictly positive at some vertex, `0 < forestDecompConst G c`. -/
theorem forestDecompConst_pos_of_exists_pos (G : SimpleGraph V) {c : V → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hpos : ∃ v, 0 < c v) : 0 < forestDecompConst G c := by
  obtain ⟨v, hv⟩ := hpos; exact (sq_pos_of_pos hv).trans_le (sq_le_forestDecompConst G hc v)
/-- For nonnegative `c`, `forestDecompConst G c = 0` if and only if `c` vanishes identically. -/
theorem forestDecompConst_eq_zero_iff (G : SimpleGraph V) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) :
    forestDecompConst G c = 0 ↔ ∀ v, c v = 0 :=
  ⟨fun h0 v ↦ sq_eq_zero_iff.mp (le_antisymm ((sq_le_forestDecompConst G hc v).trans_eq h0)
    (sq_nonneg _)), fun hc0 ↦ le_antisymm
    ((forestDecompConst_le_fractionalChromaticNumber_mul_sum_sq G c).trans (by simp [hc0]))
    (forestDecompConst_nonneg G c)⟩
end ForestDecompConst

/-! ### 3. Forest-Decomposable `c`-Lipschitz Observables -/

section ForestDecomposable
variable {V : Type*} [Fintype V]
/-- A real-valued function `f` on `∀ i, α i` is **forest-decomposable `c`-Lipschitz** with
respect to `G` if `∀ i, 0 ≤ c i` and every fractional forest vertex cover `w` of `G` admits
measurable Hamming Lipschitz components `g F` on `∀ i : F.1, α i.1` (with constants
`c ∘ Subtype.val`) satisfying `f x = ∑ F : acyclicFinsets G, w F.1 * g F (fun i ↦ x i.1)`. -/
def IsForestDecomposable (G : SimpleGraph V) {α : V → Type*} [∀ i, MeasurableSpace (α i)]
    (f : (∀ i, α i) → ℝ) (c : V → ℝ) : Prop := (∀ i, 0 ≤ c i) ∧
  ∀ w, IsFractionalForestCover G w → ∃ g : ∀ F : acyclicFinsets G, (∀ i : F.1, α i.1) → ℝ,
    (∀ F, Measurable (g F) ∧ IsHammingLipschitz (g F) (fun i ↦ c i.1)) ∧
      ∀ x, f x = ∑ F : acyclicFinsets G, w F.1 * g F (fun i ↦ x i.1)
theorem isForestDecomposable_def (G : SimpleGraph V) {α : V → Type*}
    [∀ i, MeasurableSpace (α i)] (f : (∀ i, α i) → ℝ) (c : V → ℝ) : IsForestDecomposable G f c ↔
      (∀ i, 0 ≤ c i) ∧ ∀ w, IsFractionalForestCover G w →
        ∃ g : ∀ F : acyclicFinsets G, (∀ i : F.1, α i.1) → ℝ,
          (∀ F, Measurable (g F) ∧ IsHammingLipschitz (g F) (fun i ↦ c i.1)) ∧
            ∀ x, f x = ∑ F : acyclicFinsets G, w F.1 * g F (fun i ↦ x i.1) := by rfl
/-- Coordinate Lipschitz weights of a forest-decomposable function are nonnegative. -/
theorem IsForestDecomposable.nonneg {G : SimpleGraph V} {α : V → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsForestDecomposable G f c) (i : V) : 0 ≤ c i := hf.1 i
/-- Every forest-decomposable observable is measurable on the product space. -/
theorem IsForestDecomposable.measurable {G : SimpleGraph V} {α : V → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsForestDecomposable G f c) : Measurable f := by
  obtain ⟨g, hg, hsum⟩ := hf.2 singletonWeight (singletonWeight_isFractionalForestCover G)
  rw [funext hsum]
  exact Finset.measurable_sum Finset.univ fun F _ ↦ measurable_const.mul
    ((hg F).1.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1))
/-- Every forest-decomposable `c`-Lipschitz observable is globally Hamming `c`-Lipschitz. -/
theorem IsForestDecomposable.isHammingLipschitz {G : SimpleGraph V} {α : V → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsForestDecomposable G f c) : IsHammingLipschitz f c := by
  classical
  have hw := singletonWeight_isFractionalForestCover G
  obtain ⟨g, hg, hsum⟩ := hf.2 singletonWeight hw
  refine isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨hf.nonneg, hasBoundedDifferences_iff.mpr fun i x x' hxx' ↦ ?_⟩
  rw [hsum x, hsum x', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun F : acyclicFinsets G ↦ singletonWeight F.1 * if i ∈ F.1 then c i else 0)
    fun F _ ↦ (hasBoundedDifferences_iff.mp
      (((hg F).2.comp_finset_restrict).smul_of_nonneg (hw.nonneg F.1)).hasBoundedDifferences)
      i x x' hxx').trans_eq ?_)
  rw [Finset.sum_coe_sort (acyclicFinsets G)
    (fun F ↦ singletonWeight F * if i ∈ F then c i else 0)]
  conv_rhs => rw [← one_mul (c i), ← hw.sum_ite_eq_one i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun F _ ↦ by split_ifs <;> ring
/-- Any coordinatewise sum `∑ i, h i (x i)` of measurable functions with oscillation at most `c i`
is forest-decomposable `c`-Lipschitz with respect to every graph `G`. -/
theorem isForestDecomposable_sum_coord (G : SimpleGraph V) {α : V → Type*}
    [∀ i, MeasurableSpace (α i)] {h : ∀ i, α i → ℝ} {c : V → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i, Measurable (h i)) (hosc : ∀ i (y y' : α i), |h i y - h i y'| ≤ c i) :
    IsForestDecomposable G (fun x : ∀ i, α i ↦ ∑ i, h i (x i)) c := by
  classical
  refine ⟨hc, fun w hw ↦ ⟨fun F y ↦ ∑ i : F.1, h i.1 (y i), fun F ↦
    ⟨Finset.measurable_sum Finset.univ fun i _ ↦ (hm i.1).comp (measurable_pi_apply i),
     isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr ⟨fun i ↦ hc i.1,
       hasBoundedDifferences_iff.mpr fun i y y' hyy' ↦ by
         rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
           (fun j _ hji ↦ by rw [hyy' j hji, sub_self]) (absurd <| Finset.mem_univ i)]
         exact hosc i.1 _ _⟩⟩, fun x ↦ ?_⟩⟩
  trans ∑ F ∈ acyclicFinsets G, ∑ i : V, if i ∈ F then w F * h i (x i) else 0
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← one_mul (h i (x i)), ← hw.sum_ite_eq_one i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun F _ ↦ by split_ifs <;> ring
  · rw [← Finset.sum_coe_sort (acyclicFinsets G)]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact (Finset.sum_attach F.1 fun i ↦ w F.1 * h i (x i)).symm
/-- The coordinate sum on bounded intervals `∏ i, [a i, a i + c i]` is forest-decomposable
`c`-Lipschitz with respect to every graph `G`. -/
theorem isForestDecomposable_sum_Icc (G : SimpleGraph V) (a c : V → ℝ) (hc : ∀ i, 0 ≤ c i) :
    IsForestDecomposable G (fun x : ∀ i, Set.Icc (a i) (a i + c i) ↦ ∑ i, (x i : ℝ)) c :=
  isForestDecomposable_sum_coord G hc (fun _ ↦ measurable_subtype_coe) fun _ y y' ↦
    abs_sub_le_iff.mpr ⟨by linarith [y.2.1, y.2.2, y'.2.1, y'.2.2],
      by linarith [y.2.1, y.2.2, y'.2.1, y'.2.2]⟩
omit [Fintype V] in
private lemma cast_finset_comp {α : V → Type*} [∀ i, MeasurableSpace (α i)] {c : V → ℝ}
    {S₁ S₂ : Finset V} (h : S₁ = S₂) {g₁ : (∀ i : S₁, α i.1) → ℝ}
    (hg₁ : Measurable g₁ ∧ IsHammingLipschitz g₁ (fun i ↦ c i.1)) :
    ∃ g₂ : (∀ i : S₂, α i.1) → ℝ,
      (Measurable g₂ ∧ IsHammingLipschitz g₂ (fun i ↦ c i.1)) ∧
        ∀ x : ∀ i, α i, g₂ (fun i ↦ x i.1) = g₁ (fun i ↦ x i.1) := by
  subst h; exact ⟨g₁, hg₁, fun _ ↦ rfl⟩
/-- Constructs `IsForestDecomposable G f c` from decompositions along arbitrary `Fin K`-indexed
families of acyclic subsets covering each vertex with unit weight. -/
theorem IsForestDecomposable.of_finiteFamily [DecidableEq V] {G : SimpleGraph V} {α : V → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} {c : V → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hfam : ∀ (K : ℕ) (F : Fin K → Finset V) (w : Fin K → ℝ), (∀ k, 0 ≤ w k ∧ w k ≤ 1) →
      (∀ k, (G.induce (F k : Set V)).IsAcyclic) →
      (∀ v : V, ∑ k : Fin K, (if v ∈ F k then w k else 0) = 1) →
      ∃ g : ∀ k : Fin K, (∀ i : F k, α i.1) → ℝ,
        (∀ k, Measurable (g k) ∧ IsHammingLipschitz (g k) (fun i ↦ c i.1)) ∧
          ∀ x, f x = ∑ k : Fin K, w k * g k (fun i ↦ x i.1)) : IsForestDecomposable G f c := by
  refine ⟨hc, fun w hw ↦ ?_⟩
  let e := (Fintype.equivFin (acyclicFinsets G)).symm
  obtain ⟨g', hg', hsum'⟩ := hfam _ (fun k ↦ (e k).1) (fun k ↦ w (e k).1) (fun k ↦ hw.1 (e k).1)
    (fun k ↦ mem_acyclicFinsets_iff.mp (e k).2) fun v ↦
      (Equiv.sum_comp e (fun F : acyclicFinsets G ↦ if v ∈ F.1 then w F.1 else 0)).trans
        ((Finset.sum_coe_sort (acyclicFinsets G) (fun F ↦ if v ∈ F then w F else 0)).trans
          (hw.sum_ite_eq_one v))
  have hex (F : acyclicFinsets G) :=
    cast_finset_comp (congrArg Subtype.val (e.apply_symm_apply F)) (hg' (e.symm F))
  refine ⟨fun F ↦ (hex F).choose, fun F ↦ (hex F).choose_spec.1, fun x ↦
    (hsum' x).trans ((Equiv.sum_comp e.symm _).symm.trans <| Finset.sum_congr rfl fun F _ ↦ ?_)⟩
  dsimp only; rw [← (hex F).choose_spec.2 x]
  exact congrArg (· * _) (congrArg (fun S : acyclicFinsets G ↦ w S.1) (e.apply_symm_apply F))
/-- Instantiates `IsForestDecomposable G f c` along any `Fintype`-indexed family `F : κ → Finset V`
of acyclic subsets with nonnegative weights summing to `1` at every vertex. -/
theorem IsForestDecomposable.exists_finiteFamily [DecidableEq V] {G : SimpleGraph V}
    {α : V → Type*} [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsForestDecomposable G f c) {κ : Type*} [Fintype κ] (F : κ → Finset V) (w : κ → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hacyc : ∀ k, (G.induce (F k : Set V)).IsAcyclic)
    (hcov : ∀ v : V, ∑ k : κ, (if v ∈ F k then w k else 0) = 1) :
    ∃ g : ∀ k : κ, (∀ i : F k, α i.1) → ℝ,
      (∀ k, Measurable (g k) ∧ IsHammingLipschitz (g k) (fun i ↦ c i.1)) ∧
        ∀ x, f x = ∑ k : κ, w k * g k (fun i ↦ x i.1) := by
  let w' (S : Finset V) : ℝ := if S = ∅ then 0 else ∑ k : κ, if F k = S then w k else 0
  have hw' : IsFractionalForestCover G w' := isFractionalForestCover_iff_sum_ite.mpr
    ⟨fun S ↦ ⟨by
        dsimp [w']; split_ifs; · exact le_rfl
        exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hw0 k; exact le_rfl],
      by
        dsimp [w']; split_ifs with hne; · exact zero_le_one
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact (Finset.sum_le_sum fun k _ ↦ by
          by_cases hFk : F k = S <;> by_cases hvF : v ∈ F k <;> simp [hFk, hv, hvF, hw0 k]
          ).trans_eq (hcov v)⟩,
    fun S hS ↦ by
      dsimp [w']; split_ifs; · rfl
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hFk ↦
        absurd (mem_acyclicFinsets_iff.mpr (hFk ▸ hacyc k)) hS,
    fun v ↦ by
      rw [← hcov v, show (∑ S ∈ acyclicFinsets G, if v ∈ S then w' S else 0) =
          ∑ S ∈ acyclicFinsets G, ∑ k : κ, (if F k = S ∧ v ∈ S then w k else 0) from
        Finset.sum_congr rfl fun S _ ↦ by
          by_cases hvS : v ∈ S <;> [simp [w', hvS, Finset.ne_empty_of_mem hvS]; simp [hvS]],
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_eq_single (F k) (fun S _ hne ↦ by
        simp [hne.symm]) (absurd <| mem_acyclicFinsets_iff.mpr (hacyc k))).trans
        (by by_cases hv : v ∈ F k <;> simp [hv])⟩
  obtain ⟨g', hg', hsum'⟩ := hf.2 w' hw'
  let g (k : κ) : (∀ i : F k, α i.1) → ℝ :=
    if F k = ∅ then fun _ ↦ 0 else g' ⟨F k, mem_acyclicFinsets_iff.mpr (hacyc k)⟩
  refine ⟨g, fun k ↦ ?_, fun x ↦ (hsum' x).trans ?_⟩
  · dsimp [g]; split_ifs
    exacts [⟨measurable_const, (isHammingLipschitz_const 0).mono fun i ↦ hf.nonneg i.1⟩, hg' _]
  · rw [show ∑ S : acyclicFinsets G, w' S.1 * g' S (fun i ↦ x i.1) =
        ∑ k : κ, ∑ S : acyclicFinsets G,
          if S.1 ≠ ∅ ∧ F k = S.1 then w k * g' S (fun i ↦ x i.1) else 0 from by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ by
        by_cases hS : S.1 = ∅ <;> simp [w', hS, Finset.sum_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : F k = ∅
      · exact (Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
          absurd (h2.symm.trans hk) h1).trans (by simp [g, hk])
      · let S₀ : acyclicFinsets G := ⟨F k, mem_acyclicFinsets_iff.mpr (hacyc k)⟩
        exact (Finset.sum_eq_single S₀ (fun S _ hne ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦
          absurd (Subtype.ext h.symm) hne) (absurd <| Finset.mem_univ S₀)).trans
          (by simp [g, hk, S₀])
end ForestDecomposable

end Papers.arxiv_2110_05374
