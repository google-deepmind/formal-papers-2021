module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Arash Beikmohammadi, Sandi
   Klavžar, Nazanin Movarraei, "On the chromatic vertex stability number of graphs",
   arXiv:2108.12994 (arXiv:2108.12994v2), https://arxiv.org/abs/2108.12994, DOI:
   https://doi.org/10.1016/j.ejc.2021.103504. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12994.Defs

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Papers.arxiv_2108_12994.CriticalDegree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Structural Claims on Minimum Chromatic-Vertex-Stabilizing Sets

Structural neighborhood, coloring, reinserted-component, and common-neighbor properties for minimum
chromatic-vertex-stabilizing sets in graphs with $\chi(G) = \Delta(G)$, formalizing the claims in
Section 2 of Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, and Nazanin Movarraei, *On the
Chromatic Vertex Stability Number of Graphs* (`arXiv:2108.12994v2`).

## Main declarations

- **Reinserted component carrier $H_u$**: `reinsertComponentSet`,
  `reinsertComponentSet_def`, `mem_reinsertComponentSet_iff`,
  `self_mem_reinsertComponentSet`, `reinsertComponentSet_subset`,
  `mem_reinsertComponentSet_of_adj`,
  `adj_compl_mem_reinsertComponentSet`,
  `not_adj_compl_of_mem_reinsertComponentSet_of_notMem`,
  `connected_induce_reinsertComponentSet`.
- **Color-fiber and internal-degree bounds on minimum stabilizing sets**:
  `exists_adj_color_eq_of_card_eq_chromaticVertexStability`,
  `ncard_neighbor_color_le_two_of_card_eq_chromaticVertexStability`,
  `ncard_neighborSet_inter_le_one_of_card_eq_chromaticVertexStability`,
  `ncard_neighbor_color_eq_one_of_adj_mem`,
  `existsUnique_adj_color_eq_of_adj_mem`,
  `degree_eq_maxDegree_of_adj_mem`.
- **Classification of reinserted components $H_u$ and neighborhood disjointness**:
  `reinsertComponentSet_iso_completeGraph_of_three_lt`,
  `reinsertComponentSet_iso_cycleGraph_odd_of_eq_three`,
  `reinsertComponentSet_iso_completeGraph_or_cycleGraph_odd`,
  `disjoint_neighborSet_of_adj_mem`.
- **Smallest color-class degree bound into $S$**:
  `ncard_neighborSet_inter_le_two_of_min_colorClass`.
- **Alternating component carrier $P$ in $G[S \cup C'_{i_0}]$**:
  `alternatingUnionSet`, `alternatingUnionSet_def`, `mem_alternatingUnionSet_iff`,
  `subset_alternatingUnionSet`, `mem_alternatingUnionSet_of_color_eq`,
  `color_eq_of_mem_alternatingUnionSet_of_notMem`, `alternatingComponentSet`,
  `alternatingComponentSet_def`, `mem_alternatingComponentSet_iff`,
  `self_mem_alternatingComponentSet`, `alternatingComponentSet_subset`,
  `mem_alternatingComponentSet_of_adj`, `not_adj_alternatingUnionSet_of_mem_of_notMem`,
  `connected_induce_alternatingComponentSet`, `degree_induce_alternatingComponentSet_u`,
  `degree_induce_alternatingComponentSet_le_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 2
(`main.tex` lines 149–218):
- `\label{claim:S}` (`main.tex` lines 151–154):
  `exists_adj_color_eq_of_card_eq_chromaticVertexStability`.
- `\label{claim:S3}` (`main.tex` lines 156–160):
  `ncard_neighbor_color_eq_one_of_adj_mem`,
  `existsUnique_adj_color_eq_of_adj_mem`,
  `degree_eq_maxDegree_of_adj_mem`.
- `\label{claim:S2}` (`main.tex` lines 161–164):
  `ncard_neighbor_color_le_two_of_card_eq_chromaticVertexStability`.
- `\label{claim:degreeInS}` (`main.tex` lines 166–170):
  `ncard_neighborSet_inter_le_one_of_card_eq_chromaticVertexStability`.
- Reinserted component $H_u$ (`main.tex` line 179): `reinsertComponentSet`,
  `connected_induce_reinsertComponentSet`.
- `\label{claim:complete}` (`main.tex` lines 181–191):
  `reinsertComponentSet_iso_completeGraph_of_three_lt`,
  `reinsertComponentSet_iso_cycleGraph_odd_of_eq_three`,
  `reinsertComponentSet_iso_completeGraph_or_cycleGraph_odd`.
- `\label{claim:cap}` (`main.tex` lines 193–205):
  `disjoint_neighborSet_of_adj_mem`.
- `\label{claim:colorClass}` (`main.tex` lines 209–213):
  `ncard_neighborSet_inter_le_two_of_min_colorClass`.
- Alternating component $P$ of $G[S \cup C'_1]$ and degree bounds (`main.tex` lines 215–218):
  `alternatingUnionSet`, `alternatingComponentSet`, `connected_induce_alternatingComponentSet`,
  `degree_induce_alternatingComponentSet_u`, `degree_induce_alternatingComponentSet_le_two`.
-/


public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph


section ReinsertComponent

variable {V : Type*}

/-- Vertex set of the connected component containing `u` in the induced subgraph
`G.induce (Sᶜ ∪ {u})` obtained by reinserting `u` into `Sᶜ`. -/
def reinsertComponentSet (G : SimpleGraph V) (S : Set V) (u : V) : Set V :=
  {x : V | ∃ hx : x ∈ Sᶜ ∪ {u}, (G.induce (Sᶜ ∪ {u})).Reachable ⟨u, Or.inr rfl⟩ ⟨x, hx⟩}

/-- Definitional expansion of `reinsertComponentSet`. -/
lemma reinsertComponentSet_def (G : SimpleGraph V) (S : Set V) (u : V) :
    reinsertComponentSet G S u =
      {x : V | ∃ hx : x ∈ Sᶜ ∪ {u},
        (G.induce (Sᶜ ∪ {u})).Reachable ⟨u, Or.inr rfl⟩ ⟨x, hx⟩} := by rfl

/-- Membership characterization for `reinsertComponentSet`. -/
@[simp, grind =]
theorem mem_reinsertComponentSet_iff {G : SimpleGraph V} {S : Set V} {u x : V} :
    x ∈ reinsertComponentSet G S u ↔
      ∃ hx : x ∈ Sᶜ ∪ {u}, (G.induce (Sᶜ ∪ {u})).Reachable ⟨u, Or.inr rfl⟩ ⟨x, hx⟩ := by rfl

/-- The reinserted vertex `u` belongs to `reinsertComponentSet G S u`. -/
@[simp high]
theorem self_mem_reinsertComponentSet {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ reinsertComponentSet G S u :=
  ⟨Or.inr rfl, Reachable.refl _⟩

/-- Every vertex in `reinsertComponentSet G S u` belongs to `Sᶜ ∪ {u}`. -/
theorem reinsertComponentSet_subset (G : SimpleGraph V) (S : Set V) (u : V) :
    reinsertComponentSet G S u ⊆ Sᶜ ∪ {u} :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- `reinsertComponentSet G S u` is closed under `G`-adjacency inside `Sᶜ ∪ {u}`. -/
theorem mem_reinsertComponentSet_of_adj {G : SimpleGraph V} {S : Set V} {u x y : V}
    (hx : x ∈ reinsertComponentSet G S u) (hy : y ∈ Sᶜ ∪ {u}) (hxy : G.Adj x y) :
    y ∈ reinsertComponentSet G S u := by
  obtain ⟨hx', hr⟩ := hx
  exact ⟨hy, hr.trans (Adj.reachable (show (G.induce (Sᶜ ∪ {u})).Adj ⟨x, hx'⟩ ⟨y, hy⟩ from hxy))⟩

/-- Every neighbor of `u` in `Sᶜ` belongs to `reinsertComponentSet G S u`. -/
theorem adj_compl_mem_reinsertComponentSet {G : SimpleGraph V} {S : Set V} {u y : V}
    (hy : y ∈ Sᶜ) (huy : G.Adj u y) :
    y ∈ reinsertComponentSet G S u :=
  mem_reinsertComponentSet_of_adj self_mem_reinsertComponentSet (Or.inl hy) huy

/-- No edge in `G` joins a vertex of `reinsertComponentSet G S u` to a vertex of `Sᶜ ∪ {u}`
outside `reinsertComponentSet G S u`. -/
theorem not_adj_compl_of_mem_reinsertComponentSet_of_notMem {G : SimpleGraph V} {S : Set V}
    {u x y : V} (hx : x ∈ reinsertComponentSet G S u) (hy : y ∈ Sᶜ ∪ {u})
    (hynot : y ∉ reinsertComponentSet G S u) :
    ¬ G.Adj x y :=
  fun hxy ↦ hynot (mem_reinsertComponentSet_of_adj hx hy hxy)

/-- The subgraph induced by `reinsertComponentSet G S u` is connected. -/
theorem connected_induce_reinsertComponentSet (G : SimpleGraph V) (S : Set V) (u : V) :
    (G.induce (reinsertComponentSet G S u)).Connected := by
  have hwalk : ∀ {a b : ↥(Sᶜ ∪ {u})} (q : (G.induce (Sᶜ ∪ {u})).Walk a b)
      (ha : a.1 ∈ reinsertComponentSet G S u) (hb : b.1 ∈ reinsertComponentSet G S u),
      (G.induce (reinsertComponentSet G S u)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _; exact Reachable.refl _
    | @cons a₁ a₂ _ hadj _ ih =>
      intro ha₁ hb
      have ha₂ := mem_reinsertComponentSet_of_adj ha₁ a₂.2 hadj
      exact (Adj.reachable (show (G.induce _).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ from hadj)).trans
        (ih ha₂ hb)
  have : Nonempty ↥(reinsertComponentSet G S u) := ⟨⟨u, self_mem_reinsertComponentSet⟩⟩
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨_, ⟨px⟩⟩ := x.2; obtain ⟨_, ⟨py⟩⟩ := y.2
  exact (hwalk px self_mem_reinsertComponentSet x.2).symm.trans
    (hwalk py self_mem_reinsertComponentSet y.2)

end ReinsertComponent

/-! ### 2. Color-Fiber and Internal-Degree Bounds on Minimum Stabilizing Sets -/

section NeighborhoodColorClaims

variable {V : Type*}

private lemma colorable_of_chromaticNumber_add_one_eq {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h; have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma ncard_neighborSet_inter_add_ncard_compl_eq_degree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (w : V) :
    (G.neighborSet w ∩ (S : Set V)).ncard + {z : ↥((S : Set V)ᶜ) | G.Adj w z.1}.ncard =
      G.degree w := by
  classical
  have hS : (G.neighborSet w ∩ (S : Set V)).ncard = #((G.neighborFinset w).filter (· ∈ S)) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [neighborSet]
  have hC : {z : ↥((S : Set V)ᶜ) | G.Adj w z.1}.ncard =
      #(Finset.univ.filter fun z : ↥((S : Set V)ᶜ) ↦ G.Adj w z.1) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext z; simp
  have hbij := Finset.card_bij (s := Finset.univ.filter fun z : ↥((S : Set V)ᶜ) ↦ G.Adj w z.1)
    (t := (G.neighborFinset w).filter (· ∉ S)) (fun z _ ↦ z.1)
    (fun z hz ↦ Finset.mem_filter.mpr
      ⟨(mem_neighborFinset G w z.1).mpr (Finset.mem_filter.mp hz).2, z.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_neighborFinset G w x).mp (Finset.mem_filter.mp hx).1⟩, rfl⟩)
  rw [hS, hC, hbij, Finset.card_filter_add_card_filter_not, card_neighborFinset_eq_degree]

private lemma ncard_neighborSet_inter_add_sum_ncard_color_eq_degree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))) (w : V) :
    (G.neighborSet w ∩ (S : Set V)).ncard +
        ∑ i : Fin (G.maxDegree - 1), {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard =
      G.degree w := by
  classical
  let Ncompl : Finset ↥((S : Set V)ᶜ) := Finset.univ.filter fun z ↦ G.Adj w z.1
  have hC : {z : ↥((S : Set V)ᶜ) | G.Adj w z.1}.ncard = #Ncompl := by
    rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [Ncompl]
  have hfib : ∀ i, {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard =
      #(Ncompl.filter fun z ↦ c z = i) := fun _ ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [Ncompl]
  simp only [hfib]
  rw [← Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), ← hC]
  exact ncard_neighborSet_inter_add_ncard_compl_eq_degree S w

/-- In a finite graph `G` with `G.chromaticNumber = G.maxDegree`, if `S` has cardinality
`chromaticVertexStability G` and `c` is a proper `(G.maxDegree - 1)`-coloring of `G - S`, then
every vertex `w ∈ S` has at least one neighbor in `Sᶜ` of each color `i`. -/
theorem exists_adj_color_eq_of_card_eq_chromaticVertexStability
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))) {w : V} (hw : w ∈ S)
    (i : Fin (G.maxDegree - 1)) :
    ∃ z : ↥((S : Set V)ᶜ), G.Adj w z.1 ∧ c z = i := by
  classical
  by_contra hno; push Not at hno
  have hΔ : 1 ≤ G.maxDegree := by have := i.isLt; omega
  let S' : Finset V := S.erase w
  have hmem_compl : ∀ {x : V}, x ∈ ((S' : Set V)ᶜ) → x ≠ w → x ∈ ((S : Set V)ᶜ) :=
    fun hx hne hxS ↦ hx (Finset.mem_erase.mpr ⟨hne, hxS⟩)
  have hcol : (G.induce ((S' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    ⟨Coloring.mk (fun x ↦ if hxw : x.1 = w then i else c ⟨x.1, hmem_compl x.2 hxw⟩)
      fun {a b} hab ↦ by
        have hab' : G.Adj a.1 b.1 := hab
        by_cases ha : a.1 = w <;> by_cases hb : b.1 = w
        · exact absurd (ha.trans hb.symm) hab'.ne
        · simp only [ha, hb, ↓reduceDIte]; exact (hno ⟨b.1, hmem_compl b.2 hb⟩ (ha ▸ hab')).symm
        · simp only [ha, hb, ↓reduceDIte]; exact hno ⟨a.1, hmem_compl a.2 ha⟩ (hb ▸ hab'.symm)
        · simp only [ha, hb, ↓reduceDIte]; exact c.valid hab'⟩
  exact not_colorable_induce_compl_of_card_lt_chromaticVertexStability hchi hΔ
    (hScard ▸ Finset.card_erase_lt_of_mem hw) hcol

private lemma one_le_ncard_neighbor_color
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))) {w : V} (hw : w ∈ S)
    (i : Fin (G.maxDegree - 1)) :
    1 ≤ {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard := by
  obtain ⟨z, hz⟩ := exists_adj_color_eq_of_card_eq_chromaticVertexStability hchi hScard c hw i
  exact Set.Nonempty.ncard_pos (Set.toFinite _) ⟨z, hz⟩

private lemma sum_ncard_neighbor_color_ge
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))) {w : V} (hw : w ∈ S) :
    G.maxDegree - 1 ≤
      ∑ i : Fin (G.maxDegree - 1), {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard := by
  calc G.maxDegree - 1
      = ∑ _i : Fin (G.maxDegree - 1), 1 := by simp
    _ ≤ ∑ i : Fin (G.maxDegree - 1), {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard :=
        Finset.sum_le_sum fun i _ ↦ one_le_ncard_neighbor_color hchi hScard c hw i

private lemma erase_sum_ncard_neighbor_color_ge
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))) {w : V} (hw : w ∈ S)
    (i : Fin (G.maxDegree - 1)) :
    {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard + (G.maxDegree - 2) ≤
      ∑ j : Fin (G.maxDegree - 1), {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = j}.ncard := by
  have hΔ2 : 2 ≤ G.maxDegree := by have := i.isLt; omega
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = j}.ncard) (Finset.mem_univ i)]
  refine Nat.add_le_add_left ?_ _
  calc G.maxDegree - 2
      = ∑ _j ∈ (Finset.univ : Finset (Fin (G.maxDegree - 1))).erase i, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
    _ ≤ ∑ j ∈ Finset.univ.erase i, {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = j}.ncard :=
        Finset.sum_le_sum fun j _ ↦ one_le_ncard_neighbor_color hchi hScard c hw j

/-- In a finite graph `G` with `G.chromaticNumber = G.maxDegree`, if `S` has cardinality
`chromaticVertexStability G` and `c` is a proper `(G.maxDegree - 1)`-coloring of `G - S`, then
every vertex `w ∈ S` has at most `2` neighbors in `Sᶜ` of any given color `i`. -/
theorem ncard_neighbor_color_le_two_of_card_eq_chromaticVertexStability
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))) {w : V} (hw : w ∈ S)
    (i : Fin (G.maxDegree - 1)) :
    {z : ↥((S : Set V)ᶜ) | G.Adj w z.1 ∧ c z = i}.ncard ≤ 2 := by
  have := i.isLt; have := erase_sum_ncard_neighbor_color_ge hchi hScard c hw i
  have := (ncard_neighborSet_inter_add_sum_ncard_color_eq_degree c w).trans_le
    (G.degree_le_maxDegree w)
  omega

/-- In a finite graph `G` with `G.chromaticNumber = G.maxDegree`, every vertex `w` of a
minimum chromatic-vertex-stabilizing set `S` has at most `1` neighbor inside `S`. -/
theorem ncard_neighborSet_inter_le_one_of_card_eq_chromaticVertexStability
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V)) {w : V} (hw : w ∈ S) :
    (G.neighborSet w ∩ (S : Set V)).ncard ≤ 1 := by
  by_cases hΔ : 2 ≤ G.maxDegree
  · obtain ⟨c⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
      colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
    have := sum_ncard_neighbor_color_ge hchi hScard c hw
    have := (ncard_neighborSet_inter_add_sum_ncard_color_eq_degree c w).trans_le
      (G.degree_le_maxDegree w)
    omega
  · exact (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans
      ((ncard_neighborSet G w).trans_le ((G.degree_le_maxDegree w).trans (by omega)))

/-- In a finite graph `G` with `G.chromaticNumber = G.maxDegree`, if `S` has cardinality
`chromaticVertexStability G`, `c` is a proper `(G.maxDegree - 1)`-coloring of `G - S`, and
`u, v ∈ S` are adjacent, then `u` has exactly `1` neighbor in `Sᶜ` of each color `i`. -/
theorem ncard_neighbor_color_eq_one_of_adj_mem
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) (i : Fin (G.maxDegree - 1)) :
    {z : ↥((S : Set V)ᶜ) | G.Adj u z.1 ∧ c z = i}.ncard = 1 := by
  have := i.isLt
  have : 1 ≤ (G.neighborSet u ∩ (S : Set V)).ncard :=
    Set.Nonempty.ncard_pos (Set.toFinite _) ⟨v, huv, hv⟩
  have := one_le_ncard_neighbor_color hchi hScard c hu i
  have := erase_sum_ncard_neighbor_color_ge hchi hScard c hu i
  have := (ncard_neighborSet_inter_add_sum_ncard_color_eq_degree c u).trans_le
    (G.degree_le_maxDegree u)
  omega

/-- In a finite graph `G` with `G.chromaticNumber = G.maxDegree`, if `S` has cardinality
`chromaticVertexStability G`, `c` is a proper `(G.maxDegree - 1)`-coloring of `G - S`, and
`u, v ∈ S` are adjacent, then `u` has a unique neighbor in `Sᶜ` of each color `i`. -/
theorem existsUnique_adj_color_eq_of_adj_mem
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) (i : Fin (G.maxDegree - 1)) :
    ∃! z : ↥((S : Set V)ᶜ), G.Adj u z.1 ∧ c z = i := by
  obtain ⟨z₀, hz₀⟩ := Set.ncard_eq_one.mp
    (ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c hu hv huv i)
  exact ⟨z₀, show z₀ ∈ {z : ↥((S : Set V)ᶜ) | G.Adj u z.1 ∧ c z = i} from
    hz₀.symm ▸ Set.mem_singleton z₀, fun _ hz ↦ Set.mem_singleton_iff.mp (hz₀ ▸ hz)⟩

/-- In a finite graph `G` with `G.chromaticNumber = G.maxDegree`, any vertex `u` in a minimum
chromatic-vertex-stabilizing set `S` that has an adjacent neighbor `v ∈ S` has maximum degree
`G.degree u = G.maxDegree`. -/
theorem degree_eq_maxDegree_of_adj_mem
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    G.degree u = G.maxDegree := by
  have : 2 ≤ G.maxDegree := by
    exact_mod_cast (hchi ▸ two_le_chromaticNumber_of_adj huv : (2 : ℕ∞) ≤ (G.maxDegree : ℕ))
  obtain ⟨c⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
  have : 1 ≤ (G.neighborSet u ∩ (S : Set V)).ncard :=
    Set.Nonempty.ncard_pos (Set.toFinite _) ⟨v, huv, hv⟩
  have := sum_ncard_neighbor_color_ge hchi hScard c hu
  have := ncard_neighborSet_inter_add_sum_ncard_color_eq_degree c u
  have := G.degree_le_maxDegree u
  omega

end NeighborhoodColorClaims

/-! ### 3. Classification of Reinserted Components $H_u$ -/

section ReinsertClassification

variable {V : Type*}

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Set V} [Fintype A] [DecidableRel (G.induce A).Adj] (x : A) :
    (G.induce A).degree x ≤ G.degree x.1 := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G x.1 w.1).mpr ((mem_neighborFinset (G.induce A) x w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma isIndepSet_erase_of_adj_unique [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u v : V} (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    G.IsIndepSet ((S.erase u : Finset V) : Set V) := by
  intro a ha b hb _ hab
  obtain ⟨hau, haS⟩ := Finset.mem_erase.mp ha; obtain ⟨hbu, hbS⟩ := Finset.mem_erase.mp hb
  have hu_mem : u ∈ s(a, b) := (huniq a haS b hbS hab) ▸ Sym2.mem_iff.mpr (Or.inl rfl)
  exact (Sym2.mem_iff.mp hu_mem).elim (hau ∘ Eq.symm) (hbu ∘ Eq.symm)

private lemma colorable_glue_reinsertComponentSet {G : SimpleGraph V} {S A : Set V} {u : V} {k : ℕ}
    (hA : A ⊆ Sᶜ ∪ {u}) (cC : (G.induce Sᶜ).Coloring (Fin k))
    (fU : ∀ z : ↥A, z.1 ∈ reinsertComponentSet G S u → Fin k)
    (hfU : ∀ {a b : ↥A} (ha : a.1 ∈ reinsertComponentSet G S u)
      (hb : b.1 ∈ reinsertComponentSet G S u), G.Adj a.1 b.1 → fU a ha ≠ fU b hb) :
    (G.induce A).Colorable k := by
  classical
  have hcompl : ∀ z : ↥A, z.1 ∉ reinsertComponentSet G S u → z.1 ∈ Sᶜ := fun z hzU ↦
    (hA z.2).resolve_right fun hzu ↦ hzU (hzu ▸ self_mem_reinsertComponentSet)
  refine ⟨Coloring.mk (fun z ↦ if hzU : z.1 ∈ reinsertComponentSet G S u then fU z hzU
      else cC ⟨z.1, hcompl z hzU⟩) fun {a b} hab ↦ ?_⟩
  have hab' : G.Adj a.1 b.1 := hab
  by_cases ha : a.1 ∈ reinsertComponentSet G S u <;>
    by_cases hb : b.1 ∈ reinsertComponentSet G S u
  · simp only [ha, hb, ↓reduceDIte]; exact hfU ha hb hab'
  · exact absurd hab' (not_adj_compl_of_mem_reinsertComponentSet_of_notMem ha (hA b.2) hb)
  · exact absurd hab'.symm (not_adj_compl_of_mem_reinsertComponentSet_of_notMem hb (hA a.2) ha)
  · simp only [ha, hb, ↓reduceDIte]; exact cC.valid hab'

private lemma chromaticNumber_induce_reinsertComponentSet_eq
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V)) (hu : u ∈ S) :
    (G.induce (reinsertComponentSet G (S : Set V) u)).chromaticNumber = G.maxDegree := by
  classical
  set U := reinsertComponentSet G (S : Set V) u
  refine le_antisymm (hchi ▸ chromaticNumber_mono_of_hom (Embedding.induce U).toHom) ?_
  by_contra hlt; push Not at hlt
  cases hc : (G.induce U).chromaticNumber with
  | top => rw [hc] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe m =>
    have hm : m < G.maxDegree := by exact_mod_cast (hc ▸ hlt : (m : ℕ∞) < (G.maxDegree : ℕ))
    obtain ⟨cU⟩ : (G.induce U).Colorable (G.maxDegree - 1) :=
      ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)
    obtain ⟨cC⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
      colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
    have hS'col : (G.induce (((S.erase u : Finset V) : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
      colorable_glue_reinsertComponentSet
        (fun x hx ↦ if hxu : x = u then Or.inr hxu
          else Or.inl fun hxS ↦ hx (Finset.mem_erase.mpr ⟨hxu, hxS⟩))
        cC (fun z hzU ↦ cU ⟨z.1, hzU⟩) (fun _ _ hab ↦ cU.valid hab)
    exact not_colorable_induce_compl_of_card_lt_chromaticVertexStability hchi (by omega)
      (hScard ▸ Finset.card_erase_lt_of_mem hu) hS'col

private lemma chromaticVertexStability_induce_reinsertComponentSet_eq_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V)) (hu : u ∈ S) :
    chromaticVertexStability (G.induce (reinsertComponentSet G (S : Set V) u)) = 1 := by
  classical
  set U := reinsertComponentSet G (S : Set V) u
  have hUchi := chromaticNumber_induce_reinsertComponentSet_eq hchi hScard hS hu
  have : Nonempty ↥U := ⟨⟨u, self_mem_reinsertComponentSet⟩⟩
  refine le_antisymm ?_ (chromaticVertexStability_pos (G.induce U))
  obtain ⟨cC⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
  have hΔ1 : 1 ≤ G.maxDegree := by
    by_contra h0
    rw [show G.maxDegree = 0 by omega, Nat.cast_zero] at hUchi
    exact (colorable_zero_iff.mp
      ((chromaticNumber_le_iff_colorable (n := 0)).mp hUchi.le)).false
      ⟨u, self_mem_reinsertComponentSet⟩
  let u₀ : ↥U := ⟨u, self_mem_reinsertComponentSet⟩
  have hmem_compl : ∀ z : ↥((({u₀} : Finset ↥U) : Set ↥U)ᶜ), z.1.1 ∈ (S : Set V)ᶜ := fun z ↦
    (reinsertComponentSet_subset G (S : Set V) u z.1.2).resolve_right fun hEq ↦
      z.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext hEq)))
  have hcol : ((G.induce U).induce ((({u₀} : Finset ↥U) : Set ↥U)ᶜ)).Colorable
      (G.maxDegree - 1) :=
    ⟨Coloring.mk (fun z ↦ cC ⟨z.1.1, hmem_compl z⟩) fun hab ↦ cC.valid hab⟩
  simpa using chromaticVertexStability_le_card_of_colorable hUchi hΔ1 hcol

private lemma maxDegree_induce_reinsertComponentSet_eq
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    [Fintype ↥(reinsertComponentSet G (S : Set V) u)]
    [DecidableRel (G.induce (reinsertComponentSet G (S : Set V) u)).Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    (G.induce (reinsertComponentSet G (S : Set V) u)).maxDegree = G.maxDegree - 1 := by
  let U := reinsertComponentSet G (S : Set V) u
  have hΔ2 : 2 ≤ G.maxDegree := by
    exact_mod_cast (hchi ▸ two_le_chromaticNumber_of_adj huv : (2 : ℕ∞) ≤ (G.maxDegree : ℕ))
  have hSge2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
  have hUchi := chromaticNumber_induce_reinsertComponentSet_eq hchi hScard hS hu
  have hUvs := chromaticVertexStability_induce_reinsertComponentSet_eq_one hchi hScard hS hu
  have hmax_le : (G.induce U).maxDegree ≤ G.maxDegree :=
    (G.induce U).maxDegree_le_of_forall_degree_le G.maxDegree
      fun x ↦ (degree_induce_le x).trans (G.degree_le_maxDegree x.1)
  have hmax_ge : G.maxDegree ≤ (G.induce U).maxDegree + 1 := by
    have hcol := (isSubgraphDegenerate_maxDegree (G.induce U)).colorable_of_finite
    exact_mod_cast (hUchi ▸ hcol.chromaticNumber_le : (G.maxDegree : ℕ∞) ≤ _)
  by_contra hne
  change ¬ (G.induce U).maxDegree = G.maxDegree - 1 at hne
  have hmax_eq : (G.induce U).maxDegree = G.maxDegree := by omega
  obtain ⟨x, hx_deg, hx_chi⟩ := exists_degree_eq_maxDegree_and_chromaticNumber_induce_compl_eq
    (connected_induce_reinsertComponentSet G (S : Set V) u) (by rw [hUchi, hmax_eq]) hUvs
  rw [hmax_eq] at hx_deg hx_chi
  have hncard_x : ((G.induce U).neighborSet x).ncard = G.maxDegree :=
    (ncard_neighborSet (G.induce U) x).trans hx_deg
  obtain ⟨cHx⟩ : ((G.induce U).induce ({x}ᶜ : Set ↥U)).Colorable (G.maxDegree - 1) :=
    (chromaticNumber_le_iff_colorable (n := G.maxDegree - 1)).mp hx_chi.le
  obtain ⟨cC⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
  classical
  let S' : Finset V := insert x.1 (S.erase u)
  have hx_notMem : x.1 ∉ S.erase u := fun hmem ↦
    (reinsertComponentSet_subset G (S : Set V) u x.2).elim
      (fun h ↦ h (Finset.mem_erase.mp hmem).2) (Finset.mem_erase.mp hmem).1
  have hS'_card : S'.card = chromaticVertexStability G := by
    rw [Finset.card_insert_of_notMem hx_notMem, Finset.card_erase_of_mem hu, hScard]; omega
  have hnbr_eq : G.neighborSet x.1 = Subtype.val '' (G.induce U).neighborSet x := by
    symm
    refine Set.eq_of_subset_of_ncard_le (fun _ ⟨y, hy, hyz⟩ ↦ hyz ▸ hy) ?_ (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, hncard_x, ncard_neighborSet]
    exact G.degree_le_maxDegree x.1
  have hx_no_erase : ∀ w ∈ S.erase u, ¬ G.Adj x.1 w := fun w hw hadj ↦ by
    obtain ⟨y, _, rfl⟩ : w ∈ Subtype.val '' (G.induce U).neighborSet x := hnbr_eq ▸ hadj
    exact (reinsertComponentSet_subset G (S : Set V) u y.2).elim
      (fun h ↦ h (Finset.mem_erase.mp hw).2) (Finset.mem_erase.mp hw).1
  have hS'_indep : G.IsIndepSet (S' : Set V) := fun a ha b hb _ hab ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hab.ne rfl
    · exact hx_no_erase b hb' hab
    · exact hx_no_erase a ha' hab.symm
    · exact isIndepSet_erase_of_adj_unique huniq ha' hb' hab.ne hab
  have hne_x : ∀ (z : ↥((S' : Set V)ᶜ)) (hzU : z.1 ∈ U), (⟨z.1, hzU⟩ : ↥U) ≠ x :=
    fun z _ hEq ↦ z.2 (congrArg Subtype.val hEq ▸ Finset.mem_insert_self x.1 _)
  have hS'_col : (G.induce ((S' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_glue_reinsertComponentSet
      (fun z hz ↦ if hzu : z = u then Or.inr hzu
        else Or.inl fun hzS ↦ hz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzS⟩)))
      cC (fun z hzU ↦ cHx ⟨⟨z.1, hzU⟩, hne_x z hzU⟩) (fun _ _ hab ↦ cHx.valid hab)
  exact hno_indep S' hS'_card
    ((isIndepChromaticVertexStabilizing_iff_colorable hchi (by omega) hS'_indep).mpr hS'_col)

private def cycleGraphThreeIsoCompleteGraph : cycleGraph 3 ≃g completeGraph (Fin 3) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {i j} := by
    change i ≠ j ↔ (cycleGraph 3).Adj i j
    fin_cases i <;> fin_cases j <;> decide

/-- When `3 < G.maxDegree`, `G.chromaticNumber = G.maxDegree`, no minimum stabilizing set of `G`
is independent, and `s(u, v)` is the unique edge inside a minimum chromatic-vertex-stabilizing set
`S`, the reinserted component $H_u$ is isomorphic to `completeGraph (Fin G.maxDegree)`. -/
theorem reinsertComponentSet_iso_completeGraph_of_three_lt
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (hgt : 3 < G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    Nonempty (G.induce (reinsertComponentSet G (S : Set V) u) ≃g
      completeGraph (Fin G.maxDegree)) := by
  classical
  have hmax : (G.induce (reinsertComponentSet G (S : Set V) u)).maxDegree = G.maxDegree - 1 :=
    maxDegree_induce_reinsertComponentSet_eq hchi hScard hS hno_indep hu hv huv huniq
  have hUchi : (G.induce (reinsertComponentSet G (S : Set V) u)).chromaticNumber =
      (G.induce (reinsertComponentSet G (S : Set V) u)).maxDegree + 1 := by
    rw [chromaticNumber_induce_reinsertComponentSet_eq hchi hScard hS hu, hmax]
    exact_mod_cast (by omega : G.maxDegree = G.maxDegree - 1 + 1)
  obtain ⟨e⟩ := connected_iso_completeGraph_of_chromaticNumber_eq_maxDegree_add_one
    (connected_induce_reinsertComponentSet G (S : Set V) u) hUchi (by rw [hmax]; omega)
  exact ⟨(show (G.induce (reinsertComponentSet G (S : Set V) u)).maxDegree + 1 = G.maxDegree by
    rw [hmax]; omega) ▸ e⟩

/-- When `G.maxDegree = 3`, `G.chromaticNumber = G.maxDegree`, no minimum stabilizing set of `G`
is independent, and `s(u, v)` is the unique edge inside a minimum chromatic-vertex-stabilizing set
`S`, the reinserted component $H_u$ is isomorphic to an odd cycle `cycleGraph n` with `3 ≤ n`. -/
theorem reinsertComponentSet_iso_cycleGraph_odd_of_eq_three
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (heq : G.maxDegree = 3) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    ∃ n : ℕ, Odd n ∧ 3 ≤ n ∧
      Nonempty (G.induce (reinsertComponentSet G (S : Set V) u) ≃g cycleGraph n) := by
  classical
  have hmax : (G.induce (reinsertComponentSet G (S : Set V) u)).maxDegree = 2 := by
    rw [maxDegree_induce_reinsertComponentSet_eq hchi hScard hS hno_indep hu hv huv huniq, heq]
  have hUchi : (G.induce (reinsertComponentSet G (S : Set V) u)).chromaticNumber =
      (G.induce (reinsertComponentSet G (S : Set V) u)).maxDegree + 1 := by
    rw [chromaticNumber_induce_reinsertComponentSet_eq hchi hScard hS hu, heq, hmax]; rfl
  exact connected_iso_cycleGraph_of_chromaticNumber_eq_maxDegree_add_one
    (connected_induce_reinsertComponentSet G (S : Set V) u) hUchi hmax

/-- Dichotomy for the reinserted component $H_u$ when `3 ≤ G.maxDegree`: under
`G.chromaticNumber = G.maxDegree`, no independent minimum stabilizing set, and unique internal
edge `s(u, v)` in a minimum chromatic-vertex-stabilizing set `S`, either $H_u \cong K_{\Delta(G)}$,
or $\Delta(G) = 3$ and $H_u \cong C_{2r+1}$ for some `2 ≤ r`. -/
theorem reinsertComponentSet_iso_completeGraph_or_cycleGraph_odd
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (hdeg : 3 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    Nonempty (G.induce (reinsertComponentSet G (S : Set V) u) ≃g
      completeGraph (Fin G.maxDegree)) ∨
      (G.maxDegree = 3 ∧ ∃ r : ℕ, 2 ≤ r ∧
        Nonempty (G.induce (reinsertComponentSet G (S : Set V) u) ≃g cycleGraph (2 * r + 1))) := by
  by_cases hgt : 3 < G.maxDegree
  · exact Or.inl (reinsertComponentSet_iso_completeGraph_of_three_lt hgt hchi hScard hS hno_indep
      hu hv huv huniq)
  · have heq : G.maxDegree = 3 := by omega
    obtain ⟨n, ⟨r, rfl⟩, hn3, ⟨e⟩⟩ := reinsertComponentSet_iso_cycleGraph_odd_of_eq_three heq hchi
      hScard hS hno_indep hu hv huv huniq
    by_cases hr : 2 ≤ r
    · exact Or.inr ⟨heq, r, hr, ⟨e⟩⟩
    · have hr1 : r = 1 := by omega
      subst hr1; exact Or.inl ⟨heq.symm ▸ e.trans cycleGraphThreeIsoCompleteGraph⟩

end ReinsertClassification

/-! ### 4. Disjointness of Open Neighborhoods Across the Unique Edge in $S$ -/

section DisjointNeighbors

variable {V : Type*}

private lemma clique_and_insert_ncard_of_iso_completeGraph
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V}
    (hq : q ∈ S) (hpq : p ≠ q)
    (e : G.induce (reinsertComponentSet G (S : Set V) p) ≃g completeGraph (Fin G.maxDegree)) :
    G.IsClique (reinsertComponentSet G (S : Set V) p) ∧
      q ∉ reinsertComponentSet G (S : Set V) p ∧
      (insert q (reinsertComponentSet G (S : Set V) p)).ncard = G.maxDegree + 1 := by
  classical
  set Up := reinsertComponentSet G (S : Set V) p
  have hnq : q ∉ Up := fun h ↦
    (reinsertComponentSet_subset G (S : Set V) p h).elim (fun hc ↦ hc hq) hpq.symm
  have hcard : Up.ncard = G.maxDegree := by
    rw [Set.ncard_eq_toFinset_card' Up, Set.toFinset_card, Fintype.card_congr e.toEquiv,
      Fintype.card_fin]
  refine ⟨fun a ha b hb hab ↦ show (G.induce Up).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
      e.map_rel_iff.mp (e.injective.ne fun h ↦ hab (congrArg Subtype.val h)),
    hnq, by rw [Set.ncard_insert_of_notMem hnq (Set.toFinite _), hcard]⟩

private lemma disjoint_neighborSet_of_three_lt
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (hgt : 3 < G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    Disjoint (G.neighborSet u) (G.neighborSet v) := by
  classical
  rw [Set.disjoint_left]; intro x₀ hux₀ hvx₀
  have hx₀S : x₀ ∈ (S : Set V)ᶜ := fun hxS ↦
    (Sym2.mem_iff.mp ((huniq u hu x₀ hxS hux₀) ▸ Sym2.mem_iff.mpr (Or.inr rfl))).elim
      huv.ne.symm hvx₀.ne
  set Uu := reinsertComponentSet G (S : Set V) u; set Uv := reinsertComponentSet G (S : Set V) v
  obtain ⟨eu⟩ := reinsertComponentSet_iso_completeGraph_of_three_lt hgt hchi hScard hS hno_indep
    hu hv huv huniq
  obtain ⟨ev⟩ := reinsertComponentSet_iso_completeGraph_of_three_lt hgt hchi hScard hS hno_indep
    hv hu huv.symm (fun a ha b hb hab ↦ (huniq a ha b hb hab).trans Sym2.eq_swap)
  set Nu : Set V := insert v Uu; set Nv : Set V := insert u Uv
  obtain ⟨hUu_clique, hv_notUu, hNu_card⟩ :=
    clique_and_insert_ncard_of_iso_completeGraph hv huv.ne eu
  obtain ⟨hUv_clique, _, hNv_card⟩ :=
    clique_and_insert_ncard_of_iso_completeGraph hu huv.ne.symm ev
  change Nu.ncard = G.maxDegree + 1 at hNu_card
  change Nv.ncard = G.maxDegree + 1 at hNv_card
  have hx₀Uu : x₀ ∈ Uu := adj_compl_mem_reinsertComponentSet hx₀S hux₀
  have hx₀Uv : x₀ ∈ Uv := adj_compl_mem_reinsertComponentSet hx₀S hvx₀
  have hx₀_adj : (Nu ∪ Nv) \ {x₀} ⊆ G.neighborSet x₀ := by
    rintro z ⟨(rfl | hzUu) | (rfl | hzUv), hzx₀⟩
    · exact hvx₀.symm
    · exact hUu_clique hx₀Uu hzUu (Ne.symm hzx₀)
    · exact hux₀.symm
    · exact hUv_clique hx₀Uv hzUv (Ne.symm hzx₀)
  by_cases hEq : Nu = Nv
  · have hNu_clique : G.IsClique Nu := fun a ha b hb hab ↦ by
      have hv_adj_Uu : ∀ z ∈ Uu, G.Adj v z := fun z hzUu ↦ by
        rcases (hEq ▸ Set.mem_insert_of_mem v hzUu : z ∈ Nv) with rfl | hzUv
        · exact huv.symm
        · exact hUv_clique self_mem_reinsertComponentSet hzUv fun hvz ↦ hv_notUu (hvz ▸ hzUu)
      rcases ha with rfl | haUu <;> rcases hb with rfl | hbUu
      · exact absurd rfl hab
      · exact hv_adj_Uu b hbUu
      · exact (hv_adj_Uu a haUu).symm
      · exact hUu_clique haUu hbUu hab
    exact cliqueFree_of_chromaticNumber_lt (n := G.maxDegree + 1)
      (by rw [hchi]; exact_mod_cast Nat.lt_succ_self G.maxDegree) Nu.toFinset
      ⟨by simpa using hNu_clique, by rw [← Set.ncard_eq_toFinset_card' Nu, hNu_card]⟩
  · obtain ⟨w, hwNu, hwNv⟩ := Set.not_subset.mp fun hsub ↦
      hEq (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _))
    have hunion_gt : G.maxDegree + 1 < (Nu ∪ Nv).ncard := hNv_card ▸
      Set.ncard_lt_ncard ⟨Set.subset_union_right, fun h ↦ hwNv (h (Or.inl hwNu))⟩ (Set.toFinite _)
    have hdiff_card := Set.ncard_sdiff_singleton_add_one
      (show x₀ ∈ Nu ∪ Nv from Or.inl (Set.mem_insert_of_mem v hx₀Uu)) (Set.toFinite _)
    have hle_deg : ((Nu ∪ Nv) \ {x₀}).ncard ≤ G.maxDegree :=
      (Set.ncard_le_ncard hx₀_adj (Set.toFinite _)).trans
        ((ncard_neighborSet G x₀).trans_le (G.degree_le_maxDegree x₀))
    omega

private lemma connected_induce_compl_singleton_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i₀ : Fin n) :
    ((cycleGraph n).induce ({i₀}ᶜ : Set (Fin n))).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hstep_ne : ∀ (m : ℕ) (hm : m < n - 1), i₀ + 1 + (⟨m, by omega⟩ : Fin n) ≠ i₀ :=
    fun m hm hEq ↦ by
      have h0 : ((1 : Fin n) + ⟨m, by omega⟩) = 0 := by
        have := congrArg (· - i₀) hEq; simpa [add_assoc, add_sub_cancel_left] using this
      have hval := congrArg Fin.val h0
      rw [Fin.val_add, Fin.val_one' n, Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + m < n)] at hval
      omega
  have h0_ne : i₀ + 1 ≠ i₀ := by
    simpa [show (⟨0, by omega⟩ : Fin n) = 0 from rfl] using hstep_ne 0 (by omega)
  have hreach_nat : ∀ (m : ℕ) (hm : m < n - 1),
      ((cycleGraph n).induce ({i₀}ᶜ : Set (Fin n))).Reachable
        ⟨i₀ + 1, h0_ne⟩ ⟨i₀ + 1 + ⟨m, by omega⟩, hstep_ne m hm⟩ := by
    intro m; induction m with
    | zero =>
      intro _; convert Reachable.refl _ using 1
      exact Subtype.ext (by simp [show (⟨0, by omega⟩ : Fin n) = 0 from rfl])
    | succ m ih =>
      intro hm
      have hsucc : (⟨m + 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ + 1 := Fin.ext <| by
        rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : m + 1 < n)]
      have hadj : ((cycleGraph n).induce ({i₀}ᶜ : Set (Fin n))).Adj
          ⟨i₀ + 1 + ⟨m, by omega⟩, hstep_ne m (by omega)⟩
          ⟨i₀ + 1 + ⟨m + 1, by omega⟩, hstep_ne (m + 1) hm⟩ := by
        change (cycleGraph n).Adj (i₀ + 1 + ⟨m, by omega⟩) (i₀ + 1 + ⟨m + 1, by omega⟩)
        rw [hsucc, ← add_assoc]; exact TauCeti.cycleGraph_adj_add_one hn (i₀ + 1 + ⟨m, by omega⟩)
      exact (ih (by omega)).trans (Adj.reachable hadj)
  have hreach_all : ∀ x : ↥({i₀}ᶜ : Set (Fin n)),
      ((cycleGraph n).induce ({i₀}ᶜ : Set (Fin n))).Reachable ⟨i₀ + 1, h0_ne⟩ x := by
    intro ⟨j, hj⟩; set d : Fin n := j - (i₀ + 1)
    have hd_lt : d.val < n - 1 := by
      by_contra hge
      have hd1 : d + 1 = 0 := Fin.ext <| by
        rw [Fin.val_add, show d.val = n - 1 by have := d.isLt; omega, Fin.val_one' n, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      have hj_eq : j = i₀ := by
        rw [show j = i₀ + 1 + d by simp [d], add_assoc i₀ 1 d, add_comm (1 : Fin n) d, hd1,
          add_zero]
      exact hj hj_eq
    convert hreach_nat d.val hd_lt using 1
    exact Subtype.ext (show j = i₀ + 1 + (⟨d.val, by omega⟩ : Fin n) by simp [d])
  have : Nonempty ↥({i₀}ᶜ : Set (Fin n)) := ⟨⟨i₀ + 1, h0_ne⟩⟩
  exact Connected.mk fun x y ↦ (hreach_all x).symm.trans (hreach_all y)

private lemma sub_one_ne_add_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    j - 1 ≠ j + 1 := fun hEq ↦ by
  have h1 : j + (1 + 1) = j + 0 := by rw [← add_assoc, ← hEq, sub_add_cancel, add_zero]
  have hv := congrArg Fin.val (add_left_cancel h1)
  rw [Fin.val_add, Fin.val_one' n, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt hn] at hv
  omega

private lemma cycle_reinsert_diff_props {G : SimpleGraph V} {S : Set V} {w : V} {n : ℕ}
    (hw : w ∈ S) (hn : 3 ≤ n)
    (e : G.induce (reinsertComponentSet G S w) ≃g cycleGraph n) :
    let W := reinsertComponentSet G S w \ {w}
    W ⊆ Sᶜ ∧
      (G.induce W).Connected ∧
      (∀ a ∈ W, ∀ b ∈ Sᶜ, G.Adj a b → b ∈ W) ∧
      (∀ z ∈ W, ¬ G.Adj w z ↔ ∃ t₁ ∈ W, ∃ t₂ ∈ W, t₁ ≠ t₂ ∧ G.Adj z t₁ ∧ G.Adj z t₂) ∧
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ G.Adj w x ∧ G.Adj w y ∧
        (∃ wx ∈ W, G.Adj x wx) ∧ (∃ wy ∈ W, G.Adj y wy) := by
  have : NeZero n := ⟨by omega⟩
  set U := reinsertComponentSet G S w
  intro W
  let w₀ : ↥U := ⟨w, self_mem_reinsertComponentSet⟩
  let i₀ : Fin n := e w₀
  have hsymm_eq_i₀ : ∀ {k : Fin n}, (e.symm k).1 = w → k = i₀ := fun {k} hEq ↦ by
    have hk : e.symm k = w₀ := Subtype.ext hEq
    simpa only [i₀, ← hk] using (e.apply_symm_apply k).symm
  have hadj_symm : ∀ {a b : Fin n}, (cycleGraph n).Adj a b → G.Adj (e.symm a).1 (e.symm b).1 :=
    fun {a b} h ↦ show (G.induce U).Adj (e.symm a) (e.symm b) from
      e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using h)
  have hW_sub : W ⊆ Sᶜ := fun z ⟨hzU, hzw⟩ ↦
    (reinsertComponentSet_subset G S w hzU).resolve_right hzw
  have hisoW : G.induce W ≃g (cycleGraph n).induce ({i₀}ᶜ : Set (Fin n)) :=
    { toFun := fun z ↦ ⟨e ⟨z.1, z.2.1⟩, fun hEq ↦ z.2.2 (congrArg Subtype.val (e.injective hEq))⟩
      invFun := fun j ↦ ⟨(e.symm j.1).1, (e.symm j.1).2, fun hEq ↦ j.2 (hsymm_eq_i₀ hEq)⟩
      left_inv := fun z ↦ by
        ext; exact congrArg (Subtype.val : ↥U → V) (e.symm_apply_apply ⟨z.1, z.2.1⟩)
      right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.1)
      map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  have hW_conn : (G.induce W).Connected :=
    hisoW.connected_iff.mpr (connected_induce_compl_singleton_cycleGraph hn i₀)
  have hW_closed : ∀ a ∈ W, ∀ b ∈ Sᶜ, G.Adj a b → b ∈ W := fun a ha b hbS hab ↦
    ⟨mem_reinsertComponentSet_of_adj ha.1 (Or.inl hbS) hab, fun hbw ↦ hbS (hbw ▸ hw)⟩
  have hchar : ∀ z ∈ W, ¬ G.Adj w z ↔ ∃ t₁ ∈ W, ∃ t₂ ∈ W, t₁ ≠ t₂ ∧ G.Adj z t₁ ∧ G.Adj z t₂ := by
    intro z hzW; let zU : ↥U := ⟨z, hzW.1⟩; let j : Fin n := e zU
    refine ⟨fun hnadj ↦ ?_, fun ⟨t₁, ht₁W, t₂, ht₂W, ht₁₂, hzt₁, hzt₂⟩ hwz ↦ ?_⟩
    · have hnadj_cyc : ¬ (cycleGraph n).Adj i₀ j := fun h ↦ hnadj (e.map_rel_iff.mp h)
      have hj_prev : (cycleGraph n).Adj j (j - 1) := by
        simpa using (TauCeti.cycleGraph_adj_add_one hn (j - 1)).symm
      have hj_next : (cycleGraph n).Adj j (j + 1) := TauCeti.cycleGraph_adj_add_one hn j
      have hz_eq : (e.symm j).1 = z := congrArg (Subtype.val : ↥U → V) (e.symm_apply_apply zU)
      exact ⟨(e.symm (j - 1)).1,
        ⟨(e.symm _).2, fun hEq ↦ hnadj_cyc (hsymm_eq_i₀ hEq ▸ hj_prev.symm)⟩,
        (e.symm (j + 1)).1, ⟨(e.symm _).2, fun hEq ↦ hnadj_cyc (hsymm_eq_i₀ hEq ▸ hj_next.symm)⟩,
        fun hEq ↦ sub_one_ne_add_one_fin hn j
          (by simpa using congrArg e (Subtype.ext hEq : e.symm (j - 1) = e.symm (j + 1))),
        hz_eq ▸ hadj_symm hj_prev, hz_eq ▸ hadj_symm hj_next⟩
    · have hji : (cycleGraph n).Adj j i₀ := e.map_rel_iff.mpr hwz.symm
      have hj₁ : (cycleGraph n).Adj j (e ⟨t₁, ht₁W.1⟩) := e.map_rel_iff.mpr hzt₁
      have hj₂ : (cycleGraph n).Adj j (e ⟨t₂, ht₂W.1⟩) := e.map_rel_iff.mpr hzt₂
      rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hji hj₁ hj₂ with h1 | h2 | h3
      · exact ht₁W.2 (congrArg Subtype.val (e.injective h1.symm))
      · exact ht₁₂ (congrArg Subtype.val (e.injective h2))
      · exact ht₂W.2 (congrArg Subtype.val (e.injective h3))
  have hw_eq : (e.symm i₀).1 = w := congrArg (Subtype.val : ↥U → V) (e.symm_apply_apply w₀)
  have hwx : G.Adj w (e.symm (i₀ - 1)).1 :=
    hw_eq ▸ hadj_symm (by simpa using (TauCeti.cycleGraph_adj_add_one hn (i₀ - 1)).symm)
  have hwy : G.Adj w (e.symm (i₀ + 1)).1 :=
    hw_eq ▸ hadj_symm (TauCeti.cycleGraph_adj_add_one hn i₀)
  exact ⟨hW_sub, hW_conn, hW_closed, hchar, (e.symm (i₀ - 1)).1, ⟨(e.symm _).2, hwx.ne'⟩,
    (e.symm (i₀ + 1)).1, ⟨(e.symm _).2, hwy.ne'⟩, fun hEq ↦ sub_one_ne_add_one_fin hn i₀
      (by simpa using congrArg e (Subtype.ext hEq : e.symm (i₀ - 1) = e.symm (i₀ + 1))),
    hwx, hwy, ⟨(e.symm (i₀ - 1 - 1)).1,
      ⟨(e.symm _).2, fun h ↦ sub_one_ne_add_one_fin hn (i₀ - 1) (by simpa using hsymm_eq_i₀ h)⟩,
      hadj_symm (by simpa using (TauCeti.cycleGraph_adj_add_one hn (i₀ - 1 - 1)).symm)⟩,
    ⟨(e.symm (i₀ + 1 + 1)).1, ⟨(e.symm _).2,
        fun h ↦ sub_one_ne_add_one_fin hn (i₀ + 1) (by simpa using (hsymm_eq_i₀ h).symm)⟩,
      hadj_symm (TauCeti.cycleGraph_adj_add_one hn (i₀ + 1))⟩⟩

private lemma subset_of_connected_closed {G : SimpleGraph V} {A B C : Set V}
    (hAsub : A ⊆ C) (hAconn : (G.induce A).Connected)
    (hBclosed : ∀ a ∈ B, ∀ b ∈ C, G.Adj a b → b ∈ B) {x₀ : V} (hx₀A : x₀ ∈ A) (hx₀B : x₀ ∈ B) :
    A ⊆ B := by
  intro z hzA; obtain ⟨p⟩ := hAconn ⟨x₀, hx₀A⟩ ⟨z, hzA⟩
  have hwalk : ∀ {a b : ↥A}, (G.induce A).Walk a b → a.1 ∈ B → b.1 ∈ B := by
    intro a b q; induction q with
    | nil => exact id
    | @cons a₁ a₂ _ hadj _ ih => exact fun ha₁ ↦ ih (hBclosed a₁.1 ha₁ a₂.1 (hAsub a₂.2) hadj)
  exact hwalk p hx₀B

private lemma neighborSet_eq_triple [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg3 : G.maxDegree = 3) {w a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwc : G.Adj w c) :
    G.neighborSet w = {a, b, c} := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet w := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hbc]) (Set.toFinite _), Set.ncard_singleton]
  exact (Set.eq_of_subset_of_ncard_le hsub
    ((ncard_neighborSet G w).trans_le ((G.degree_le_maxDegree w).trans (hdeg3 ▸ hcard.symm.le)))
    (Set.toFinite _)).symm

private lemma false_of_nonadj_common_neighbors_eq_three
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v x y wx wy : V}
    (heq : G.maxDegree = 3) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v))
    (hxS : x ∉ S) (hyS : y ∉ S) (hwxS : wx ∉ S) (hwyS : wy ∉ S)
    (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hx_wx : G.Adj x wx) (hy_wy : G.Adj y wy) : False := by
  classical
  have hNu : G.neighborSet u = {v, x, y} :=
    neighborSet_eq_triple heq (fun h ↦ hxS (h ▸ hv)) (fun h ↦ hyS (h ▸ hv)) hxy_ne huv hux huy
  have hNv : G.neighborSet v = {u, x, y} :=
    neighborSet_eq_triple heq (fun h ↦ hxS (h ▸ hu)) (fun h ↦ hyS (h ▸ hu)) hxy_ne huv.symm hvx hvy
  have hNx : G.neighborSet x = {u, v, wx} :=
    neighborSet_eq_triple heq huv.ne (fun h ↦ hwxS (h ▸ hu)) (fun h ↦ hwxS (h ▸ hv))
      hux.symm hvx.symm hx_wx
  have hNy : G.neighborSet y = {u, v, wy} :=
    neighborSet_eq_triple heq huv.ne (fun h ↦ hwyS (h ▸ hu)) (fun h ↦ hwyS (h ▸ hv))
      huy.symm hvy.symm hy_wy
  let R : Finset V := (S.erase u).erase v; let S' : Finset V := insert x (insert y R)
  have hR_card : R.card + 2 = S.card := by
    have hc1 : R.card = (S.erase u).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, hv⟩)
    have hc2 := Finset.card_erase_of_mem hu
    have hge2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩; omega
  have hxR : x ∉ R := fun h ↦ hxS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hyR : y ∉ R := fun h ↦ hyS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hS'_card : S'.card = chromaticVertexStability G := by
    rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxR]),
      Finset.card_insert_of_notMem hyR, ← hScard]; omega
  have hno_R : ∀ {q wq : V}, G.neighborSet q = {u, v, wq} → wq ∉ S → ∀ z ∈ R, ¬ G.Adj q z :=
    fun {q wq} hNq hwqS z hz hadj ↦ by
      rcases (hNq ▸ (hadj : z ∈ G.neighborSet q) : z ∈ ({u, v, wq} : Set V)) with rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1 rfl
      · exact (Finset.mem_erase.mp hz).1 rfl
      · exact hwqS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
  have hR_indep : G.IsIndepSet (R : Set V) :=
    (isIndepSet_erase_of_adj_unique huniq).mono
      (Finset.coe_subset.mpr (Finset.erase_subset v (S.erase u)))
  have hS'_indep : G.IsIndepSet (S' : Set V) := fun a ha b hb hab hadj ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
    · exact hab rfl
    · exact (Finset.mem_insert.mp hb1).elim (fun h ↦ hxy_nadj (h ▸ hadj))
        (fun h ↦ hno_R hNx hwxS b h hadj)
    · exact (Finset.mem_insert.mp ha1).elim (fun h ↦ hxy_nadj (h ▸ hadj.symm))
        (fun h ↦ hno_R hNx hwxS a h hadj.symm)
    · rcases Finset.mem_insert.mp ha1 with rfl | haR <;>
        rcases Finset.mem_insert.mp hb1 with rfl | hbR
      · exact hab rfl
      · exact hno_R hNy hwyS b hbR hadj
      · exact hno_R hNy hwyS a haR hadj.symm
      · exact hR_indep haR hbR hab hadj
  obtain ⟨c⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
  let c₀ : Fin (G.maxDegree - 1) := ⟨0, by omega⟩; let c₁ : Fin (G.maxDegree - 1) := ⟨1, by omega⟩
  have hc01 : c₀ ≠ c₁ := fun h ↦ by simpa [c₀, c₁] using congrArg Fin.val h
  have hmem_compl : ∀ z : ↥((S' : Set V)ᶜ), z.1 ≠ u → z.1 ≠ v → z.1 ∈ (S : Set V)ᶜ :=
    fun z hzu hzv hzS ↦ z.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzS⟩⟩)))
  have honly : ∀ {p q : V}, G.neighborSet p = {q, x, y} →
      ∀ z : ↥((S' : Set V)ᶜ), G.Adj p z.1 → z.1 = q := fun {p q} hNp z hadj ↦ by
    rcases (hNp ▸ (hadj : z.1 ∈ G.neighborSet p) : z.1 ∈ ({q, x, y} : Set V)) with hzq | hzx | hzy
    · exact hzq
    · exact absurd (hzx ▸ Finset.mem_insert_self x _) z.2
    · exact absurd (hzy ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _)) z.2
  have hS'_col : (G.induce ((S' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    ⟨Coloring.mk (fun z ↦ if hzu : z.1 = u then c₀ else if hzv : z.1 = v then c₁
        else c ⟨z.1, hmem_compl z hzu hzv⟩) fun {a b} hab ↦ by
      have hab' : G.Adj a.1 b.1 := hab
      split_ifs with ha_u hb_u hb_v ha_v hb_u hb_v hb_u hb_v
      · exact absurd (ha_u.trans hb_u.symm) hab'.ne
      · exact hc01
      · exact absurd (honly hNu b (ha_u ▸ hab')) hb_v
      · exact hc01.symm
      · exact absurd (ha_v.trans hb_v.symm) hab'.ne
      · exact absurd (honly hNv b (ha_v ▸ hab')) hb_u
      · exact absurd (honly hNu a (hb_u ▸ hab'.symm)) ha_v
      · exact absurd (honly hNv a (hb_v ▸ hab'.symm)) ha_u
      · exact c.valid hab'⟩
  exact hno_indep S' hS'_card
    ((isIndepChromaticVertexStabilizing_iff_colorable hchi (by omega) hS'_indep).mpr hS'_col)

private lemma disjoint_neighborSet_of_eq_three
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (heq : G.maxDegree = 3) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    Disjoint (G.neighborSet u) (G.neighborSet v) := by
  classical
  rw [Set.disjoint_left]; intro x₀ hux₀ hvx₀
  have hx₀S : x₀ ∈ (S : Set V)ᶜ := fun hxS ↦
    (Sym2.mem_iff.mp ((huniq u hu x₀ hxS hux₀) ▸ Sym2.mem_iff.mpr (Or.inr rfl))).elim
      huv.ne.symm hvx₀.ne
  obtain ⟨nu, _, hnu, ⟨eu⟩⟩ := reinsertComponentSet_iso_cycleGraph_odd_of_eq_three heq hchi hScard
    hS hno_indep hu hv huv huniq
  obtain ⟨nv, _, hnv, ⟨ev⟩⟩ := reinsertComponentSet_iso_cycleGraph_odd_of_eq_three heq hchi hScard
    hS hno_indep hv hu huv.symm (fun a ha b hb hab ↦ (huniq a ha b hb hab).trans Sym2.eq_swap)
  obtain ⟨hWu_sub, hWu_conn, hWu_closed, hWu_char, x, hxWu, y, hyWu, hxy_ne, hux, huy,
    ⟨wx, hwxWu, hx_wx⟩, ⟨wy, hwyWu, hy_wy⟩⟩ :=
    cycle_reinsert_diff_props (S := (S : Set V)) hu hnu eu
  obtain ⟨hWv_sub, hWv_conn, hWv_closed, hWv_char, _⟩ :=
    cycle_reinsert_diff_props (S := (S : Set V)) hv hnv ev
  set Wu := reinsertComponentSet G (S : Set V) u \ {u}
  set Wv := reinsertComponentSet G (S : Set V) v \ {v}
  have hx₀Wu : x₀ ∈ Wu := ⟨adj_compl_mem_reinsertComponentSet hx₀S hux₀, hux₀.ne'⟩
  have hx₀Wv : x₀ ∈ Wv := ⟨adj_compl_mem_reinsertComponentSet hx₀S hvx₀, hvx₀.ne'⟩
  have hWu_eq_Wv : Wu = Wv := le_antisymm
    (subset_of_connected_closed hWu_sub hWu_conn hWv_closed hx₀Wu hx₀Wv)
    (subset_of_connected_closed hWv_sub hWv_conn hWu_closed hx₀Wv hx₀Wu)
  have hadj_iff : ∀ z ∈ Wu, G.Adj u z ↔ G.Adj v z := fun z hzWu ↦
    not_iff_not.mp ((hWu_char z hzWu).trans (hWu_eq_Wv ▸ (hWv_char z (hWu_eq_Wv ▸ hzWu)).symm))
  have hvx : G.Adj v x := (hadj_iff x hxWu).mp hux
  have hvy : G.Adj v y := (hadj_iff y hyWu).mp huy
  have hxS : x ∉ S := hWu_sub hxWu; have hyS : y ∉ S := hWu_sub hyWu
  by_cases hxy_adj : G.Adj x y
  · let K : Finset V := {u, v, x, y}
    have hK_card : K.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv.ne, show u ≠ x from fun h ↦ hxS (h ▸ hu),
            show u ≠ y from fun h ↦ hyS (h ▸ hu)]),
        Finset.card_insert_of_notMem (by simp [show v ≠ x from fun h ↦ hxS (h ▸ hv),
            show v ≠ y from fun h ↦ hyS (h ▸ hv)]),
        Finset.card_pair hxy_ne]
    refine cliqueFree_of_chromaticNumber_lt (n := 4) (by rw [hchi, heq]; decide) K ⟨?_, hK_card⟩
    intro a ha b hb hab
    simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab | exact huv | exact huv.symm | exact hux | exact hux.symm
      | exact huy | exact huy.symm | exact hvx | exact hvx.symm | exact hvy | exact hvy.symm
      | exact hxy_adj | exact hxy_adj.symm
  · exact false_of_nonadj_common_neighbors_eq_three heq hchi hScard hS hno_indep hu hv huv huniq
      hxS hyS (hWu_sub hwxWu) (hWu_sub hwyWu) hxy_ne hxy_adj hux huy hvx hvy hx_wx hy_wy

/-- When `3 ≤ G.maxDegree`, `G.chromaticNumber = G.maxDegree`, no minimum stabilizing set of `G`
is independent, and `s(u, v)` is the unique edge inside a minimum chromatic-vertex-stabilizing set
`S`, the endpoints `u` and `v` have disjoint open neighborhoods in `G`. -/
theorem disjoint_neighborSet_of_adj_mem
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (hdeg : 3 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G) (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) :
    Disjoint (G.neighborSet u) (G.neighborSet v) := by
  by_cases hgt : 3 < G.maxDegree
  · exact disjoint_neighborSet_of_three_lt hgt hchi hScard hS hno_indep hu hv huv huniq
  · exact disjoint_neighborSet_of_eq_three (by omega) hchi hScard hS hno_indep hu hv huv huniq

end DisjointNeighbors

/-! ### 5. Smallest Color-Class Degree Bound into $S$ -/

section MinColorClass

variable {V : Type*}

/-- If `3 ≤ G.maxDegree` and `(c', i₀)` minimizes the color-class cardinality among all proper
`(G.maxDegree - 1)`-colorings of `G - S`, then every vertex `x` in the color class `i₀` has at most
`2` neighbors in `S`. -/
theorem ncard_neighborSet_inter_le_two_of_min_colorClass
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : 3 ≤ G.maxDegree)
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1))
    (hmin : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      (j : Fin (G.maxDegree - 1)),
      {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard ≤ {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard)
    {x : ↥((S : Set V)ᶜ)} (hx : c' x = i₀) :
    (G.neighborSet x.1 ∩ (S : Set V)).ncard ≤ 2 := by
  classical
  by_contra hgt; push Not at hgt
  let Ncompl : Finset ↥((S : Set V)ᶜ) := Finset.univ.filter fun z ↦ G.Adj x.1 z.1
  have hC : {z : ↥((S : Set V)ᶜ) | G.Adj x.1 z.1}.ncard = #Ncompl := by
    rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [Ncompl]
  have hsum : (G.neighborSet x.1 ∩ (S : Set V)).ncard + #Ncompl = G.degree x.1 := by
    rw [← hC]; exact ncard_neighborSet_inter_add_ncard_compl_eq_degree S x.1
  have hdeg_le := G.degree_le_maxDegree x.1
  have hlt_pal : #(Ncompl.image c') <
      #((Finset.univ : Finset (Fin (G.maxDegree - 1))).erase i₀) := by
    calc #(Ncompl.image c')
        ≤ #Ncompl := Finset.card_image_le
      _ ≤ G.maxDegree - 3 := by omega
      _ < #((Finset.univ : Finset (Fin (G.maxDegree - 1))).erase i₀) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
  obtain ⟨j, hj_erase, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_pal
  have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp hj_erase).1
  have havoid : ∀ z : ↥((S : Set V)ᶜ), G.Adj x.1 z.1 → c' z ≠ j := fun z hadj hEq ↦
    hj_not (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hadj⟩, hEq⟩)
  let c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)) :=
    Coloring.mk (fun z ↦ if z = x then j else c' z) fun {a b} hab ↦ by
      have hab' : G.Adj a.1 b.1 := hab
      by_cases ha : a = x <;> by_cases hb : b = x
      · exact absurd (congrArg Subtype.val (ha.trans hb.symm)) hab'.ne
      · subst ha; simp only [hb, ↓reduceIte]; exact (havoid b hab').symm
      · subst hb; simp only [ha, ↓reduceIte]; exact havoid a hab'.symm
      · simp only [ha, hb, ↓reduceIte]; exact c'.valid hab
  have hss : {z : ↥((S : Set V)ᶜ) | c'' z = i₀} ⊂ {z : ↥((S : Set V)ᶜ) | c' z = i₀} := by
    refine ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · change (if z = x then j else c' z) = i₀ at hz
      by_cases hzx : z = x
      · simp only [hzx, ↓reduceIte] at hz; exact absurd hz hji₀
      · simp only [hzx, ↓reduceIte] at hz; exact hz
    · have hx_in : (if x = x then j else c' x) = i₀ := hsub hx
      simp only [↓reduceIte] at hx_in; exact hji₀ hx_in
  exact (Set.ncard_lt_ncard hss (Set.toFinite _)).not_ge (hmin c'' i₀)

end MinColorClass

/-! ### 6. Alternating Component Carrier $P$ in $G[S \cup C'_{i_0}]$ -/

section AlternatingComponentCarrier

variable {V : Type*}

/-- Vertex union `S ∪ C'_{i₀}` of `S` with the `i₀`-color class of a coloring `c'` of `G - S`. -/
def alternatingUnionSet (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) : Set V :=
  S ∪ {x : V | ∃ hx : x ∈ Sᶜ, c' ⟨x, hx⟩ = i₀}

/-- Definitional expansion of `alternatingUnionSet`. -/
lemma alternatingUnionSet_def (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) :
    alternatingUnionSet G S c' i₀ = S ∪ {x : V | ∃ hx : x ∈ Sᶜ, c' ⟨x, hx⟩ = i₀} := by rfl

/-- Membership characterization for `alternatingUnionSet`. -/
@[simp, grind =]
theorem mem_alternatingUnionSet_iff {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {x : V} :
    x ∈ alternatingUnionSet G S c' i₀ ↔
      x ∈ S ∨ ∃ hx : x ∈ Sᶜ, c' ⟨x, hx⟩ = i₀ := by rfl

/-- `S` is contained in `alternatingUnionSet G S c' i₀`. -/
theorem subset_alternatingUnionSet (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) :
    S ⊆ alternatingUnionSet G S c' i₀ :=
  fun _ hx ↦ Or.inl hx

/-- Every vertex `x : ↥Sᶜ` colored `i₀` by `c'` belongs to `alternatingUnionSet G S c' i₀`. -/
theorem mem_alternatingUnionSet_of_color_eq {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {x : ↥Sᶜ} (hx : c' x = i₀) :
    x.1 ∈ alternatingUnionSet G S c' i₀ :=
  Or.inr ⟨x.2, hx⟩

/-- Every vertex in `alternatingUnionSet G S c' i₀ \ S` has color `i₀` under `c'`. -/
theorem color_eq_of_mem_alternatingUnionSet_of_notMem {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {x : V}
    (hxU : x ∈ alternatingUnionSet G S c' i₀) (hxS : x ∉ S) :
    c' ⟨x, hxS⟩ = i₀ := by
  rcases hxU with hS | ⟨_, hcol⟩
  · exact (hxS hS).elim
  · exact hcol

/-- Vertex set of the connected component containing `u` in the subgraph induced by
`alternatingUnionSet G S c' i₀`. -/
def alternatingComponentSet (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) (u : V) : Set V :=
  {x : V | ∃ (hu : u ∈ alternatingUnionSet G S c' i₀)
    (hx : x ∈ alternatingUnionSet G S c' i₀),
    (G.induce (alternatingUnionSet G S c' i₀)).Reachable ⟨u, hu⟩ ⟨x, hx⟩}

/-- Definitional expansion of `alternatingComponentSet`. -/
lemma alternatingComponentSet_def (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) (u : V) :
    alternatingComponentSet G S c' i₀ u =
      {x : V | ∃ (hu : u ∈ alternatingUnionSet G S c' i₀)
        (hx : x ∈ alternatingUnionSet G S c' i₀),
        (G.induce (alternatingUnionSet G S c' i₀)).Reachable ⟨u, hu⟩ ⟨x, hx⟩} := by rfl

/-- Membership characterization for `alternatingComponentSet`. -/
@[simp, grind =]
theorem mem_alternatingComponentSet_iff {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {u x : V} :
    x ∈ alternatingComponentSet G S c' i₀ u ↔
      ∃ (hu : u ∈ alternatingUnionSet G S c' i₀)
        (hx : x ∈ alternatingUnionSet G S c' i₀),
        (G.induce (alternatingUnionSet G S c' i₀)).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by rfl

/-- When `u ∈ S`, `u` belongs to `alternatingComponentSet G S c' i₀ u`. -/
theorem self_mem_alternatingComponentSet {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {u : V} (hu : u ∈ S) :
    u ∈ alternatingComponentSet G S c' i₀ u :=
  ⟨Or.inl hu, Or.inl hu, Reachable.refl _⟩

/-- Every vertex of `alternatingComponentSet G S c' i₀ u` lies in
`alternatingUnionSet G S c' i₀`. -/
theorem alternatingComponentSet_subset (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) (u : V) :
    alternatingComponentSet G S c' i₀ u ⊆ alternatingUnionSet G S c' i₀ :=
  fun _ ⟨_, hx, _⟩ ↦ hx

/-- `alternatingComponentSet G S c' i₀ u` is closed under `G`-adjacency inside
`alternatingUnionSet G S c' i₀`. -/
theorem mem_alternatingComponentSet_of_adj {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {u x y : V}
    (hx : x ∈ alternatingComponentSet G S c' i₀ u)
    (hy : y ∈ alternatingUnionSet G S c' i₀) (hxy : G.Adj x y) :
    y ∈ alternatingComponentSet G S c' i₀ u := by
  obtain ⟨hu, hx', hr⟩ := hx
  exact ⟨hu, hy, hr.trans (Adj.reachable (show (G.induce _).Adj ⟨x, hx'⟩ ⟨y, hy⟩ from hxy))⟩

/-- No edge in `G` joins a vertex of `alternatingComponentSet G S c' i₀ u` to a vertex of
`alternatingUnionSet G S c' i₀` outside `alternatingComponentSet G S c' i₀ u`. -/
theorem not_adj_alternatingUnionSet_of_mem_of_notMem {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {c' : (G.induce Sᶜ).Coloring (Fin k)} {i₀ : Fin k} {u x y : V}
    (hx : x ∈ alternatingComponentSet G S c' i₀ u)
    (hy : y ∈ alternatingUnionSet G S c' i₀)
    (hynot : y ∉ alternatingComponentSet G S c' i₀ u) :
    ¬ G.Adj x y :=
  fun hxy ↦ hynot (mem_alternatingComponentSet_of_adj hx hy hxy)

/-- When `u ∈ S`, the subgraph induced by `alternatingComponentSet G S c' i₀ u` is connected. -/
theorem connected_induce_alternatingComponentSet {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ : Fin k) {u : V} (hu : u ∈ S) :
    (G.induce (alternatingComponentSet G S c' i₀ u)).Connected := by
  set U := alternatingUnionSet G S c' i₀
  set P := alternatingComponentSet G S c' i₀ u
  have hwalk : ∀ {a b : ↥U} (q : (G.induce U).Walk a b) (ha : a.1 ∈ P) (hb : b.1 ∈ P),
      (G.induce P).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _; exact Reachable.refl _
    | @cons a₁ a₂ _ hadj _ ih =>
      intro ha₁ hb
      have ha₂ := mem_alternatingComponentSet_of_adj ha₁ a₂.2 hadj
      exact (Adj.reachable (show (G.induce P).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ from hadj)).trans
        (ih ha₂ hb)
  have huP : u ∈ P := self_mem_alternatingComponentSet hu
  have : Nonempty ↥P := ⟨⟨u, huP⟩⟩
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨hu₁, hxU, ⟨px⟩⟩ := x.2
  obtain ⟨hu₂, hyU, ⟨py⟩⟩ := y.2
  exact (hwalk px huP x.2).symm.trans (hwalk py huP y.2)

private lemma ncard_neighbor_induce_alternatingComponentSet_eq
    [Finite V] {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin k)) (i₀ : Fin k) {u : V}
    [Fintype ↥(alternatingComponentSet G (S : Set V) c' i₀ u)]
    [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).Adj]
    (z : ↥(alternatingComponentSet G (S : Set V) c' i₀ u)) :
    (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).degree z =
      (G.neighborSet z.1 ∩ (S : Set V)).ncard +
        {w : ↥((S : Set V)ᶜ) | G.Adj z.1 w.1 ∧ c' w = i₀}.ncard := by
  let P := alternatingComponentSet G (S : Set V) c' i₀ u
  have hP_eq : {y : V | y ∈ P ∧ G.Adj z.1 y} =
      (G.neighborSet z.1 ∩ (S : Set V)) ∪
        Subtype.val '' {w : ↥((S : Set V)ᶜ) | G.Adj z.1 w.1 ∧ c' w = i₀} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, mem_neighborSet, Set.mem_image]
    refine ⟨fun ⟨hyP, hzy⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases alternatingComponentSet_subset G (S : Set V) c' i₀ u hyP with hyS | ⟨hyS, hcol⟩
      · exact Or.inl ⟨hzy, hyS⟩
      · exact Or.inr ⟨⟨y, hyS⟩, ⟨hzy, hcol⟩, rfl⟩
    · rcases h with ⟨hzy, hyS⟩ | ⟨w, ⟨hzw, hcol⟩, rfl⟩
      · exact ⟨mem_alternatingComponentSet_of_adj z.2 (Or.inl hyS) hzy, hzy⟩
      · exact ⟨mem_alternatingComponentSet_of_adj z.2 (Or.inr ⟨w.2, hcol⟩) hzw, hzw⟩
  have hdisj : Disjoint (G.neighborSet z.1 ∩ (S : Set V))
      (Subtype.val '' {w : ↥((S : Set V)ᶜ) | G.Adj z.1 w.1 ∧ c' w = i₀}) :=
    Set.disjoint_left.mpr fun _ ⟨_, hyS⟩ ⟨w, _, hwEq⟩ ↦ w.2 (hwEq ▸ hyS)
  have hdeg_ncard : (G.induce P).degree z = {y : V | y ∈ P ∧ G.Adj z.1 y}.ncard := by
    rw [← ncard_neighborSet (G.induce P) z,
      ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ P)))]
    congr 1; ext y; simp [neighborSet, and_comm]
  exact hdeg_ncard.trans ((congrArg Set.ncard hP_eq).trans
    ((Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).trans
      (congrArg _ (Set.ncard_image_of_injective _ Subtype.val_injective))))

/-- Under the unique-internal-edge condition `s(u, v)` on `S`, `u` has degree `2` inside the
induced alternating component `G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)`. -/
theorem degree_induce_alternatingComponentSet_u
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hchi : G.chromaticNumber = G.maxDegree) (hScard : S.card = chromaticVertexStability G)
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1)) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v))
    [Fintype ↥(alternatingComponentSet G (S : Set V) c' i₀ u)]
    [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).Adj] :
    (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).degree
      ⟨u, self_mem_alternatingComponentSet hu⟩ = 2 := by
  rw [ncard_neighbor_induce_alternatingComponentSet_eq c' i₀
      ⟨u, self_mem_alternatingComponentSet hu⟩,
    ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c' hu hv huv i₀]
  have hS_eq : G.neighborSet u ∩ (S : Set V) = {v} := by
    ext y; simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨huy, hyS⟩ ↦ ?_, fun h ↦ h ▸ ⟨huv, hv⟩⟩
    rcases Sym2.eq_iff.mp (huniq u hu y hyS huy) with ⟨-, hy⟩ | ⟨-, hy_eq⟩
    · exact hy
    · exact False.elim (G.loopless.irrefl u (hy_eq ▸ huy))
  rw [hS_eq, Set.ncard_singleton]

/-- When `3 ≤ G.maxDegree`, `(c', i₀)` minimizes the color-class cardinality on `G - S`, and
`s(u, v)` is the unique edge inside `S`, every vertex of the alternating component `P` has degree
at most `2` in `P`. -/
theorem degree_induce_alternatingComponentSet_le_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : 3 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V))
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1))
    (hmin : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      (j : Fin (G.maxDegree - 1)),
      {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard ≤ {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v))
    [Fintype ↥(alternatingComponentSet G (S : Set V) c' i₀ u)]
    [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).Adj]
    (z : ↥(alternatingComponentSet G (S : Set V) c' i₀ u)) :
    (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).degree z ≤ 2 := by
  rw [ncard_neighbor_induce_alternatingComponentSet_eq c' i₀ z]
  rcases alternatingComponentSet_subset G (S : Set V) c' i₀ u z.2 with hzS | ⟨hzS, hcol⟩
  · have hSle1 := ncard_neighborSet_inter_le_one_of_card_eq_chromaticVertexStability hchi hScard hS
      hzS
    by_cases hzu : z.1 = u
    · have h1 := ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c' hu hv huv i₀
      rw [hzu] at hSle1 ⊢; omega
    · by_cases hzv : z.1 = v
      · have h1 := ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c' hv hu huv.symm i₀
        rw [hzv] at hSle1 ⊢; omega
      · have hS0 : G.neighborSet z.1 ∩ (S : Set V) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hzy, hyS⟩ ↦ by
            rcases Sym2.eq_iff.mp (huniq z.1 hzS y hyS hzy) with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact hzu h1
            · exact hzv h1
        have hle2 := ncard_neighbor_color_le_two_of_card_eq_chromaticVertexStability hchi hScard c'
          hzS i₀
        rw [hS0, Set.ncard_empty, zero_add]; exact hle2
  · have hC0 : {w : ↥((S : Set V)ᶜ) | G.Adj z.1 w.1 ∧ c' w = i₀} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hzw, hcw⟩ ↦
        c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj ⟨z.1, hzS⟩ w from hzw) (hcol.trans hcw.symm)
    have hle2 := ncard_neighborSet_inter_le_two_of_min_colorClass hdeg c' i₀ hmin
      (x := ⟨z.1, hzS⟩) hcol
    rw [hC0, Set.ncard_empty, add_zero]; exact hle2

end AlternatingComponentCarrier

end Papers.arxiv_2108_12994
