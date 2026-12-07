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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chromatic Vertex and Edge Stability Numbers of Simple Graphs

Foundational chromatic stability predicates and invariants, discrete intermediate-value criteria,
attained-minimum characterizations, general inequalities, and baseline evaluations on complete
graphs, odd cycles, and `3`-chromatic graphs from Section 1 of Saieed Akbari, Arash Beikmohammadi,
Sandi Klavžar, and Nazanin Movarraei, *On the chromatic vertex stability number of graphs*
(`arXiv:2108.12994v2`).

## Main declarations

- **Core chromatic stability predicates and invariants**: `IsChromaticVertexStabilizing`,
  `IsIndepChromaticVertexStabilizing`, `IsChromaticEdgeStabilizing`, `chromaticVertexStability`,
  `indepChromaticVertexStability`, `chromaticEdgeStability`.
- **Finset characterizations, attained minima, isomorphism invariance, and general bounds**:
  `chromaticVertexStability_congr`, `indepChromaticVertexStability_congr`,
  `chromaticEdgeStability_congr`, `chromaticVertexStability_eq_sInf_finset`,
  `indepChromaticVertexStability_eq_sInf_finset`, `chromaticEdgeStability_eq_sInf_finset`,
  `chromaticEdgeStability_eq_sInf_finset_deleteEdges`,
  `exists_finset_isChromaticVertexStabilizing_card_eq`,
  `exists_finset_isIndepChromaticVertexStabilizing_card_eq`,
  `exists_finset_isChromaticEdgeStabilizing_card_eq`, `chromaticVertexStability_pos`,
  `indepChromaticVertexStability_pos`, `chromaticEdgeStability_pos`,
  `nonempty_compl_of_isChromaticVertexStabilizing`,
  `chromaticVertexStability_le_card_of_colorable`,
  `indepChromaticVertexStability_le_card_of_colorable`,
  `chromaticEdgeStability_le_card_of_colorable`, `le_chromaticVertexStability_iff`,
  `le_indepChromaticVertexStability_iff`, `le_chromaticEdgeStability_iff`,
  `not_colorable_induce_compl_of_card_lt_chromaticVertexStability`,
  `chromaticNumber_induce_compl_eq_of_card_lt_chromaticVertexStability`,
  `chromaticVertexStability_le_indepChromaticVertexStability`,
  `chromaticVertexStability_le_chromaticEdgeStability`,
  `indepChromaticVertexStability_mul_toNat_chromaticNumber_le_card`,
  `chromaticVertexStability_mul_toNat_chromaticNumber_le_card`.
- **Baseline benchmarks and `χ = 3` bipartization characterization**:
  `chromaticVertexStability_top`, `indepChromaticVertexStability_top`,
  `chromaticEdgeStability_top`, `chromaticVertexStability_cycleGraph_odd`,
  `indepChromaticVertexStability_cycleGraph_odd`, `chromaticEdgeStability_cycleGraph_odd`,
  `chromaticVertexStability_eq_sInf_isBipartite_of_chromaticNumber_eq_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 1
(`main.tex` lines 95–102): definitions of $\mathrm{es}_\chi(G)$, $\mathrm{vs}_\chi(G)$, and
$\mathrm{ivs}_\chi(G)$, basic inequalities and criticality evaluations on $K_n$ and odd cycles,
and the $\chi(G) = 3$ bipartite vertex-deletion characterization. Under the standing convention
(`main.tex` line 95) that graphs are finite, simple, and have at least one edge, every graph
satisfies `G ≠ ⊥` (`2 ≤ χ(G)`); individual declarations state the exact finiteness, nonemptiness,
or non-edgelessness assumptions they require.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

section Defs

variable {V : Type*}

/-- A vertex subset `S` of `G` is **chromatic-vertex-stabilizing** if deleting `S` lowers the
chromatic number of `G` by `1`, i.e., `(G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber`. -/
def IsChromaticVertexStabilizing (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber

/-- Definitional expansion of `IsChromaticVertexStabilizing`. -/
lemma isChromaticVertexStabilizing_def (G : SimpleGraph V) (S : Set V) :
    IsChromaticVertexStabilizing G S = ((G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber) := by
  rfl

@[simp, grind =]
theorem isChromaticVertexStabilizing_iff {G : SimpleGraph V} {S : Set V} :
    IsChromaticVertexStabilizing G S ↔ (G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber := by
  rfl

/-- A vertex subset `S` of `G` is **independent chromatic-vertex-stabilizing** if `S` is an
independent set in `G` and deleting `S` lowers the chromatic number of `G` by `1`. -/
def IsIndepChromaticVertexStabilizing (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ (G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber

/-- Definitional expansion of `IsIndepChromaticVertexStabilizing`. -/
lemma isIndepChromaticVertexStabilizing_def (G : SimpleGraph V) (S : Set V) :
    IsIndepChromaticVertexStabilizing G S =
      (G.IsIndepSet S ∧ (G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber) := by rfl

@[simp, grind =]
theorem isIndepChromaticVertexStabilizing_iff {G : SimpleGraph V} {S : Set V} :
    IsIndepChromaticVertexStabilizing G S ↔
      G.IsIndepSet S ∧ (G.induce Sᶜ).chromaticNumber + 1 = G.chromaticNumber := by rfl

/-- Every independent chromatic-vertex-stabilizing set is an independent set. -/
theorem IsIndepChromaticVertexStabilizing.isIndepSet {G : SimpleGraph V} {S : Set V}
    (h : IsIndepChromaticVertexStabilizing G S) : G.IsIndepSet S := h.1

/-- Every independent chromatic-vertex-stabilizing set is chromatic-vertex-stabilizing. -/
theorem IsIndepChromaticVertexStabilizing.isChromaticVertexStabilizing {G : SimpleGraph V}
    {S : Set V} (h : IsIndepChromaticVertexStabilizing G S) :
    IsChromaticVertexStabilizing G S := h.2

/-- An edge subset `F` of `G` is **chromatic-edge-stabilizing** if `F ⊆ G.edgeSet` and deleting `F`
lowers the chromatic number of `G` by `1`. -/
def IsChromaticEdgeStabilizing (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (G.deleteEdges F).chromaticNumber + 1 = G.chromaticNumber

/-- Definitional expansion of `IsChromaticEdgeStabilizing`. -/
lemma isChromaticEdgeStabilizing_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsChromaticEdgeStabilizing G F =
      (F ⊆ G.edgeSet ∧ (G.deleteEdges F).chromaticNumber + 1 = G.chromaticNumber) := by rfl

@[simp, grind =]
theorem isChromaticEdgeStabilizing_iff {G : SimpleGraph V} {F : Set (Sym2 V)} :
    IsChromaticEdgeStabilizing G F ↔
      F ⊆ G.edgeSet ∧ (G.deleteEdges F).chromaticNumber + 1 = G.chromaticNumber := by rfl

/-- Every chromatic-edge-stabilizing set is contained in `G.edgeSet`. -/
theorem IsChromaticEdgeStabilizing.subset_edgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (h : IsChromaticEdgeStabilizing G F) : F ⊆ G.edgeSet := h.1

/-- The **chromatic vertex stability number** $\mathrm{vs}_\chi(G)$: the minimum cardinality of a
finite vertex set `S` whose deletion lowers the chromatic number of `G` by `1`. -/
noncomputable def chromaticVertexStability (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsChromaticVertexStabilizing G S}

/-- Definitional expansion of `chromaticVertexStability`. -/
lemma chromaticVertexStability_def (G : SimpleGraph V) :
    chromaticVertexStability G =
      sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsChromaticVertexStabilizing G S} := by
  rfl

/-- The **independent chromatic vertex stability number** $\mathrm{ivs}_\chi(G)$: the minimum
cardinality of a finite independent vertex set `S` whose deletion lowers the chromatic number of
`G` by `1`. -/
noncomputable def indepChromaticVertexStability (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsIndepChromaticVertexStabilizing G S}

/-- Definitional expansion of `indepChromaticVertexStability`. -/
lemma indepChromaticVertexStability_def (G : SimpleGraph V) :
    indepChromaticVertexStability G =
      sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧
        IsIndepChromaticVertexStabilizing G S} := by rfl

/-- The **chromatic edge stability number** $\mathrm{es}_\chi(G)$: the minimum cardinality of a
finite edge subset `F ⊆ G.edgeSet` whose deletion lowers the chromatic number of `G` by `1`. -/
noncomputable def chromaticEdgeStability (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ F.ncard = k ∧ IsChromaticEdgeStabilizing G F}

/-- Definitional expansion of `chromaticEdgeStability`. -/
lemma chromaticEdgeStability_def (G : SimpleGraph V) :
    chromaticEdgeStability G =
      sInf {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ F.ncard = k ∧
        IsChromaticEdgeStabilizing G F} := by rfl

end Defs

/-! ### 2. Deletion Bounds, Finset Characterizations, Attained Minima, and General Inequalities -/

section GeneralAPI

variable {V W : Type*}

private lemma colorable_one_iff_eq_bot {G : SimpleGraph V} : G.Colorable 1 ↔ G = ⊥ := by
  refine ⟨fun ⟨C⟩ ↦ ?_, fun h ↦ h ▸ ⟨Coloring.mk (fun _ ↦ 0) fun h' ↦ False.elim h'⟩⟩
  ext u v
  simp only [bot_adj, iff_false]
  exact fun huv ↦ C.valid huv (Subsingleton.elim (C u) (C v))

private lemma not_top_le_natCast (n : ℕ) : ¬ ((⊤ : ℕ∞) ≤ (n : ℕ)) :=
  fun h ↦ ENat.natCast_ne_top n (top_unique h)

private lemma colorable_of_chromaticNumber_add_one_eq {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h
    have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma one_le_chromaticNumber_of_nonempty {U : Type*} [Nonempty U] (H : SimpleGraph U) :
    (1 : ℕ∞) ≤ H.chromaticNumber := by
  obtain ⟨v₀⟩ := ‹Nonempty U›
  cases hc : H.chromaticNumber with
  | top => exact le_top
  | coe m =>
    rcases m with _ | m
    · exact False.elim ((colorable_zero_iff.mp
        ((chromaticNumber_le_iff_colorable (n := 0)).mp hc.le)).false v₀)
    · exact_mod_cast Nat.succ_pos m

/-- Deleting a chromatic-vertex-stabilizing set from a non-edgeless graph leaves a nonempty
complement. -/
theorem nonempty_compl_of_isChromaticVertexStabilizing {G : SimpleGraph V} {S : Set V}
    (hG : G ≠ ⊥) (hS : IsChromaticVertexStabilizing G S) : Sᶜ.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have hEmpty : IsEmpty (Sᶜ : Set V) := Set.isEmpty_coe_sort.mpr hemp
  have hchi0 : (G.induce Sᶜ).chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
  have hchi1 : G.chromaticNumber = (1 : ℕ) := by
    rw [isChromaticVertexStabilizing_iff, hchi0, zero_add] at hS
    exact hS.symm
  exact hG (colorable_one_iff_eq_bot.mp ((chromaticNumber_le_iff_colorable (n := 1)).mp hchi1.le))

/-- Removing a single vertex cannot increase the chromatic number. -/
theorem chromaticNumber_induce_compl_singleton_le (G : SimpleGraph V) (v : V) :
    (G.induce ({v}ᶜ : Set V)).chromaticNumber ≤ G.chromaticNumber :=
  chromaticNumber_mono_of_hom (Embedding.induce ({v}ᶜ : Set V)).toHom

/-- Removing a single vertex lowers the chromatic number by at most `1`. -/
theorem chromaticNumber_le_chromaticNumber_induce_compl_singleton_add_one
    (G : SimpleGraph V) (v : V) :
    G.chromaticNumber ≤ (G.induce ({v}ᶜ : Set V)).chromaticNumber + 1 := by
  cases h : (G.induce ({v}ᶜ : Set V)).chromaticNumber with
  | top => exact le_top
  | coe m =>
    exact (colorable_succ_of_colorable_induce_compl_singleton
      ((chromaticNumber_le_iff_colorable (n := m)).mp h.le)).chromaticNumber_le

/-- If `S` is an independent set in `G` and `G - S` is `m`-colorable, then `G` is
`(m + 1)`-colorable by assigning a fresh color to all vertices of `S`. -/
theorem colorable_succ_of_isIndepSet_of_colorable_induce_compl {G : SimpleGraph V} {S : Set V}
    {m : ℕ} (hS : G.IsIndepSet S) (hcol : (G.induce Sᶜ).Colorable m) : G.Colorable (m + 1) := by
  classical
  obtain ⟨C⟩ := hcol
  refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ S then Fin.last m else (C ⟨x, hx⟩).castSucc) ?_⟩
  intro x y hxy
  split_ifs with hx hy hy
  · exact absurd hxy (hS hx hy (G.ne_of_adj hxy))
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact (Fin.castSucc_injective m).ne (C.valid hxy)

/-- For an independent set `S` in a graph `G` of chromatic number `k ≥ 1`, `S` is independent
chromatic-vertex-stabilizing if and only if `G - S` is `(k - 1)`-colorable. -/
theorem isIndepChromaticVertexStabilizing_iff_colorable {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (hchi : G.chromaticNumber = k) (hk : 1 ≤ k) (hS : G.IsIndepSet S) :
    IsIndepChromaticVertexStabilizing G S ↔ (G.induce Sᶜ).Colorable (k - 1) := by
  rw [isIndepChromaticVertexStabilizing_iff, and_iff_right hS, hchi]
  refine ⟨colorable_of_chromaticNumber_add_one_eq, fun hcol ↦ ?_⟩
  have hle : (G.induce Sᶜ).chromaticNumber ≤ (k - 1 : ℕ) := hcol.chromaticNumber_le
  cases hc : (G.induce Sᶜ).chromaticNumber with
  | top => rw [hc] at hle; exact absurd hle (not_top_le_natCast _)
  | coe m =>
    have hm_le : m ≤ k - 1 := by exact_mod_cast (hc ▸ hle : (m : ℕ∞) ≤ (k - 1 : ℕ))
    have hGcol : G.Colorable (m + 1) := colorable_succ_of_isIndepSet_of_colorable_induce_compl hS
      ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le)
    have hk_le : k ≤ m + 1 := by
      exact_mod_cast (hchi ▸ hGcol.chromaticNumber_le : (k : ℕ∞) ≤ (m + 1 : ℕ))
    exact_mod_cast (by omega : m + 1 = k)

private def isoInduceImageCompl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.1, fun ⟨_, hu, heq⟩ ↦ x.2 (e.injective heq ▸ hu)⟩
  invFun y := ⟨e.symm y.1, fun hu ↦ y.2 ⟨e.symm y.1, hu, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff'

private def isoDeleteEdgesImage {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (Sym2 V)) : G.deleteEdges F ≃g H.deleteEdges (Sym2.map e '' F) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [deleteEdges_adj]
    refine and_congr e.map_rel_iff (not_congr ⟨?_, fun ha ↦ ⟨s(u, v), ha, rfl⟩⟩)
    rintro ⟨a, ha, heq⟩
    have hEq : a = s(u, v) :=
      Sym2.map.injective e.injective (heq : Sym2.map e a = Sym2.map e s(u, v))
    exact hEq ▸ ha

private lemma isChromaticVertexStabilizing_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} (h : IsChromaticVertexStabilizing G S) :
    IsChromaticVertexStabilizing H (e '' S) := by
  rw [isChromaticVertexStabilizing_iff] at h ⊢
  rwa [← chromaticNumber_congr (isoInduceImageCompl e S), ← chromaticNumber_congr e]

private lemma isIndepChromaticVertexStabilizing_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} (h : IsIndepChromaticVertexStabilizing G S) :
    IsIndepChromaticVertexStabilizing H (e '' S) := by
  refine ⟨?_, isChromaticVertexStabilizing_image e h.2⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
  exact h.1 hu hv (fun huv ↦ hne (congrArg e huv)) (e.map_adj_iff.mp hadj)

private lemma isChromaticEdgeStabilizing_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {F : Set (Sym2 V)} (h : IsChromaticEdgeStabilizing G F) :
    IsChromaticEdgeStabilizing H (Sym2.map e '' F) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact e.map_mem_edgeSet_iff.mpr (h.1 ha)
  · rw [← chromaticNumber_congr (isoDeleteEdgesImage e F), ← chromaticNumber_congr e]; exact h.2

private lemma sInf_ncard_eq_of_bij {α β : Type*} {P : Set α → Prop} {Q : Set β → Prop}
    (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g)
    (hPQ : ∀ S, P S → Q (f '' S)) (hQP : ∀ T, Q T → P (g '' T)) :
    sInf {k : ℕ | ∃ S : Set α, S.Finite ∧ S.ncard = k ∧ P S} =
      sInf {k : ℕ | ∃ T : Set β, T.Finite ∧ T.ncard = k ∧ Q T} := by
  congr 1; ext _
  exact ⟨fun ⟨S, hfin, hc, hS⟩ ↦
      ⟨f '' S, hfin.image f, (Set.ncard_image_of_injective S hf).trans hc, hPQ S hS⟩,
    fun ⟨T, hfin, hc, hT⟩ ↦
      ⟨g '' T, hfin.image g, (Set.ncard_image_of_injective T hg).trans hc, hQP T hT⟩⟩

/-- Graph isomorphisms preserve the chromatic vertex stability number. -/
theorem chromaticVertexStability_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    chromaticVertexStability G = chromaticVertexStability H :=
  sInf_ncard_eq_of_bij e e.symm e.injective e.symm.injective
    (fun _ ↦ isChromaticVertexStabilizing_image e)
    (fun _ ↦ isChromaticVertexStabilizing_image e.symm)

/-- Graph isomorphisms preserve the independent chromatic vertex stability number. -/
theorem indepChromaticVertexStability_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    indepChromaticVertexStability G = indepChromaticVertexStability H :=
  sInf_ncard_eq_of_bij e e.symm e.injective e.symm.injective
    (fun _ ↦ isIndepChromaticVertexStabilizing_image e)
    (fun _ ↦ isIndepChromaticVertexStabilizing_image e.symm)

/-- Graph isomorphisms preserve the chromatic edge stability number. -/
theorem chromaticEdgeStability_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    chromaticEdgeStability G = chromaticEdgeStability H :=
  sInf_ncard_eq_of_bij (Sym2.map e) (Sym2.map e.symm)
    (Sym2.map.injective e.injective) (Sym2.map.injective e.symm.injective)
    (fun _ ↦ isChromaticEdgeStabilizing_image e)
    (fun _ ↦ isChromaticEdgeStabilizing_image e.symm)

private lemma sInf_set_eq_sInf_finset {U : Type*} (P : Set U → Prop) :
    sInf {k : ℕ | ∃ S : Set U, S.Finite ∧ S.ncard = k ∧ P S} =
      sInf {k : ℕ | ∃ S : Finset U, S.card = k ∧ P (S : Set U)} := by
  congr 1
  ext k
  exact ⟨fun ⟨S, hfin, hcard, hS⟩ ↦ ⟨hfin.toFinset,
      (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard, by simpa using hS⟩,
    fun ⟨S, hcard, hS⟩ ↦ ⟨(S : Set U), S.finite_toSet, (Set.ncard_coe_finset S).trans hcard, hS⟩⟩

/-- Characterization of `chromaticVertexStability` as the infimum of `S.card` over
chromatic-vertex-stabilizing `Finset`s `S`. -/
theorem chromaticVertexStability_eq_sInf_finset (G : SimpleGraph V) :
    chromaticVertexStability G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsChromaticVertexStabilizing G (S : Set V)} :=
  sInf_set_eq_sInf_finset (IsChromaticVertexStabilizing G)

/-- Characterization of `indepChromaticVertexStability` as the infimum of `S.card` over independent
chromatic-vertex-stabilizing `Finset`s `S`. -/
theorem indepChromaticVertexStability_eq_sInf_finset (G : SimpleGraph V) :
    indepChromaticVertexStability G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧
        IsIndepChromaticVertexStabilizing G (S : Set V)} :=
  sInf_set_eq_sInf_finset (IsIndepChromaticVertexStabilizing G)

/-- Characterization of `chromaticEdgeStability` as the infimum of `F.card` over
chromatic-edge-stabilizing `Finset`s `F` of `Sym2 V`. -/
theorem chromaticEdgeStability_eq_sInf_finset (G : SimpleGraph V) :
    chromaticEdgeStability G =
      sInf {k : ℕ | ∃ F : Finset (Sym2 V), F.card = k ∧
        IsChromaticEdgeStabilizing G (F : Set (Sym2 V))} :=
  sInf_set_eq_sInf_finset (IsChromaticEdgeStabilizing G)

private lemma deleteEdges_inter_edgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.deleteEdges (F ∩ G.edgeSet) = G.deleteEdges F := by
  ext u v; simp only [deleteEdges_adj, Set.mem_inter_iff, mem_edgeSet]; tauto

/-- Dropping the `F ⊆ G.edgeSet` constraint in the `Finset` infimum for `chromaticEdgeStability`
does not change its value, since non-edges do not affect `deleteEdges`. -/
theorem chromaticEdgeStability_eq_sInf_finset_deleteEdges (G : SimpleGraph V) :
    chromaticEdgeStability G =
      sInf {k : ℕ | ∃ F : Finset (Sym2 V), F.card = k ∧
        (G.deleteEdges (F : Set (Sym2 V))).chromaticNumber + 1 = G.chromaticNumber} := by
  classical
  rw [chromaticEdgeStability_eq_sInf_finset]
  set A := {k : ℕ | ∃ F : Finset (Sym2 V), F.card = k ∧
    IsChromaticEdgeStabilizing G (F : Set (Sym2 V))}
  set B := {k : ℕ | ∃ F : Finset (Sym2 V), F.card = k ∧
    (G.deleteEdges (F : Set (Sym2 V))).chromaticNumber + 1 = G.chromaticNumber}
  have hAB : A ⊆ B := fun _ ⟨F, hcard, hF⟩ ↦ ⟨F, hcard, hF.2⟩
  by_cases hBne : B.Nonempty
  · obtain ⟨F, hFcard, hFchi⟩ := Nat.sInf_mem hBne
    let F' : Finset (Sym2 V) := F.filter (· ∈ G.edgeSet)
    have hF'eq : (F' : Set (Sym2 V)) = (F : Set (Sym2 V)) ∩ G.edgeSet := by ext e; simp [F']
    have hF'mem : F'.card ∈ A := ⟨F', rfl, fun _ he ↦ (Finset.mem_filter.mp he).2,
      by rw [hF'eq, deleteEdges_inter_edgeSet]; exact hFchi⟩
    refine le_antisymm ?_ (csInf_le_csInf (OrderBot.bddBelow B) ⟨F'.card, hF'mem⟩ hAB)
    exact (Nat.sInf_le hF'mem).trans ((Finset.card_filter_le _ _).trans hFcard.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    rw [Set.eq_empty_of_subset hAB hBne, hBne]

private def isoInduceComplInsert [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {v : V}
    (hv : v ∉ T) :
    G.induce (((insert v T : Finset V) : Set V)ᶜ) ≃g
      (G.induce ((T : Set V)ᶜ)).induce ({(⟨v, hv⟩ : ↥((T : Set V)ᶜ))}ᶜ : Set ↥((T : Set V)ᶜ)) where
  toFun x := ⟨⟨x.1, fun hT ↦ x.2 (Finset.mem_insert_of_mem hT)⟩,
    fun heq ↦ x.2 (congrArg Subtype.val heq ▸ Finset.mem_insert_self v T)⟩
  invFun y := ⟨y.1.1, fun hins ↦ (Finset.mem_insert.mp hins).elim
    (fun h ↦ y.2 (Subtype.ext h)) y.1.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_rel_iff' := by rfl

private def isoInduceComplEmpty (G : SimpleGraph V) :
    G.induce (((∅ : Finset V) : Set V)ᶜ) ≃g G where
  toFun x := x.1
  invFun v := ⟨v, by simp⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_rel_iff' := by rfl

private lemma exists_subset_isChromaticVertexStabilizing_of_colorable {G : SimpleGraph V}
    {S : Finset V} {k : ℕ} (hchi : G.chromaticNumber = k) (hk : 1 ≤ k)
    (hcol : (G.induce ((S : Set V)ᶜ)).Colorable (k - 1)) :
    ∃ T : Finset V, T ⊆ S ∧ IsChromaticVertexStabilizing G (T : Set V) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hGcol : G.Colorable (k - 1) := (colorable_congr (isoInduceComplEmpty G)).mp hcol
    have hkn : k ≤ k - 1 := by exact_mod_cast (hchi ▸ hGcol.chromaticNumber_le : (k : ℕ∞) ≤ _)
    omega
  | @insert v T hv ih =>
    by_cases hTcol : (G.induce ((T : Set V)ᶜ)).Colorable (k - 1)
    · obtain ⟨U, hUT, hU⟩ := ih hTcol
      exact ⟨U, hUT.trans (Finset.subset_insert v T), hU⟩
    · refine ⟨insert v T, Finset.Subset.refl _, ?_⟩
      rw [isChromaticVertexStabilizing_iff, hchi]
      have hle := hcol.chromaticNumber_le
      cases hc : (G.induce (((insert v T : Finset V) : Set V)ᶜ)).chromaticNumber with
      | top => rw [hc] at hle; exact absurd hle (not_top_le_natCast _)
      | coe m =>
        have hm_le : m ≤ k - 1 := by exact_mod_cast (hc ▸ hle : (m : ℕ∞) ≤ (k - 1 : ℕ))
        have hT_m1 : (G.induce ((T : Set V)ᶜ)).Colorable (m + 1) :=
          colorable_succ_of_colorable_induce_compl_singleton
            ((colorable_congr (isoInduceComplInsert hv)).mp
              ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le))
        have hnot_le : ¬ (m + 1 ≤ k - 1) := fun hmk ↦ hTcol (hT_m1.mono hmk)
        exact_mod_cast (by omega : m + 1 = k)

/-- Discrete intermediate-value upper bound for `chromaticVertexStability`: if `G` has chromatic
number `k ≥ 1` and deleting `S : Finset V` leaves a `(k - 1)`-colorable graph, then
`chromaticVertexStability G ≤ S.card`. -/
theorem chromaticVertexStability_le_card_of_colorable {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hchi : G.chromaticNumber = k) (hk : 1 ≤ k)
    (hcol : (G.induce ((S : Set V)ᶜ)).Colorable (k - 1)) :
    chromaticVertexStability G ≤ S.card := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_isChromaticVertexStabilizing_of_colorable hchi hk hcol
  have hmem : T.card ∈ {m : ℕ | ∃ U : Finset V, U.card = m ∧
      IsChromaticVertexStabilizing G (U : Set V)} := ⟨T, rfl, hT⟩
  rw [chromaticVertexStability_eq_sInf_finset]
  exact (Nat.sInf_le hmem).trans (Finset.card_le_card hTS)

/-- Upper bound for `indepChromaticVertexStability`: if `G` has chromatic number `k ≥ 1`, `S` is an
independent `Finset`, and `G - S` is `(k - 1)`-colorable, then
`indepChromaticVertexStability G ≤ S.card`. -/
theorem indepChromaticVertexStability_le_card_of_colorable {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hchi : G.chromaticNumber = k) (hk : 1 ≤ k) (hS : G.IsIndepSet (S : Set V))
    (hcol : (G.induce ((S : Set V)ᶜ)).Colorable (k - 1)) :
    indepChromaticVertexStability G ≤ S.card := by
  have hmem : S.card ∈ {m : ℕ | ∃ U : Finset V, U.card = m ∧
      IsIndepChromaticVertexStabilizing G (U : Set V)} :=
    ⟨S, rfl, (isIndepChromaticVertexStabilizing_iff_colorable hchi hk hS).mpr hcol⟩
  rw [indepChromaticVertexStability_eq_sInf_finset]
  exact Nat.sInf_le hmem

private lemma exists_subset_isChromaticEdgeStabilizing_of_colorable {G : SimpleGraph V}
    {F : Finset (Sym2 V)} {k : ℕ} (hchi : G.chromaticNumber = k) (hk : 2 ≤ k)
    (hsub : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hcol : (G.deleteEdges (F : Set (Sym2 V))).Colorable (k - 1)) :
    ∃ E : Finset (Sym2 V), E ⊆ F ∧ IsChromaticEdgeStabilizing G (E : Set (Sym2 V)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, deleteEdges_empty] at hcol
    have hkn : k ≤ k - 1 := by exact_mod_cast (hchi ▸ hcol.chromaticNumber_le : (k : ℕ∞) ≤ _)
    omega
  | @insert e E he ih =>
    have hEsub : (E : Set (Sym2 V)) ⊆ G.edgeSet :=
      (Finset.coe_subset.mpr (Finset.subset_insert e E)).trans hsub
    by_cases hEcol : (G.deleteEdges (E : Set (Sym2 V))).Colorable (k - 1)
    · obtain ⟨D, hDE, hD⟩ := ih hEsub hEcol
      exact ⟨D, hDE.trans (Finset.subset_insert e E), hD⟩
    · refine ⟨insert e E, Finset.Subset.refl _, hsub, ?_⟩
      rw [hchi]
      have hdel_eq : G.deleteEdges ((insert e E : Finset (Sym2 V)) : Set (Sym2 V)) =
          (G.deleteEdges (E : Set (Sym2 V))).deleteEdges {e} := by
        rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, deleteEdges_deleteEdges]
      have hle := hcol.chromaticNumber_le
      cases hc : (G.deleteEdges ((insert e E : Finset (Sym2 V)) : Set (Sym2 V))).chromaticNumber
      with
      | top => rw [hc] at hle; exact absurd hle (not_top_le_natCast _)
      | coe m =>
        have hm_le : m ≤ k - 1 := by exact_mod_cast (hc ▸ hle : (m : ℕ∞) ≤ (k - 1 : ℕ))
        have hcol_m : ((G.deleteEdges (E : Set (Sym2 V))).deleteEdges {e}).Colorable m := by
          rw [← hdel_eq]
          exact (chromaticNumber_le_iff_colorable (n := m)).mp hc.le
        have hE_m1 := colorable_succ_of_colorable_deleteEdges hcol_m
        have hnot_le : ¬ (m + 1 ≤ k - 1) := fun hmk ↦ hEcol (hE_m1.mono hmk)
        exact_mod_cast (by omega : m + 1 = k)

/-- Discrete intermediate-value upper bound for `chromaticEdgeStability`: if `G` has chromatic
number `k ≥ 2` and deleting `F : Finset (Sym2 V)` leaves a `(k - 1)`-colorable graph, then
`chromaticEdgeStability G ≤ F.card`. -/
theorem chromaticEdgeStability_le_card_of_colorable {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {k : ℕ} (hchi : G.chromaticNumber = k) (hk : 2 ≤ k)
    (hcol : (G.deleteEdges (F : Set (Sym2 V))).Colorable (k - 1)) :
    chromaticEdgeStability G ≤ F.card := by
  classical
  let F₀ : Finset (Sym2 V) := F.filter (· ∈ G.edgeSet)
  have hF₀eq : (F₀ : Set (Sym2 V)) = (F : Set (Sym2 V)) ∩ G.edgeSet := by ext e; simp [F₀]
  obtain ⟨E, hEF₀, hE⟩ := exists_subset_isChromaticEdgeStabilizing_of_colorable hchi hk
    (fun _ he ↦ (Finset.mem_filter.mp he).2) (by rw [hF₀eq, deleteEdges_inter_edgeSet]; exact hcol)
  have hmem : E.card ∈ {m : ℕ | ∃ D : Finset (Sym2 V), D.card = m ∧
      IsChromaticEdgeStabilizing G (D : Set (Sym2 V))} := ⟨E, rfl, hE⟩
  rw [chromaticEdgeStability_eq_sInf_finset]
  exact (Nat.sInf_le hmem).trans
    ((Finset.card_le_card hEF₀).trans (Finset.card_filter_le _ _))

/-- Deleting fewer than `chromaticVertexStability G` vertices from a graph of chromatic number
`k ≥ 1` never produces a `(k - 1)`-colorable subgraph. -/
theorem not_colorable_induce_compl_of_card_lt_chromaticVertexStability {G : SimpleGraph V}
    {S : Finset V} {k : ℕ} (hchi : G.chromaticNumber = k) (hk : 1 ≤ k)
    (hlt : S.card < chromaticVertexStability G) :
    ¬ (G.induce ((S : Set V)ᶜ)).Colorable (k - 1) :=
  fun hcol ↦ hlt.not_ge (chromaticVertexStability_le_card_of_colorable hchi hk hcol)

/-- Deleting fewer than `chromaticVertexStability G` vertices from a graph of chromatic number
`k ≥ 1` leaves the chromatic number unchanged at `k`. -/
theorem chromaticNumber_induce_compl_eq_of_card_lt_chromaticVertexStability {G : SimpleGraph V}
    {S : Finset V} {k : ℕ} (hchi : G.chromaticNumber = k) (hk : 1 ≤ k)
    (hlt : S.card < chromaticVertexStability G) :
    (G.induce ((S : Set V)ᶜ)).chromaticNumber = k := by
  refine le_antisymm (hchi ▸ chromaticNumber_mono_of_hom (Embedding.induce ((S : Set V)ᶜ)).toHom) ?_
  by_contra hlt_chi; push Not at hlt_chi
  cases hc : (G.induce ((S : Set V)ᶜ)).chromaticNumber with
  | top => rw [hc] at hlt_chi; exact absurd hlt_chi (not_lt_of_ge le_top)
  | coe m =>
    have hmk : m < k := by exact_mod_cast (hc ▸ hlt_chi : (m : ℕ∞) < (k : ℕ))
    exact not_colorable_induce_compl_of_card_lt_chromaticVertexStability hchi hk hlt
      (((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega))

end GeneralAPI

section FiniteBounds

variable {V : Type*}

private lemma chromaticNumber_eq_toNat_of_finite [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ) := by
  have := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le
  exact (ENat.natCast_toNat_eq_self.mpr hne).symm

private lemma isIndepChromaticVertexStabilizing_colorClass {G : SimpleGraph V} {k : ℕ}
    (hchi : G.chromaticNumber = k) (C : G.Coloring (Fin k)) (c : Fin k) (S : Finset V)
    (hS_iff : ∀ v : V, v ∈ S ↔ C v = c) :
    IsIndepChromaticVertexStabilizing G (S : Set V) := by
  classical
  have hk : 1 ≤ k := by have := c.isLt; omega
  have hS : G.IsIndepSet (S : Set V) := fun u hu v hv _ hadj ↦
    C.valid hadj (((hS_iff u).mp hu).trans ((hS_iff v).mp hv).symm)
  refine (isIndepChromaticVertexStabilizing_iff_colorable hchi hk hS).mpr ?_
  let e : {i : Fin k // i ≠ c} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨Coloring.mk (fun x ↦ e ⟨C x.1, fun hc_eq ↦ x.2 ((hS_iff x.1).mpr hc_eq)⟩) fun hxy heq ↦
    C.valid hxy (congrArg Subtype.val (e.injective heq))⟩

/-- Every nonempty finite simple graph admits an independent chromatic-vertex-stabilizing `Finset`
attaining `indepChromaticVertexStability G`. -/
theorem exists_finset_isIndepChromaticVertexStabilizing_card_eq [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = indepChromaticVertexStability G ∧
      IsIndepChromaticVertexStabilizing G (S : Set V) := by
  classical
  have := Fintype.ofFinite V
  have hchi := chromaticNumber_eq_toNat_of_finite G
  set k := G.chromaticNumber.toNat
  have hk_pos : 1 ≤ k := by
    exact_mod_cast (hchi ▸ one_le_chromaticNumber_of_nonempty G : (1 : ℕ∞) ≤ (k : ℕ))
  obtain ⟨C⟩ : G.Colorable k := (chromaticNumber_le_iff_colorable (n := k)).mp hchi.le
  let c₀ : Fin k := ⟨0, hk_pos⟩
  let S₀ : Finset V := Finset.univ.filter fun v : V ↦ C v = c₀
  have hne : {m : ℕ | ∃ S : Finset V, S.card = m ∧
      IsIndepChromaticVertexStabilizing G (S : Set V)}.Nonempty :=
    ⟨S₀.card, S₀, rfl, isIndepChromaticVertexStabilizing_colorClass hchi C c₀ S₀
      fun _ ↦ by simp [S₀]⟩
  rw [indepChromaticVertexStability_eq_sInf_finset]
  exact Nat.sInf_mem hne

/-- Every nonempty finite simple graph admits a chromatic-vertex-stabilizing `Finset` attaining
`chromaticVertexStability G`. -/
theorem exists_finset_isChromaticVertexStabilizing_card_eq [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = chromaticVertexStability G ∧
      IsChromaticVertexStabilizing G (S : Set V) := by
  obtain ⟨S₀, _, hS₀⟩ := exists_finset_isIndepChromaticVertexStabilizing_card_eq G
  have hne : {m : ℕ | ∃ S : Finset V, S.card = m ∧
      IsChromaticVertexStabilizing G (S : Set V)}.Nonempty :=
    ⟨S₀.card, S₀, rfl, hS₀.isChromaticVertexStabilizing⟩
  rw [chromaticVertexStability_eq_sInf_finset]
  exact Nat.sInf_mem hne

private lemma not_isChromaticVertexStabilizing_empty [Finite V] (G : SimpleGraph V) :
    ¬ IsChromaticVertexStabilizing G ((∅ : Finset V) : Set V) := fun hS ↦ by
  rw [isChromaticVertexStabilizing_iff, chromaticNumber_congr (isoInduceComplEmpty G),
    chromaticNumber_eq_toNat_of_finite G] at hS
  have hEq : G.chromaticNumber.toNat + 1 = G.chromaticNumber.toNat := by exact_mod_cast hS
  omega

/-- On a nonempty finite vertex type, `1 ≤ chromaticVertexStability G`. -/
theorem chromaticVertexStability_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ chromaticVertexStability G := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G
  rw [← hScard, Finset.one_le_card]
  exact Finset.nonempty_iff_ne_empty.mpr fun h ↦
    not_isChromaticVertexStabilizing_empty G (h ▸ hS)

/-- On a nonempty finite vertex type, `1 ≤ indepChromaticVertexStability G`. -/
theorem indepChromaticVertexStability_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ indepChromaticVertexStability G := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_isIndepChromaticVertexStabilizing_card_eq G
  rw [← hScard, Finset.one_le_card]
  exact Finset.nonempty_iff_ne_empty.mpr fun h ↦
    not_isChromaticVertexStabilizing_empty G (h ▸ hS.isChromaticVertexStabilizing)

/-- Every finite simple graph `G ≠ ⊥` admits a chromatic-edge-stabilizing `Finset` attaining
`chromaticEdgeStability G`. -/
theorem exists_finset_isChromaticEdgeStabilizing_card_eq [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) :
    ∃ F : Finset (Sym2 V), F.card = chromaticEdgeStability G ∧
      IsChromaticEdgeStabilizing G (F : Set (Sym2 V)) := by
  classical
  have := Fintype.ofFinite V
  have hchi := chromaticNumber_eq_toNat_of_finite G
  set k := G.chromaticNumber.toNat
  obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr (edgeSet_eq_empty.not.mpr hG)
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hk_ge : 2 ≤ k := by
      exact_mod_cast (hchi ▸ two_le_chromaticNumber_of_adj (G.mem_edgeSet.mp he₀) : (2 : ℕ∞) ≤ k)
    have hbot1 : (⊥ : SimpleGraph V).Colorable 1 := colorable_one_iff_eq_bot.mpr rfl
    have hbot_col : (G.deleteEdges (G.edgeFinset : Set (Sym2 V))).Colorable (k - 1) := by
      rw [coe_edgeFinset, deleteEdges_edgeSet, sdiff_self]
      exact hbot1.mono (by omega)
    obtain ⟨E, _, hE⟩ := exists_subset_isChromaticEdgeStabilizing_of_colorable hchi hk_ge
      (by simp) hbot_col
    have hne : {m : ℕ | ∃ F : Finset (Sym2 V), F.card = m ∧
        IsChromaticEdgeStabilizing G (F : Set (Sym2 V))}.Nonempty := ⟨E.card, E, rfl, hE⟩
    rw [chromaticEdgeStability_eq_sInf_finset]
    exact Nat.sInf_mem hne

/-- For any finite simple graph `G ≠ ⊥`, `1 ≤ chromaticEdgeStability G`. -/
theorem chromaticEdgeStability_pos [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    1 ≤ chromaticEdgeStability G := by
  obtain ⟨F, hFcard, hF⟩ := exists_finset_isChromaticEdgeStabilizing_card_eq hG
  rw [← hFcard, Finset.one_le_card]
  refine Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  subst hemp
  have hEq := hF.2
  rw [Finset.coe_empty, deleteEdges_empty, chromaticNumber_eq_toNat_of_finite G] at hEq
  have hNat : G.chromaticNumber.toNat + 1 = G.chromaticNumber.toNat := by exact_mod_cast hEq
  omega

/-- Lower-bound criterion for `chromaticVertexStability` on a nonempty finite vertex type. -/
theorem le_chromaticVertexStability_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {m : ℕ} :
    m ≤ chromaticVertexStability G ↔
      ∀ S : Finset V, IsChromaticVertexStabilizing G (S : Set V) → m ≤ S.card := by
  refine ⟨fun hm S hS ↦ ?_, fun hall ↦
    let ⟨S, hc, hS⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G; hc ▸ hall S hS⟩
  have hmem : S.card ∈ {n : ℕ | ∃ U : Finset V, U.card = n ∧
      IsChromaticVertexStabilizing G (U : Set V)} := ⟨S, rfl, hS⟩
  rw [chromaticVertexStability_eq_sInf_finset] at hm; exact hm.trans (Nat.sInf_le hmem)

/-- Lower-bound criterion for `indepChromaticVertexStability` on a nonempty finite vertex type. -/
theorem le_indepChromaticVertexStability_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {m : ℕ} :
    m ≤ indepChromaticVertexStability G ↔
      ∀ S : Finset V, IsIndepChromaticVertexStabilizing G (S : Set V) → m ≤ S.card := by
  refine ⟨fun hm S hS ↦ ?_, fun hall ↦
    let ⟨S, hc, hS⟩ := exists_finset_isIndepChromaticVertexStabilizing_card_eq G; hc ▸ hall S hS⟩
  have hmem : S.card ∈ {n : ℕ | ∃ U : Finset V, U.card = n ∧
      IsIndepChromaticVertexStabilizing G (U : Set V)} := ⟨S, rfl, hS⟩
  rw [indepChromaticVertexStability_eq_sInf_finset] at hm; exact hm.trans (Nat.sInf_le hmem)

/-- Lower-bound criterion for `chromaticEdgeStability` on a finite graph `G ≠ ⊥`. -/
theorem le_chromaticEdgeStability_iff [Finite V] {G : SimpleGraph V} {m : ℕ} (hG : G ≠ ⊥) :
    m ≤ chromaticEdgeStability G ↔
      ∀ F : Finset (Sym2 V), IsChromaticEdgeStabilizing G (F : Set (Sym2 V)) → m ≤ F.card := by
  refine ⟨fun hm F hF ↦ ?_, fun hall ↦
    let ⟨F, hc, hF⟩ := exists_finset_isChromaticEdgeStabilizing_card_eq hG; hc ▸ hall F hF⟩
  have hmem : F.card ∈ {n : ℕ | ∃ D : Finset (Sym2 V), D.card = n ∧
      IsChromaticEdgeStabilizing G (D : Set (Sym2 V))} := ⟨F, rfl, hF⟩
  rw [chromaticEdgeStability_eq_sInf_finset] at hm; exact hm.trans (Nat.sInf_le hmem)

/-- For every finite simple graph `G`,
`chromaticVertexStability G ≤ indepChromaticVertexStability G`. -/
theorem chromaticVertexStability_le_indepChromaticVertexStability [Finite V] (G : SimpleGraph V) :
    chromaticVertexStability G ≤ indepChromaticVertexStability G := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · have h0 : G.chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
    have hemp : {k : ℕ | ∃ S : Finset V, S.card = k ∧
        IsChromaticVertexStabilizing G (S : Set V)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨S, _, hEq⟩ ↦ by
        rw [isChromaticVertexStabilizing_iff, h0] at hEq
        cases hc : (G.induce ((S : Set V)ᶜ)).chromaticNumber <;> rw [hc] at hEq <;> simp at hEq
    rw [chromaticVertexStability_eq_sInf_finset, hemp, Nat.sInf_empty]; exact Nat.zero_le _
  · obtain ⟨S, hScard, hS⟩ := exists_finset_isIndepChromaticVertexStabilizing_card_eq G
    have hmem : S.card ∈ {n : ℕ | ∃ U : Finset V, U.card = n ∧
        IsChromaticVertexStabilizing G (U : Set V)} := ⟨S, rfl, hS.isChromaticVertexStabilizing⟩
    rw [← hScard, chromaticVertexStability_eq_sInf_finset]; exact Nat.sInf_le hmem

/-- For every finite simple graph `G ≠ ⊥`,
`chromaticVertexStability G ≤ chromaticEdgeStability G`. -/
theorem chromaticVertexStability_le_chromaticEdgeStability [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) : chromaticVertexStability G ≤ chromaticEdgeStability G := by
  classical
  obtain ⟨F, hFcard, hF⟩ := exists_finset_isChromaticEdgeStabilizing_card_eq hG
  have hchi := chromaticNumber_eq_toNat_of_finite G
  set k := G.chromaticNumber.toNat
  obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr (edgeSet_eq_empty.not.mpr hG)
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have hk_ge : 2 ≤ k := by
      exact_mod_cast (hchi ▸ two_le_chromaticNumber_of_adj (G.mem_edgeSet.mp he₀) : (2 : ℕ∞) ≤ k)
    have hFcol : (G.deleteEdges (F : Set (Sym2 V))).Colorable (k - 1) :=
      colorable_of_chromaticNumber_add_one_eq (hF.2.trans hchi)
    let S : Finset V := F.image fun e ↦ e.out.1
    let f : G.induce ((S : Set V)ᶜ) →g G.deleteEdges (F : Set (Sym2 V)) :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy ↦ deleteEdges_adj.mpr ⟨hxy, fun hmem ↦ by
          have hout_S : s(x.1, y.1).out.1 ∈ S := Finset.mem_image_of_mem _ hmem
          exact (Sym2.mem_iff.mp (Sym2.out_fst_mem s(x.1, y.1))).elim
            (fun hEq ↦ x.2 (hEq ▸ hout_S)) (fun hEq ↦ y.2 (hEq ▸ hout_S))⟩ }
    calc chromaticVertexStability G
        ≤ S.card := chromaticVertexStability_le_card_of_colorable hchi (by omega) (hFcol.of_hom f)
      _ ≤ F.card := Finset.card_image_le
      _ = chromaticEdgeStability G := hFcard

/-- Color-class pigeonhole bound for `indepChromaticVertexStability`:
`indepChromaticVertexStability G * G.chromaticNumber.toNat ≤ Fintype.card V`. -/
theorem indepChromaticVertexStability_mul_toNat_chromaticNumber_le_card [Fintype V]
    (G : SimpleGraph V) :
    indepChromaticVertexStability G * G.chromaticNumber.toNat ≤ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · rw [chromaticNumber_eq_zero_of_isEmpty]; simp
  · have hchi := chromaticNumber_eq_toNat_of_finite G
    set k := G.chromaticNumber.toNat
    obtain ⟨C⟩ : G.Colorable k := (chromaticNumber_le_iff_colorable (n := k)).mp hchi.le
    have hsum : ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c) = Fintype.card V := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hclass : ∀ c : Fin k, indepChromaticVertexStability G ≤
        #(Finset.univ.filter fun v : V ↦ C v = c) := fun c ↦ by
      let Sc : Finset V := Finset.univ.filter fun v : V ↦ C v = c
      have hmem : Sc.card ∈ {n : ℕ | ∃ U : Finset V, U.card = n ∧
          IsIndepChromaticVertexStabilizing G (U : Set V)} :=
        ⟨Sc, rfl, isIndepChromaticVertexStabilizing_colorClass hchi C c Sc fun _ ↦ by simp [Sc]⟩
      rw [indepChromaticVertexStability_eq_sInf_finset]
      exact Nat.sInf_le hmem
    calc indepChromaticVertexStability G * k
        = ∑ _c : Fin k, indepChromaticVertexStability G := by simp [Nat.mul_comm]
      _ ≤ ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c) :=
          Finset.sum_le_sum fun c _ ↦ hclass c
      _ = Fintype.card V := hsum

/-- Color-class pigeonhole bound for `chromaticVertexStability`:
`chromaticVertexStability G * G.chromaticNumber.toNat ≤ Fintype.card V`. -/
theorem chromaticVertexStability_mul_toNat_chromaticNumber_le_card [Fintype V]
    (G : SimpleGraph V) :
    chromaticVertexStability G * G.chromaticNumber.toNat ≤ Fintype.card V :=
  (Nat.mul_le_mul_right _ (chromaticVertexStability_le_indepChromaticVertexStability G)).trans
    (indepChromaticVertexStability_mul_toNat_chromaticNumber_le_card G)

end FiniteBounds

/-! ### 3. Section 1 Concrete Benchmarks and Characterizations -/

section Benchmarks

variable {V : Type*}

private lemma colorable_pred_of_chromaticNumber_lt {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (hlt : H.chromaticNumber < (k : ℕ)) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe m =>
    have hm : m < k := by exact_mod_cast (hc ▸ hlt : (m : ℕ∞) < k)
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

/-- Every nonempty finite complete graph has independent chromatic vertex stability `1`. -/
theorem indepChromaticVertexStability_top [Finite V] [Nonempty V] :
    indepChromaticVertexStability (⊤ : SimpleGraph V) = 1 := by
  classical
  have := Fintype.ofFinite V; obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (indepChromaticVertexStability_pos ⊤)
  have hcol : (((⊤ : SimpleGraph V).induce (({v₀} : Finset V) : Set V)ᶜ)).Colorable
      (Fintype.card V - 1) := by
    rw [Finset.coe_singleton]
    exact colorable_pred_of_chromaticNumber_lt (isVertexCritical_top.2 v₀)
  simpa using indepChromaticVertexStability_le_card_of_colorable (G := (⊤ : SimpleGraph V))
    (S := {v₀}) chromaticNumber_top (Fintype.card_pos_iff.mpr ⟨v₀⟩) (by simp [isIndepSet_iff]) hcol

/-- Every nonempty finite complete graph has chromatic vertex stability `1`. -/
theorem chromaticVertexStability_top [Finite V] [Nonempty V] :
    chromaticVertexStability (⊤ : SimpleGraph V) = 1 :=
  le_antisymm ((chromaticVertexStability_le_indepChromaticVertexStability ⊤).trans
    indepChromaticVertexStability_top.le) (chromaticVertexStability_pos ⊤)

/-- Every nontrivial finite complete graph has chromatic edge stability `1`. -/
theorem chromaticEdgeStability_top [Finite V] [Nontrivial V] :
    chromaticEdgeStability (⊤ : SimpleGraph V) = 1 := by
  have := Fintype.ofFinite V; obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne_bot : (⊤ : SimpleGraph V) ≠ ⊥ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph V).Adj u v := huv; rw [h] at hadj; exact hadj
  refine le_antisymm ?_ (chromaticEdgeStability_pos hne_bot)
  have hcol : ((⊤ : SimpleGraph V).deleteEdges ({s(u, v)} : Finset (Sym2 V))).Colorable
      (Fintype.card V - 1) := by
    rw [Finset.coe_singleton]
    exact colorable_pred_of_chromaticNumber_lt
      (isEdgeChromaticCritical_top.2 s(u, v) ((⊤ : SimpleGraph V).mem_edgeSet.mpr huv))
  simpa using chromaticEdgeStability_le_card_of_colorable (G := (⊤ : SimpleGraph V))
    (F := {s(u, v)}) chromaticNumber_top (Nat.succ_le_of_lt Fintype.one_lt_card) hcol

/-- Every odd cycle `C_n` (`n ≥ 3`) has independent chromatic vertex stability `1`. -/
theorem indepChromaticVertexStability_cycleGraph_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    indepChromaticVertexStability (cycleGraph n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hvc := (isEdgeChromaticCritical_cycleGraph_odd hodd hn).isVertexCritical_of_forall_exists_adj
    fun v ↦ ⟨v + 1, TauCeti.cycleGraph_adj_add_one hn v⟩
  obtain ⟨_, hdel⟩ := isVertexCritical_succ_iff_colorable.mp hvc
  refine le_antisymm ?_ (indepChromaticVertexStability_pos (cycleGraph n))
  have hcol : ((cycleGraph n).induce (({(0 : Fin n)} : Finset (Fin n)) : Set (Fin n))ᶜ).Colorable
      (3 - 1) := by rw [Finset.coe_singleton]; exact hdel 0
  simpa using indepChromaticVertexStability_le_card_of_colorable hvc.1 (by omega)
    (by simp [isIndepSet_iff]) hcol

/-- Every odd cycle `C_n` (`n ≥ 3`) has chromatic vertex stability `1`. -/
theorem chromaticVertexStability_cycleGraph_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    chromaticVertexStability (cycleGraph n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  exact le_antisymm
    ((chromaticVertexStability_le_indepChromaticVertexStability (cycleGraph n)).trans
      (indepChromaticVertexStability_cycleGraph_odd hodd hn).le)
    (chromaticVertexStability_pos (cycleGraph n))

/-- Every odd cycle `C_n` (`n ≥ 3`) has chromatic edge stability `1`. -/
theorem chromaticEdgeStability_cycleGraph_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    chromaticEdgeStability (cycleGraph n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hadj01 : (cycleGraph n).Adj 0 1 := by simpa using TauCeti.cycleGraph_adj_add_one hn 0
  have hne_bot : cycleGraph n ≠ ⊥ := fun h ↦ by rw [h] at hadj01; exact hadj01
  have hec := isEdgeChromaticCritical_cycleGraph_odd hodd hn
  obtain ⟨_, hdel⟩ := isEdgeChromaticCritical_succ_iff_colorable.mp hec
  refine le_antisymm ?_ (chromaticEdgeStability_pos hne_bot)
  have hcol : ((cycleGraph n).deleteEdges ({s((0 : Fin n), 1)} : Finset (Sym2 (Fin n)))).Colorable
      (3 - 1) := by
    rw [Finset.coe_singleton]; exact hdel s(0, 1) ((cycleGraph n).mem_edgeSet.mpr hadj01)
  simpa using chromaticEdgeStability_le_card_of_colorable hec.1 (by omega) hcol

/-- For a finite graph `G` with `G.chromaticNumber = 3`, `chromaticVertexStability G` equals the
minimum cardinality of a vertex subset `X` whose removal leaves a bipartite induced subgraph. -/
theorem chromaticVertexStability_eq_sInf_isBipartite_of_chromaticNumber_eq_three [Finite V]
    {G : SimpleGraph V} (hchi : G.chromaticNumber = 3) :
    chromaticVertexStability G =
      sInf {k : ℕ | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsBipartite} := by
  have hchi3 : G.chromaticNumber = (3 : ℕ) := hchi
  have hneV : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    rw [chromaticNumber_eq_zero_of_isEmpty] at hchi; exact absurd hchi (by decide)
  obtain ⟨S, hScard, hS⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G
  have hSbip : (G.induce ((S : Set V)ᶜ)).IsBipartite :=
    colorable_of_chromaticNumber_add_one_eq (hS.trans hchi3)
  set B := {k : ℕ | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsBipartite}
  have hSmem : S.card ∈ B := ⟨S, rfl, hSbip⟩
  exact le_antisymm (le_csInf ⟨S.card, hSmem⟩ fun _ ⟨X, hX, hXbip⟩ ↦ hX ▸
    chromaticVertexStability_le_card_of_colorable hchi3 (by omega) hXbip)
    (hScard ▸ Nat.sInf_le hSmem)

end Benchmarks

end Papers.arxiv_2108_12994
