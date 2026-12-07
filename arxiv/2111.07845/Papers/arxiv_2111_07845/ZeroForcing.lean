module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, Ignacio M. Pelayo, "Metric dimension on sparse graphs and its applications to zero
   forcing sets", arXiv:2111.07845, https://arxiv.org/abs/2111.07845. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Zero Forcing Edge-Modification Bounds and Reversible Forcing Edges

Formalizes the sequential forcing chain API, the reversible forced-edge characterization, and the
single-edge variation bounds for the zero forcing number from Section 4.1 of Bousquet, Deschamps,
Parreau, and Pelayo (*Metric dimension on sparse graphs and its applications to zero forcing sets*,
`arXiv:2111.07845v2`). The open cycle-rank conjecture of Eroh, Kang, and Yi (``) is
imported downstream from `PaperLib.Combinatorics.SimpleGraph.CycleRankConjecture`.

## Main declarations

- **Forcing-sequence uniqueness and composition**:
  `Papers.arxiv_2111_07845.isForcingSeq_nodup_map_fst`,
  `Papers.arxiv_2111_07845.isForcingSeq_fst_eq_of_mem`,
  `Papers.arxiv_2111_07845.isForcingSeq_snd_eq_of_mem`,
  `Papers.arxiv_2111_07845.isForcingSeq_idx_eq_of_snd_eq`,
  `Papers.arxiv_2111_07845.isForcingSeq_idx_eq_of_fst_eq`,
  `Papers.arxiv_2111_07845.exists_lt_getElem_snd_of_mem_forcingPrefix`,
  `Papers.arxiv_2111_07845.isForcingSeq_append`.
- **Unused edges and reversible forced-edge criterion**:
  `Papers.arxiv_2111_07845.isForcingSeq_deleteEdges_of_not_mem`,
  `Papers.arxiv_2111_07845.isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq`,
  `Papers.arxiv_2111_07845.mem_forcingSeq_of_zeroForcingNumber_addEdge_lt`,
  `Papers.arxiv_2111_07845.isZeroForcingSet_deleteEdges_insert_of_mem`.
- **Single-edge deletion and addition bounds**:
  `Papers.arxiv_2111_07845.zeroForcingNumber_deleteEdges_singleton_le_add_one`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_le_deleteEdges_singleton_add_one`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_sub_one_le_deleteEdges_singleton`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_deleteEdges_singleton_bounds`.

## Source correspondence

Corresponds to `main.tex`:

- `` (Section 4.1):
  `Papers.arxiv_2111_07845.zeroForcingNumber_deleteEdges_singleton_le_add_one`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_le_deleteEdges_singleton_add_one`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_sub_one_le_deleteEdges_singleton`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_deleteEdges_singleton_bounds`.
- `` (Section 4.1):
  `Papers.arxiv_2111_07845.isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq`,
  `Papers.arxiv_2111_07845.mem_forcingSeq_of_zeroForcingNumber_addEdge_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Forcing-Sequence Uniqueness and Concatenation -/

section ForcingSequenceHelpers

private lemma getElem_inj_of_nodup_map {α β : Type*} {L : List α} {f : α → β}
    (hnd : (L.map f).Nodup) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (heq : f L[i] = f L[j]) : i = j :=
  Fin.val_eq_of_eq <| (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using heq)

private lemma mem_take_getElem_of_mem_map {α β : Type*} {L : List α} {f : α → β} {k : ℕ} {b : β}
    (hb : b ∈ (L.take k).map f) :
    ∃ j : ℕ, ∃ _ : j < min k L.length, f (L[j]'(by omega)) = b := by
  obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hb
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
  exact ⟨j, hj, rfl⟩

variable {V : Type*}

private lemma fst_eq_of_mem_nodup_snd {L : List (V × V)} (hnd : (L.map Prod.snd).Nodup)
    {a b v : V} (ha : (a, v) ∈ L) (hb : (b, v) ∈ L) : a = b := by
  obtain ⟨i₁, hi₁, hL₁⟩ := List.getElem_of_mem ha
  obtain ⟨i₂, hi₂, hL₂⟩ := List.getElem_of_mem hb
  have hieq := getElem_inj_of_nodup_map hnd hi₁ hi₂ (by simp [hL₁, hL₂])
  have hpair : L[i₁] = L[i₂] := by simp [hieq]
  rw [hL₁, hL₂] at hpair
  exact congrArg Prod.fst hpair

private lemma snd_eq_of_mem_nodup_fst {L : List (V × V)} (hnd : (L.map Prod.fst).Nodup)
    {u a b : V} (ha : (u, a) ∈ L) (hb : (u, b) ∈ L) : a = b := by
  obtain ⟨i₁, hi₁, hL₁⟩ := List.getElem_of_mem ha
  obtain ⟨i₂, hi₂, hL₂⟩ := List.getElem_of_mem hb
  have hieq := getElem_inj_of_nodup_map hnd hi₁ hi₂ (by simp [hL₁, hL₂])
  have hpair : L[i₁] = L[i₂] := by simp [hieq]
  rw [hL₁, hL₂] at hpair
  exact congrArg Prod.snd hpair

/-- Every vertex acts as the forcing vertex at most once along any forcing sequence `L`. -/
theorem isForcingSeq_nodup_map_fst {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) : (L.map Prod.fst).Nodup :=
  hL.isZGrundySeq_map_fst.nodup

/-- Each forced target vertex `v` in a forcing sequence `L` has a unique forcing predecessor. -/
theorem isForcingSeq_fst_eq_of_mem {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {a b v : V} (ha : (a, v) ∈ L) (hb : (b, v) ∈ L) : a = b :=
  fst_eq_of_mem_nodup_snd hL.nodup_map_snd ha hb

/-- Each forcing vertex `u` in a forcing sequence `L` forces at most one target vertex. -/
theorem isForcingSeq_snd_eq_of_mem {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {u a b : V} (ha : (u, a) ∈ L) (hb : (u, b) ∈ L) : a = b :=
  snd_eq_of_mem_nodup_fst (isForcingSeq_nodup_map_fst hL) ha hb

/-- Two steps of a forcing sequence `L` with the same forced target vertex occur at equal
indices. -/
theorem isForcingSeq_idx_eq_of_snd_eq {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (heq : (L[i]'hi).2 = (L[j]'hj).2) : i = j :=
  getElem_inj_of_nodup_map hL.nodup_map_snd hi hj heq

/-- Two steps of a forcing sequence `L` with the same forcing vertex occur at equal indices. -/
theorem isForcingSeq_idx_eq_of_fst_eq {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (heq : (L[i]'hi).1 = (L[j]'hj).1) : i = j :=
  getElem_inj_of_nodup_map (isForcingSeq_nodup_map_fst hL) hi hj heq

/-- Any vertex in `forcingPrefix B L k` outside the initial set `B` appears as the target of a step
strictly before `k`. -/
theorem exists_lt_getElem_snd_of_mem_forcingPrefix {B : Set V} {L : List (V × V)} {k : ℕ} {v : V}
    (hv : v ∈ forcingPrefix B L k) (hvB : v ∉ B) :
    ∃ j : ℕ, ∃ hj : j < L.length, j < k ∧ (L[j]'hj).2 = v := by
  obtain ⟨j, hj, hj_eq⟩ :=
    mem_take_getElem_of_mem_map (((mem_forcingPrefix _ _ _ _).mp hv).resolve_left hvB)
  exact ⟨j, hj.trans_le (Nat.min_le_right _ _), lt_of_lt_of_le hj (Nat.min_le_left _ _), hj_eq⟩

/-- Concatenating a forcing sequence `L₁` from `B` with a forcing sequence `L₂` from the vertices
colored after `L₁` produces a forcing sequence from `B`. -/
theorem isForcingSeq_append {G : SimpleGraph V} {B : Set V} {L₁ L₂ : List (V × V)}
    (h₁ : G.IsForcingSeq B L₁) (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    G.IsForcingSeq B (L₁ ++ L₂) := by
  rw [isForcingSeq_iff] at h₁ h₂ ⊢; intro i
  by_cases hi : i.1 < L₁.length
  · rw [show forcingPrefix B (L₁ ++ L₂) i.1 = forcingPrefix B L₁ i.1 by
      simp [forcingPrefix_def, List.take_append_of_le_length hi.le]]
    simpa [List.getElem_append_left hi] using h₁ ⟨i.1, hi⟩
  · have hlen : i.1 < L₁.length + L₂.length := List.length_append ▸ i.2
    rw [show forcingPrefix B (L₁ ++ L₂) i.1 =
        forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.1 - L₁.length) by
      ext v; simp only [mem_forcingPrefix, List.take_append, List.take_of_length_le
        (Nat.le_of_not_lt hi), List.map_append, List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
      tauto]
    simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h₂ ⟨i.1 - L₁.length, by omega⟩

end ForcingSequenceHelpers

/-! ### 2. Unused Forcing Edges, Reversible Forced Edges, and Edge Variation Bounds -/

section EdgeModification

variable {V : Type*}

private lemma subset_iterate_zeroForcingStep (G : SimpleGraph V) (B : Set V) (k : ℕ) :
    B ⊆ (G.zeroForcingStep)^[k] B := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (G.subset_zeroForcingStep _)

/-- A forcing sequence `L` of `G` from `B` that contains neither `(u, v)` nor `(v, u)` remains a
valid forcing sequence in `G.deleteEdges {s(u, v)}`. -/
theorem isForcingSeq_deleteEdges_of_not_mem {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {u v : V}
    (huv : (u, v) ∉ L) (hvu : (v, u) ∉ L) :
    (G.deleteEdges {s(u, v)}).IsForcingSeq B L := by
  rw [isForcingSeq_iff] at hL ⊢
  intro i
  have hfi := (zeroForces_iff _ _ _ _).mp (hL i)
  refine (zeroForces_iff _ _ _ _).mpr ⟨hfi.1, hfi.2.1, deleteEdges_adj.mpr ⟨hfi.2.2.1, fun hmem ↦
    ?_⟩, fun w haw hwP ↦ hfi.2.2.2 w (deleteEdges_adj.mp haw).1 hwP⟩
  have hmemL : L[i] ∈ L := List.getElem_mem i.2
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpair : L[i] = (u, v) := Prod.ext h1 h2; exact huv (hpair ▸ hmemL)
  · have hpair : L[i] = (v, u) := Prod.ext h1 h2; exact hvu (hpair ▸ hmemL)

/-- If a complete forcing sequence `L` of `G` from `B` never uses `(u, v)` or `(v, u)`, then `B` is
also a zero forcing set of `G.deleteEdges {s(u, v)}`. -/
theorem isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L)
    (huniv : B ∪ {w | w ∈ L.map Prod.snd} = Set.univ) {u v : V}
    (huv : (u, v) ∉ L) (hvu : (v, u) ∉ L) :
    (G.deleteEdges {s(u, v)}).IsZeroForcingSet B :=
  isZeroForcingSet_of_isForcingSeq (isForcingSeq_deleteEdges_of_not_mem hL huv hvu) huniv

/-- **Reversible forced-edge criterion**: if `u ≠ v`, `¬ G.Adj u v`, and adding the edge `uv`
strictly decreases the zero forcing number, then in every complete forcing sequence `L` of
`G ⊔ SimpleGraph.edge u v` starting from a minimum zero forcing set `B`, either `u` forces `v` or
`v` forces `u`. -/
theorem mem_forcingSeq_of_zeroForcingNumber_addEdge_lt {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (hadj : ¬G.Adj u v)
    (hlt : (G ⊔ SimpleGraph.edge u v).zeroForcingNumber < G.zeroForcingNumber)
    {B : Set V} (hcard : B.ncard = (G ⊔ SimpleGraph.edge u v).zeroForcingNumber)
    {L : List (V × V)} (hL : (G ⊔ SimpleGraph.edge u v).IsForcingSeq B L)
    (huniv : B ∪ {w | w ∈ L.map Prod.snd} = Set.univ) :
    (u, v) ∈ L ∨ (v, u) ∈ L := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨huv, hvu⟩
  have hdel : (G ⊔ SimpleGraph.edge u v).deleteEdges {s(u, v)} = G := by
    rw [← edgeSet_inj, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne hne]; ext; simp [hadj]
  have hzf : G.IsZeroForcingSet B :=
    hdel ▸ isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq hL huniv huv hvu
  have hle : G.zeroForcingNumber ≤ B.ncard := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
  omega

private lemma forcingPrefix_subset_iterate_deleteEdges_insert {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {u v : V} (huv : (u, v) ∈ L) :
    ∀ k ≤ L.length,
      forcingPrefix B L k ⊆ ((G.deleteEdges {s(u, v)}).zeroForcingStep)^[k] (insert v B) := by
  intro k hk
  induction k with
  | zero => rw [forcingPrefix_zero, Function.iterate_zero_apply]; exact Set.subset_insert v B
  | succ k ih =>
    have hklt : k < L.length := hk
    set G' := G.deleteEdges {s(u, v)}
    set C := (G'.zeroForcingStep)^[k] (insert v B)
    have hprev : forcingPrefix B L k ⊆ C := ih hklt.le
    rw [Function.iterate_succ_apply']
    intro z hz
    rcases (mem_forcingPrefix _ _ _ _).mp hz with hzB | hzL
    · exact G'.subset_zeroForcingStep C (hprev (Or.inl hzB))
    · rw [List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton,
        List.mem_append, List.mem_singleton] at hzL
      rcases hzL with hpre | rfl
      · exact G'.subset_zeroForcingStep C (hprev (Or.inr hpre))
      · by_cases hyC : L[k].2 ∈ C
        · exact G'.subset_zeroForcingStep C hyC
        have hyne : L[k].2 ≠ v := fun hy ↦
          hyC (subset_iterate_zeroForcingStep G' (insert v B) k (hy ▸ Set.mem_insert v B))
        have hfk := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL ⟨k, hklt⟩)
        have hne_edge : s(L[k].1, L[k].2) ≠ s(u, v) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, hy_v⟩ | ⟨hx_v, hy_u⟩
          · exact hyne hy_v
          · obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem huv
            have hfi := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL ⟨i, hi⟩)
            have hu_i : u ∈ forcingPrefix B L i := by simpa [hi_eq] using hfi.1
            have hv_i : v ∉ forcingPrefix B L i := by simpa [hi_eq] using hfi.2.1
            have hik : i < k := by
              by_contra hnot
              exact hv_i (forcingPrefix_mono B L (Nat.le_of_not_lt hnot)
                (by simpa [hx_v] using hfk.1))
            have hu_not_k : u ∉ forcingPrefix B L k := by simpa [hy_u] using hfk.2.1
            exact hu_not_k (forcingPrefix_mono B L hik.le hu_i)
        exact (mem_zeroForcingStep _ _ _).mpr <| Or.inr ⟨L[k].1, (zeroForces_iff _ _ _ _).mpr
          ⟨hprev hfk.1, hyC, deleteEdges_adj.mpr ⟨hfk.2.2.1, hne_edge⟩, fun w haw hwC ↦
            hfk.2.2.2 w (deleteEdges_adj.mp haw).1 fun hwP ↦ hwC (hprev hwP)⟩⟩

/-- If `u` forces `v` along a complete forcing sequence `L` of `G` starting from `B`, then
`insert v B` is a zero forcing set of `G.deleteEdges {s(u, v)}`. -/
theorem isZeroForcingSet_deleteEdges_insert_of_mem {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L)
    (huniv : B ∪ {w | w ∈ L.map Prod.snd} = Set.univ) {u v : V} (huv : (u, v) ∈ L) :
    (G.deleteEdges {s(u, v)}).IsZeroForcingSet (insert v B) := by
  rw [isZeroForcingSet_iff]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← huniv, ← forcingPrefix_of_length_le B L le_rfl]
  exact (forcingPrefix_subset_iterate_deleteEdges_insert hL huv L.length le_rfl).trans
    (Set.subset_iUnion (fun n ↦ ((G.deleteEdges {s(u, v)}).zeroForcingStep)^[n] (insert v B))
      L.length)

/-- **Edge deletion upper bound** (Edholm et al., 2012): deleting a single edge from a finite
simple graph `G` increases its zero forcing number by at most `1`. -/
theorem zeroForcingNumber_deleteEdges_singleton_le_add_one [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
    by_cases huv : (u, v) ∈ L
    · exact ((G.deleteEdges {s(u, v)}).zeroForcingNumber_le_of_isZeroForcingSet
        (isZeroForcingSet_deleteEdges_insert_of_mem hL huniv huv)).trans
        ((Set.ncard_insert_le v B).trans (by omega))
    · by_cases hvu : (v, u) ∈ L
      · have hzf := isZeroForcingSet_deleteEdges_insert_of_mem hL huniv hvu
        rw [Sym2.eq_swap] at hzf
        exact ((G.deleteEdges {s(u, v)}).zeroForcingNumber_le_of_isZeroForcingSet hzf).trans
          ((Set.ncard_insert_le u B).trans (by omega))
      · exact ((G.deleteEdges {s(u, v)}).zeroForcingNumber_le_of_isZeroForcingSet
          (isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq hL huniv huv hvu)).trans (by omega)

private lemma forcingPrefix_subset_iterate_addEdge_insert {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} {u v : V} (hL : (G.deleteEdges {s(u, v)}).IsForcingSeq B L)
    (hpref : ∀ k ≤ L.length, v ∈ forcingPrefix B L k → u ∈ forcingPrefix B L k) :
    ∀ k ≤ L.length, forcingPrefix B L k ⊆ (G.zeroForcingStep)^[k] (insert v B) := by
  intro k hk
  induction k with
  | zero => rw [forcingPrefix_zero, Function.iterate_zero_apply]; exact Set.subset_insert v B
  | succ k ih =>
    have hklt : k < L.length := hk
    set C := (G.zeroForcingStep)^[k] (insert v B)
    have hprev : forcingPrefix B L k ⊆ C := ih hklt.le
    rw [Function.iterate_succ_apply']
    intro z hz
    rcases (mem_forcingPrefix _ _ _ _).mp hz with hzB | hzL
    · exact G.subset_zeroForcingStep C (hprev (Or.inl hzB))
    · rw [List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton,
        List.mem_append, List.mem_singleton] at hzL
      rcases hzL with hpre | rfl
      · exact G.subset_zeroForcingStep C (hprev (Or.inr hpre))
      · by_cases hyC : L[k].2 ∈ C
        · exact G.subset_zeroForcingStep C hyC
        have hfk := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL ⟨k, hklt⟩)
        refine (mem_zeroForcingStep _ _ _).mpr <| Or.inr ⟨L[k].1, (zeroForces_iff _ _ _ _).mpr
          ⟨hprev hfk.1, hyC, (deleteEdges_adj.mp hfk.2.2.1).1, fun w haw hwC ↦ ?_⟩⟩
        by_cases hsw : s(L[k].1, w) = s(u, v)
        · rcases Sym2.eq_iff.mp hsw with ⟨_, hw_v⟩ | ⟨hx_v, hw_u⟩
          · exact absurd (subset_iterate_zeroForcingStep G (insert v B) k
              (hw_v ▸ Set.mem_insert v B)) hwC
          · exact absurd (hprev (hw_u ▸ hpref k hklt.le (hx_v ▸ hfk.1))) hwC
        · exact hfk.2.2.2 w (deleteEdges_adj.mpr ⟨haw, hsw⟩) fun hwP ↦ hwC (hprev hwP)

private lemma exists_ordered_forcing_pair {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) (huniv : B ∪ {w | w ∈ L.map Prod.snd} = Set.univ)
    (u v : V) :
    (∀ k ≤ L.length, v ∈ forcingPrefix B L k → u ∈ forcingPrefix B L k) ∨
      (∀ k ≤ L.length, u ∈ forcingPrefix B L k → v ∈ forcingPrefix B L k) := by
  by_cases huB : u ∈ B
  · exact Or.inl fun _ _ _ ↦ Or.inl huB
  by_cases hvB : v ∈ B
  · exact Or.inr fun _ _ _ ↦ Or.inl hvB
  have hmemL : ∀ z, z ∉ B → ∃ i : ℕ, ∃ hi : i < L.length, (L[i]'hi).2 = z := fun z hzB ↦ by
    obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp ((huniv ▸ Set.mem_univ z).resolve_left hzB)
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hp
    exact ⟨i, hi, by simpa [hi_eq] using hp_eq⟩
  obtain ⟨iu, hiu, hiu_eq⟩ := hmemL u huB
  obtain ⟨iv, hiv, hiv_eq⟩ := hmemL v hvB
  have hordered : ∀ (a b : V) (ia ib : ℕ) (hia : ia < L.length) (hib : ib < L.length),
      (L[ia]'hia).2 = a → (L[ib]'hib).2 = b → b ∉ B → ia ≤ ib →
      ∀ k ≤ L.length, b ∈ forcingPrefix B L k → a ∈ forcingPrefix B L k := by
    intro a b ia ib hia hib ha_eq hb_eq hbB hle k hk hbmem
    obtain ⟨j, hjlt, hj_lt_k, hj_eq⟩ := exists_lt_getElem_snd_of_mem_forcingPrefix hbmem hbB
    have hj_eq_ib := isForcingSeq_idx_eq_of_snd_eq hL hjlt hib (hj_eq.trans hb_eq.symm)
    rw [mem_forcingPrefix]
    exact Or.inr (List.mem_map.mpr
      ⟨L[ia], List.mem_take_iff_getElem.mpr ⟨ia, lt_min (by omega) hia, rfl⟩, ha_eq⟩)
  rcases le_total iu iv with hle | hle
  · exact Or.inl (hordered u v iu iv hiu hiv hiu_eq hiv_eq hvB hle)
  · exact Or.inr (hordered v u iv iu hiv hiu hiv_eq hiu_eq huB hle)

/-- **Edge deletion lower bound** (Edholm et al., 2012): deleting a single edge from a finite
simple graph `G` decreases its zero forcing number by at most `1`, so
`G.zeroForcingNumber ≤ (G.deleteEdges {e}).zeroForcingNumber + 1`. -/
theorem zeroForcingNumber_le_deleteEdges_singleton_add_one [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    G.zeroForcingNumber ≤ (G.deleteEdges {e}).zeroForcingNumber + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨B, hB, hBcard⟩ := (G.deleteEdges {s(u, v)}).exists_isZeroForcingSet_ncard_eq
    obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
    have hfinish : ∀ {a b : V},
        (∀ k ≤ L.length, b ∈ forcingPrefix B L k → a ∈ forcingPrefix B L k) →
        (G.deleteEdges {s(a, b)}).IsForcingSeq B L → G.IsZeroForcingSet (insert b B) := by
      intro a b hpref hL'
      rw [isZeroForcingSet_iff]
      refine Set.eq_univ_of_univ_subset ?_
      rw [← huniv, ← forcingPrefix_of_length_le B L le_rfl]
      exact (forcingPrefix_subset_iterate_addEdge_insert hL' hpref L.length le_rfl).trans
        (Set.subset_iUnion (fun n ↦ (G.zeroForcingStep)^[n] (insert b B)) L.length)
    rcases exists_ordered_forcing_pair hL huniv u v with hpref | hpref
    · exact (G.zeroForcingNumber_le_of_isZeroForcingSet (hfinish hpref hL)).trans
        ((Set.ncard_insert_le v B).trans (by omega))
    · have hL' : (G.deleteEdges {s(v, u)}).IsForcingSeq B L := by rwa [Sym2.eq_swap]
      exact (G.zeroForcingNumber_le_of_isZeroForcingSet (hfinish hpref hL')).trans
        ((Set.ncard_insert_le u B).trans (by omega))

/-- Subtraction form of the single-edge deletion lower bound:
`G.zeroForcingNumber - 1 ≤ (G.deleteEdges {e}).zeroForcingNumber`. -/
theorem zeroForcingNumber_sub_one_le_deleteEdges_singleton [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    G.zeroForcingNumber - 1 ≤ (G.deleteEdges {e}).zeroForcingNumber := by
  have h := zeroForcingNumber_le_deleteEdges_singleton_add_one G e; omega

/-- **Two-sided single-edge variation bounds for zero forcing** (Edholm et al., 2012):
`G.zeroForcingNumber - 1 ≤ (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber + 1`. -/
theorem zeroForcingNumber_deleteEdges_singleton_bounds [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    G.zeroForcingNumber - 1 ≤ (G.deleteEdges {e}).zeroForcingNumber ∧
      (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber + 1 :=
  ⟨zeroForcingNumber_sub_one_le_deleteEdges_singleton G e,
    zeroForcingNumber_deleteEdges_singleton_le_add_one G e⟩

end EdgeModification

end Papers.arxiv_2111_07845
