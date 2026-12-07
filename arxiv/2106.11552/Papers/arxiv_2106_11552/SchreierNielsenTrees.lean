module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11552.NielsenSystems
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.Combinatorics.Graph.Stallings.Basis
public import TauCeti.Combinatorics.Graph.Stallings.Core
public import TauCeti.Combinatorics.Graph.Stallings.Coset.Basic
import Mathlib.Combinatorics.Quiver.Arborescence
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Combinatorics.Quiver.Prefunctor
import TauCeti.Combinatorics.Quiver.Symmetric
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Geodesic Spanning Trees and Schreier–Nielsen Bases

Formalizes the geometric construction of Nielsen bases from Section 4 of Darbinyan, Grigorchuk,
and Shaikh (`arXiv:2106.11552v2`):

1. Existence of a geodesic spanning tree `IsGeodesicSpanningTree` rooted at any vertex of a
   connected Serre graph (`exists_geodesic_spanningTree`).
2. Every geodesic spanning tree of a folded Stallings graph produces a Nielsen generating system
   (`isNielsenSystem_of_isGeodesicSpanningTree`) and a free basis (`geodesicFreeGroupBasis`).
3. Every subgroup `H ≤ FreeGroup α` admits a geodesic-tree Nielsen basis via its extended core
   `H.subgroupGraph`, whose generating set coincides with the generating set from extending that
   tree across the hanging branches of `H.cosetGraph` (`exists_nielsenBasis_of_subgroup`).
4. **Formalization Note #4**: An explicit 3-vertex folded core Stallings graph with a
   non-geodesic spanning tree whose Schreier basis fails `HasNielsenProperty₁`
   (`erratum_non_geodesic_tree_not_nielsen`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_11552

open FreeGroup TauCeti

/-! ### Geodesic Spanning Trees of Serre Graphs -/

section GeodesicSpanningTree

open SerreGraph

/-- A spanning tree `T` of `Γ` is **geodesic** with respect to `r : Γ.V` if for every vertex
`v`, the unique tree path `T.path r v` has minimum length among all paths from `r` to `v`. -/
def IsGeodesicSpanningTree {Γ : SerreGraph} (T : Γ.SpanningTree) (r : Γ.V) : Prop :=
  ∀ (v : Γ.V) (p : Γ.Path r v), (T.path r v).length ≤ p.length

/-- Definitional formula for `IsGeodesicSpanningTree`. -/
theorem isGeodesicSpanningTree_def {Γ : SerreGraph} (T : Γ.SpanningTree) (r : Γ.V) :
    IsGeodesicSpanningTree T r = ∀ (v : Γ.V) (p : Γ.Path r v), (T.path r v).length ≤ p.length :=
  by rfl

@[simp]
theorem isGeodesicSpanningTree_iff {Γ : SerreGraph} (T : Γ.SpanningTree) (r : Γ.V) :
    IsGeodesicSpanningTree T r ↔ ∀ (v : Γ.V) (p : Γ.Path r v), (T.path r v).length ≤ p.length :=
  by rfl

theorem IsGeodesicSpanningTree.length_path_le {Γ : SerreGraph} {T : Γ.SpanningTree} {r : Γ.V}
    (hT : IsGeodesicSpanningTree T r) {v : Γ.V} (p : Γ.Path r v) :
    (T.path r v).length ≤ p.length :=
  (isGeodesicSpanningTree_iff T r).mp hT v p

theorem IsGeodesicSpanningTree.length_path_tgt_le {Γ : SerreGraph} {T : Γ.SpanningTree} {r : Γ.V}
    (hT : IsGeodesicSpanningTree T r) (e : Γ.E) :
    (T.path r (Γ.tgt e)).length ≤ (T.path r (Γ.src e)).length + 1 := by
  have h := hT.length_path_le ((T.path r (Γ.src e)).cons (Γ.dart e))
  rwa [Quiver.Path.length_cons] at h

theorem IsGeodesicSpanningTree.length_path_src_le {Γ : SerreGraph} {T : Γ.SpanningTree} {r : Γ.V}
    (hT : IsGeodesicSpanningTree T r) (e : Γ.E) :
    (T.path r (Γ.src e)).length ≤ (T.path r (Γ.tgt e)).length + 1 := by
  have h := hT.length_path_tgt_le (Γ.rev e)
  rw [Γ.tgt_rev, Γ.src_rev] at h
  exact h

private lemma geodesicSubtree_ht_succ {Γ : SerreGraph} (r : Γ.V)
    (rc : @Quiver.RootedConnected Γ.V Γ.toQuiver r) {a b : Γ.V}
    {f : @Quiver.Hom Γ.V Γ.toQuiver a b}
    (hf : f ∈ @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc a b) :
    (@Quiver.shortestPath Γ.V Γ.toQuiver r rc a).length + 1 =
      (@Quiver.shortestPath Γ.V Γ.toQuiver r rc b).length := by
  obtain ⟨p, hp⟩ := hf
  have hle1 : (@Quiver.shortestPath Γ.V Γ.toQuiver r rc b).length ≤
      (@Quiver.shortestPath Γ.V Γ.toQuiver r rc a).length + 1 := by
    simpa [Quiver.Path.length_cons] using
      @Quiver.shortest_path_spec Γ.V Γ.toQuiver r rc b
        ((@Quiver.shortestPath Γ.V Γ.toQuiver r rc a).cons f)
  have hle2 : (@Quiver.shortestPath Γ.V Γ.toQuiver r rc a).length ≤ p.length :=
    @Quiver.shortest_path_spec Γ.V Γ.toQuiver r rc a p
  have hp_len : (@Quiver.shortestPath Γ.V Γ.toQuiver r rc b).length = p.length + 1 := by
    simpa [Quiver.Path.length_cons] using congrArg Quiver.Path.length hp
  omega

private lemma geodesicSubtree_ht_path {Γ : SerreGraph} (r : Γ.V)
    (rc : @Quiver.RootedConnected Γ.V Γ.toQuiver r) {a b : Γ.V} (p : Γ.Path a b)
    (hp : ∀ d ∈ Path.darts Γ p,
      Γ.dart d ∈ @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc (Γ.src d) (Γ.tgt d)) :
    (@Quiver.shortestPath Γ.V Γ.toQuiver r rc a).length + p.length =
      (@Quiver.shortestPath Γ.V Γ.toQuiver r rc b).length := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    have hstep := geodesicSubtree_ht_succ r rc (hp e.1 (by simp))
    have ih' := ih fun d hd ↦ hp d (by simp [hd])
    rw [e.2.1, e.2.2] at hstep
    rw [Quiver.Path.length_cons]
    omega

private lemma geodesicSubtree_no_up_down {Γ : SerreGraph} (r : Γ.V)
    (rc : @Quiver.RootedConnected Γ.V Γ.toQuiver r) {a b c : Γ.V}
    (e : @Quiver.Hom Γ.V Γ.toQuiver a b) (f : @Quiver.Hom Γ.V Γ.toQuiver b c)
    (he : e ∈ @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc a b)
    (hf : Quiver.reverse f ∈ @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc c b) :
    f.1 = Γ.rev e.1 := by
  obtain ⟨pe, hpe⟩ := he
  obtain ⟨pf, hpf⟩ := hf
  have heq : pe.cons e = pf.cons (Quiver.reverse f) := hpe.symm.trans hpf
  have ha : a = c := by cases heq; rfl
  subst ha
  cases heq
  rw [Γ.reverse_val, Γ.rev_rev]

private lemma dart_mem_geodesic_rev_iff {Γ : SerreGraph} (gs : WideSubquiver Γ.V) (e : Γ.E) :
    (Γ.dart (Γ.rev e) ∈ gs (Γ.src (Γ.rev e)) (Γ.tgt (Γ.rev e)) ∨
      Quiver.reverse (Γ.dart (Γ.rev e)) ∈ gs (Γ.tgt (Γ.rev e)) (Γ.src (Γ.rev e))) ↔
    (Γ.dart e ∈ gs (Γ.src e) (Γ.tgt e) ∨
      Quiver.reverse (Γ.dart e) ∈ gs (Γ.tgt e) (Γ.src e)) := by
  have hmem_cast : ∀ {a b a' b' : Γ.V} (ha : a = a') (hb : b = b')
      (u : @Quiver.Hom Γ.V Γ.toQuiver a b) (v : @Quiver.Hom Γ.V Γ.toQuiver a' b'),
      u.1 = v.1 → (u ∈ gs a b ↔ v ∈ gs a' b') := by
    intro a b a' b' ha hb u v huv
    subst ha hb
    have : u = v := Subtype.ext huv
    subst this
    rfl
  have h₁ := hmem_cast (Γ.src_rev e) (Γ.tgt_rev e) (Γ.dart (Γ.rev e))
    (Quiver.reverse (Γ.dart e)) (by rw [Γ.dart_val, Γ.reverse_val, Γ.dart_val])
  have h₂ := hmem_cast (Γ.tgt_rev e) (Γ.src_rev e) (Quiver.reverse (Γ.dart (Γ.rev e)))
    (Γ.dart e) (by rw [Γ.reverse_val, Γ.dart_val, Γ.rev_rev, Γ.dart_val])
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (h₁.mp h)) (fun h ↦ Or.inl (h₂.mp h)),
    fun h ↦ h.elim (fun h ↦ Or.inr (h₂.mpr h)) (fun h ↦ Or.inl (h₁.mpr h))⟩

private def ofV {Γ : SerreGraph} (gs : WideSubquiver Γ.V) (x : Γ.V) :
    WideSubquiver.toType Γ.V gs := x

private def geodesicHom (Γ : SerreGraph) (gs : WideSubquiver Γ.V) :
    (WideSubquiver.toType Γ.V gs) ⥤q Γ.V where
  obj x := x
  map e := e.1

private lemma geodesicHom_obj_ofV (Γ : SerreGraph) (gs : WideSubquiver Γ.V) (x : Γ.V) :
    (geodesicHom Γ gs).obj (ofV gs x) = x := rfl

private lemma geodesicHom_map_val (Γ : SerreGraph) (gs : WideSubquiver Γ.V)
    {a b : WideSubquiver.toType Γ.V gs} (e : a ⟶ b) : ((geodesicHom Γ gs).map e).1 = e.1.1 := rfl

private lemma path_cast_cons {U : Type*} [Quiver U] {a b c a' b' c' : U}
    (p : Quiver.Path a b) (e : b ⟶ c) (ha : a = a') (hb : b = b') (hc : c = c') :
    (p.cons e).cast ha hc = (p.cast ha hb).cons (e.cast hb hc) := by
  subst ha hb hc; rfl

private lemma hom_cast_val {Γ : SerreGraph} {a b a' b' : Γ.V}
    (e : @Quiver.Hom Γ.V Γ.toQuiver a b) (ha : a = a') (hb : b = b') :
    (e.cast ha hb).1 = e.1 := by
  subst ha hb; rfl

private lemma geodesicHom_map_mem (Γ : SerreGraph) (gs : WideSubquiver Γ.V)
    {x : WideSubquiver.toType Γ.V gs} {y : Γ.V} (g : x ⟶ ofV gs y) :
    ((geodesicHom Γ gs).map g).cast rfl (geodesicHom_obj_ofV Γ gs y) ∈
      gs ((geodesicHom Γ gs).obj x) y := by
  dsimp [geodesicHom, ofV]
  exact Subtype.ext (hom_cast_val _ _ _) ▸ g.2

private lemma darts_geodesicHom {Γ : SerreGraph} (gs : WideSubquiver Γ.V)
    {a b : WideSubquiver.toType Γ.V gs} (q : @Quiver.Path _ _ a b) (d : Γ.E)
    (hd : d ∈ Path.darts Γ ((geodesicHom Γ gs).mapPath q)) :
    Γ.dart d ∈ gs (Γ.src d) (Γ.tgt d) := by
  induction q with
  | nil =>
    rw [Prefunctor.mapPath_nil, Path.darts_nil] at hd
    simp at hd
  | @cons b c q f ih =>
    rw [Prefunctor.mapPath_cons, Path.darts_cons, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact ih hd
    · rw [geodesicHom_map_val] at hd
      subst hd
      obtain ⟨⟨e, he1, he2⟩, hf⟩ := f
      dsimp only at he1 he2 hf ⊢
      subst he1 he2
      convert hf using 1
      exact Subtype.ext (Γ.dart_val e)

private lemma isReduced_geodesicHom {Γ : SerreGraph} (r : Γ.V)
    (rc : @Quiver.RootedConnected Γ.V Γ.toQuiver r)
    {a b : WideSubquiver.toType Γ.V (@Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc)}
    (q : @Quiver.Path _ _ a b) :
    Path.IsReduced Γ
      ((geodesicHom Γ (@Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc)).mapPath q) := by
  let gs := @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc
  let ht : Γ.V → ℕ := fun v ↦ (@Quiver.shortestPath Γ.V Γ.toQuiver r rc v).length
  have hgs_ht : ∀ {x y : Γ.V} {f : @Quiver.Hom Γ.V Γ.toQuiver x y}, f ∈ gs x y →
      ht x + 1 = ht y := fun hf ↦ geodesicSubtree_ht_succ r rc hf
  induction q with
  | nil => rw [Prefunctor.mapPath_nil]; exact Path.isReduced_nil Γ _
  | @cons b c q f ih =>
    cases q with
    | nil =>
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
      exact Path.isReduced_toPath Γ _
    | @cons mid b q' g =>
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons, Path.isReduced_cons_cons]
      refine ⟨?_, ?_⟩
      · rwa [← Prefunctor.mapPath_cons]
      · intro hrev
        rw [geodesicHom_map_val, geodesicHom_map_val] at hrev
        have hg := hgs_ht g.2
        have hf := hgs_ht f.2
        have h1 : Γ.tgt g.1.1 = Γ.src f.1.1 := g.1.2.2.trans f.1.2.1.symm
        have h2 : Γ.src g.1.1 = Γ.tgt f.1.1 := by rw [hrev, Γ.tgt_rev]
        have heq1 : ht (Γ.src g.1.1) + 1 = ht (Γ.tgt g.1.1) := by
          obtain ⟨g', rfl, rfl⟩ := g.1; exact hg
        have heq2 : ht (Γ.src f.1.1) + 1 = ht (Γ.tgt f.1.1) := by
          obtain ⟨f', rfl, rfl⟩ := f.1; exact hf
        rw [h1, h2] at heq1
        omega

private lemma isAcyclic_geodesicDarts (Γ : SerreGraph) (r : Γ.V)
    (rc : @Quiver.RootedConnected Γ.V Γ.toQuiver r) :
    let gs : WideSubquiver Γ.V := @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc
    let D : Set Γ.E := { e : Γ.E |
      Γ.dart e ∈ gs (Γ.src e) (Γ.tgt e) ∨
        (Quiver.reverse (Γ.dart e)) ∈ gs (Γ.tgt e) (Γ.src e) }
    ∀ (hD_rev : ∀ e ∈ D, Γ.rev e ∈ D), (Γ.restrict D hD_rev).IsAcyclic := by
  intro gs D hD_rev
  have hgs_of_dart : ∀ {a b : Γ.V} (f : @Quiver.Hom Γ.V Γ.toQuiver a b),
      Γ.dart f.1 ∈ gs (Γ.src f.1) (Γ.tgt f.1) → f ∈ gs a b := by
    intro a b f hf
    obtain ⟨f', rfl, rfl⟩ := f
    convert hf using 1
    exact Subtype.ext (Γ.dart_val f').symm
  have hgs_rev_of_dart : ∀ {a b : Γ.V} (f : @Quiver.Hom Γ.V Γ.toQuiver a b),
      Quiver.reverse (Γ.dart f.1) ∈ gs (Γ.tgt f.1) (Γ.src f.1) →
      Quiver.reverse f ∈ gs b a := by
    intro a b f hf
    obtain ⟨f', rfl, rfl⟩ := f
    convert hf using 1
    exact Subtype.ext (by rw [Γ.reverse_val, Γ.reverse_val, Γ.dart_val])
  have hvshape : ∀ {a b : Γ.V} (p : Γ.Path a b),
      Path.IsReduced Γ p → (∀ d ∈ Path.darts Γ p, d ∈ D) →
      ∃ (m : WideSubquiver.toType Γ.V gs)
        (q₁ : @Quiver.Path _ _ m (ofV gs a)) (q₂ : @Quiver.Path _ _ m (ofV gs b)),
        p = (((geodesicHom Γ gs).mapPath q₁).reverse.comp
          ((geodesicHom Γ gs).mapPath q₂)).cast
            (geodesicHom_obj_ofV Γ gs a) (geodesicHom_obj_ofV Γ gs b) := by
    intro a b p hp hpD
    induction p with
    | nil =>
      refine ⟨ofV gs a, .nil, .nil, ?_⟩
      rw [Prefunctor.mapPath_nil]
      dsimp only [Quiver.Path.reverse]
      rw [Quiver.Path.nil_comp, Quiver.Path.cast_nil]
    | @cons b' c p' e ih =>
      obtain ⟨m, q₁, q₂, hp'⟩ := ih (hp.of_cons Γ) fun d hd ↦ hpD d (by simp [hd])
      rcases hpD e.1 (by simp) with he_up | he_down
      · let e' : @Quiver.Hom (WideSubquiver.toType Γ.V gs) _ (ofV gs b') (ofV gs c) :=
          ⟨e, hgs_of_dart e he_up⟩
        refine ⟨m, q₁, q₂.cons e', ?_⟩
        rw [Prefunctor.mapPath_cons, Quiver.Path.comp_cons,
          path_cast_cons _ _ (geodesicHom_obj_ofV Γ gs a) (geodesicHom_obj_ofV Γ gs b')
            (geodesicHom_obj_ofV Γ gs c), ← hp']
        congr 1
      · cases q₂ with
        | nil =>
          let f : @Quiver.Hom (WideSubquiver.toType Γ.V gs) _ (ofV gs c) (ofV gs b') :=
            ⟨Quiver.reverse e, hgs_rev_of_dart e he_down⟩
          refine ⟨ofV gs c, f.toPath.comp q₁, .nil, ?_⟩
          rw [Prefunctor.mapPath_nil, Quiver.Path.comp_nil] at hp'
          rw [Prefunctor.mapPath_nil, Quiver.Path.comp_nil, Prefunctor.mapPath_comp,
            Prefunctor.mapPath_toPath, Quiver.Path.reverse_comp, Quiver.Path.reverse_toPath,
            Quiver.Path.comp_toPath_eq_cons,
            path_cast_cons _ _ (geodesicHom_obj_ofV Γ gs a) (geodesicHom_obj_ofV Γ gs b')
              (geodesicHom_obj_ofV Γ gs c), ← hp']
          congr 1
          apply Subtype.ext
          have hrev_val : f.1.1 = Γ.rev e.1 := by dsimp only [f]; exact Γ.reverse_val e
          rw [hom_cast_val, Γ.reverse_val, geodesicHom_map_val, hrev_val, Γ.rev_rev]
        | @cons mid _ q₂' g =>
          exfalso
          let g' : @Quiver.Hom Γ.V Γ.toQuiver ((geodesicHom Γ gs).obj mid) b' :=
            ((geodesicHom Γ gs).map g).cast rfl (geodesicHom_obj_ofV Γ gs b')
          have hrev := geodesicSubtree_no_up_down r rc g' e
            (geodesicHom_map_mem Γ gs g) (hgs_rev_of_dart e he_down)
          rw [Prefunctor.mapPath_cons, Quiver.Path.comp_cons,
            path_cast_cons _ _ (geodesicHom_obj_ofV Γ gs a)
              (rfl : (geodesicHom Γ gs).obj mid = (geodesicHom Γ gs).obj mid)
              (geodesicHom_obj_ofV Γ gs b')] at hp'
          rw [hp'] at hp
          exact ((Path.isReduced_cons_cons Γ _ g' e).mp hp).2 hrev
  rw [Γ.isAcyclic_restrict_iff D hD_rev]
  intro u p hp hpD
  obtain ⟨m, q₁, q₂, hp_eq⟩ := hvshape p hp hpD
  let arb : Quiver.Arborescence (WideSubquiver.toType Γ.V gs) :=
    @Quiver.geodesicArborescence Γ.V Γ.toQuiver r rc
  let q₀ : @Quiver.Path _ _ arb.root m := (arb.uniquePath m).default
  have hq : q₁ = q₂ :=
    Quiver.Path.comp_inj_right.mp
      (((arb.uniquePath (ofV gs u)).uniq (q₀.comp q₁)).trans
        ((arb.uniquePath (ofV gs u)).uniq (q₀.comp q₂)).symm)
  subst hq
  have hred_mid : Path.IsReduced Γ
      (((geodesicHom Γ gs).mapPath q₁).reverse.comp ((geodesicHom Γ gs).mapPath q₁)) := by
    rw [hp_eq, Path.isReduced_cast] at hp
    exact hp
  have hnil_mid := Path.Homotopic.eq_of_isReduced Γ
    (Path.Homotopic.reverse_comp Γ ((geodesicHom Γ gs).mapPath q₁))
    hred_mid (Path.isReduced_nil Γ _)
  rw [hp_eq, hnil_mid, Quiver.Path.cast_nil]

/-- Every connected Serre graph admits a geodesic spanning tree rooted at `r`. -/
theorem exists_geodesic_spanningTree (Γ : SerreGraph) (hΓ : Γ.Connected) (r : Γ.V) :
    ∃ T : Γ.SpanningTree, IsGeodesicSpanningTree T r := by
  let rc : @Quiver.RootedConnected Γ.V Γ.toQuiver r :=
    ⟨fun v ↦ (Γ.preconnected_iff.mp ((Γ.connected_iff.mp hΓ).2)) r v⟩
  let sp : ∀ b : Γ.V, @Quiver.Path Γ.V Γ.toQuiver r b := @Quiver.shortestPath Γ.V Γ.toQuiver r rc
  let hsp_spec : ∀ {a : Γ.V} (p : @Quiver.Path Γ.V Γ.toQuiver r a), (sp a).length ≤ p.length :=
    fun p ↦ @Quiver.shortest_path_spec Γ.V Γ.toQuiver r rc _ p
  let gs : WideSubquiver Γ.V := @Quiver.geodesicSubtree Γ.V Γ.toQuiver r rc
  let D : Set Γ.E := { e : Γ.E |
    Γ.dart e ∈ gs (Γ.src e) (Γ.tgt e) ∨
      (Quiver.reverse (Γ.dart e)) ∈ gs (Γ.tgt e) (Γ.src e) }
  have hD_rev : ∀ e ∈ D, Γ.rev e ∈ D := fun e he ↦ (dart_mem_geodesic_rev_iff gs e).mpr he
  let arb : Quiver.Arborescence (WideSubquiver.toType Γ.V gs) :=
    @Quiver.geodesicArborescence Γ.V Γ.toQuiver r rc
  have hroot : (geodesicHom Γ gs).obj arb.root = r := rfl
  have hconn_res : (Γ.restrict D hD_rev).Connected := by
    rw [connected_iff]
    refine ⟨((connected_iff Γ).mp hΓ).1, (Γ.preconnected_restrict_iff D hD_rev).mpr ?_⟩
    intro a b
    let qa_raw := (arb.uniquePath (ofV gs a)).default
    let qb_raw := (arb.uniquePath (ofV gs b)).default
    let qa : Γ.Path r a := ((geodesicHom Γ gs).mapPath qa_raw).cast hroot
      (geodesicHom_obj_ofV Γ gs a)
    let qb : Γ.Path r b := ((geodesicHom Γ gs).mapPath qb_raw).cast hroot
      (geodesicHom_obj_ofV Γ gs b)
    refine ⟨qa.reverse.comp qb, fun e he ↦ ?_⟩
    simp only [Path.darts_comp, Path.darts_reverse, List.mem_append, List.mem_map,
      List.mem_reverse] at he
    rcases he with ⟨d, hd, rfl⟩ | he
    · rw [Path.darts_cast] at hd
      exact hD_rev d (Or.inl (darts_geodesicHom gs qa_raw d hd))
    · rw [Path.darts_cast] at he
      exact Or.inl (darts_geodesicHom gs qb_raw e he)
  let T : Γ.SpanningTree :=
    { darts := D
      rev_mem := hD_rev
      isTree := (isTree_iff _).mpr ⟨hconn_res, isAcyclic_geodesicDarts Γ r rc hD_rev⟩ }
  refine ⟨T, fun v p ↦ ?_⟩
  let qv_raw := (arb.uniquePath (ofV gs v)).default
  let qv : Γ.Path r v := ((geodesicHom Γ gs).mapPath qv_raw).cast hroot
    (geodesicHom_obj_ofV Γ gs v)
  have hqv_darts : ∀ e ∈ Path.darts Γ qv, Γ.dart e ∈ gs (Γ.src e) (Γ.tgt e) := fun e he ↦
    darts_geodesicHom gs qv_raw e (by rwa [Path.darts_cast] at he)
  have hqv_red : Path.IsReduced Γ qv :=
    (Path.isReduced_cast Γ _ _ _).mpr (isReduced_geodesicHom r rc qv_raw)
  have hT_eq : qv = T.path r v := T.eq_path hqv_red fun e he ↦ Or.inl (hqv_darts e he)
  rw [← hT_eq]
  have hup_len := geodesicSubtree_ht_path r rc qv hqv_darts
  have hht_root : (sp r).length = 0 := Nat.eq_zero_of_le_zero (hsp_spec Quiver.Path.nil)
  have hle_sp : (sp v).length ≤ p.length := hsp_spec p
  dsimp only [sp] at hht_root hle_sp
  omega

end GeodesicSpanningTree

/-! ### Geodesic Spanning Trees Yield Nielsen Systems -/

section GeodesicNielsen

open SerreGraph

private noncomputable def treeLoopPath {Γ : SerreGraph} (T : Γ.SpanningTree) (r : Γ.V) (e : Γ.E) :
    Γ.Path r r :=
  ((T.path r (Γ.src e)).cons (Γ.dart e)).comp (T.path (Γ.tgt e) r)

private lemma isReduced_treeLoopPath {Γ : SerreGraph} (T : Γ.SpanningTree) (r : Γ.V)
    {e : Γ.E} (he : e ∉ T.darts) :
    Path.IsReduced Γ (treeLoopPath T r e) := by
  rw [treeLoopPath, Path.isReduced_comp_iff]
  refine ⟨?_, T.isReduced_path (Γ.tgt e) r, ?_⟩
  · cases hp : T.path r (Γ.src e) with
    | nil => exact Path.isReduced_toPath Γ (Γ.dart e)
    | cons p' f =>
      rw [Path.isReduced_cons_cons]
      refine ⟨?_, fun hrev ↦ ?_⟩
      · simpa [hp] using T.isReduced_path r (Γ.src e)
      · have hfT : f.1 ∈ T.darts := by
          apply T.mem_of_mem_darts_path
          rw [hp]
          simp
        rw [Γ.dart_val] at hrev
        exact he (hrev ▸ T.rev_mem f.1 hfT)
  · intro a ha b hb hrev
    have hae : a = e := by
      rw [Path.darts_cons, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      exact ha.symm.trans (Γ.dart_val e)
    subst hae
    have hbT : b ∈ T.darts :=
      T.mem_of_mem_darts_path (List.mem_of_mem_head? (Option.mem_def.mp hb))
    exact he (by rw [← Γ.rev_rev a, ← hrev]; exact T.rev_mem b hbT)

private lemma read_treeLoopPath {α : Type*} (S : TauCeti.StallingsGraph α)
    (T : S.graph.SpanningTree) (r : S.graph.V) (e : S.graph.E) :
    S.read (treeLoopPath T r e) = S.treeLoopWord T r e := by
  rw [treeLoopPath, S.treeLoopWord_eq, S.read_comp, S.read_cons, S.graph.dart_val]

private lemma length_word {α : Type*} (S : TauCeti.StallingsGraph α)
    {a b : S.graph.V} (p : S.graph.Path a b) :
    (S.word p).length = p.length := by
  induction p with
  | nil => simp [S.word_nil]
  | cons p e ih =>
    rw [S.word_cons, List.length_append, List.length_singleton, ih, Quiver.Path.length_cons]

private lemma word_eq_map_darts {α : Type*} (S : TauCeti.StallingsGraph α)
    {a b : S.graph.V} (p : S.graph.Path a b) :
    S.word p = (Path.darts S.graph p).map S.label := by
  induction p with
  | nil => simp [S.word_nil, Path.darts_nil]
  | cons p e ih => rw [S.word_cons, Path.darts_cons, List.map_append, List.map_singleton, ih]

private lemma path_darts_eq_of_word_eq {α : Type*} {S : TauCeti.StallingsGraph α}
    (hS : S.IsFolded) {a b c : S.graph.V} (p : S.graph.Path a b) (q : S.graph.Path a c)
    (h : S.word p = S.word q) :
    Path.darts S.graph p = Path.darts S.graph q := by
  obtain rfl := hS.eq_tgt_of_word_eq S p q h
  exact congrArg (Path.darts S.graph) (hS.path_eq_of_word_eq S p q h)

private lemma exists_prefix_path_of_le_length {α : Type*} (S : TauCeti.StallingsGraph α)
    {a b : S.graph.V} (p : S.graph.Path a b) (m : ℕ) (hm : m ≤ p.length) :
    ∃ (v : S.graph.V) (q : S.graph.Path a v),
      q.length = m ∧ S.word q = (S.word p).take m ∧
        ∀ d ∈ Path.darts S.graph q, d ∈ Path.darts S.graph p := by
  induction p with
  | nil =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    exact ⟨a, .nil, rfl, by simp [S.word_nil], by simp⟩
  | @cons b c p' e ih =>
    rw [Quiver.Path.length_cons] at hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · refine ⟨c, p'.cons e, rfl, ?_, fun _ h ↦ h⟩
      have hlen : (S.word (p'.cons e)).length = p'.length + 1 := by
        rw [length_word, Quiver.Path.length_cons]
      rw [← hlen, List.take_length]
    · obtain ⟨v, q, hlen, hword, hdarts⟩ := ih (Nat.lt_succ_iff.mp hlt)
      refine ⟨v, q, hlen, ?_, fun d hd ↦ ?_⟩
      · rw [S.word_cons, List.take_append_of_le_length (by rw [length_word]; omega), hword]
      · simp only [Path.darts_cons, List.mem_append]
        exact Or.inl (hdarts d hd)

private lemma norm_treeLoopWord {α : Type*} [DecidableEq α] (S : TauCeti.StallingsGraph α)
    (hS : S.IsFolded) (T : S.graph.SpanningTree) (r : S.graph.V) {e : S.graph.E}
    (he : e ∉ T.darts) :
    FreeGroup.norm (S.treeLoopWord T r e) =
      (T.path r (S.graph.src e)).length + 1 + (T.path r (S.graph.tgt e)).length := by
  have hred := isReduced_treeLoopPath T r he
  have hword : (S.treeLoopWord T r e).toWord = S.word (treeLoopPath T r e) := by
    rw [← read_treeLoopPath]
    exact hS.toWord_read_eq_word S _ hred
  have hnorm : FreeGroup.norm (S.treeLoopWord T r e) = (S.treeLoopWord T r e).toWord.length := rfl
  rw [hnorm, hword, length_word, treeLoopPath, Quiver.Path.length_comp,
    Quiver.Path.length_cons, ← T.reverse_path r (S.graph.tgt e), Quiver.Path.length_reverse]

private lemma lcp_treeLoopWord_le_min_aux {α : Type*} [DecidableEq α]
    (S : TauCeti.StallingsGraph α) (hS : S.IsFolded) (T : S.graph.SpanningTree)
    (r : S.graph.V) {d₁ d₂ : S.graph.E} (hd₁ : d₁ ∉ T.darts) (hd₂ : d₂ ∉ T.darts)
    (hne : d₁ ≠ d₂)
    (hle : (T.path r (S.graph.src d₁)).length ≤ (T.path r (S.graph.src d₂)).length) :
    FreeGroup.lcp (S.treeLoopWord T r d₁) (S.treeLoopWord T r d₂) ≤
      (T.path r (S.graph.src d₁)).length := by
  by_contra hlt
  have hk_le : (T.path r (S.graph.src d₁)).length + 1 ≤
      FreeGroup.lcp (S.treeLoopWord T r d₁) (S.treeLoopWord T r d₂) := by omega
  obtain ⟨_, _, htake⟩ := FreeGroup.le_lcp_iff.mp hk_le
  have hword₁ : (S.treeLoopWord T r d₁).toWord = S.word (treeLoopPath T r d₁) := by
    rw [← read_treeLoopPath]
    exact hS.toWord_read_eq_word S _ (isReduced_treeLoopPath T r hd₁)
  have hword₂ : (S.treeLoopWord T r d₂).toWord = S.word (treeLoopPath T r d₂) := by
    rw [← read_treeLoopPath]
    exact hS.toWord_read_eq_word S _ (isReduced_treeLoopPath T r hd₂)
  rw [hword₁, hword₂] at htake
  set p₁ := (T.path r (S.graph.src d₁)).cons (S.graph.dart d₁)
  have htake_lhs : (S.word (treeLoopPath T r d₁)).take
      ((T.path r (S.graph.src d₁)).length + 1) = S.word p₁ := by
    rw [treeLoopPath, S.word_comp]
    have hlen₁ : (S.word p₁).length = (T.path r (S.graph.src d₁)).length + 1 := by
      rw [length_word, Quiver.Path.length_cons]
    rw [← hlen₁, List.take_append_of_le_length le_rfl, List.take_length]
  rw [htake_lhs] at htake
  rcases Nat.eq_or_lt_of_le hle with heq | hlt_src
  · set p₂ := (T.path r (S.graph.src d₂)).cons (S.graph.dart d₂)
    have htake_rhs : (S.word (treeLoopPath T r d₂)).take
        ((T.path r (S.graph.src d₁)).length + 1) = S.word p₂ := by
      rw [heq, treeLoopPath, S.word_comp]
      have hlen₂ : (S.word p₂).length = (T.path r (S.graph.src d₂)).length + 1 := by
        rw [length_word, Quiver.Path.length_cons]
      rw [← hlen₂, List.take_append_of_le_length le_rfl, List.take_length]
    rw [htake_rhs] at htake
    have hdarts := path_darts_eq_of_word_eq hS p₁ p₂ htake
    have hlast : (Path.darts S.graph p₁).getLast? = (Path.darts S.graph p₂).getLast? :=
      congrArg List.getLast? hdarts
    simp only [p₁, p₂, Path.darts_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, S.graph.dart_val, Option.some.injEq] at hlast
    exact hne hlast
  · have hm_le : (T.path r (S.graph.src d₁)).length + 1 ≤ (T.path r (S.graph.src d₂)).length := by
      omega
    obtain ⟨v, q₂, -, hq₂_word, hq₂_darts⟩ :=
      exists_prefix_path_of_le_length S (T.path r (S.graph.src d₂)) _ hm_le
    have htake_rhs : (S.word (treeLoopPath T r d₂)).take
        ((T.path r (S.graph.src d₁)).length + 1) = S.word q₂ := by
      rw [treeLoopPath, S.word_comp, S.word_cons, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [length_word]; exact hm_le)]
      exact hq₂_word.symm
    rw [htake_rhs] at htake
    have hdarts := path_darts_eq_of_word_eq hS p₁ q₂ htake
    have hd₁_mem : d₁ ∈ Path.darts S.graph q₂ := by
      rw [← hdarts]
      simp [p₁]
    exact hd₁ (T.mem_of_mem_darts_path (hq₂_darts d₁ hd₁_mem))

private lemma lcp_treeLoopWord_le_min {α : Type*} [DecidableEq α]
    (S : TauCeti.StallingsGraph α) (hS : S.IsFolded) (T : S.graph.SpanningTree)
    (r : S.graph.V) {d₁ d₂ : S.graph.E} (hd₁ : d₁ ∉ T.darts) (hd₂ : d₂ ∉ T.darts)
    (hne : d₁ ≠ d₂) :
    FreeGroup.lcp (S.treeLoopWord T r d₁) (S.treeLoopWord T r d₂) ≤
      min (T.path r (S.graph.src d₁)).length (T.path r (S.graph.src d₂)).length := by
  rcases le_total (T.path r (S.graph.src d₁)).length (T.path r (S.graph.src d₂)).length with
    hle | hle
  · exact le_min (lcp_treeLoopWord_le_min_aux S hS T r hd₁ hd₂ hne hle)
      ((lcp_treeLoopWord_le_min_aux S hS T r hd₁ hd₂ hne hle).trans hle)
  · rw [FreeGroup.lcp_comm]
    exact le_min ((lcp_treeLoopWord_le_min_aux S hS T r hd₂ hd₁ hne.symm hle).trans hle)
      (lcp_treeLoopWord_le_min_aux S hS T r hd₂ hd₁ hne.symm hle)

theorem mem_symmSet_range_treeLoopWord_iff {α : Type*} (S : TauCeti.StallingsGraph α)
    (T : S.graph.SpanningTree) (r : S.graph.V) {O : Set S.graph.E}
    (hO : S.graph.IsOrientation O) {u : FreeGroup α} :
    u ∈ symmSet (Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T r e.1) ↔
      ∃ e : S.graph.E, e ∉ T.darts ∧ u = S.treeLoopWord T r e := by
  rw [mem_symmSet_iff]
  constructor
  · rintro (⟨e, rfl⟩ | ⟨e, he⟩)
    · exact ⟨e.1, e.2.2, rfl⟩
    · refine ⟨S.graph.rev e.1, fun hrev ↦ e.2.2 ?_, ?_⟩
      · simpa only [S.graph.rev_rev] using T.rev_mem _ hrev
      · dsimp only at he
        rw [S.treeLoopWord_rev, he, inv_inv]
  · rintro ⟨e, heT, rfl⟩
    by_cases heO : e ∈ O
    · exact Or.inl ⟨⟨e, heO, heT⟩, rfl⟩
    · refine Or.inr ⟨⟨S.graph.rev e, (hO.mem_rev_iff _ e).mpr heO, fun hrev ↦ heT ?_⟩, ?_⟩
      · simpa only [S.graph.rev_rev] using T.rev_mem _ hrev
      · simp

/-- If `T` is a geodesic spanning tree of a folded Stallings graph `S` rooted at `r`, then the
Schreier generating set `{S.treeLoopWord T r e | e ∈ O \ T.darts}` is a Nielsen system. -/
theorem isNielsenSystem_range_treeLoopWord_of_isGeodesicSpanningTree {α : Type*} [DecidableEq α]
    (S : TauCeti.StallingsGraph α) (hS : S.IsFolded) (T : S.graph.SpanningTree) (r : S.graph.V)
    (hgeo : IsGeodesicSpanningTree T r) {O : Set S.graph.E} (hO : S.graph.IsOrientation O) :
    IsNielsenSystem (Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T r e.1) := by
  rw [isNielsenSystem_iff, hasNielsenProperty₁_iff, hasNielsenProperty₂_iff]
  have h1 : (1 : FreeGroup α) ∉
      Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T r e.1 := by
    rintro ⟨e, he⟩
    dsimp only at he
    have hnorm := norm_treeLoopWord S hS T r e.2.2
    rw [he, FreeGroup.norm_one] at hnorm
    omega
  have hlcp_pair : ∀ {d₁ d₂ : S.graph.E}, d₁ ∉ T.darts → d₂ ∉ T.darts →
      S.treeLoopWord T r d₁ ≠ (S.treeLoopWord T r d₂)⁻¹ →
      FreeGroup.lcp (S.treeLoopWord T r d₁)⁻¹ (S.treeLoopWord T r d₂) ≤
        min (T.path r (S.graph.tgt d₁)).length (T.path r (S.graph.src d₂)).length := by
    intro d₁ d₂ hd₁ hd₂ hne_inv
    have hd₁_rev : S.graph.rev d₁ ∉ T.darts := fun h ↦
      hd₁ (by simpa only [S.graph.rev_rev] using T.rev_mem _ h)
    have hne : S.graph.rev d₁ ≠ d₂ := by
      intro h
      apply hne_inv
      rw [← h, S.treeLoopWord_rev, inv_inv]
    rw [← S.treeLoopWord_rev]
    have h := lcp_treeLoopWord_le_min S hS T r hd₁_rev hd₂ hne
    rwa [S.graph.src_rev] at h
  refine ⟨⟨h1, fun u hu v hv huv ↦ ?_⟩, fun u hu v hv w hw huv hvw ↦ ?_⟩
  · obtain ⟨e₁, he₁T, rfl⟩ := (mem_symmSet_range_treeLoopWord_iff S T r hO).mp hu
    obtain ⟨e₂, he₂T, rfl⟩ := (mem_symmSet_range_treeLoopWord_iff S T r hO).mp hv
    have hlcp := hlcp_pair he₁T he₂T huv
    have hnu := norm_treeLoopWord S hS T r he₁T
    have hnv := norm_treeLoopWord S hS T r he₂T
    have hR₁ := hgeo.length_path_tgt_le e₁
    have hL₂ := hgeo.length_path_src_le e₂
    have hmul := FreeGroup.norm_inv_mul_add_two_mul_lcp
      (S.treeLoopWord T r e₁)⁻¹ (S.treeLoopWord T r e₂)
    simp only [inv_inv, FreeGroup.norm_inv_eq] at hmul
    omega
  · obtain ⟨e₁, he₁T, rfl⟩ := (mem_symmSet_range_treeLoopWord_iff S T r hO).mp hu
    obtain ⟨e₂, he₂T, rfl⟩ := (mem_symmSet_range_treeLoopWord_iff S T r hO).mp hv
    obtain ⟨e₃, he₃T, rfl⟩ := (mem_symmSet_range_treeLoopWord_iff S T r hO).mp hw
    have hlcp₁ := hlcp_pair he₁T he₂T huv
    have hlcp₂ := hlcp_pair he₂T he₃T hvw
    have hnv := norm_treeLoopWord S hS T r he₂T
    have hsum_lt :
        FreeGroup.lcp (S.treeLoopWord T r e₁)⁻¹ (S.treeLoopWord T r e₂) +
          FreeGroup.lcp (S.treeLoopWord T r e₂)⁻¹ (S.treeLoopWord T r e₃) <
        FreeGroup.norm (S.treeLoopWord T r e₂) := by omega
    have hmul := (norm_mul_mul_of_lcp_add_lt hsum_lt).2
    omega

/-- Specialization of `isNielsenSystem_range_treeLoopWord_of_isGeodesicSpanningTree` at `S.base`.
-/
theorem isNielsenSystem_of_isGeodesicSpanningTree {α : Type*} [DecidableEq α]
    (S : TauCeti.StallingsGraph α) (hS : S.IsFolded) (T : S.graph.SpanningTree)
    (hgeo : IsGeodesicSpanningTree T S.base) {O : Set S.graph.E} (hO : S.graph.IsOrientation O) :
    IsNielsenSystem (Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T S.base e.1) :=
  isNielsenSystem_range_treeLoopWord_of_isGeodesicSpanningTree S hS T S.base hgeo hO

theorem treeLoopWord_injective_of_isFolded {α : Type*} (S : TauCeti.StallingsGraph α)
    (hS : S.IsFolded) (T : S.graph.SpanningTree) (r : S.graph.V) {O : Set S.graph.E}
    (hO : S.graph.IsOrientation O) :
    Function.Injective (fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T r e.1) := by
  intro i j hij
  have hinj := S.lift_treeLoopWord_injective T r hS hO
  apply FreeGroup.of_injective
  apply hinj
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  exact hij

theorem treeLoopWord_ne_inv_of_isFolded {α : Type*} (S : TauCeti.StallingsGraph α)
    (hS : S.IsFolded) (T : S.graph.SpanningTree) (r : S.graph.V) {O : Set S.graph.E}
    (hO : S.graph.IsOrientation O) (i j : ↥(O \ T.darts)) :
    S.treeLoopWord T r i.1 ≠ (S.treeLoopWord T r j.1)⁻¹ := by
  classical
  intro hij
  have hinj := S.lift_treeLoopWord_injective T r hS hO
  have heq : FreeGroup.of i = (FreeGroup.of j)⁻¹ := by
    apply hinj
    rw [MonoidHom.map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hij
  have hw := congrArg FreeGroup.toWord heq
  simp [FreeGroup.toWord_inv, FreeGroup.invRev] at hw

/-- A geodesic spanning tree `T` of a folded Stallings graph `S` rooted at `r` gives a free
basis `FreeGroupBasis ↥(O \ T.darts) (S.subgroup r)` whose elements form a Nielsen system. -/
noncomputable def geodesicFreeGroupBasis {α : Type*} [DecidableEq α]
    (S : TauCeti.StallingsGraph α) (hS : S.IsFolded) (T : S.graph.SpanningTree) (r : S.graph.V)
    (hgeo : IsGeodesicSpanningTree T r) {O : Set S.graph.E} (hO : S.graph.IsOrientation O) :
    FreeGroupBasis ↥(O \ T.darts) (S.subgroup r) :=
  FreeGroupBasis.ofRepr
    ((MulEquiv.subgroupCongr
        (by rw [← FreeGroup.range_lift, S.range_lift_treeLoopWord T r hO])).symm.trans
      (freeGroupBasisOfNielsen
        (isNielsenSystem_range_treeLoopWord_of_isGeodesicSpanningTree S hS T r hgeo hO)
        (fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T r e.1)
        (fun e ↦ ⟨e, rfl⟩)
        (treeLoopWord_injective_of_isFolded S hS T r hO)
        (treeLoopWord_ne_inv_of_isFolded S hS T r hO)).repr)

@[simp]
theorem geodesicFreeGroupBasis_apply {α : Type*} [DecidableEq α]
    (S : TauCeti.StallingsGraph α) (hS : S.IsFolded) (T : S.graph.SpanningTree) (r : S.graph.V)
    (hgeo : IsGeodesicSpanningTree T r) {O : Set S.graph.E} (hO : S.graph.IsOrientation O)
    (e : ↥(O \ T.darts)) :
    (geodesicFreeGroupBasis S hS T r hgeo hO e : FreeGroup α) = S.treeLoopWord T r e.1 := by
  change ((geodesicFreeGroupBasis S hS T r hgeo hO).repr.symm (FreeGroup.of e) : FreeGroup α) =
    S.treeLoopWord T r e.1
  simp only [geodesicFreeGroupBasis, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.subgroupCongr_apply]
  change ((freeGroupBasisOfNielsen
      (isNielsenSystem_range_treeLoopWord_of_isGeodesicSpanningTree S hS T r hgeo hO)
      (fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T r e.1)
      (fun e ↦ ⟨e, rfl⟩)
      (treeLoopWord_injective_of_isFolded S hS T r hO)
      (treeLoopWord_ne_inv_of_isFolded S hS T r hO) e : FreeGroup α)) =
    S.treeLoopWord T r e.1
  exact freeGroupBasisOfNielsen_apply _ _ _ _ _ e

end GeodesicNielsen

/-! ### Hanging-Branch Coincidence (`S = S'`) and Subgroup Nielsen Bases -/

section HangingBranchCoincidence

open SerreGraph

/-- Every dart outside a spanning tree lies on a reduced based loop, hence in `Γ.coreDarts r`. -/
theorem mem_coreDarts_of_notMem_spanningTree {Γ : SerreGraph} (T : Γ.SpanningTree) (r : Γ.V)
    {e : Γ.E} (he : e ∉ T.darts) : e ∈ Γ.coreDarts r :=
  (Γ.mem_coreDarts_iff r e).mpr ⟨treeLoopPath T r e, isReduced_treeLoopPath T r he, by
    simp [treeLoopPath]⟩

private lemma mem_darts_reduce_comp_of_notMem {Γ : SerreGraph} {S : Set Γ.E}
    (hS : ∀ d ∈ S, Γ.rev d ∈ S) {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c)
    (hp : Path.IsReduced Γ p) (hq : ∀ d ∈ Path.darts Γ q, d ∈ S) {e : Γ.E}
    (he : e ∈ Path.darts Γ p) (heS : e ∉ S) :
    e ∈ Path.darts Γ (Path.reduce Γ (p.comp q)) := by
  induction q with
  | nil =>
    rw [Quiver.Path.comp_nil, Path.reduce_eq_self_of_isReduced Γ p hp]
    exact he
  | @cons b' c' q' f ih =>
    have hq' : ∀ d ∈ Path.darts Γ q', d ∈ S := fun d hd ↦ hq d (by simp [hd])
    have hfS : f.1 ∈ S := hq f.1 (by simp)
    have hih := ih hq'
    have hred_eq : Path.reduce Γ (p.comp (q'.cons f)) =
        Path.reduce Γ ((Path.reduce Γ (p.comp q')).cons f) := by
      rw [Quiver.Path.comp_cons, ← Quiver.Path.comp_toPath_eq_cons,
        ← Quiver.Path.comp_toPath_eq_cons, Path.reduce_comp_reduce_left]
    rw [hred_eq]
    set r' := Path.reduce Γ (p.comp q')
    have hr'_red : Path.IsReduced Γ r' := Path.isReduced_reduce Γ (p.comp q')
    by_cases hrf : Path.IsReduced Γ (r'.cons f)
    · rw [Path.reduce_cons_of_isReduced Γ r' f
        (by rwa [Path.reduce_eq_self_of_isReduced Γ r' hr'_red]),
        Path.reduce_eq_self_of_isReduced Γ r' hr'_red]
      simp [hih]
    · cases hr_eq : r' with
      | nil => exact False.elim (hrf (by rw [hr_eq]; exact Path.isReduced_toPath Γ f))
      | @cons mid _ r'' g =>
        have hrev : f.1 = Γ.rev g.1 := by
          by_contra hne
          exact hrf (by
            rw [hr_eq, Path.isReduced_cons_cons]
            exact ⟨by simpa [hr_eq] using hr'_red, hne⟩)
        have hmid : mid = c' := by
          calc mid = Γ.src g.1 := g.2.1.symm
            _ = Γ.src (Γ.rev f.1) := by rw [hrev, Γ.rev_rev]
            _ = Γ.tgt f.1 := Γ.src_rev f.1
            _ = c' := f.2.2
        subst hmid
        have hgr : g = Quiver.reverse f := by
          apply Subtype.ext
          rw [Γ.reverse_val, hrev, Γ.rev_rev]
        have hr_red_eq : Path.reduce Γ r' = r''.cons (Quiver.reverse f) := by
          rw [Path.reduce_eq_self_of_isReduced Γ r' hr'_red, hr_eq, hgr]
        rw [← hr_eq, Path.reduce_cons_of_reduce_eq_cons_reverse Γ r' r'' f hr_red_eq]
        rw [hr_eq, Path.darts_cons, List.mem_append, List.mem_singleton] at hih
        rcases hih with hih | rfl
        · exact hih
        · exact False.elim (heS (by simpa [hrev] using hS f.1 hfS))

private lemma darts_subset_coreDarts_of_isReduced_to_coreVertices {Γ : SerreGraph} {r v : Γ.V}
    (hv : v ∈ Γ.coreVertices r) {p : Γ.Path r v} (hp : Path.IsReduced Γ p) :
    ∀ e ∈ Path.darts Γ p, e ∈ Γ.coreDarts r := by
  intro e he
  by_contra he_not
  rcases (Γ.mem_coreVertices_iff r v).mp hv with hvr | ⟨d, hd, hdv⟩
  · exact he_not ((Γ.mem_coreDarts_iff r e).mpr
      ⟨p.cast rfl hvr, (Path.isReduced_cast Γ rfl hvr p).mpr hp, by rwa [Path.darts_cast]⟩)
  · obtain ⟨l, hl_red, hd_mem⟩ := (Γ.mem_coreDarts_iff r d).mp hd
    obtain ⟨_, l₂, hl_eq⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ l hd_mem
    let q : Γ.Path v r := ((Γ.dart d).toPath.comp l₂).cast hdv rfl
    have hq_darts : ∀ x ∈ Path.darts Γ q, x ∈ Γ.coreDarts r := by
      intro x hx
      refine (Γ.mem_coreDarts_iff r x).mpr ⟨l, hl_red, ?_⟩
      rw [hl_eq]
      simp only [q, Path.darts_cast, Path.darts_comp, Path.darts_toPath, List.singleton_append,
        List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · simp [hx]
    have hsurv : e ∈ Path.darts Γ (Path.reduce Γ (p.comp q)) :=
      mem_darts_reduce_comp_of_notMem (fun x hx ↦ (Γ.rev_mem_coreDarts_iff r x).mpr hx)
        p q hp hq_darts he he_not
    have hcore : e ∈ Γ.coreDarts r :=
      (Γ.mem_coreDarts_iff r e).mpr
        ⟨Path.reduce Γ (p.comp q), Path.isReduced_reduce Γ (p.comp q), hsurv⟩
    exact he_not hcore

private lemma split_reduced_path_core_tail {Γ : SerreGraph} (r : Γ.V) {v : Γ.V}
    (p : Γ.Path r v) (hp : Path.IsReduced Γ p) :
    ∃ (u : Γ.V) (_ : u ∈ Γ.coreVertices r) (p₁ : Γ.Path r u) (p₂ : Γ.Path u v),
      p = p₁.comp p₂ ∧ (∀ e ∈ Path.darts Γ p₁, e ∈ Γ.coreDarts r) ∧
        ∀ e ∈ Path.darts Γ p₂, e ∉ Γ.coreDarts r := by
  induction p with
  | nil => exact ⟨r, by simp, .nil, .nil, rfl, by simp, by simp⟩
  | @cons b c p' e ih =>
    by_cases he : e.1 ∈ Γ.coreDarts r
    · have hc : c ∈ Γ.coreVertices r := by
        simpa only [e.2.2] using Γ.tgt_mem_coreVertices r he
      exact ⟨c, hc, p'.cons e, .nil, (Quiver.Path.comp_nil _).symm,
        darts_subset_coreDarts_of_isReduced_to_coreVertices hc hp, by simp⟩
    · obtain ⟨u, hu, p₁, p₂, hp_eq, hp₁, hp₂⟩ := ih (hp.of_cons Γ)
      refine ⟨u, hu, p₁, p₂.cons e, ?_, hp₁, fun d hd ↦ ?_⟩
      · rw [hp_eq, Quiver.Path.comp_cons]
      · simp only [Path.darts_cons, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hp₂ d hd
        · exact he

private lemma length_path_cast {Γ : SerreGraph} {a b a' b' : Γ.V}
    (ha : a = a') (hb : b = b') (p : Γ.Path a b) :
    (p.cast ha hb).length = p.length := by
  rw [← Path.length_darts Γ, Path.darts_cast, Path.length_darts Γ]

private lemma read_path_cast {α : Type*} (S : TauCeti.StallingsGraph α)
    {a b a' b' : S.graph.V} (ha : a = a') (hb : b = b') (p : S.graph.Path a b) :
    S.read (p.cast ha hb) = S.read p := by
  subst ha hb
  rw [Quiver.Path.cast_rfl_rfl]

/-- Extend any spanning tree `T_core` of the based core `Γ.core r` to a spanning tree of `Γ`
by including all darts outside `Γ.coreDarts r` (the hanging branches). -/
noncomputable def extendCoreSpanningTree (Γ : SerreGraph) (hΓ : Γ.Connected) (r : Γ.V)
    (T_core : (Γ.core r).SpanningTree) : Γ.SpanningTree :=
  let D : Set Γ.E := ((Γ.coreInclusion r).mapE '' T_core.darts) ∪ (Γ.coreDarts r)ᶜ
  have hD_rev : ∀ e ∈ D, Γ.rev e ∈ D := by
    rintro e (⟨e', he', rfl⟩ | he)
    · exact Or.inl ⟨(Γ.core r).rev e', T_core.rev_mem e' he', rfl⟩
    · exact Or.inr (by simpa [Γ.rev_mem_coreDarts_iff] using he)
  have hreach_r : ∀ v : Γ.V, ∃ q : Γ.Path r v, ∀ e ∈ Path.darts Γ q, e ∈ D := by
    intro v
    obtain ⟨p⟩ := (Γ.preconnected_iff.mp ((Γ.connected_iff.mp hΓ).2)) r v
    obtain ⟨u, hu, _, p₂, _, _, hp₂⟩ :=
      split_reduced_path_core_tail r (Path.reduce Γ p) (Path.isReduced_reduce Γ p)
    let u' : (Γ.core r).V := ⟨u, hu⟩
    let tp : (Γ.core r).Path (Γ.coreBase r) u' := T_core.path (Γ.coreBase r) u'
    let q₁ : Γ.Path r u :=
      ((Γ.coreInclusion r).toPrefunctor.mapPath tp).cast
        (((Γ.coreInclusion r).toPrefunctor_obj _).trans
          ((Γ.subgraphInclusion_mapV _ _ _ _ _).trans (Γ.coreBase_val r)))
        (((Γ.coreInclusion r).toPrefunctor_obj _).trans (Γ.subgraphInclusion_mapV _ _ _ _ _))
    refine ⟨q₁.comp p₂, fun e he ↦ ?_⟩
    rw [Path.darts_comp, List.mem_append] at he
    rcases he with he | he
    · rw [Path.darts_cast, Hom.darts_mapPath] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨e', T_core.mem_of_mem_darts_path he', rfl⟩
    · exact Or.inr (hp₂ e he)
  have hconn : (Γ.restrict D hD_rev).Connected := by
    rw [connected_iff]
    refine ⟨((connected_iff Γ).mp hΓ).1, (Γ.preconnected_restrict_iff D hD_rev).mpr ?_⟩
    intro a b
    obtain ⟨qa, hqa⟩ := hreach_r a
    obtain ⟨qb, hqb⟩ := hreach_r b
    refine ⟨qa.reverse.comp qb, fun e he ↦ ?_⟩
    simp only [Path.darts_comp, Path.darts_reverse, List.mem_append, List.mem_map,
      List.mem_reverse] at he
    rcases he with ⟨d, hd, rfl⟩ | he
    · exact hD_rev d (hqa d hd)
    · exact hqb e he
  have hacyc : (Γ.restrict D hD_rev).IsAcyclic := by
    rw [Γ.isAcyclic_restrict_iff D hD_rev]
    intro u p hp hpD
    by_contra hp_ne
    obtain ⟨q, hqD⟩ := hreach_r u
    let loop : Γ.Path r r := Path.reduce Γ ((q.comp p).comp q.reverse)
    have hloop_ne : loop ≠ .nil := by
      intro hnil
      have h1 : Path.Homotopic Γ ((q.comp p).comp q.reverse) .nil :=
        hnil ▸ Path.homotopic_reduce Γ _
      have h2 := Path.Homotopic.comp_right Γ (Path.Homotopic.comp_left Γ h1 q.reverse) q
      have hlhs : (q.reverse.comp ((q.comp p).comp q.reverse)).comp q =
          ((q.reverse.comp q).comp p).comp (q.reverse.comp q) := by
        rw [← Quiver.Path.comp_assoc q.reverse (q.comp p) q.reverse,
          ← Quiver.Path.comp_assoc q.reverse q p,
          Quiver.Path.comp_assoc ((q.reverse.comp q).comp p) q.reverse q]
      have hmid : Path.Homotopic Γ (((q.reverse.comp q).comp p).comp (q.reverse.comp q)) p := by
        simpa [Quiver.Path.nil_comp, Quiver.Path.comp_nil] using Path.Homotopic.comp Γ
          (Path.Homotopic.comp_right Γ (Path.Homotopic.reverse_comp Γ q) p)
          (Path.Homotopic.reverse_comp Γ q)
      have hrhs : Path.Homotopic Γ ((q.reverse.comp .nil).comp q) .nil := by
        rw [Quiver.Path.comp_nil]; exact Path.Homotopic.reverse_comp Γ q
      exact hp_ne (Path.Homotopic.eq_of_isReduced Γ (hmid.symm.trans ((hlhs ▸ h2).trans hrhs))
        hp (Path.isReduced_nil Γ u))
    have hloop_core : ∀ e ∈ Path.darts Γ loop, e ∈ (Γ.coreInclusion r).mapE '' T_core.darts := by
      intro e he
      have he' := (Path.darts_reduce_sublist Γ _).subset he
      simp only [Path.darts_comp, Path.darts_reverse, List.mem_append, List.mem_map,
        List.mem_reverse] at he'
      have heD : e ∈ D := by
        rcases he' with (heq | hep) | ⟨d, hd, rfl⟩
        · exact hqD e heq
        · exact hpD e hep
        · exact hD_rev d (hqD d hd)
      rcases heD with h | h
      · exact h
      · exact False.elim (h ((Γ.mem_coreDarts_iff r e).mpr ⟨loop, Path.isReduced_reduce Γ _, he⟩))
    obtain ⟨q_core, hq_core⟩ := Γ.exists_core_loop r loop (Path.isReduced_reduce Γ _)
    have hq_red : Path.IsReduced (Γ.core r) q_core := by
      rw [← Γ.isReduced_subgraphInclusion_mapPath_iff _ _ _ _ q_core, hq_core]
      exact Path.isReduced_reduce Γ _
    have hq_T : ∀ d ∈ Path.darts (Γ.core r) q_core, d ∈ T_core.darts := by
      intro d hd
      have hm : d.1 ∈ Path.darts Γ ((Γ.coreInclusion r).toPrefunctor.mapPath q_core) := by
        rw [Hom.darts_mapPath]; exact List.mem_map_of_mem hd
      rw [hq_core] at hm
      obtain ⟨d', hd', hd'_eq⟩ := hloop_core d.1 hm
      exact (Subtype.ext ((Γ.subgraphInclusion_mapE _ _ _ _ d').symm.trans hd'_eq)) ▸ hd'
    have hq_nil : q_core = (.nil : (Γ.core r).Path (Γ.coreBase r) (Γ.coreBase r)) :=
      (Γ.core r).isAcyclic_restrict_iff T_core.darts T_core.rev_mem |>.mp
        T_core.isTree.isAcyclic (Γ.coreBase r) q_core hq_red hq_T
    exact hloop_ne (by rw [← hq_core, hq_nil, Prefunctor.mapPath_nil]; rfl)
  { darts := D
    rev_mem := hD_rev
    isTree := (isTree_iff _).mpr ⟨hconn, hacyc⟩ }

theorem extendCoreSpanningTree_darts (Γ : SerreGraph) (hΓ : Γ.Connected) (r : Γ.V)
    (T_core : (Γ.core r).SpanningTree) :
    (extendCoreSpanningTree Γ hΓ r T_core).darts =
      ((Γ.coreInclusion r).mapE '' T_core.darts) ∪ (Γ.coreDarts r)ᶜ := by
  rfl

theorem mem_extendCoreSpanningTree_darts_iff_of_core (Γ : SerreGraph) (hΓ : Γ.Connected)
    (r : Γ.V) (T_core : (Γ.core r).SpanningTree) (e : (Γ.core r).E) :
    e.1 ∈ (extendCoreSpanningTree Γ hΓ r T_core).darts ↔ e ∈ T_core.darts := by
  rw [extendCoreSpanningTree_darts]
  constructor
  · rintro (⟨e', he', he_eq⟩ | he_not)
    · exact (Subtype.ext ((Γ.subgraphInclusion_mapE _ _ _ _ e').symm.trans he_eq)) ▸ he'
    · exact False.elim (he_not e.2)
  · intro he
    exact Or.inl ⟨e, he, Γ.subgraphInclusion_mapE _ _ _ _ e⟩

/-- Extending a geodesic spanning tree of `Γ.core r` across hanging branches yields a geodesic
spanning tree of `Γ` rooted at `r`. -/
theorem isGeodesicSpanningTree_extendCoreSpanningTree (Γ : SerreGraph) (hΓ : Γ.Connected)
    (r : Γ.V) (T_core : (Γ.core r).SpanningTree)
    (hgeo : IsGeodesicSpanningTree T_core (Γ.coreBase r)) :
    IsGeodesicSpanningTree (extendCoreSpanningTree Γ hΓ r T_core) r := by
  intro v p
  let T := extendCoreSpanningTree Γ hΓ r T_core
  let p' := Path.reduce Γ p
  obtain ⟨u, hu, p₁, p₂, hp'_eq, hp₁, hp₂⟩ :=
    split_reduced_path_core_tail r p' (Path.isReduced_reduce Γ p)
  obtain ⟨q₁, hq₁⟩ :=
    Γ.exists_subgraph_path (Γ.coreVertices r) (Γ.coreDarts r) _ _ p₁ hp₁ (by simp) hu
  let u' : (Γ.core r).V := ⟨u, hu⟩
  let tp : (Γ.core r).Path (Γ.coreBase r) u' := T_core.path (Γ.coreBase r) u'
  let q_tree : Γ.Path r u :=
    ((Γ.coreInclusion r).toPrefunctor.mapPath tp).cast
      (((Γ.coreInclusion r).toPrefunctor_obj _).trans
        ((Γ.subgraphInclusion_mapV _ _ _ _ _).trans (Γ.coreBase_val r)))
      (((Γ.coreInclusion r).toPrefunctor_obj _).trans (Γ.subgraphInclusion_mapV _ _ _ _ _))
  let q := q_tree.comp p₂
  have hq_darts : ∀ e ∈ Path.darts Γ q, e ∈ T.darts := by
    intro e he
    rw [Path.darts_comp, List.mem_append] at he
    rcases he with he | he
    · rw [Path.darts_cast, Hom.darts_mapPath] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (mem_extendCoreSpanningTree_darts_iff_of_core Γ hΓ r T_core e').mpr
        (T_core.mem_of_mem_darts_path he')
    · rw [extendCoreSpanningTree_darts]
      exact Or.inr (hp₂ e he)
  have hT_eq : Path.reduce Γ q = T.path r v := by
    apply T.eq_path (Path.isReduced_reduce Γ q)
    intro e he
    exact hq_darts e ((Path.darts_reduce_sublist Γ q).subset he)
  have hgeo_len : tp.length ≤ q₁.length := hgeo.length_path_le q₁
  have hq₁_len : q₁.length = p₁.length := by
    rw [← hq₁]
    exact (Prefunctor.length_mapPath _ q₁).symm
  have hq_tree_len : q_tree.length = tp.length := by
    dsimp only [q_tree]
    rw [length_path_cast, Prefunctor.length_mapPath]
  have hp'_len : p'.length ≤ p.length := Path.length_reduce_le Γ p
  have hp'_split_len : p'.length = p₁.length + p₂.length := by
    rw [hp'_eq, Quiver.Path.length_comp]
  have hred_len : (Path.reduce Γ q).length ≤ q.length := Path.length_reduce_le Γ q
  have hq_len : q.length = q_tree.length + p₂.length := Quiver.Path.length_comp q_tree p₂
  rw [← hT_eq]
  omega

/-- Coincidence `S = S'` for any connected Stallings graph: extending a spanning tree `T_core`
of `S.core` to `S` across hanging branches produces the exact same tree-loop generators on core
darts, and every non-tree dart of `S` lies in `S.core`. -/
theorem range_treeLoopWord_extendCoreSpanningTree_eq_core {α : Type*}
    (S : TauCeti.StallingsGraph α) (hconn : S.graph.Connected)
    (T_core : S.core.graph.SpanningTree) (O : Set S.graph.E) :
    let T := extendCoreSpanningTree S.graph hconn S.base T_core
    let O_core : Set S.core.graph.E := { e | e.1 ∈ O }
    (Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T S.base e.1) =
      (Set.range fun e : ↥(O_core \ T_core.darts) ↦ S.core.treeLoopWord T_core S.core.base e.1) :=
  by
  intro T O_core
  have hmapE_eq : ∀ e : S.core.graph.E, S.coreInclusion.graphHom.mapE e = e.1 := by
    intro e
    rw [S.coreInclusion_graphHom]
    exact S.graph.subgraphInclusion_mapE _ _ _ _ e
  have hpath_eq : ∀ a b : S.core.graph.V,
      (S.coreInclusion.graphHom.toPrefunctor.mapPath (T_core.path a b)).cast
        (S.coreInclusion.graphHom.toPrefunctor_obj a)
        (S.coreInclusion.graphHom.toPrefunctor_obj b) =
        T.path (S.coreInclusion.graphHom.mapV a) (S.coreInclusion.graphHom.mapV b) := by
    intro a b
    apply T.eq_path
    · rw [Path.isReduced_cast]
      exact (S.coreInclusion.graphHom.isReduced_mapPath_iff S.core.graph
        (fun x y _ h ↦ Subtype.ext ((hmapE_eq x).symm.trans (h.trans (hmapE_eq y)))) _).mpr
        (T_core.isReduced_path a b)
    · intro e he
      rw [Path.darts_cast, SerreGraph.Hom.darts_mapPath] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rw [hmapE_eq]
      exact (mem_extendCoreSpanningTree_darts_iff_of_core S.graph hconn S.base T_core e').mpr
        (T_core.mem_of_mem_darts_path he')
  have hword_eq : ∀ e : S.core.graph.E,
      S.treeLoopWord T S.base e.1 = S.core.treeLoopWord T_core S.core.base e := by
    intro e
    rw [← hmapE_eq e, S.treeLoopWord_eq, S.core.treeLoopWord_eq, S.coreInclusion.map_label,
      S.coreInclusion.graphHom.map_src, S.coreInclusion.graphHom.map_tgt,
      ← S.coreInclusion.map_base,
      ← hpath_eq S.core.base (S.core.graph.src e),
      ← hpath_eq (S.core.graph.tgt e) S.core.base,
      read_path_cast, read_path_cast,
      S.coreInclusion.read_mapPath, S.coreInclusion.read_mapPath]
  ext u
  constructor
  · rintro ⟨⟨e, heO, heT⟩, rfl⟩
    have he_core : e ∈ S.graph.coreDarts S.base :=
      mem_coreDarts_of_notMem_spanningTree T S.base heT
    let e' : S.core.graph.E := ⟨e, he_core⟩
    refine ⟨⟨e', heO, ?_⟩, (hword_eq e').symm⟩
    intro hmem
    exact heT ((mem_extendCoreSpanningTree_darts_iff_of_core S.graph hconn S.base T_core
      e').mpr hmem)
  · rintro ⟨⟨e, heO, heT⟩, rfl⟩
    refine ⟨⟨e.1, heO, ?_⟩, hword_eq e⟩
    intro hmem
    exact heT ((mem_extendCoreSpanningTree_darts_iff_of_core S.graph hconn S.base T_core e).mp
      hmem)

/-- For any finite-index subgroup `H ≤ FreeGroup α`, every dart of `H.cosetGraph` lies on a
reduced loop at the base vertex (`coreDarts = Set.univ`). -/
theorem cosetGraph_coreDarts_eq_univ_of_finiteIndex {α : Type*} (H : Subgroup (FreeGroup α))
    [H.FiniteIndex] :
    H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ := by
  classical
  ext e
  simp only [Set.mem_univ, iff_true]
  rw [H.cosetGraph.graph.mem_coreDarts_iff]
  obtain ⟨q, l⟩ := e
  let x := FreeGroup.mk [l]
  have hfin : Finite (FreeGroup α ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ Subgroup.cosetStep H q (x ^ n))
  have hper : ∃ d : ℕ, 0 < d ∧ Subgroup.cosetStep H q (x ^ d) = q := by
    wlog hij' : i < j generalizing i j
    · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hij') hij.symm)
    refine ⟨j - i, Nat.sub_pos_of_lt hij', ?_⟩
    have h1 : Subgroup.cosetStep H (Subgroup.cosetStep H q (x ^ (j - i))) (x ^ i) =
        Subgroup.cosetStep H q (x ^ i) := by
      rw [Subgroup.cosetStep_mul, ← pow_add, Nat.sub_add_cancel hij'.le, hEq]
    have h2 := congrArg (fun v ↦ Subgroup.cosetStep H v ((x ^ i)⁻¹)) h1
    simp only [Subgroup.cosetStep_mul, mul_assoc, mul_inv_cancel, mul_one,
      Subgroup.cosetStep_one] at h2
    exact h2
  obtain ⟨d, hd_pos, hd_eq⟩ := hper
  have hpow_mul : ∀ m : ℕ, Subgroup.cosetStep H q (x ^ (m * d)) = q := by
    intro m; induction m with
    | zero => simp [Subgroup.cosetStep_one]
    | succ m ih => rw [Nat.succ_mul, pow_add, ← Subgroup.cosetStep_mul, ih, hd_eq]
  obtain ⟨r₀⟩ := H.cosetGraph_base_reachable q
  let g₀ := H.cosetGraph.read r₀
  have hqg₀ : Subgroup.cosetStep H H.cosetGraph.base g₀ = q :=
    (H.cosetGraph_path_endpoint r₀).symm
  have htoWord_pow : ∀ n : ℕ, (x ^ n).toWord = List.replicate n l := by
    intro n
    have hmk : FreeGroup.mk (List.replicate n l) = x ^ n := by
      induction n with
      | zero => simp [FreeGroup.one_eq_mk]
      | succ n ih =>
        rw [List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk, ih, pow_succ']
    rw [← hmk, FreeGroup.toWord_mk, FreeGroup.reduce_replicate]
  let castC {a b a' b' : H.cosetGraph.graph.V} (ha : a = a') (hb : b = b')
      (p : H.cosetGraph.graph.Path a b) : H.cosetGraph.graph.Path a' b' :=
    @Quiver.Path.cast _ H.cosetGraph.graph.toQuiver _ _ _ _ ha hb p
  let compC {a b c : H.cosetGraph.graph.V} (u : H.cosetGraph.graph.Path a b)
      (v : H.cosetGraph.graph.Path b c) : H.cosetGraph.graph.Path a c :=
    @Quiver.Path.comp _ H.cosetGraph.graph.toQuiver _ _ _ u v
  let m₁ := g₀.toWord.length + 1; let K₁ := m₁ * d
  have hK₁ : g₀.toWord.length < K₁ :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right m₁ hd_pos)
  let g₁ := g₀ * x ^ K₁
  have hg₁_end : Subgroup.cosetStep H H.cosetGraph.base g₁ = q := by
    rw [← Subgroup.cosetStep_mul, hqg₀, hpow_mul m₁]
  obtain ⟨p₁_raw, hp₁_raw⟩ := H.cosetGraph_exists_path_read H.cosetGraph.base g₁
  obtain ⟨p₁, hp₁_red, hp₁_read⟩ :=
    H.cosetGraph.exists_reduced_path_read_eq (castC rfl hg₁_end p₁_raw)
  have hp₁_read' : H.cosetGraph.read p₁ = g₁ :=
    hp₁_read.trans ((read_path_cast H.cosetGraph rfl hg₁_end p₁_raw).trans hp₁_raw)
  let m₂ := g₀.toWord.length + 2; let N₂ := m₂ * d - 1
  have hm₂ : m₂ ≤ m₂ * d := Nat.le_mul_of_pos_right m₂ hd_pos
  have hN₂_succ : N₂ + 1 = m₂ * d := Nat.sub_add_cancel (by omega)
  have hN₂ : g₀.toWord.length < N₂ := by omega
  let q' := H.cosetGraph.graph.tgt (q, l); let g₂ := x ^ N₂ * g₀⁻¹
  have hg₂_end : Subgroup.cosetStep H q' g₂ = H.cosetGraph.base := by
    have hq' : q' = Subgroup.cosetStep H q x := H.cosetGraph_tgt (q, l)
    rw [hq', Subgroup.cosetStep_mul, ← mul_assoc, ← pow_succ', hN₂_succ, ← Subgroup.cosetStep_mul,
      hpow_mul m₂, ← hqg₀, Subgroup.cosetStep_mul, mul_inv_cancel, Subgroup.cosetStep_one]
  obtain ⟨p₂_raw, hp₂_raw⟩ := H.cosetGraph_exists_path_read q' g₂
  obtain ⟨p₂, hp₂_red, hp₂_read⟩ :=
    H.cosetGraph.exists_reduced_path_read_eq (castC rfl hg₂_end p₂_raw)
  have hp₂_read' : H.cosetGraph.read p₂ = g₂ :=
    hp₂_read.trans ((read_path_cast H.cosetGraph rfl hg₂_end p₂_raw).trans hp₂_raw)
  have hg₁_last : g₁.toWord.getLast? = some l := by
    rw [FreeGroup.toWord_mul_eq_take_append_drop, htoWord_pow K₁]
    have hle : FreeGroup.lcp g₀⁻¹ (x ^ K₁) ≤ g₀.toWord.length := by
      simpa [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
        FreeGroup.lcp_le_length_left g₀⁻¹ (x ^ K₁)
    have hsub_ne : K₁ - FreeGroup.lcp g₀⁻¹ (x ^ K₁) ≠ 0 := by omega
    rw [List.drop_replicate, List.getLast?_append_of_ne_nil _ (by simp [hsub_ne]),
      List.getLast?_replicate]
    simp [hsub_ne]
  have hg₂_head : g₂.toWord.head? = some l := by
    rw [FreeGroup.toWord_mul_eq_take_append_drop, htoWord_pow N₂]
    have hle : FreeGroup.lcp (x ^ N₂)⁻¹ g₀⁻¹ ≤ g₀.toWord.length := by
      simpa [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
        FreeGroup.lcp_le_length_right (x ^ N₂)⁻¹ g₀⁻¹
    have hsub_ne : N₂ - FreeGroup.lcp (x ^ N₂)⁻¹ g₀⁻¹ ≠ 0 := by omega
    rw [List.take_replicate, List.length_replicate, min_eq_left (Nat.sub_le _ _),
      List.head?_append_of_ne_nil _ (by simp [hsub_ne]), List.head?_replicate]
    simp [hsub_ne]
  have hne_linv : l ≠ (l.1, !l.2) := by
    intro h; have hb := congrArg Prod.snd h; cases l.2 <;> simp at hb
  let de : @Quiver.Hom H.cosetGraph.graph.V H.cosetGraph.graph.toQuiver q q' := ⟨(q, l), rfl, rfl⟩
  let dePath : H.cosetGraph.graph.Path q q' :=
    @Quiver.Hom.toPath H.cosetGraph.graph.V H.cosetGraph.graph.toQuiver q q' de
  let loop : H.cosetGraph.graph.Path H.cosetGraph.base H.cosetGraph.base :=
    compC (compC p₁ dePath) p₂
  have hde_darts : Path.darts H.cosetGraph.graph dePath = [(q, l)] :=
    @Path.darts_toPath H.cosetGraph.graph q q' de
  have hmem_loop : (q, l) ∈ Path.darts H.cosetGraph.graph loop := by
    dsimp only [loop, compC]; rw [Path.darts_comp, Path.darts_comp, hde_darts]; simp
  refine ⟨loop, ?_, hmem_loop⟩
  dsimp only [loop, compC]
  rw [Path.isReduced_comp_iff]
  refine ⟨?_, hp₂_red, fun a ha b hb hrev ↦ ?_⟩
  · rw [Path.isReduced_comp_iff]
    refine ⟨hp₁_red, @Path.isReduced_toPath H.cosetGraph.graph q q' de, fun a ha b hb hrev ↦ ?_⟩
    have hbe : b = (q, l) := by
      rw [hde_darts, List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
      exact hb.symm
    subst hbe
    have hword₁ : (H.cosetGraph.word p₁).getLast? = some l := by
      rw [← H.cosetGraph_isFolded.toWord_read_eq_word _ p₁ hp₁_red, hp₁_read', hg₁_last]
    have ha_lbl : H.cosetGraph.label a = l := by
      rw [word_eq_map_darts, List.getLast?_map, Option.mem_def.mp ha] at hword₁
      exact Option.some.inj hword₁
    have hlbl := congrArg H.cosetGraph.label hrev
    rw [H.cosetGraph.label_rev, ha_lbl, H.cosetGraph_label] at hlbl
    dsimp only at hlbl; exact hne_linv hlbl
  · have hae : a = (q, l) := by
      rw [Path.darts_comp, hde_darts, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      exact ha.symm
    subst hae
    have hword₂ : (H.cosetGraph.word p₂).head? = some l := by
      rw [← H.cosetGraph_isFolded.toWord_read_eq_word _ p₂ hp₂_red, hp₂_read', hg₂_head]
    have hb_lbl : H.cosetGraph.label b = l := by
      rw [word_eq_map_darts, List.head?_map, Option.mem_def.mp hb] at hword₂
      exact Option.some.inj hword₂
    have hlbl := congrArg H.cosetGraph.label hrev
    rw [H.cosetGraph.label_rev, hb_lbl, H.cosetGraph_label] at hlbl
    dsimp only at hlbl; exact hne_linv hlbl

/-- Every subgroup `H ≤ FreeGroup α` admits a geodesic spanning tree `T_core` of `H.subgroupGraph`
whose Schreier generating set `S'` is a Nielsen system (`IsNielsenSystem S'`) and freely
generates `H`, and `T_core` extends across the hanging branches of `H.cosetGraph` to a geodesic
spanning tree `T_coset` producing the exact same generating set (`S = S'`). -/
theorem exists_nielsenBasis_of_subgroup {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    ∃ (T_core : H.subgroupGraph.graph.SpanningTree) (O_core : Set H.subgroupGraph.graph.E)
      (T_coset : H.cosetGraph.graph.SpanningTree) (O_coset : Set H.cosetGraph.graph.E),
      IsGeodesicSpanningTree T_core H.subgroupGraph.base ∧
      H.subgroupGraph.graph.IsOrientation O_core ∧
      IsGeodesicSpanningTree T_coset H.cosetGraph.base ∧
      H.cosetGraph.graph.IsOrientation O_coset ∧
      IsNielsenSystem
        (Set.range fun e : ↥(O_core \ T_core.darts) ↦
          H.subgroupGraph.treeLoopWord T_core H.subgroupGraph.base e.1) ∧
      (Set.range fun e : ↥(O_coset \ T_coset.darts) ↦
          H.cosetGraph.treeLoopWord T_coset H.cosetGraph.base e.1) =
        (Set.range fun e : ↥(O_core \ T_core.darts) ↦
          H.subgroupGraph.treeLoopWord T_core H.subgroupGraph.base e.1) ∧
      Subgroup.closure
        (Set.range fun e : ↥(O_core \ T_core.darts) ↦
          H.subgroupGraph.treeLoopWord T_core H.subgroupGraph.base e.1) = H := by
  rw [Subgroup.subgroupGraph_def]
  obtain ⟨T_core, hgeo_core⟩ := exists_geodesic_spanningTree H.cosetGraph.core.graph
    H.cosetGraph.core_isCore.connected H.cosetGraph.core.base
  let O_coset : Set H.cosetGraph.graph.E := { e | e.2.2 = true }
  have hO_coset : H.cosetGraph.graph.IsOrientation O_coset := by
    rw [SerreGraph.isOrientation_iff]; rintro ⟨_, _, b⟩; cases b <;> simp [O_coset]
  let O_core : Set H.cosetGraph.core.graph.E := { e | e.1 ∈ O_coset }
  have hO_core : H.cosetGraph.core.graph.IsOrientation O_core := by
    rw [SerreGraph.isOrientation_iff]; intro e
    exact (H.cosetGraph.graph.isOrientation_iff O_coset).mp hO_coset e.1
  let T_coset := extendCoreSpanningTree H.cosetGraph.graph H.cosetGraph_connected
    H.cosetGraph.base T_core
  have hgeo_coset : IsGeodesicSpanningTree T_coset H.cosetGraph.base :=
    isGeodesicSpanningTree_extendCoreSpanningTree H.cosetGraph.graph H.cosetGraph_connected
      H.cosetGraph.base T_core hgeo_core
  have hnielsen : IsNielsenSystem
      (Set.range fun e : ↥(O_core \ T_core.darts) ↦
        H.cosetGraph.core.treeLoopWord T_core H.cosetGraph.core.base e.1) :=
    isNielsenSystem_of_isGeodesicSpanningTree H.cosetGraph.core H.cosetGraph_isFolded.core
      T_core hgeo_core hO_core
  have hcoinc :
      (Set.range fun e : ↥(O_coset \ T_coset.darts) ↦
        H.cosetGraph.treeLoopWord T_coset H.cosetGraph.base e.1) =
      (Set.range fun e : ↥(O_core \ T_core.darts) ↦
        H.cosetGraph.core.treeLoopWord T_core H.cosetGraph.core.base e.1) :=
    range_treeLoopWord_extendCoreSpanningTree_eq_core H.cosetGraph H.cosetGraph_connected
      T_core O_coset
  have hgen : Subgroup.closure
      (Set.range fun e : ↥(O_core \ T_core.darts) ↦
        H.cosetGraph.core.treeLoopWord T_core H.cosetGraph.core.base e.1) = H := by
    rw [← FreeGroup.range_lift, H.cosetGraph.core.range_lift_treeLoopWord T_core
      H.cosetGraph.core.base hO_core, H.cosetGraph.core_base, H.cosetGraph.core_subgroup,
      H.cosetGraph_subgroup]
  exact ⟨T_core, O_core, T_coset, O_coset, hgeo_core, hO_core, hgeo_coset, hO_coset,
    hnielsen, hcoinc, hgen⟩

end HangingBranchCoincidence

/-! ### Formalization Note #4: Non-Geodesic Spanning Trees Need Not Yield Nielsen Systems -/

section ErratumNonGeodesicTree

open SerreGraph

/-- **Formalization Note #4** (§4): A non-geodesic spanning tree of a folded core Stallings graph
need not produce a Nielsen system. On the 3-vertex folded core Stallings graph over `Fin 3`
(`a, b, c`) with edges `0 --a--> 1`, `0 --b--> 2`, `2 --b--> 1`, `1 --c--> 1` and spanning tree
`{0 --b--> 2, 2 --b--> 1}`, the Schreier basis `{a b⁻², b² c b⁻²}` fails `HasNielsenProperty₁`
(and hence `IsNielsenSystem`), because `|(a b⁻²) * (b² c b⁻²)| = |a c b⁻²| = 4 < 5 = |b² c b⁻²|`.
-/
theorem erratum_non_geodesic_tree_not_nielsen :
    ∃ (S : TauCeti.StallingsGraph.{0, 0, 0} (Fin 3)) (T : S.graph.SpanningTree)
      (O : Set S.graph.E),
      S.IsFolded ∧ S.graph.IsCore S.base ∧ S.graph.IsOrientation O ∧
        ¬ HasNielsenProperty₁
          (Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T S.base e.1) ∧
        ¬ IsNielsenSystem
          (Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T S.base e.1) := by
  let Γ : SerreGraph :=
    { V := Fin 3, E := Fin 4 × Bool
      src := fun e ↦ match e with
        | (0, true) => 0 | (0, false) => 1 | (1, true) => 0 | (1, false) => 2
        | (2, true) => 2 | (2, false) => 1 | (3, true) => 1 | (3, false) => 1
      rev := fun e ↦ (e.1, !e.2)
      rev_rev := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      rev_ne := fun ⟨_, b⟩ h ↦ by have hb := congrArg Prod.snd h; cases b <;> simp at hb }
  let nilP (a : Γ.V) : Γ.Path a a := @Quiver.Path.nil Γ.V Γ.toQuiver a
  let mkP {a b : Γ.V} (e : @Quiver.Hom Γ.V Γ.toQuiver a b) : Γ.Path a b :=
    @Quiver.Hom.toPath Γ.V Γ.toQuiver a b e
  let consP {a b c : Γ.V} (p : Γ.Path a b) (e : @Quiver.Hom Γ.V Γ.toQuiver b c) : Γ.Path a c :=
    @Quiver.Path.cons Γ.V Γ.toQuiver a b c p e
  let revP {a b : Γ.V} (p : Γ.Path a b) : Γ.Path b a :=
    @Quiver.Path.reverse Γ.V Γ.toQuiver Γ.toQuiverHasInvolutiveReverse.toHasReverse a b p
  let S : TauCeti.StallingsGraph (Fin 3) :=
    { graph := Γ, base := (0 : Fin 3)
      label := fun e ↦ match e.1 with
        | 0 => (0, e.2) | 1 => (1, e.2) | 2 => (1, e.2) | 3 => (2, e.2)
      label_rev := fun ⟨⟨i, _⟩, _⟩ ↦ by
        rcases i with _ | _ | _ | _ | i <;> first | rfl | (exfalso; omega) }
  have hS_folded : S.IsFolded := by
    rw [TauCeti.StallingsGraph.isFolded_def]
    intro ⟨⟨i, _⟩, b₁⟩ ⟨⟨j, _⟩, b₂⟩ hsrc hlbl
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      cases b₁ <;> cases b₂ <;> simp [S, Γ, Fin.ext_iff] at hsrc hlbl ⊢
  let d0t : @Quiver.Hom Γ.V Γ.toQuiver (0 : Fin 3) 1 := ⟨(0, true), rfl, rfl⟩
  let d1t : @Quiver.Hom Γ.V Γ.toQuiver (0 : Fin 3) 2 := ⟨(1, true), rfl, rfl⟩
  let d2t : @Quiver.Hom Γ.V Γ.toQuiver (2 : Fin 3) 1 := ⟨(2, true), rfl, rfl⟩
  let d2f : @Quiver.Hom Γ.V Γ.toQuiver (1 : Fin 3) 2 := ⟨(2, false), rfl, rfl⟩
  let d1f : @Quiver.Hom Γ.V Γ.toQuiver (2 : Fin 3) 0 := ⟨(1, false), rfl, rfl⟩
  let d3t : @Quiver.Hom Γ.V Γ.toQuiver (1 : Fin 3) 1 := ⟨(3, true), rfl, rfl⟩
  have hS_core : Γ.IsCore (0 : Fin 3) := by
    rw [SerreGraph.isCore_iff]
    let loop012 : Γ.Path (0 : Fin 3) 0 := consP (consP (mkP d0t) d2f) d1f
    let loop3 : Γ.Path (0 : Fin 3) 0 := consP (consP (consP (mkP d0t) d3t) d2f) d1f
    have hred012 : Path.IsReduced Γ loop012 := by
      dsimp only [loop012, consP, mkP, Quiver.Hom.toPath]
      rw [Path.isReduced_cons_cons, Path.isReduced_cons_cons]
      refine ⟨⟨Path.isReduced_toPath Γ d0t, by simp [d0t, d2f, Γ]⟩, by simp [d2f, d1f, Γ]⟩
    have hred3 : Path.IsReduced Γ loop3 := by
      dsimp only [loop3, consP, mkP, Quiver.Hom.toPath]
      rw [Path.isReduced_cons_cons, Path.isReduced_cons_cons, Path.isReduced_cons_cons]
      refine ⟨⟨⟨Path.isReduced_toPath Γ d0t, by simp [d0t, d3t, Γ]⟩,
        by simp [d3t, d2f, Γ]⟩, by simp [d2f, d1f, Γ]⟩
    have hd012 : Path.darts Γ loop012 = [(0, true), (2, false), (1, false)] := by
      simp [loop012, consP, mkP, Quiver.Hom.toPath, Path.darts_cons, Path.darts_nil, d0t, d2f, d1f]
    have hd3 : Path.darts Γ loop3 = [(0, true), (3, true), (2, false), (1, false)] := by
      simp [loop3, consP, mkP, Quiver.Hom.toPath, Path.darts_cons, Path.darts_nil,
        d0t, d3t, d2f, d1f]
    have hd012_rev : Path.darts Γ (revP loop012) = [(1, true), (2, true), (0, false)] := by
      dsimp only [revP]; rw [Path.darts_reverse, hd012]; simp [Γ]
    have hd3_rev :
        Path.darts Γ (revP loop3) = [(1, true), (2, true), (3, false), (0, false)] := by
      dsimp only [revP]; rw [Path.darts_reverse, hd3]; simp [Γ]
    refine ⟨fun a ↦ ?_, fun ⟨⟨i, _⟩, b⟩ ↦ ?_⟩
    · rcases a with ⟨_ | _ | _ | _, _⟩ <;>
        first | exact ⟨nilP 0⟩ | exact ⟨mkP d0t⟩ | exact ⟨mkP d1t⟩ | (exfalso; omega)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        cases b <;> first
        | (refine ⟨loop012, hred012, ?_⟩; simp [hd012]; done)
        | (refine ⟨revP loop012, (Path.isReduced_reverse Γ _).mpr hred012, ?_⟩;
            simp [hd012_rev]; done)
        | (refine ⟨loop3, hred3, ?_⟩; simp [hd3]; done)
        | (refine ⟨revP loop3, (Path.isReduced_reverse Γ _).mpr hred3, ?_⟩; simp [hd3_rev])
  let D : Set Γ.E := { e | e.1 = 1 ∨ e.1 = 2 }
  have hD_rev : ∀ e ∈ D, Γ.rev e ∈ D := fun _ he ↦ he
  have hconn : (Γ.restrict D hD_rev).Connected := by
    rw [SerreGraph.connected_iff]
    refine ⟨⟨0⟩, (Γ.preconnected_restrict_iff D hD_rev).mpr ?_⟩
    let from0 : ∀ v : Fin 3, { p : Γ.Path 0 v // ∀ e ∈ Path.darts Γ p, e ∈ D } := fun v ↦
      match v with
      | 0 => ⟨nilP 0, by simp [nilP]⟩
      | 2 => ⟨mkP d1t, by simp [mkP, Quiver.Hom.toPath, D, d1t]⟩
      | 1 => ⟨consP (mkP d1t) d2t, by simp [consP, mkP, Quiver.Hom.toPath, D, d1t, d2t]⟩
    intro a b
    refine ⟨@Quiver.Path.comp Γ.V Γ.toQuiver _ _ _ (revP (from0 a).1) (from0 b).1, fun e he ↦ ?_⟩
    dsimp only [revP] at he
    simp only [Path.darts_comp, Path.darts_reverse, List.mem_append, List.mem_map,
      List.mem_reverse] at he
    rcases he with ⟨d, hd, rfl⟩ | he
    · exact hD_rev d ((from0 a).2 d hd)
    · exact (from0 b).2 e he
  have hacyc : (Γ.restrict D hD_rev).IsAcyclic := by
    let idx : Fin 3 → ℕ := fun v ↦ match v with | 0 => 0 | 2 => 1 | 1 => 2
    have hstep : ∀ d ∈ D,
        (d.2 = true ∧ idx (Γ.src d) + 1 = idx (Γ.tgt d)) ∨
        (d.2 = false ∧ idx (Γ.tgt d) + 1 = idx (Γ.src d)) := by
      rintro ⟨i, b⟩ (h | h) <;> dsimp only at h <;> subst h <;>
        cases b <;> simp [Γ, SerreGraph.tgt, idx]
    have hdir : ∀ {f e : Γ.E}, f ∈ D → e ∈ D → Γ.tgt f = Γ.src e →
        e ≠ Γ.rev f → f.2 = e.2 := by
      rintro ⟨fi, fb⟩ ⟨ei, eb⟩ (hf | hf) (he | he) hst hne <;>
        dsimp only at hf he <;> subst hf he <;> cases fb <;> cases eb <;>
        first | rfl | exact absurd rfl hne |
        exact False.elim (by simp [Γ, SerreGraph.tgt] at hst)
    have hmono : ∀ {a c b : Fin 3} (p' : Γ.Path a c) (e : @Quiver.Hom Γ.V Γ.toQuiver c b),
        Path.IsReduced Γ (consP p' e) → (∀ d ∈ Path.darts Γ (consP p' e), d ∈ D) →
        (e.1.2 = true ∧ idx a < idx b) ∨ (e.1.2 = false ∧ idx b < idx a) := by
      intro a c b p'
      induction p' generalizing b with
      | nil =>
        intro e _ hpD
        have hs : idx (Γ.src e.1) = idx a := congrArg idx e.2.1
        have ht : idx (Γ.tgt e.1) = idx b := congrArg idx e.2.2
        rcases hstep e.1 (hpD e.1 (by simp [consP])) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
          [exact Or.inl ⟨hb, by omega⟩; exact Or.inr ⟨hb, by omega⟩]
      | @cons a' c' p'' f ih =>
        intro e hp_red hpD
        have hp''D : ∀ d ∈ Path.darts Γ (consP p'' f), d ∈ D := fun d hd ↦
          hpD d (by dsimp only [consP]; rw [Path.darts_cons]; exact List.mem_append_left _ hd)
        have ih' := ih f (hp_red.of_cons Γ) hp''D
        have heD := hpD e.1 (by simp [consP])
        have heq_dir := hdir (hp''D f.1 (by simp [consP, Path.darts_cons])) heD
          (f.2.2.trans e.2.1.symm) ((Path.isReduced_cons_cons Γ p'' f e).mp hp_red).2
        have hs : idx (Γ.src e.1) = idx c' := congrArg idx e.2.1
        have ht : idx (Γ.tgt e.1) = idx b := congrArg idx e.2.2
        rcases hstep e.1 heD with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rcases ih' with ⟨hf, _⟩ | ⟨hf, _⟩ <;>
          first | exact Or.inl ⟨hb, by omega⟩ | exact Or.inr ⟨hb, by omega⟩ |
          (exfalso; rw [hf, hb] at heq_dir; cases heq_dir)
    rw [Γ.isAcyclic_restrict_iff D hD_rev]
    intro u p hp hpD
    cases p with
    | nil => rfl
    | cons p' e => exfalso; rcases hmono p' e hp hpD with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  let T : Γ.SpanningTree :=
    { darts := D, rev_mem := hD_rev, isTree := (SerreGraph.isTree_iff _).mpr ⟨hconn, hacyc⟩ }
  let O : Set Γ.E := { e | e.2 = true }
  have hO : Γ.IsOrientation O := by
    rw [SerreGraph.isOrientation_iff]; intro e; cases e.2 <;> simp [O, Γ]
  let genSet := Set.range fun e : ↥(O \ T.darts) ↦ S.treeLoopWord T S.base e.1
  have hT00 : T.path 0 0 = nilP 0 := T.path_self 0
  have hT01 : T.path 0 1 = consP (consP (nilP 0) d1t) d2t := by
    symm; apply T.eq_path
    · dsimp only [consP, nilP]; rw [Path.isReduced_cons_cons]
      exact ⟨Path.isReduced_toPath Γ d1t, by simp [d1t, d2t, Γ]⟩
    · intro e he
      simp only [consP, nilP, Path.darts_cons, Path.darts_nil, List.nil_append, List.mem_append,
        List.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [D, T, d1t, d2t]
  let u := S.treeLoopWord T S.base (0, true); let v := S.treeLoopWord T S.base (3, true)
  have hu_mem : u ∈ symmSet genSet :=
    mem_symmSet_iff.mpr (Or.inl ⟨⟨(0, true), by simp [O], by simp [T, D]⟩, rfl⟩)
  have hv_mem : v ∈ symmSet genSet :=
    mem_symmSet_iff.mpr (Or.inl ⟨⟨(3, true), by simp [O], by simp [T, D]⟩, rfl⟩)
  have hu_eq : u = FreeGroup.of (0 : Fin 3) * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ := by
    simp only [u, S.treeLoopWord_eq]
    have h0 : S.graph.src (0, true) = 0 ∧ S.graph.tgt (0, true) = 1 := ⟨rfl, rfl⟩
    have hb : S.base = 0 := rfl
    rw [h0.1, h0.2, hb, hT00, ← T.reverse_path 0 1, hT01]
    dsimp only [S, consP, nilP]
    rw [S.read_nil, one_mul, S.read_reverse, S.read_cons, S.read_cons, S.read_nil, one_mul]
    simp [d1t, d2t, S, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.invRev]
  have hv_eq : v = FreeGroup.of (1 : Fin 3) * FreeGroup.of 1 * FreeGroup.of 2 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ := by
    simp only [v, S.treeLoopWord_eq]
    have h3 : S.graph.src (3, true) = 1 ∧ S.graph.tgt (3, true) = 1 := ⟨rfl, rfl⟩
    have hb : S.base = 0 := rfl
    rw [h3.1, h3.2, hb, ← T.reverse_path 0 1, hT01]
    dsimp only [S, consP, nilP]
    rw [S.read_reverse, S.read_cons, S.read_cons, S.read_nil, one_mul]
    simp [d1t, d2t, S, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.invRev]
  have hnorm_of_red : ∀ (w : FreeGroup (Fin 3)) (L : List (Fin 3 × Bool)),
      w = FreeGroup.mk L → FreeGroup.IsReduced L → FreeGroup.norm w = L.length := by
    intro w L hmk hred; change w.toWord.length = L.length
    rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]
  have hnv : FreeGroup.norm v = 5 :=
    hnorm_of_red v [(1, true), (1, true), (2, true), (1, false), (1, false)]
      (by rw [hv_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk])
      (by simp [FreeGroup.IsReduced])
  have hnu : FreeGroup.norm u = 3 :=
    hnorm_of_red u [(0, true), (1, false), (1, false)]
      (by rw [hu_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk])
      (by simp [FreeGroup.IsReduced])
  have huv_norm : FreeGroup.norm (u * v) = 4 :=
    hnorm_of_red (u * v) [(0, true), (2, true), (1, false), (1, false)]
      (by
        rw [hu_eq, hv_eq]
        simp only [mul_assoc, inv_mul_cancel_left]
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk])
      (by simp [FreeGroup.IsReduced])
  have huv_ne : u ≠ v⁻¹ := fun h ↦ by
    have hn := congrArg FreeGroup.norm h; rw [FreeGroup.norm_inv_eq, hnu, hnv] at hn; omega
  have hnot1 : ¬ HasNielsenProperty₁ genSet := fun h1 ↦ by
    have hle := ((hasNielsenProperty₁_iff genSet).mp h1).2 u hu_mem v hv_mem huv_ne; omega
  exact ⟨S, T, O, hS_folded, hS_core, hO, hnot1,
    fun hN ↦ hnot1 ((isNielsenSystem_iff genSet).mp hN).1⟩

end ErratumNonGeodesicTree

end Papers.arxiv_2106_11552
