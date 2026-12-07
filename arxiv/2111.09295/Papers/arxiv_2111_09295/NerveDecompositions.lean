module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Topology.Coarse.MetricCover
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

/-!
# Nerves of Coverings and Hierarchical Tree-Like Decompositions

Formalization of nerve complexes, simplicial trees/forests, and hierarchical tree-like and
forest-like decompositions (`DefRef{HTLD}`) from Section 5 (`SecRef{EX}`) of Douglas Lenseth and
Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric
parallelization"* (`arXiv:2111.09295v2`), under standard Lean axioms.

## Main declarations

- `mem_nerve_univ_iff`, `oneSkeleton_nerve_adj_iff`, `induce_oneSkeleton_nerve_adj_iff`,
  `IsSimplicialForest`, `dimension_nerve_le_one`, `IsSimplicialTree`,
  `IsSimplicialTreeNonempty`, `isAcyclic_of_level_parent`, `isTree_of_level_parent`.
- `IsTreeLikeDecomp`, `IsForestLikeDecomp`, `HierarchicalTreeDecomp`, `HierarchicalForestDecomp`,
  `HierarchicalTreeDecomp.toForest`, `HierarchicalForestDecomp.restrict`.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

universe u

/-! ### 1. Nerves of Coverings, Simplicial Forests/Trees, and Graded Parent Graphs -/

section NervesAndTrees

/-- Characterization of faces in the canonical nerve `PreAbstractSimplicialComplex.nerve Set.univ U`
of `U : ι → Set X`. -/
theorem mem_nerve_univ_iff {ι X : Type*} (U : ι → Set X) (s : Finset ι) :
    s ∈ PreAbstractSimplicialComplex.nerve Set.univ U ↔
      s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty := by
  rw [PreAbstractSimplicialComplex.mem_nerve_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, Set.subset_univ _, h3⟩⟩

/-- Adjacency in the $1$-skeleton `(PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton`. -/
theorem oneSkeleton_nerve_adj_iff {ι X : Type*} (U : ι → Set X) (i j : ι) :
    (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.Adj i j ↔
      i ≠ j ∧ (U i ∩ U j).Nonempty := by
  classical
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj, mem_nerve_univ_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hxi, hxj⟩ ↦ ?_⟩
  · simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hx
    exact ⟨hx i (Or.inl rfl), hx j (Or.inr rfl)⟩
  · refine ⟨⟨i, by simp⟩, x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton]
    rintro k (rfl | rfl) <;> assumption

/-- Adjacency in the induced $1$-skeleton of `PreAbstractSimplicialComplex.nerve Set.univ U` on
nonempty cover members `{i : ι // (U i).Nonempty}`. -/
theorem induce_oneSkeleton_nerve_adj_iff {ι X : Type*} (U : ι → Set X)
    (i j : {i : ι // (U i).Nonempty}) :
    ((PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.induce
        {i : ι | (U i).Nonempty}).Adj i j ↔
      i.1 ≠ j.1 ∧ (U i.1 ∩ U j.1).Nonempty := by
  change (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.Adj i.1 j.1 ↔ _
  exact oneSkeleton_nerve_adj_iff U i.1 j.1

/-- `U : ι → Set X` is a **simplicial forest** if no three indices share a point and the
$1$-skeleton of its nerve is acyclic. -/
def IsSimplicialForest {ι X : Type*} (U : ι → Set X) : Prop :=
  (∀ s : Finset ι, 3 ≤ s.card → ¬ (⋂ i ∈ s, U i).Nonempty) ∧
    (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.IsAcyclic

/-- The nerve of any simplicial forest has dimension at most $1$. -/
theorem dimension_nerve_le_one {ι X : Type*} (U : ι → Set X) (h : IsSimplicialForest U) :
    PreAbstractSimplicialComplex.dimension (PreAbstractSimplicialComplex.nerve Set.univ U) ≤ 1 := by
  refine PreAbstractSimplicialComplex.dimension_le_iff.mpr fun s hs ↦ ?_
  have hne : (⋂ i ∈ s, U i).Nonempty := ((mem_nerve_univ_iff U s).mp hs).2
  have hlt : ¬ (3 ≤ s.card) := fun h3 ↦ h.1 s h3 hne
  exact_mod_cast (by omega : s.card - 1 ≤ 1)

theorem IsSimplicialForest.mono {ι X : Type*} {U V : ι → Set X}
    (h : IsSimplicialForest U) (hsub : ∀ i, V i ⊆ U i) : IsSimplicialForest V :=
  ⟨fun s hs ⟨x, hx⟩ ↦ h.1 s hs ⟨x, Set.mem_iInter₂.mpr fun i hi ↦
    hsub i (Set.mem_iInter₂.mp hx i hi)⟩,
   SimpleGraph.IsAcyclic.anti
     (G := (PreAbstractSimplicialComplex.nerve Set.univ V).oneSkeleton)
     (G' := (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton)
     (fun a b hadj ↦ (oneSkeleton_nerve_adj_iff U a b).mpr <|
       let ⟨hne, x, hxa, hxb⟩ := (oneSkeleton_nerve_adj_iff V a b).mp hadj
       ⟨hne, x, hsub _ hxa, hsub _ hxb⟩) h.2⟩

theorem IsSimplicialForest.comap {ι κ X : Type*} (U : ι → Set X) (f : κ ↪ ι)
    (h : IsSimplicialForest U) : IsSimplicialForest (U ∘ f) := by
  classical
  refine ⟨fun s hs ⟨x, hx⟩ ↦ h.1 (s.image f) ?_ ⟨x, ?_⟩,
    SimpleGraph.IsAcyclic.comap
      (G := (PreAbstractSimplicialComplex.nerve Set.univ (U ∘ f)).oneSkeleton)
      (G' := (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton)
      ⟨f, fun {a b} hadj ↦ (oneSkeleton_nerve_adj_iff U (f a) (f b)).mpr <|
        let ⟨hne, hne'⟩ := (oneSkeleton_nerve_adj_iff (U ∘ f) a b).mp hadj
        ⟨f.injective.ne hne, hne'⟩⟩ f.injective h.2⟩
  · rwa [Finset.card_image_of_injective s f.injective]
  · simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢; rintro _ ⟨i, hi, rfl⟩; exact hx i hi

theorem IsSimplicialForest.inter {ι X : Type*} {U : ι → Set X}
    (h : IsSimplicialForest U) (Y : Set X) : IsSimplicialForest (fun i ↦ Y ∩ U i) :=
  h.mono fun _ ↦ Set.inter_subset_right

theorem IsSimplicialForest.preimage {ι X Y : Type*} {U : ι → Set X}
    (h : IsSimplicialForest U) (f : Y → X) : IsSimplicialForest (fun i ↦ f ⁻¹' (U i)) :=
  ⟨fun s hs ⟨y, hy⟩ ↦ h.1 s hs ⟨f y, by simpa using hy⟩,
    SimpleGraph.IsAcyclic.anti
      (G := (PreAbstractSimplicialComplex.nerve Set.univ fun i ↦ f ⁻¹' U i).oneSkeleton)
      (G' := (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton)
      (fun a b hadj ↦ (oneSkeleton_nerve_adj_iff U a b).mpr <|
        let ⟨hne, y, hyi, hyj⟩ := (oneSkeleton_nerve_adj_iff _ a b).mp hadj
        ⟨hne, f y, hyi, hyj⟩) h.2⟩

/-- `U : ι → Set X` is a **simplicial tree** if it is a simplicial forest and the $1$-skeleton
of its nerve on nonempty members is a tree. -/
def IsSimplicialTree {ι X : Type*} (U : ι → Set X) : Prop :=
  Nonempty {i : ι // (U i).Nonempty} ∧ IsSimplicialForest U ∧
    ((PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.induce
      {i : ι | (U i).Nonempty}).IsTree

/-- Strong form of `IsSimplicialTree` when every indexed member `U i` is nonempty. -/
def IsSimplicialTreeNonempty {ι X : Type*} (U : ι → Set X) : Prop :=
  (∀ i : ι, (U i).Nonempty) ∧ IsSimplicialForest U ∧
    (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.IsTree

theorem IsSimplicialTree.isSimplicialForest {ι X : Type*} {U : ι → Set X}
    (h : IsSimplicialTree U) : IsSimplicialForest U := h.2.1

theorem IsSimplicialTree.inter_isSimplicialForest {ι X : Type*} {U : ι → Set X}
    (h : IsSimplicialTree U) (Y : Set X) : IsSimplicialForest (fun i ↦ Y ∩ U i) :=
  h.isSimplicialForest.inter Y

theorem isSimplicialTree_iff_isSimplicialTreeNonempty {ι X : Type*} {U : ι → Set X}
    (hne : ∀ i : ι, (U i).Nonempty) : IsSimplicialTree U ↔ IsSimplicialTreeNonempty U := by
  let e : (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.induce
      {i : ι | (U i).Nonempty} ≃g (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton :=
    { toFun := Subtype.val, invFun := fun i ↦ ⟨i, hne i⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine ⟨fun ⟨_, hf, ht⟩ ↦ ⟨hne, hf, e.isTree_iff.mp ht⟩, fun ⟨_, hf, ht⟩ ↦ ?_⟩
  obtain ⟨i₀⟩ := ht.connected.nonempty
  exact ⟨⟨⟨i₀, hne i₀⟩⟩, hf, e.isTree_iff.mpr ht⟩

theorem IsSimplicialTree.preimage_of_surjective {ι X Y : Type*} {U : ι → Set X}
    (h : IsSimplicialTree U) {f : Y → X} (hf : Function.Surjective f) :
    IsSimplicialTree (fun i ↦ f ⁻¹' (U i)) := by
  obtain ⟨⟨i₀, hi₀⟩⟩ := h.1
  have hne : ∀ i : ι, (f ⁻¹' U i).Nonempty ↔ (U i).Nonempty := fun i ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨f y, hy⟩, fun ⟨x, hx⟩ ↦
      let ⟨y, hy⟩ := hf x; ⟨y, show f y ∈ U i from hy.symm ▸ hx⟩⟩
  let e : (PreAbstractSimplicialComplex.nerve Set.univ fun i ↦ f ⁻¹' U i).oneSkeleton.induce
        {i : ι | (f ⁻¹' U i).Nonempty} ≃g
      (PreAbstractSimplicialComplex.nerve Set.univ U).oneSkeleton.induce
        {i : ι | (U i).Nonempty} :=
    { toFun := fun i ↦ ⟨i.1, (hne i.1).mp i.2⟩, invFun := fun i ↦ ⟨i.1, (hne i.1).mpr i.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_rel_iff' := fun {a b} ↦ by
        simp only [induce_oneSkeleton_nerve_adj_iff]
        refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx1, hx2⟩ ↦ ?_,
          fun ⟨y, hy1, hy2⟩ ↦ ⟨f y, hy1, hy2⟩⟩
        obtain ⟨y, rfl⟩ := hf x; exact ⟨y, hx1, hx2⟩ }
  exact ⟨⟨⟨i₀, (hne i₀).mpr hi₀⟩⟩, h.2.1.preimage f, e.isTree_iff.mpr h.2.2⟩

/-- **Graded Unique-Parent Forest Theorem**: if `G : SimpleGraph V` admits `level : V → ℕ` such
that every edge joins adjacent levels and every vertex has at most one parent at `level v - 1`,
then `G` is acyclic. -/
theorem isAcyclic_of_level_parent {V : Type*} (G : SimpleGraph V) (level : V → ℕ)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → level u + 1 = level v ∨ level v + 1 = level u)
    (hparent : ∀ ⦃u₁ u₂ v : V⦄,
      G.Adj u₁ v → level u₁ + 1 = level v → G.Adj u₂ v → level u₂ + 1 = level v → u₁ = u₂) :
    G.IsAcyclic := by
  intro w p hp
  set n := p.length; have hn3 : 3 ≤ n := hp.three_le_length
  have hLlen : p.support.length = n + 1 := p.length_support
  have hL0 : p.support[0]'(by omega) = w := p.support_getElem_zero
  have hLn : p.support[n]'(by omega) = w := p.support_getElem_length
  have hchain : ∀ k (hk : k < n),
      G.Adj (p.support[k]'(by omega)) (p.support[k + 1]'(by omega)) :=
    fun k hk ↦ (List.isChain_iff_getElem.mp p.isChain_adj_support) k (by omega)
  have hnodup : ∀ a b (ha1 : 1 ≤ a) (ha2 : a ≤ n) (hb1 : 1 ≤ b) (hb2 : b ≤ n),
      p.support[a]'(by omega) = p.support[b]'(by omega) → a = b := by
    intro a b ha1 ha2 hb1 hb2 heq
    have htail_len : p.support.tail.length = n := by rw [List.length_tail, hLlen]; omega
    have hget : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ n),
        p.support.tail[k - 1]'(by rw [htail_len]; omega) = p.support[k]'(by omega) :=
      fun k hk1 hk2 ↦ by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => arg 1; rw [← p.cons_tail_support]
        conv_rhs => arg 2; rw [hk_eq]
        exact List.getElem_cons_succ w p.support.tail (k - 1) (by simp; omega)
    have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have hsub : a - 1 = b - 1 := Fin.ext_iff.mp (@hinj ⟨a - 1, by rw [htail_len]; omega⟩
      ⟨b - 1, by rw [htail_len]; omega⟩
      (by change p.support.tail[a - 1]'(by rw [htail_len]; omega) =
            p.support.tail[b - 1]'(by rw [htail_len]; omega)
          rw [hget a ha1 ha2, hget b hb1 hb2, heq]))
    omega
  obtain ⟨i, hi_mem, himax⟩ := Finset.exists_max_image (Finset.range n)
    (fun k ↦ if hk : k < n then level (p.support[k]'(by omega)) else 0)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hi_lt : i < n := Finset.mem_range.mp hi_mem
  have himax' : ∀ k (hk : k < n),
      level (p.support[k]'(by omega)) ≤ level (p.support[i]'(by omega)) :=
    fun k hk ↦ by simpa [hk, hi_lt] using himax k (Finset.mem_range.mpr hk)
  have hpar : ∀ u (hadj : G.Adj u (p.support[i]'(by omega)))
      (hle : level u ≤ level (p.support[i]'(by omega))),
      level u + 1 = level (p.support[i]'(by omega)) :=
    fun u hadj hle ↦ by rcases hstep hadj with h | h <;> omega
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have hadj1 : G.Adj (p.support[1]'(by omega)) (p.support[0]'(by omega)) :=
      (hchain 0 (by omega)).symm
    have hadj2 : G.Adj (p.support[n - 1]'(by omega)) (p.support[0]'(by omega)) := by
      have h := hchain (n - 1) (by omega); have hn1 : n - 1 + 1 = n := by omega
      simpa only [hn1, hLn, ← hL0] using h
    have heq := hparent hadj1 (hpar _ hadj1 (himax' 1 (by omega)))
      hadj2 (hpar _ hadj2 (himax' (n - 1) (by omega)))
    exact absurd (hnodup 1 (n - 1) le_rfl (by omega) (by omega) (by omega) heq) (by omega)
  · have hadj1 : G.Adj (p.support[i - 1]'(by omega)) (p.support[i]'(by omega)) := by
      have h := hchain (i - 1) (by omega); have hi1 : i - 1 + 1 = i := by omega
      simpa only [hi1] using h
    have h1 := hpar _ hadj1 (himax' (i - 1) (by omega))
    by_cases hi_last : i + 1 < n
    · have hadj2 : G.Adj (p.support[i + 1]'(by omega)) (p.support[i]'(by omega)) :=
        (hchain i hi_lt).symm
      have heq := hparent hadj1 h1 hadj2 (hpar _ hadj2 (himax' (i + 1) hi_last))
      rcases Nat.eq_zero_or_pos (i - 1) with hi0 | hipos'
      · have hLi0 : p.support[i - 1]'(by omega) = p.support[0]'(by omega) := by simp [hi0]
        exact absurd (hnodup (i + 1) n (by omega) (by omega) (by omega) le_rfl
          (heq.symm.trans (hLi0.trans (hL0.trans hLn.symm)))) (by omega)
      · exact absurd (hnodup (i - 1) (i + 1) hipos' (by omega) (by omega) (by omega) heq)
          (by omega)
    · have hin : i + 1 = n := by omega
      have hadj2 : G.Adj (p.support[0]'(by omega)) (p.support[i]'(by omega)) := by
        simpa only [hin, hLn, ← hL0] using (hchain i hi_lt).symm
      have heq := hparent hadj1 h1 hadj2 (hpar _ hadj2 (himax' 0 (by omega)))
      exact absurd (hnodup (i - 1) n (by omega) (by omega) (by omega) le_rfl
        (heq.trans (hL0.trans hLn.symm))) (by omega)

/-- **Graded Unique-Parent Tree Theorem**: if in addition `r : V` is the unique level-`0` vertex
and every `v ≠ r` has an adjacent parent at `level v - 1`, then `G.IsTree`. -/
theorem isTree_of_level_parent {V : Type*} (G : SimpleGraph V) (level : V → ℕ) (r : V)
    (hr0 : level r = 0) (hr_uniq : ∀ v : V, level v = 0 → v = r)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → level u + 1 = level v ∨ level v + 1 = level u)
    (hparent : ∀ ⦃u₁ u₂ v : V⦄,
      G.Adj u₁ v → level u₁ + 1 = level v → G.Adj u₂ v → level u₂ + 1 = level v → u₁ = u₂)
    (hex : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ level u + 1 = level v) : G.IsTree := by
  have : Nonempty V := ⟨r⟩
  refine ⟨SimpleGraph.Connected.mk ?_, isAcyclic_of_level_parent G level hstep hparent⟩
  have hreach : ∀ k : ℕ, ∀ v : V, level v = k → G.Reachable r v := by
    intro k; induction k with
    | zero => intro v hv; rw [hr_uniq v hv]
    | succ m ih =>
      intro v hv
      have hne : v ≠ r := fun hvr ↦ by rw [hvr, hr0] at hv; exact Nat.zero_ne_add_one m hv
      obtain ⟨u, hadj, _⟩ := hex v hne
      exact (ih u (by omega)).trans hadj.reachable
  exact fun u v ↦ (hreach (level u) u rfl).symm.trans (hreach (level v) v rfl)

end NervesAndTrees

/-! ### 2. Hierarchical Tree-Like and Forest-Like Decompositions (`DefRef{HTLD}`) -/

section HierarchicalDecompositions

/-- `U : ι → Set X` is a **tree-like decomposition with margin `k`** (`DefRef{HTLD}`). -/
def IsTreeLikeDecomp (X : Type*) [MetricSpace X] (k : ℝ) {ι : Type*} (U : ι → Set X) : Prop :=
  Metric.IsCoverFamily (Set.range U) ∧ IsSimplicialTree (fun i ↦ Metric.thicken k (U i))

/-- `U : ι → Set X` is a **forest-like decomposition with margin `k`**. -/
def IsForestLikeDecomp (X : Type*) [MetricSpace X] (k : ℝ) {ι : Type*} (U : ι → Set X) : Prop :=
  Metric.IsCoverFamily (Set.range U) ∧ IsSimplicialForest (fun i ↦ Metric.thicken k (U i))

theorem IsTreeLikeDecomp.isForestLikeDecomp {X : Type*} [MetricSpace X] {k : ℝ}
    {ι : Type*} {U : ι → Set X} (h : IsTreeLikeDecomp X k U) : IsForestLikeDecomp X k U :=
  ⟨h.1, h.2.isSimplicialForest⟩

theorem IsForestLikeDecomp.restrict {X : Type*} [MetricSpace X] {k : ℝ}
    {ι : Type*} {U : ι → Set X} (h : IsForestLikeDecomp X k U) (Y : Set X) :
    IsForestLikeDecomp ↥Y k (fun i ↦ (Subtype.val : ↥Y → X) ⁻¹' (U i)) :=
  ⟨Metric.isCoverFamily_range.mpr fun y ↦ let ⟨_, ⟨i, rfl⟩, hy⟩ := h.1 y.1; ⟨i, hy⟩,
   ⟨fun s hs ⟨⟨v, _⟩, hv⟩ ↦ h.2.1 s hs ⟨v, Set.mem_iInter₂.mpr fun i hi ↦
      let ⟨u, hu, hdu⟩ := Set.mem_iInter₂.mp hv i hi; ⟨u.1, hu, hdu⟩⟩,
    SimpleGraph.IsAcyclic.anti
      (G := (PreAbstractSimplicialComplex.nerve Set.univ
        fun i ↦ Metric.thicken k ((Subtype.val : ↥Y → X) ⁻¹' U i)).oneSkeleton)
      (G' := (PreAbstractSimplicialComplex.nerve Set.univ
        fun i ↦ Metric.thicken k (U i)).oneSkeleton)
      (fun a b hadj ↦ (oneSkeleton_nerve_adj_iff _ a b).mpr <|
        let ⟨hne, ⟨v, _⟩, ⟨u₁, hu₁, hd₁⟩, ⟨u₂, hu₂, hd₂⟩⟩ :=
          (oneSkeleton_nerve_adj_iff _ a b).mp hadj
        ⟨hne, v, ⟨u₁.1, hu₁, hd₁⟩, ⟨u₂.1, hu₂, hd₂⟩⟩) h.2.2⟩⟩

private lemma thicken_image_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (k : ℝ) (S : Set X) :
    Metric.thicken k (e '' S) = e.symm ⁻¹' Metric.thicken k S := by
  ext y; simp only [Metric.mem_thicken, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; rw [← e.apply_symm_apply y, e.dist_eq] at h; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← e.apply_symm_apply y, e.dist_eq]; exact h

theorem IsTreeLikeDecomp.map_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {k : ℝ} {ι : Type*} {U : ι → Set X} (e : X ≃ᵢ Y) (h : IsTreeLikeDecomp X k U) :
    IsTreeLikeDecomp Y k (fun i ↦ e '' U i) :=
  ⟨Metric.isCoverFamily_range.mpr fun y ↦
    let ⟨_, ⟨i, rfl⟩, hx⟩ := h.1 (e.symm y); ⟨i, e.symm y, hx, e.apply_symm_apply y⟩,
   by simp_rw [thicken_image_isometryEquiv e k]; exact h.2.preimage_of_surjective e.symm.surjective⟩

theorem IsForestLikeDecomp.map_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {k : ℝ} {ι : Type*} {U : ι → Set X} (e : X ≃ᵢ Y) (h : IsForestLikeDecomp X k U) :
    IsForestLikeDecomp Y k (fun i ↦ e '' U i) :=
  ⟨Metric.isCoverFamily_range.mpr fun y ↦
    let ⟨_, ⟨i, rfl⟩, hx⟩ := h.1 (e.symm y); ⟨i, e.symm y, hx, e.apply_symm_apply y⟩,
   by simp_rw [thicken_image_isometryEquiv e k]; exact h.2.preimage e.symm⟩

/-- **Hierarchical tree-like decomposition** of margin `k` and depth `D` (`DefRef{HTLD}`). -/
inductive HierarchicalTreeDecomp :
    ∀ (X : Type u) [MetricSpace X], ℝ → ℕ → Set (Set X) → Prop where
  | zero {X : Type u} [MetricSpace X] {k : ℝ} : HierarchicalTreeDecomp X k 0 {Set.univ}
  | succ {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ} {ι : Type u}
      (U : ι → Set X) (P : ∀ i : ι, Set (Set ↥(U i))) :
      IsTreeLikeDecomp X k U →
      (∀ i : ι, (U i).Nonempty → HierarchicalTreeDecomp ↥(U i) k D (P i)) →
      HierarchicalTreeDecomp X k (D + 1)
        (⋃ (i : ι) (_hi : (U i).Nonempty),
          (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i)

/-- **Hierarchical forest-like decomposition** of margin `k` and depth `D`. -/
inductive HierarchicalForestDecomp :
    ∀ (X : Type u) [MetricSpace X], ℝ → ℕ → Set (Set X) → Prop where
  | zero {X : Type u} [MetricSpace X] {k : ℝ} : HierarchicalForestDecomp X k 0 {Set.univ}
  | succ {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ} {ι : Type u}
      (U : ι → Set X) (P : ∀ i : ι, Set (Set ↥(U i))) :
      IsForestLikeDecomp X k U →
      (∀ i : ι, HierarchicalForestDecomp ↥(U i) k D (P i)) →
      HierarchicalForestDecomp X k (D + 1)
        (⋃ i : ι, (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i)

theorem HierarchicalTreeDecomp.isCoverFamily {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ}
    {P : Set (Set X)} (h : HierarchicalTreeDecomp X k D P) : Metric.IsCoverFamily P := by
  induction h with
  | zero => exact fun x ↦ ⟨Set.univ, Set.mem_singleton _, Set.mem_univ x⟩
  | succ U P hU _ ih =>
    intro x; obtain ⟨_, ⟨i, rfl⟩, hx⟩ := hU.1 x
    obtain ⟨S, hS, hxS⟩ := ih i ⟨x, hx⟩ ⟨x, hx⟩
    exact ⟨Subtype.val '' S, Set.mem_iUnion₂.mpr ⟨i, ⟨x, hx⟩, S, hS, rfl⟩, ⟨x, hx⟩, hxS, rfl⟩

theorem HierarchicalForestDecomp.isCoverFamily {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ}
    {P : Set (Set X)} (h : HierarchicalForestDecomp X k D P) : Metric.IsCoverFamily P := by
  induction h with
  | zero => exact fun x ↦ ⟨Set.univ, Set.mem_singleton _, Set.mem_univ x⟩
  | succ U P hU _ ih =>
    intro x; obtain ⟨_, ⟨i, rfl⟩, hx⟩ := hU.1 x
    obtain ⟨S, hS, hxS⟩ := ih i ⟨x, hx⟩
    exact ⟨Subtype.val '' S, Set.mem_iUnion.mpr ⟨i, S, hS, rfl⟩, ⟨x, hx⟩, hxS, rfl⟩

theorem HierarchicalTreeDecomp.of_nonempty {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ}
    {ι : Type u} (U : ι → Set X) (hne : ∀ i : ι, (U i).Nonempty)
    (P : ∀ i : ι, Set (Set ↥(U i))) (hU : IsTreeLikeDecomp X k U)
    (hsub : ∀ i : ι, HierarchicalTreeDecomp ↥(U i) k D (P i)) :
    HierarchicalTreeDecomp X k (D + 1)
      (⋃ i : ι, (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
  have heq : (⋃ (i : ι) (_hi : (U i).Nonempty),
      (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) =
      (⋃ i : ι, (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
    ext Q; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨i, _, S, hS, hQ⟩ ↦ ⟨i, S, hS, hQ⟩, fun ⟨i, S, hS, hQ⟩ ↦ ⟨i, hne i, S, hS, hQ⟩⟩
  rw [← heq]; exact HierarchicalTreeDecomp.succ U P hU (fun i _ ↦ hsub i)

theorem HierarchicalForestDecomp.succ_nonempty {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ}
    {ι : Type u} (U : ι → Set X) (P : ∀ i : ι, Set (Set ↥(U i)))
    (hU : IsForestLikeDecomp X k U)
    (hsub : ∀ i : ι, (U i).Nonempty → HierarchicalForestDecomp ↥(U i) k D (P i)) :
    HierarchicalForestDecomp X k (D + 1)
      (⋃ (i : ι) (_hi : (U i).Nonempty),
        (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
  let ι' := {i : ι // (U i).Nonempty}
  have hU' : IsForestLikeDecomp X k (fun i : ι' ↦ U i.1) :=
    ⟨Metric.isCoverFamily_range.mpr fun x ↦
      let ⟨_, ⟨i, rfl⟩, hx⟩ := hU.1 x; ⟨⟨i, ⟨x, hx⟩⟩, hx⟩,
     hU.2.comap (fun i ↦ Metric.thicken k (U i)) ⟨Subtype.val, Subtype.val_injective⟩⟩
  have heq : (⋃ i : ι', (fun S : Set ↥(U i.1) ↦ (Subtype.val : ↥(U i.1) → X) '' S) '' P i.1) =
      (⋃ (i : ι) (_hi : (U i).Nonempty),
        (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
    ext Q; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨⟨i, hi⟩, S, hS, hQ⟩ ↦ ⟨i, hi, S, hS, hQ⟩,
      fun ⟨i, hi, S, hS, hQ⟩ ↦ ⟨⟨i, hi⟩, S, hS, hQ⟩⟩
  rw [← heq]
  exact HierarchicalForestDecomp.succ (fun i : ι' ↦ U i.1) (fun i : ι' ↦ P i.1) hU'
    (fun i ↦ hsub i.1 i.2)

/-- Every hierarchical tree-like decomposition is a hierarchical forest-like decomposition. -/
theorem HierarchicalTreeDecomp.toForest {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ}
    {P : Set (Set X)} (h : HierarchicalTreeDecomp X k D P) : HierarchicalForestDecomp X k D P := by
  induction h with
  | zero => exact HierarchicalForestDecomp.zero
  | succ U P hU _ ih => exact HierarchicalForestDecomp.succ_nonempty U P hU.isForestLikeDecomp ih

private def subIsometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (S : Set X) : ↥S ≃ᵢ ↥(e '' S) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, let ⟨x, hx, hxy⟩ := y.2; by simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ e.dist_eq x₁.1 x₂.1

private lemma subIsometryEquiv_image_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (U : Set X) (S : Set ↥U) :
    (Subtype.val : ↥(e '' U) → Y) '' ((subIsometryEquiv e U) '' S) =
      e '' ((Subtype.val : ↥U → X) '' S) := by
  ext y; simp only [Set.mem_image, subIsometryEquiv, Equiv.coe_fn_mk, IsometryEquiv.coe_mk]
  constructor
  · rintro ⟨_, ⟨⟨x, hxU⟩, hxS, rfl⟩, rfl⟩; exact ⟨x, ⟨⟨x, hxU⟩, hxS, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨⟨x', hxU⟩, hxS, rfl⟩, rfl⟩
    exact ⟨⟨e x', x', hxU, rfl⟩, ⟨⟨x', hxU⟩, hxS, rfl⟩, rfl⟩

theorem HierarchicalTreeDecomp.map_isometryEquiv {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {k : ℝ} {D : ℕ} {P : Set (Set X)} (e : X ≃ᵢ Y) (h : HierarchicalTreeDecomp X k D P) :
    HierarchicalTreeDecomp Y k D ((fun Q : Set X ↦ e '' Q) '' P) := by
  induction h generalizing Y with
  | zero =>
    rw [Set.image_singleton, Set.image_univ_of_surjective e.surjective]
    exact HierarchicalTreeDecomp.zero
  | @succ X _ k D ι U P hU _ ih =>
    let V : ι → Set Y := fun i ↦ e '' U i
    let P' : ∀ i : ι, Set (Set ↥(V i)) :=
      fun i ↦ (fun S : Set ↥(U i) ↦ (subIsometryEquiv e (U i)) '' S) '' P i
    have hde := HierarchicalTreeDecomp.succ V P' (hU.map_isometryEquiv e)
      fun i ⟨_, x, hx, _⟩ ↦ ih i ⟨x, hx⟩ (subIsometryEquiv e (U i))
    have himg : (⋃ (i : ι) (_hi : (V i).Nonempty),
          (fun S : Set ↥(V i) ↦ (Subtype.val : ↥(V i) → Y) '' S) '' P' i) =
        (fun Q : Set X ↦ e '' Q) ''
          (⋃ (i : ι) (_hi : (U i).Nonempty),
            (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
      ext Q; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨i, ⟨_, x, hx, _⟩, _, ⟨S, hS, rfl⟩, rfl⟩
        exact ⟨Subtype.val '' S, ⟨i, ⟨x, hx⟩, S, hS, rfl⟩,
          (subIsometryEquiv_image_eq e (U i) S).symm⟩
      · rintro ⟨_, ⟨i, ⟨x, hx⟩, S, hS, rfl⟩, rfl⟩
        exact ⟨i, ⟨e x, x, hx, rfl⟩, (subIsometryEquiv e (U i)) '' S, ⟨S, hS, rfl⟩,
          subIsometryEquiv_image_eq e (U i) S⟩
    rwa [← himg]

theorem HierarchicalForestDecomp.map_isometryEquiv {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {k : ℝ} {D : ℕ} {P : Set (Set X)} (e : X ≃ᵢ Y) (h : HierarchicalForestDecomp X k D P) :
    HierarchicalForestDecomp Y k D ((fun Q : Set X ↦ e '' Q) '' P) := by
  induction h generalizing Y with
  | zero =>
    rw [Set.image_singleton, Set.image_univ_of_surjective e.surjective]
    exact HierarchicalForestDecomp.zero
  | @succ X _ k D ι U P hU _ ih =>
    let V : ι → Set Y := fun i ↦ e '' U i
    let P' : ∀ i : ι, Set (Set ↥(V i)) :=
      fun i ↦ (fun S : Set ↥(U i) ↦ (subIsometryEquiv e (U i)) '' S) '' P i
    have hde := HierarchicalForestDecomp.succ V P' (hU.map_isometryEquiv e)
      fun i ↦ ih i (subIsometryEquiv e (U i))
    have himg : (⋃ i : ι, (fun S : Set ↥(V i) ↦ (Subtype.val : ↥(V i) → Y) '' S) '' P' i) =
        (fun Q : Set X ↦ e '' Q) ''
          (⋃ i : ι, (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
      ext Q; simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨i, _, ⟨S, hS, rfl⟩, rfl⟩
        exact ⟨Subtype.val '' S, ⟨i, S, hS, rfl⟩, (subIsometryEquiv_image_eq e (U i) S).symm⟩
      · rintro ⟨_, ⟨i, S, hS, rfl⟩, rfl⟩
        exact ⟨i, (subIsometryEquiv e (U i)) '' S, ⟨S, hS, rfl⟩,
          subIsometryEquiv_image_eq e (U i) S⟩
    rwa [← himg]

/-- Restricting a hierarchical forest-like decomposition of `X` to any subset `Y : Set X` yields a
hierarchical forest-like decomposition of `↥Y` with the same margin `k` and depth `D`. -/
theorem HierarchicalForestDecomp.restrict {X : Type u} [MetricSpace X] {k : ℝ} {D : ℕ}
    {P : Set (Set X)} (h : HierarchicalForestDecomp X k D P) (Y : Set X) :
    HierarchicalForestDecomp ↥Y k D ((fun Q : Set X ↦ (Subtype.val : ↥Y → X) ⁻¹' Q) '' P) := by
  induction h with
  | zero => rw [Set.image_singleton, Set.preimage_univ]; exact HierarchicalForestDecomp.zero
  | @succ X _ k D ι U P hU _ ih =>
    let UY : ι → Set ↥Y := fun i ↦ (Subtype.val : ↥Y → X) ⁻¹' (U i)
    let Z : ∀ i : ι, Set ↥(U i) := fun i ↦ {x : ↥(U i) | x.1 ∈ Y}
    let eSub : ∀ i : ι, ↥(Z i) ≃ᵢ ↥(UY i) := fun i ↦
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩,
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let P' : ∀ i : ι, Set (Set ↥(UY i)) := fun i ↦
      (fun A : Set ↥(Z i) ↦ (eSub i) '' A) ''
        ((fun S : Set ↥(U i) ↦ (Subtype.val : ↥(Z i) → ↥(U i)) ⁻¹' S) '' P i)
    have hde := HierarchicalForestDecomp.succ UY P' (hU.restrict Y)
      fun i ↦ (ih i (Z i)).map_isometryEquiv (eSub i)
    have hpre : ∀ (i : ι) (S : Set ↥(U i)),
        (Subtype.val : ↥(UY i) → ↥Y) ''
          ((eSub i) '' ((Subtype.val : ↥(Z i) → ↥(U i)) ⁻¹' S)) =
        (Subtype.val : ↥Y → X) ⁻¹' ((Subtype.val : ↥(U i) → X) '' S) := by
      intro i S; ext y
      simp only [Set.mem_image, Set.mem_preimage, eSub, Equiv.coe_fn_mk, IsometryEquiv.coe_mk]
      constructor
      · rintro ⟨_, ⟨⟨⟨x, hxU⟩, hxY⟩, hxS, rfl⟩, rfl⟩; exact ⟨⟨x, hxU⟩, hxS, rfl⟩
      · rintro ⟨⟨x, hxU⟩, hxS, hyx⟩
        have hyU : y.1 ∈ U i := hyx ▸ hxU
        refine ⟨⟨y, hyU⟩, ⟨⟨⟨y.1, hyU⟩, y.2⟩, ?_, rfl⟩, Subtype.ext rfl⟩
        convert hxS using 2; exact hyx.symm
    have himg : (⋃ i : ι, (fun T : Set ↥(UY i) ↦ (Subtype.val : ↥(UY i) → ↥Y) '' T) '' P' i) =
        (fun Q : Set X ↦ (Subtype.val : ↥Y → X) ⁻¹' Q) ''
          (⋃ i : ι, (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → X) '' S) '' P i) := by
      ext Q; simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨i, _, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Subtype.val '' S, ⟨i, S, hS, rfl⟩, (hpre i S).symm⟩
      · rintro ⟨_, ⟨i, S, hS, rfl⟩, rfl⟩
        refine ⟨i, (eSub i) '' ((Subtype.val : ↥(Z i) → ↥(U i)) ⁻¹' S),
          ⟨(Subtype.val : ↥(Z i) → ↥(U i)) ⁻¹' S, ⟨S, hS, rfl⟩, rfl⟩, hpre i S⟩
    rwa [← himg]

theorem HierarchicalTreeDecomp.prodLeft (M : Type u) [MetricSpace M] [Nonempty M]
    {N : Type u} [MetricSpace N] {k : ℝ} (hk : 0 ≤ k) {D : ℕ} {P : Set (Set N)}
    (h : HierarchicalTreeDecomp N k D P) :
    HierarchicalTreeDecomp (M × N) k D ((fun S : Set N ↦ (Prod.snd : M × N → N) ⁻¹' S) '' P) := by
  induction h with
  | zero => rw [Set.image_singleton, Set.preimage_univ]; exact HierarchicalTreeDecomp.zero
  | @succ N _ k D ι U P hU _ ih =>
    let V : ι → Set (M × N) := fun i ↦ Prod.snd ⁻¹' (U i)
    have hthick : ∀ i : ι, Metric.thicken k (V i) = Prod.snd ⁻¹' Metric.thicken k (U i) := by
      intro i; ext ⟨m, n⟩; simp only [Metric.mem_thicken, Set.mem_preimage, V]
      exact ⟨fun ⟨⟨_, n'⟩, hn', hd⟩ ↦ ⟨n', hn', (le_max_right _ _).trans hd⟩,
        fun ⟨n', hn', hd⟩ ↦ ⟨(m, n'), hn', by rw [Prod.dist_eq, dist_self]; exact max_le hk hd⟩⟩
    have hV : IsTreeLikeDecomp (M × N) k V :=
      ⟨Metric.isCoverFamily_range.mpr fun p ↦ let ⟨_, ⟨i, rfl⟩, hn⟩ := hU.1 p.2; ⟨i, hn⟩,
       by simp_rw [hthick]; exact hU.2.preimage_of_surjective Prod.snd_surjective⟩
    let eSub : ∀ i : ι, M × ↥(U i) ≃ᵢ ↥(V i) := fun i ↦
      { toFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, invFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩),
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let P' : ∀ i : ι, Set (Set ↥(V i)) := fun i ↦
      (fun A : Set (M × ↥(U i)) ↦ (eSub i) '' A) ''
        ((fun S : Set ↥(U i) ↦ (Prod.snd : M × ↥(U i) → ↥(U i)) ⁻¹' S) '' P i)
    have hde := HierarchicalTreeDecomp.succ V P' hV
      fun i ⟨⟨_, n⟩, hn⟩ ↦ (ih i ⟨n, hn⟩ hk).map_isometryEquiv (eSub i)
    have himg : (⋃ (i : ι) (_hi : (V i).Nonempty),
          (fun T : Set ↥(V i) ↦ (Subtype.val : ↥(V i) → M × N) '' T) '' P' i) =
        (fun S : Set N ↦ (Prod.snd : M × N → N) ⁻¹' S) ''
          (⋃ (i : ι) (_hi : (U i).Nonempty),
            (fun S : Set ↥(U i) ↦ (Subtype.val : ↥(U i) → N) '' S) '' P i) := by
      ext Q; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨i, ⟨⟨_, n⟩, hn⟩, _, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Subtype.val '' S, ⟨i, ⟨n, hn⟩, S, hS, rfl⟩,
          by ext ⟨m, n'⟩; simp [eSub, V]⟩
      · rintro ⟨_, ⟨i, ⟨n, hn⟩, S, hS, rfl⟩, rfl⟩
        refine ⟨i, ⟨(Classical.arbitrary M, n), hn⟩,
          (eSub i) '' ((Prod.snd : M × ↥(U i) → ↥(U i)) ⁻¹' S),
          ⟨(Prod.snd : M × ↥(U i) → ↥(U i)) ⁻¹' S, ⟨S, hS, rfl⟩, rfl⟩,
          by ext ⟨m, n'⟩; simp [eSub, V]⟩
    rwa [← himg]

end HierarchicalDecompositions

end Papers.arxiv_2111_09295
