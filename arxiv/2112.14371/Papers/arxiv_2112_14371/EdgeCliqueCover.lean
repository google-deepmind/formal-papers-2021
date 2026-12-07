module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang
   Cheon, Suh-Ryung Kim, Bumtle Kang, "Structural properties of Toeplitz graphs",
   arXiv:2112.14371v1, https://arxiv.org/abs/2112.14371v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vertex and Edge Clique Cover Numbers of Simple Graphs

Foundational definitions and theorems for vertex clique covers ($\theta_v$) and edge clique covers
($\theta_E$) used in the formalization of `arXiv:2112.14371v1`:

1. **Vertex clique covers and complement chromatic duality (Eq. (1))**:
   `IsVertexCliqueCover`, `IsCliqueCoverable`, `cliqueCoverNumber`, `vertexCliqueCoverNum`,
   `coe_vertexCliqueCoverNum_eq_chromaticNumber_compl` ($\theta_v(G) = \chi(\overline{G})$),
   clique-number lower bound `div_le_vertexCliqueCoverNum_of_cliqueNum_le`,
   isomorphism invariance, and connected-component additivity.
2. **Edge clique covers**:
   `IsEdgeCliqueCover`, `IsEdgeCliqueCoverable`, `edgeCliqueCoverNum`, pairwise
   clique-incompatible edge lower bound `card_le_edgeCliqueCoverNum_of_pairwise_not_isClique`,
   base values on `⊥` and `⊤`, isomorphism invariance, and connected-component additivity.
-/

public section

namespace Papers.arxiv_2112_14371

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### 1. Vertex Clique Covers and Complement Chromatic Duality -/

/-- A family `f : ι → Set V` is a **vertex clique cover** of `G` if every `f i` is a clique in `G`
and the union of the sets `f i` is `Set.univ`. -/
@[expose] def IsVertexCliqueCover {ι : Type*} (G : SimpleGraph V) (f : ι → Set V) : Prop :=
  (∀ i, G.IsClique (f i)) ∧ (⋃ i, f i) = Set.univ

/-- `G` is `k`-clique-coverable if its vertex set can be covered by `k` cliques. -/
@[expose] def IsCliqueCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → Set V, IsVertexCliqueCover G f

/-- Expansion of `IsCliqueCoverable` in terms of `Fin k`-indexed vertex clique covers. -/
theorem isCliqueCoverable_iff_exists_isVertexCliqueCover_fin {k : ℕ} :
    IsCliqueCoverable G k ↔ ∃ f : Fin k → Set V, IsVertexCliqueCover G f := Iff.rfl

/-- `G` is `k`-clique-coverable iff its complement `Gᶜ` is `k`-colorable. -/
theorem isCliqueCoverable_iff_colorable_compl {k : ℕ} :
    IsCliqueCoverable G k ↔ Gᶜ.Colorable k := by
  constructor
  · rintro ⟨f, hcl, hcov⟩
    have hex (v : V) : ∃ i : Fin k, v ∈ f i := by
      have : v ∈ ⋃ i, f i := hcov ▸ Set.mem_univ v
      exact Set.mem_iUnion.mp this
    refine ⟨Coloring.mk (fun v ↦ Classical.choose (hex v)) ?_⟩
    intro u v hadj heq
    have hu : u ∈ f (Classical.choose (hex u)) := Classical.choose_spec (hex u)
    have hv : v ∈ f (Classical.choose (hex u)) := heq ▸ Classical.choose_spec (hex v)
    exact hadj.2 (hcl _ hu hv hadj.1)
  · rintro ⟨c⟩
    refine ⟨fun i ↦ {v | c v = i}, fun i u hu v hv huv ↦ ?_, ?_⟩
    · by_contra hnadj
      exact c.valid ⟨huv, hnadj⟩ (hu.trans hv.symm)
    · ext v
      exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨c v, rfl⟩⟩

/-- Monotonicity of `IsCliqueCoverable` in the number of cliques. -/
theorem IsCliqueCoverable.mono {m n : ℕ} (hmn : m ≤ n) (hm : IsCliqueCoverable G m) :
    IsCliqueCoverable G n :=
  isCliqueCoverable_iff_colorable_compl.mpr
    ((isCliqueCoverable_iff_colorable_compl.mp hm).mono hmn)

/-- Every finite graph `G` is `(Nat.card V)`-clique-coverable. -/
theorem isCliqueCoverable_card [Finite V] (G : SimpleGraph V) :
    IsCliqueCoverable G (Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isCliqueCoverable_iff_colorable_compl, Nat.card_eq_fintype_card]
  exact Gᶜ.colorable_of_fintype

/-- The `ℕ∞`-valued vertex clique cover number $\theta_v(G)$. -/
@[expose] noncomputable def cliqueCoverNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (IsCliqueCoverable G), (n : ℕ∞)

/-- Complement chromatic duality (Eq. (1)): $\theta_v(G) = \chi(\overline{G})$ in `ℕ∞`. -/
theorem cliqueCoverNumber_eq_chromaticNumber_compl (G : SimpleGraph V) :
    cliqueCoverNumber G = Gᶜ.chromaticNumber := by
  have hset : Set.ofPred (IsCliqueCoverable G) = Set.ofPred Gᶜ.Colorable := by
    ext k
    exact isCliqueCoverable_iff_colorable_compl
  rw [cliqueCoverNumber, chromaticNumber, hset]

/-- The `ℕ`-valued vertex clique cover number $\theta_v(G)$ for a finite graph `G`. -/
noncomputable def vertexCliqueCoverNum [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (⟨Nat.card V, isCliqueCoverable_card G⟩ : ∃ n, IsCliqueCoverable G n)

/-- `vertexCliqueCoverNum G ≤ k` iff `G` is `k`-clique-coverable. -/
theorem vertexCliqueCoverNum_le_iff [Finite V] {k : ℕ} :
    vertexCliqueCoverNum G ≤ k ↔ IsCliqueCoverable G k := by
  classical
  unfold vertexCliqueCoverNum
  refine ⟨fun h ↦ (Nat.find_spec (⟨Nat.card V, isCliqueCoverable_card G⟩ :
      ∃ n, IsCliqueCoverable G n)).mono h, fun h ↦ Nat.find_min' _ h⟩

/-- The `ℕ`-valued `vertexCliqueCoverNum` coerces to the `ℕ∞`-valued `cliqueCoverNumber`. -/
theorem coe_vertexCliqueCoverNum_eq_cliqueCoverNumber [Finite V] (G : SimpleGraph V) :
    (vertexCliqueCoverNum G : ℕ∞) = cliqueCoverNumber G := by
  rw [cliqueCoverNumber]
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun k hk ↦ Nat.cast_le.mpr (vertexCliqueCoverNum_le_iff.mpr hk)
  · exact iInf₂_le (vertexCliqueCoverNum G) (vertexCliqueCoverNum_le_iff.mp le_rfl)

/-- Complement chromatic duality (Eq. (1)) for finite graphs:
`(vertexCliqueCoverNum G : ℕ∞) = Gᶜ.chromaticNumber`. -/
theorem coe_vertexCliqueCoverNum_eq_chromaticNumber_compl [Finite V] (G : SimpleGraph V) :
    (vertexCliqueCoverNum G : ℕ∞) = Gᶜ.chromaticNumber :=
  (coe_vertexCliqueCoverNum_eq_cliqueCoverNumber G).trans
    (cliqueCoverNumber_eq_chromaticNumber_compl G)

/-- `ℕ`-valued complement chromatic duality (Eq. (1)):
`vertexCliqueCoverNum G = Gᶜ.chromaticNumber.toNat`. -/
theorem vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl [Finite V] (G : SimpleGraph V) :
    vertexCliqueCoverNum G = Gᶜ.chromaticNumber.toNat := by
  rw [← coe_vertexCliqueCoverNum_eq_chromaticNumber_compl, ENat.toNat_natCast]

/-- The vertex clique cover number of the edgeless graph `⊥` equals `Nat.card V`. -/
@[scoped simp] theorem vertexCliqueCoverNum_bot [Finite V] :
    vertexCliqueCoverNum (⊥ : SimpleGraph V) = Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  have h := coe_vertexCliqueCoverNum_eq_chromaticNumber_compl (⊥ : SimpleGraph V)
  rw [compl_bot, chromaticNumber_top, ← Nat.card_eq_fintype_card] at h
  exact Nat.cast_injective h

/-- Graph isomorphisms preserve `vertexCliqueCoverNum`. -/
theorem Iso.vertexCliqueCoverNum_eq [Finite V] [Finite W] (e : G ≃g H) :
    vertexCliqueCoverNum G = vertexCliqueCoverNum H := by
  have h : (vertexCliqueCoverNum G : ℕ∞) = (vertexCliqueCoverNum H : ℕ∞) := by
    rw [coe_vertexCliqueCoverNum_eq_chromaticNumber_compl,
      coe_vertexCliqueCoverNum_eq_chromaticNumber_compl]
    let ec : Gᶜ ≃g Hᶜ :=
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro u v
          simp only [compl_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff, e.map_adj_iff] }
    exact chromaticNumber_congr ec
  exact Nat.cast_injective h

/-- Clique-size lower bound on `vertexCliqueCoverNum`: if `0 < c` and `G.cliqueNum ≤ c`, then
`(Nat.card V + c - 1) / c ≤ vertexCliqueCoverNum G`. -/
theorem div_le_vertexCliqueCoverNum_of_cliqueNum_le [Finite V] {c : ℕ} (hc : 0 < c)
    (hcl : G.cliqueNum ≤ c) :
    (Nat.card V + c - 1) / c ≤ vertexCliqueCoverNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨f, hcl_f, hcov_f⟩ := vertexCliqueCoverNum_le_iff.mp (le_refl (vertexCliqueCoverNum G))
  have hcard_le : Fintype.card V ≤ vertexCliqueCoverNum G * c := by
    have huniv : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion fun i ↦ (f i).toFinset := by
      intro v _
      have hv : v ∈ ⋃ i, f i := hcov_f ▸ Set.mem_univ v
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Set.mem_toFinset.mpr hi⟩
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ (Finset.univ.biUnion fun i ↦ (f i).toFinset).card := Finset.card_le_card huniv
      _ ≤ ∑ i : Fin (vertexCliqueCoverNum G), (f i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (vertexCliqueCoverNum G), c := Finset.sum_le_sum fun i _ ↦ by
            have hcl_i : G.IsClique (((f i).toFinset : Finset V) : Set V) := by
              simpa using hcl_f i
            exact hcl_i.card_le_cliqueNum.trans hcl
      _ = vertexCliqueCoverNum G * c := by simp
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.succ_mul]; omega))

/-- Connected-component additivity of `vertexCliqueCoverNum`. -/
theorem vertexCliqueCoverNum_eq_sum_connectedComponent_equiv [Finite V] {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (e : ι ≃ G.ConnectedComponent) :
    vertexCliqueCoverNum G = ∑ r : ι, vertexCliqueCoverNum (G.induce (e r).supp) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [vertexCliqueCoverNum_le_iff]
    let k : ι → ℕ := fun r ↦ vertexCliqueCoverNum (G.induce (e r).supp)
    have hcov_r : ∀ r : ι, ∃ f : Fin (k r) → Set (e r).supp,
        IsVertexCliqueCover (G.induce (e r).supp) f := fun r ↦
      vertexCliqueCoverNum_le_iff.mp (le_refl (k r))
    let f_r : ∀ r : ι, Fin (k r) → Set (e r).supp := fun r ↦ Classical.choose (hcov_r r)
    have hf_r : ∀ r : ι, IsVertexCliqueCover (G.induce (e r).supp) (f_r r) := fun r ↦
      Classical.choose_spec (hcov_r r)
    let eqv : Fin (∑ r : ι, k r) ≃ (r : ι) × Fin (k r) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨fun j ↦ Subtype.val '' f_r (eqv j).1 (eqv j).2, fun j ↦ ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (hf_r (eqv j).1).1 (eqv j).2 ha hb (fun h ↦ hab (congrArg Subtype.val h))
    · ext v
      refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
      let r := e.symm (G.connectedComponentMk v)
      have hv_supp : v ∈ (e r).supp := by
        rw [ConnectedComponent.mem_supp_iff, e.apply_symm_apply]
      have hv_u : (⟨v, hv_supp⟩ : (e r).supp) ∈ ⋃ i, f_r r i :=
        (hf_r r).2 ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv_u
      refine ⟨eqv.symm ⟨r, i⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨⟨v, hv_supp⟩, hi, rfl⟩
  · obtain ⟨f, hcl, hcov⟩ := vertexCliqueCoverNum_le_iff.mp (le_refl (vertexCliqueCoverNum G))
    let S : ι → Finset (Fin (vertexCliqueCoverNum G)) :=
      fun r ↦ Finset.univ.filter fun i ↦ (f i ∩ (e r).supp).Nonempty
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) S := by
      intro r₁ _ r₂ _ hne
      change Disjoint (S r₁) (S r₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨u, hu_f, hu_r₁⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨v, hv_f, hv_r₂⟩ := (Finset.mem_filter.mp hi₂).2
      have hreach : G.Reachable u v := by
        by_cases huv : u = v
        · exact huv ▸ Reachable.rfl
        · exact (hcl i hu_f hv_f huv).reachable
      have heq : e r₁ = e r₂ := by
        rw [ConnectedComponent.mem_supp_iff] at hu_r₁ hv_r₂
        exact hu_r₁.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hv_r₂)
      exact hne (e.injective heq)
    have hle_r (r : ι) : vertexCliqueCoverNum (G.induce (e r).supp) ≤ (S r).card := by
      rw [vertexCliqueCoverNum_le_iff]
      let eqv : Fin (S r).card ≃ S r := (Fintype.equivFinOfCardEq (Fintype.card_coe (S r))).symm
      refine ⟨fun j ↦ Subtype.val ⁻¹' f (eqv j).1, fun j a ha b hb hab ↦ ?_, ?_⟩
      · exact hcl (eqv j).1 ha hb (Subtype.coe_ne_coe.mpr hab)
      · ext v
        refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
        have hv : v.1 ∈ ⋃ i, f i := hcov ▸ Set.mem_univ v.1
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
        have hiS : i ∈ S r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v.1, hi, v.2⟩⟩
        exact ⟨eqv.symm ⟨i, hiS⟩, by simpa using hi⟩
    calc ∑ r : ι, vertexCliqueCoverNum (G.induce (e r).supp)
        ≤ ∑ r : ι, (S r).card := Finset.sum_le_sum fun r _ ↦ hle_r r
      _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin (vertexCliqueCoverNum G))).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = vertexCliqueCoverNum G := by simp

/-! ### 2. Edge Clique Covers -/

/-- A family `f : ι → Set V` is an **edge clique cover** of `G` if every `f i` is a clique in `G`
and every edge `G.Adj u v` is contained in some `f i`. -/
@[expose] def IsEdgeCliqueCover {ι : Type*} (G : SimpleGraph V) (f : ι → Set V) : Prop :=
  (∀ i, G.IsClique (f i)) ∧ ∀ u v, G.Adj u v → ∃ i, u ∈ f i ∧ v ∈ f i

/-- `G` is `k`-edge-clique-coverable if its edges can be covered by `k` cliques. -/
@[expose] def IsEdgeCliqueCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → Set V, IsEdgeCliqueCover G f

/-- Expansion of `IsEdgeCliqueCoverable` in terms of `Fin k`-indexed families of cliques. -/
theorem isEdgeCliqueCoverable_iff_exists_fin {k : ℕ} :
    IsEdgeCliqueCoverable G k ↔
      ∃ f : Fin k → Set V, (∀ i, G.IsClique (f i)) ∧ ∀ u v, G.Adj u v → ∃ i, u ∈ f i ∧ v ∈ f i :=
  Iff.rfl

/-- Monotonicity of `IsEdgeCliqueCoverable` in the number of cliques. -/
theorem IsEdgeCliqueCoverable.mono {m n : ℕ} (hmn : m ≤ n) (hm : IsEdgeCliqueCoverable G m) :
    IsEdgeCliqueCoverable G n := by
  obtain ⟨f, hcl, hcov⟩ := hm
  refine ⟨fun i ↦ if h : i.val < m then f ⟨i.val, h⟩ else ∅, fun i ↦ ?_, fun u v hadj ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hcl ⟨i.val, h⟩
    · exact isClique_empty
  · obtain ⟨j, hu, hv⟩ := hcov u v hadj
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hmn⟩, by simp [j.isLt, hu, hv]⟩

/-- Every finite graph admits a finite edge clique cover (covering each ordered pair of adjacent
vertices by its 2-element clique). -/
theorem exists_isEdgeCliqueCoverable [Finite V] (G : SimpleGraph V) :
    ∃ k, IsEdgeCliqueCoverable G k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let E := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  let eqv : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  refine ⟨E.card, fun i ↦ {(eqv i).1.1, (eqv i).1.2}, fun i ↦ ?_, fun u v hadj ↦ ?_⟩
  · have hp := (Finset.mem_filter.mp (eqv i).2).2
    exact isClique_pair.mpr fun _ ↦ hp
  · have hp : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    exact ⟨eqv.symm ⟨(u, v), hp⟩, by simp⟩

/-- The **edge clique cover number** $\theta_E(G)$ of a finite graph `G`. -/
noncomputable def edgeCliqueCoverNum [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_isEdgeCliqueCoverable G)

/-- `edgeCliqueCoverNum G ≤ k` iff `G` is `k`-edge-clique-coverable. -/
theorem edgeCliqueCoverNum_le_iff [Finite V] {k : ℕ} :
    edgeCliqueCoverNum G ≤ k ↔ IsEdgeCliqueCoverable G k := by
  classical
  unfold edgeCliqueCoverNum
  exact ⟨fun h ↦ (Nat.find_spec (exists_isEdgeCliqueCoverable G)).mono h, fun h ↦ Nat.find_min' _ h⟩

/-- `edgeCliqueCoverNum G = 0` iff `G` has no edges (`G = ⊥`). -/
theorem edgeCliqueCoverNum_eq_zero_iff [Finite V] :
    edgeCliqueCoverNum G = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, edgeCliqueCoverNum_le_iff]
  constructor
  · rintro ⟨f, _, hcov⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    obtain ⟨i, _⟩ := hcov u v hadj
    exact Fin.elim0 i
  · rintro rfl
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ hadj ↦ False.elim hadj⟩

/-- The edgeless graph `⊥` has edge clique cover number `0`. -/
@[scoped simp] theorem edgeCliqueCoverNum_bot [Finite V] :
    edgeCliqueCoverNum (⊥ : SimpleGraph V) = 0 :=
  edgeCliqueCoverNum_eq_zero_iff.mpr rfl

/-- On a subsingleton vertex type, `⊤` is edgeless and has edge clique cover number `0`. -/
theorem edgeCliqueCoverNum_top_of_subsingleton [Finite V] [Subsingleton V] :
    edgeCliqueCoverNum (⊤ : SimpleGraph V) = 0 := by
  rw [edgeCliqueCoverNum_eq_zero_iff]
  ext u v
  simp [Subsingleton.elim u v]

/-- On a nontrivial finite vertex type, the complete graph `⊤` has edge clique cover number `1`. -/
theorem edgeCliqueCoverNum_top_of_nontrivial [Finite V] [Nontrivial V] :
    edgeCliqueCoverNum (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [edgeCliqueCoverNum_le_iff]
    exact ⟨fun _ ↦ Set.univ, fun _ u _ v _ huv ↦ huv, fun _ _ _ ↦ ⟨0, trivial, trivial⟩⟩
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hne : (⊤ : SimpleGraph V) ≠ ⊥ := fun h ↦ by
      have hadj : (⊤ : SimpleGraph V).Adj u v := huv
      rw [h] at hadj
      exact hadj
    have h0 := mt edgeCliqueCoverNum_eq_zero_iff.mp hne
    omega

/-- Graph isomorphisms preserve `edgeCliqueCoverNum`. -/
theorem Iso.edgeCliqueCoverNum_eq [Finite V] [Finite W] (e : G ≃g H) :
    edgeCliqueCoverNum G = edgeCliqueCoverNum H := by
  have hcov_iff (k : ℕ) : IsEdgeCliqueCoverable G k ↔ IsEdgeCliqueCoverable H k := by
    constructor
    · rintro ⟨f, hcl, hcov⟩
      refine ⟨fun i ↦ e '' f i, fun i ↦ ?_, fun u v hadj ↦ ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact e.map_adj_iff.mpr (hcl i ha hb (fun h ↦ hab (congrArg e h)))
      · obtain ⟨i, hu, hv⟩ := hcov (e.symm u) (e.symm v) (e.symm.map_adj_iff.mpr hadj)
        exact ⟨i, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
    · rintro ⟨f, hcl, hcov⟩
      refine ⟨fun i ↦ e.symm '' f i, fun i ↦ ?_, fun u v hadj ↦ ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact e.symm.map_adj_iff.mpr (hcl i ha hb (fun h ↦ hab (congrArg e.symm h)))
      · obtain ⟨i, hu, hv⟩ := hcov (e u) (e v) (e.map_adj_iff.mpr hadj)
        exact ⟨i, ⟨e u, hu, e.symm_apply_apply u⟩, ⟨e v, hv, e.symm_apply_apply v⟩⟩
  refine le_antisymm ?_ ?_
  · rw [edgeCliqueCoverNum_le_iff, hcov_iff, ← edgeCliqueCoverNum_le_iff]
  · rw [edgeCliqueCoverNum_le_iff, ← hcov_iff, ← edgeCliqueCoverNum_le_iff]

/-- **Pairwise clique-incompatible edge lower bound**: if `u i` and `v i` form a family of edges
indexed by `ι` such that no two distinct edges lie in a common clique, then
`Fintype.card ι ≤ edgeCliqueCoverNum G`. -/
theorem card_le_edgeCliqueCoverNum_of_pairwise_not_isClique [Finite V] {ι : Type*} [Fintype ι]
    {u v : ι → V} (hadj : ∀ i, G.Adj (u i) (v i))
    (hpair : ∀ i j, i ≠ j → ¬ G.IsClique ({u i, v i, u j, v j} : Set V)) :
    Fintype.card ι ≤ edgeCliqueCoverNum G := by
  obtain ⟨f, hcl, hcov⟩ := edgeCliqueCoverNum_le_iff.mp (le_refl (edgeCliqueCoverNum G))
  let g : ι → Fin (edgeCliqueCoverNum G) := fun i ↦ Classical.choose (hcov (u i) (v i) (hadj i))
  have hg (i : ι) : u i ∈ f (g i) ∧ v i ∈ f (g i) :=
    Classical.choose_spec (hcov (u i) (v i) (hadj i))
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    refine hpair i j hne ((hcl (g i)).subset ?_)
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (hg i).1
    · exact (hg i).2
    · exact hij ▸ (hg j).1
    · exact hij ▸ (hg j).2
  simpa using Fintype.card_le_of_injective g hinj

/-- Connected-component additivity of `edgeCliqueCoverNum`. -/
theorem edgeCliqueCoverNum_eq_sum_connectedComponent_equiv [Finite V] {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (e : ι ≃ G.ConnectedComponent) :
    edgeCliqueCoverNum G = ∑ r : ι, edgeCliqueCoverNum (G.induce (e r).supp) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [edgeCliqueCoverNum_le_iff]
    let k : ι → ℕ := fun r ↦ edgeCliqueCoverNum (G.induce (e r).supp)
    have hcov_r : ∀ r : ι, ∃ f : Fin (k r) → Set (e r).supp,
        IsEdgeCliqueCover (G.induce (e r).supp) f := fun r ↦
      edgeCliqueCoverNum_le_iff.mp (le_refl (k r))
    let f_r : ∀ r : ι, Fin (k r) → Set (e r).supp := fun r ↦ Classical.choose (hcov_r r)
    have hf_r : ∀ r : ι, IsEdgeCliqueCover (G.induce (e r).supp) (f_r r) := fun r ↦
      Classical.choose_spec (hcov_r r)
    let eqv : Fin (∑ r : ι, k r) ≃ (r : ι) × Fin (k r) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨fun j ↦ Subtype.val '' f_r (eqv j).1 (eqv j).2, fun j ↦ ?_, fun u v hadj ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (hf_r (eqv j).1).1 (eqv j).2 ha hb (fun h ↦ hab (congrArg Subtype.val h))
    · let r := e.symm (G.connectedComponentMk u)
      have hu_supp : u ∈ (e r).supp := by
        rw [ConnectedComponent.mem_supp_iff, e.apply_symm_apply]
      have hv_supp : v ∈ (e r).supp := by
        rw [ConnectedComponent.mem_supp_iff, e.apply_symm_apply]
        exact ConnectedComponent.eq.mpr hadj.symm.reachable
      obtain ⟨i, hu_i, hv_i⟩ := (hf_r r).2 ⟨u, hu_supp⟩ ⟨v, hv_supp⟩ hadj
      refine ⟨eqv.symm ⟨r, i⟩, ?_, ?_⟩
      · dsimp only
        rw [Equiv.apply_symm_apply]
        exact ⟨⟨u, hu_supp⟩, hu_i, rfl⟩
      · dsimp only
        rw [Equiv.apply_symm_apply]
        exact ⟨⟨v, hv_supp⟩, hv_i, rfl⟩
  · obtain ⟨f, hcl, hcov⟩ := edgeCliqueCoverNum_le_iff.mp (le_refl (edgeCliqueCoverNum G))
    let S : ι → Finset (Fin (edgeCliqueCoverNum G)) :=
      fun r ↦ Finset.univ.filter fun i ↦ (f i ∩ (e r).supp).Nonempty
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) S := by
      intro r₁ _ r₂ _ hne
      change Disjoint (S r₁) (S r₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨u, hu_f, hu_r₁⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨v, hv_f, hv_r₂⟩ := (Finset.mem_filter.mp hi₂).2
      have hreach : G.Reachable u v := by
        by_cases huv : u = v
        · exact huv ▸ Reachable.rfl
        · exact (hcl i hu_f hv_f huv).reachable
      have heq : e r₁ = e r₂ := by
        rw [ConnectedComponent.mem_supp_iff] at hu_r₁ hv_r₂
        exact hu_r₁.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hv_r₂)
      exact hne (e.injective heq)
    have hle_r (r : ι) : edgeCliqueCoverNum (G.induce (e r).supp) ≤ (S r).card := by
      rw [edgeCliqueCoverNum_le_iff]
      let eqv : Fin (S r).card ≃ S r := (Fintype.equivFinOfCardEq (Fintype.card_coe (S r))).symm
      refine ⟨fun j ↦ Subtype.val ⁻¹' f (eqv j).1, fun j a ha b hb hab ↦ ?_, fun u v hadj ↦ ?_⟩
      · exact hcl (eqv j).1 ha hb (Subtype.coe_ne_coe.mpr hab)
      · obtain ⟨i, hu, hv⟩ := hcov u.1 v.1 hadj
        have hiS : i ∈ S r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨u.1, hu, u.2⟩⟩
        exact ⟨eqv.symm ⟨i, hiS⟩, by simpa using hu, by simpa using hv⟩
    calc ∑ r : ι, edgeCliqueCoverNum (G.induce (e r).supp)
        ≤ ∑ r : ι, (S r).card := Finset.sum_le_sum fun r _ ↦ hle_r r
      _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin (edgeCliqueCoverNum G))).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = edgeCliqueCoverNum G := by simp

end Papers.arxiv_2112_14371
