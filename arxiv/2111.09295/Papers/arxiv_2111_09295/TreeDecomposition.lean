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

public import Papers.arxiv_2111_09295.JetCoverings
public import Papers.arxiv_2111_09295.NerveDecompositions

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite Products of Trees, Depth-`D` Decompositions, and Layer Notation `NBBBB`

Formalization of the product-tree hierarchical decomposition theorem and the trailing-empty
coordinate layer notation `NotRef{NBBBB}` (`X(s)`, `C_x`, `\mathcal{C}(s)`) from Section 5
(`SecRef{EX}`) of Douglas Lenseth and Boris Goldfarb, *"Merging discrete Morse vector fields: a case
of stubborn geometric parallelization"* (`arXiv:2111.09295v2`, lines 935–976), under standard Lean
axioms. Also re-exports `NerveDecompositions` and `JetCoverings`.

## Main declarations

- `PiTree`, `coordSlice`, `lipschitzWith_coordProj`, `thicken_coordSlice_subset`,
  `thicken_coordSlice_eq`, `hypercube`, `thicken_hypercube_subset`, `thicken_hypercube_eq`,
  `diam_hypercube_le`, `productJetHypercubes`, `isBoundedCover_productJetHypercubes`,
  `hierarchicalTreeDecomp_piTree`, `hierarchicalForestDecomp_subset_piTree`,
  `treeProductJetHypercubes`, `hierarchicalTreeDecomp_piTreeRealization`,
  `hierarchicalForestDecomp_subset_piTreeRealization`.
- `TrailingEmptyVector`, `maxNonemptyIndex`, `isSome_iff_lt_maxNonemptyIndex`,
  `eq_none_iff_maxNonemptyIndex_le`, `indexLayer`, `optionFactorSet`, `trailingHypercube`,
  `layerHypercubes`, `isCoverFamily_layerHypercubes`, `isCoverFamily_layerHypercubes_inter`,
  `hasPointMultiplicityLE_thicken_layerHypercubes`, `hasScaleMultiplicityLE_layerHypercubes`,
  `hasScaleMultiplicityLE_layerHypercubes_inter`, `isTreeLikeDecomp_layerHypercubes_top`,
  `extendTrailingVector`, `mem_indexLayer_extendTrailingVector`,
  `isTreeLikeDecomp_layerHypercubes_fiber`.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

universe u

/-! ### 4. Finite Products of Trees, Depth-`D` Decompositions, and Notation `NBBBB` -/

section ProductTreesAndLayers

/-- Finite $\ell^\infty$ product $\prod_{i < D} T_i$ of metric spaces. -/
abbrev PiTree (D : ℕ) (T : Fin D → Type*) := ∀ i : Fin D, T i

/-- Coordinate slice $S_{i, V} = \pi_i^{-1}(V)$ in `PiTree D T`. -/
def coordSlice {D : ℕ} {T : Fin D → Type*} (i : Fin D) (V : Set (T i)) : Set (PiTree D T) :=
  (fun x : PiTree D T ↦ x i) ⁻¹' V

@[simp] theorem mem_coordSlice {D : ℕ} {T : Fin D → Type*} (i : Fin D) (V : Set (T i))
    (x : PiTree D T) : x ∈ coordSlice i V ↔ x i ∈ V := Iff.rfl

theorem lipschitzWith_coordProj {D : ℕ} (T : Fin D → Type*) [∀ i, MetricSpace (T i)]
    (i : Fin D) : LipschitzWith 1 (fun x : PiTree D T ↦ x i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_le_pi_dist x y i

theorem thicken_coordSlice_subset {D : ℕ} {T : Fin D → Type*} [∀ i, MetricSpace (T i)]
    (k : ℝ) (i : Fin D) (V : Set (T i)) :
    Metric.thicken k (coordSlice i V) ⊆ coordSlice i (Metric.thicken k V) :=
  fun x ⟨u, hu, hxu⟩ ↦ ⟨u i, hu, (dist_le_pi_dist x u i).trans hxu⟩

theorem thicken_coordSlice_eq {D : ℕ} {T : Fin D → Type*} [∀ i, MetricSpace (T i)]
    {k : ℝ} (hk : 0 ≤ k) (i : Fin D) (V : Set (T i)) :
    Metric.thicken k (coordSlice i V) = coordSlice i (Metric.thicken k V) := by
  classical
  refine Set.Subset.antisymm (thicken_coordSlice_subset k i V) fun x ⟨ui, hui, hxi⟩ ↦ ?_
  refine ⟨Function.update x i ui, by simp [hui], (dist_pi_le_iff hk).mpr fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa using hxi
  · simp [hji, hk]

/-- Hypercube $C_V = \bigcap_{i < D} \pi_i^{-1}(V_i)$ in `PiTree D T` (`NotRef{NBBBB}`). -/
def hypercube {D : ℕ} {T : Fin D → Type*} (V : ∀ i : Fin D, Set (T i)) : Set (PiTree D T) :=
  ⋂ i : Fin D, coordSlice i (V i)

@[simp] theorem mem_hypercube {D : ℕ} {T : Fin D → Type*} (V : ∀ i : Fin D, Set (T i))
    (x : PiTree D T) : x ∈ hypercube V ↔ ∀ i : Fin D, x i ∈ V i := by simp [hypercube]

theorem thicken_hypercube_subset {D : ℕ} {T : Fin D → Type*} [∀ i, MetricSpace (T i)]
    (k : ℝ) (V : ∀ i : Fin D, Set (T i)) :
    Metric.thicken k (hypercube V) ⊆ hypercube (fun i ↦ Metric.thicken k (V i)) := fun x hx ↦
  (mem_hypercube _ x).mpr fun i ↦ thicken_coordSlice_subset k i (V i) <|
    Metric.thicken_mono_set (Set.iInter_subset (fun j ↦ coordSlice j (V j)) i) hx

theorem thicken_hypercube_eq {D : ℕ} {T : Fin D → Type*} [∀ i, MetricSpace (T i)]
    {k : ℝ} (hk : 0 ≤ k) (V : ∀ i : Fin D, Set (T i)) :
    Metric.thicken k (hypercube V) = hypercube (fun i ↦ Metric.thicken k (V i)) := by
  classical
  refine Set.Subset.antisymm (thicken_hypercube_subset k V) fun x hx ↦ ?_
  choose u hu hdist using (mem_hypercube _ x).mp hx
  exact ⟨u, (mem_hypercube V u).mpr hu, (dist_pi_le_iff hk).mpr hdist⟩

theorem diam_hypercube_le {D : ℕ} {T : Fin D → Type*} [∀ i, MetricSpace (T i)]
    {M : ℝ} (hM : 0 ≤ M) {V : ∀ i : Fin D, Set (T i)}
    (hV : ∀ i : Fin D, ∀ a ∈ V i, ∀ b ∈ V i, dist a b ≤ M) :
    ∀ x ∈ hypercube V, ∀ y ∈ hypercube V, dist x y ≤ M := fun x hx y hy ↦
  (dist_pi_le_iff hM).mpr fun i ↦ hV i (x i) ((mem_hypercube V x).mp hx i)
    (y i) ((mem_hypercube V y).mp hy i)

/-- Primary hypercubes $\prod_{i < D} V_i$ formed from nonempty members of the scale-`r` jet covers
in each factor tree `T i`. -/
def productJetHypercubes {D : ℕ} (T : Fin D → Type u) [∀ i, MetricSpace (T i)]
    (v₀ : PiTree D T) (r : ℝ) : Set (Set (PiTree D T)) :=
  Set.range fun f : (∀ i : Fin D, {a : JetCoverIndex (v₀ i) r // (jetCover (v₀ i) r a).Nonempty}) ↦
    hypercube fun i ↦ jetCover (v₀ i) r (f i).1

theorem isBoundedCover_productJetHypercubes {D : ℕ} (T : Fin D → Type u) [∀ i, MetricSpace (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) :
    Metric.IsBoundedCover (6 * r) (productJetHypercubes T v₀ r) := by
  rintro _ ⟨f, rfl⟩
  exact diam_hypercube_le (by linarith) fun i a ha b hb ↦
    isBoundedCover_jetCover (v₀ i) hr _ ⟨(f i).1, rfl⟩ a ha b hb

private def piTreeHeadTailIso {D : ℕ} {T : Fin (D + 1) → Type u} [∀ i, MetricSpace (T i)]
    (S : Set (T 0)) : ↥S × (∀ j : Fin D, T j.succ) ≃ᵢ ↥(coordSlice 0 S) where
  toFun p := ⟨Fin.cons p.1.1 p.2, by simp⟩
  invFun q := (⟨q.1 0, q.2⟩, Fin.tail q.1)
  left_inv p := by rcases p with ⟨⟨x₀, hx₀⟩, xt⟩; ext i <;> simp
  right_inv q := by rcases q with ⟨x, hx⟩; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ le_antisymm
    ((dist_pi_le_iff dist_nonneg).mpr (Fin.cases (le_max_left _ _)
      fun j ↦ (dist_le_pi_dist p.2 q.2 j).trans (le_max_right _ _)))
    (max_le (dist_le_pi_dist (Fin.cons p.1.1 p.2) (Fin.cons q.1.1 q.2) 0)
      ((dist_pi_le_iff dist_nonneg).mpr fun j ↦
        dist_le_pi_dist (Fin.cons p.1.1 p.2) (Fin.cons q.1.1 q.2) j.succ))

/-- Explicit depth-`D` hierarchical tree-like decomposition with margin `r - 1` on `PiTree D T`,
whose primary sets are `productJetHypercubes T v₀ r`. -/
theorem hierarchicalTreeDecomp_piTree {D : ℕ} (T : Fin D → Type u)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) :
    HierarchicalTreeDecomp (PiTree D T) (r - 1) D (productJetHypercubes T v₀ r) := by
  induction D with
  | zero =>
    have heq : productJetHypercubes T v₀ r = {Set.univ} := by
      ext P; simp only [productJetHypercubes, Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h ▸ by ext x; simp, fun h ↦ ?_⟩
      subst h; exact ⟨fun i ↦ i.elim0, by ext x; simp⟩
    rw [heq]; exact HierarchicalTreeDecomp.zero
  | succ D ih =>
    let ι₀ := {a : JetCoverIndex (v₀ 0) r // (jetCover (v₀ 0) r a).Nonempty}
    let U₀ : ι₀ → Set (T 0) := fun a ↦ jetCover (v₀ 0) r a.1
    let U : ι₀ → Set (PiTree (D + 1) T) := fun a ↦ coordSlice 0 (U₀ a)
    have hU₀_tree : IsTreeLikeDecomp (T 0) (r - 1) U₀ := by
      have h0 := isTreeLikeDecomp_jetCover (v₀ 0) hr (by linarith) le_rfl
      refine ⟨Metric.isCoverFamily_range.mpr fun x ↦ ?_, ?_⟩
      · obtain ⟨_, ⟨a, rfl⟩, hx⟩ := h0.1 x; exact ⟨⟨a, ⟨x, hx⟩⟩, hx⟩
      · let W : JetCoverIndex (v₀ 0) r → Set (T 0) :=
          fun a ↦ Metric.thicken (r - 1) (jetCover (v₀ 0) r a)
        have hW_ne : ∀ a, (W a).Nonempty ↔ (jetCover (v₀ 0) r a).Nonempty := fun a ↦
          ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩,
            fun ⟨u, hu⟩ ↦ ⟨u, Metric.subset_thicken (by linarith) _ hu⟩⟩
        let e : ((PreAbstractSimplicialComplex.nerve Set.univ
              (fun a ↦ Metric.thicken (r - 1) (U₀ a))).oneSkeleton.induce
              {a : ι₀ | (Metric.thicken (r - 1) (U₀ a)).Nonempty}) ≃g
            ((PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.induce
              {a : JetCoverIndex (v₀ 0) r | (W a).Nonempty}) :=
          { toFun := fun a ↦ ⟨a.1.1, a.2⟩, invFun := fun a ↦ ⟨⟨a.1, (hW_ne a.1).mp a.2⟩, a.2⟩,
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
            map_rel_iff' := fun {a b} ↦ by
              simp only [induce_oneSkeleton_nerve_adj_iff]
              exact and_congr_left fun _ ↦ not_congr
                ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg (fun x : ι₀ ↦ x.1) h⟩ }
        obtain ⟨⟨a₀, ha₀⟩⟩ := h0.2.1
        exact ⟨⟨⟨⟨a₀, (hW_ne a₀).mp ha₀⟩, ha₀⟩⟩,
          h0.2.isSimplicialForest.comap W ⟨Subtype.val, Subtype.val_injective⟩,
          e.isTree_iff.mpr h0.2.2.2⟩
    have hU_ne : ∀ a : ι₀, (U a).Nonempty := fun a ↦
      ⟨Fin.cons a.2.some (Fin.tail v₀), by simpa [U, U₀] using a.2.some_mem⟩
    have hthickU : ∀ a : ι₀, Metric.thicken (r - 1) (U a) =
        (fun x : PiTree (D + 1) T ↦ x 0) ⁻¹' Metric.thicken (r - 1) (U₀ a) :=
      fun a ↦ thicken_coordSlice_eq (by linarith) 0 (U₀ a)
    have hU_tree : IsTreeLikeDecomp (PiTree (D + 1) T) (r - 1) U := by
      refine ⟨Metric.isCoverFamily_range.mpr fun x ↦ ?_, ?_⟩
      · obtain ⟨_, ⟨a, rfl⟩, hx⟩ := hU₀_tree.1 (x 0); exact ⟨a, hx⟩
      · simp_rw [hthickU]
        exact hU₀_tree.2.preimage_of_surjective fun x₀ ↦ ⟨Fin.cons x₀ (Fin.tail v₀), rfl⟩
    have ih_tail := ih (fun j : Fin D ↦ T j.succ) (fun j : Fin D ↦ v₀ j.succ)
    let P_sub (a : ι₀) : Set (Set ↥(U a)) :=
      (fun S : Set (↥(U₀ a) × (∀ j : Fin D, T j.succ)) ↦ (piTreeHeadTailIso (U₀ a)) '' S) ''
        ((fun Q : Set (∀ j : Fin D, T j.succ) ↦
          (Prod.snd : ↥(U₀ a) × (∀ j : Fin D, T j.succ) → (∀ j : Fin D, T j.succ)) ⁻¹' Q) ''
            productJetHypercubes (fun j : Fin D ↦ T j.succ) (fun j : Fin D ↦ v₀ j.succ) r)
    have hsub : ∀ a : ι₀, HierarchicalTreeDecomp ↥(U a) (r - 1) D (P_sub a) := fun a ↦ by
      have _ : Nonempty ↥(U₀ a) := ⟨⟨a.2.some, a.2.some_mem⟩⟩
      exact (ih_tail.prodLeft ↥(U₀ a) (by linarith)).map_isometryEquiv (piTreeHeadTailIso (U₀ a))
    have hde := HierarchicalTreeDecomp.of_nonempty U hU_ne P_sub hU_tree hsub
    have hset : ∀ (a : ι₀) (ft : ∀ j : Fin D,
          {b : JetCoverIndex (v₀ j.succ) r // (jetCover (v₀ j.succ) r b).Nonempty}),
        (Subtype.val : ↥(U a) → PiTree (D + 1) T) ''
          ((piTreeHeadTailIso (U₀ a)) ''
            ((Prod.snd : ↥(U₀ a) × (∀ j : Fin D, T j.succ) → (∀ j : Fin D, T j.succ)) ⁻¹'
              hypercube (fun j ↦ jetCover (v₀ j.succ) r (ft j).1))) =
        hypercube (fun i ↦ jetCover (v₀ i) r
          (Fin.cons (α := fun k ↦
            {b : JetCoverIndex (v₀ k) r // (jetCover (v₀ k) r b).Nonempty}) a ft i).1) := by
      intro a ft; ext x
      simp only [Set.mem_image, mem_hypercube, Fin.forall_fin_succ, Set.mem_preimage,
        piTreeHeadTailIso, Equiv.coe_fn_mk, IsometryEquiv.coe_mk]
      constructor
      · rintro ⟨q, ⟨⟨⟨x₀, hx₀⟩, xt⟩, hxt, hq⟩, hqx⟩
        subst hqx; rw [← hq]; exact ⟨hx₀, hxt⟩
      · rintro ⟨hx₀, hxt⟩
        refine ⟨⟨x, hx₀⟩,
          ⟨⟨⟨x 0, hx₀⟩, Fin.tail x⟩, ⟨hxt, Subtype.ext (Fin.cons_self_tail x)⟩⟩, rfl⟩
    have himg : (⋃ a : ι₀, (fun S : Set ↥(U a) ↦ (Subtype.val : ↥(U a) → PiTree (D + 1) T) '' S) ''
          P_sub a) = productJetHypercubes T v₀ r := by
      ext P; simp only [Set.mem_iUnion, Set.mem_image, productJetHypercubes, Set.mem_range]
      constructor
      · rintro ⟨a, _, ⟨_, ⟨_, ⟨ft, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Fin.cons (α := fun k ↦
          {b : JetCoverIndex (v₀ k) r // (jetCover (v₀ k) r b).Nonempty}) a ft, (hset a ft).symm⟩
      · rintro ⟨f, rfl⟩
        let f₀ : ι₀ := f 0
        let ft : ∀ j : Fin D,
            {b : JetCoverIndex (v₀ j.succ) r // (jetCover (v₀ j.succ) r b).Nonempty} :=
          fun j ↦ f j.succ
        let H := hypercube fun j ↦ jetCover (v₀ j.succ) r (ft j).1
        let Q := (Prod.snd : ↥(U₀ f₀) × (∀ j : Fin D, T j.succ) → (∀ j : Fin D, T j.succ)) ⁻¹' H
        refine ⟨f₀, (piTreeHeadTailIso (U₀ f₀)) '' Q, ⟨Q, ⟨H, ⟨ft, rfl⟩, rfl⟩, rfl⟩,
          (hset f₀ ft).trans ?_⟩
        congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rwa [← himg]

theorem hierarchicalForestDecomp_subset_piTree {D : ℕ} (T : Fin D → Type u)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) (K : Set (PiTree D T)) :
    HierarchicalForestDecomp ↥K (r - 1) D
      ((fun P : Set (PiTree D T) ↦ (Subtype.val : ↥K → PiTree D T) ⁻¹' P) ''
        productJetHypercubes T v₀ r) :=
  (hierarchicalTreeDecomp_piTree T v₀ hr).toForest.restrict K

/-- Primary jet-cover hypercubes on a finite product of metric tree realizations. -/
noncomputable def treeProductJetHypercubes {D : ℕ} {V : Fin D → Type u}
    {G : ∀ i : Fin D, SimpleGraph (V i)} (hT : ∀ i : Fin D, (G i).IsTree)
    (v₀ : ∀ i : Fin D, V i) (r : ℕ) :
    Set (Set (PiTree D fun i ↦ Metric.TreeRealization (hT i) (v₀ i))) :=
  Set.range fun f : (∀ i : Fin D,
      {a : TreeJetCoverIndex (G i) (v₀ i) r // (treeJetCover (hT i) (v₀ i) r a).Nonempty}) ↦
    hypercube fun i ↦ treeJetCover (hT i) (v₀ i) r (f i).1

theorem hierarchicalTreeDecomp_piTreeRealization {D : ℕ} {V : Fin D → Type u}
    {G : ∀ i : Fin D, SimpleGraph (V i)} (hT : ∀ i : Fin D, (G i).IsTree)
    (v₀ : ∀ i : Fin D, V i) {r : ℕ} (hr : 2 ≤ r) :
    HierarchicalTreeDecomp (PiTree D fun i ↦ Metric.TreeRealization (hT i) (v₀ i))
      ((r : ℝ) - 1) D (treeProductJetHypercubes hT v₀ r) := by
  let T : Fin D → Type u := fun i ↦ Metric.TreeRealization (hT i) (v₀ i)
  let r₀ : PiTree D T := fun i ↦ Metric.TreeRealization.root (hT i) (v₀ i)
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have h0 := hierarchicalTreeDecomp_piTree T r₀ hrR
  have heq : productJetHypercubes T r₀ (r : ℝ) = treeProductJetHypercubes hT v₀ r := by
    let e := fun i ↦ treeJetCoverEquiv (hT i) (v₀ i) hr
    ext P; simp only [productJetHypercubes, treeProductJetHypercubes, Set.mem_range]
    refine ⟨fun ⟨f, h⟩ ↦ ⟨fun i ↦ ⟨(e i).symm (f i).1, ?_⟩, ?_⟩,
      fun ⟨f, h⟩ ↦ ⟨fun i ↦ ⟨e i (f i).1, ?_⟩, ?_⟩⟩
    · have hm := (f i).2
      rwa [← (e i).apply_symm_apply (f i).1, jetCover_treeJetCoverEquiv (hT i) (v₀ i) hr] at hm
    · subst h; ext x; simp only [mem_hypercube]; refine forall_congr' fun i ↦ ?_
      have hs := jetCover_treeJetCoverEquiv (hT i) (v₀ i) hr ((e i).symm (f i).1)
      rw [(e i).apply_symm_apply (f i).1] at hs; rw [hs]
    · rw [jetCover_treeJetCoverEquiv (hT i) (v₀ i) hr]; exact (f i).2
    · subst h; ext x; simp only [mem_hypercube]; refine forall_congr' fun i ↦ ?_
      rw [jetCover_treeJetCoverEquiv (hT i) (v₀ i) hr]
  rwa [← heq]

theorem hierarchicalForestDecomp_subset_piTreeRealization {D : ℕ} {V : Fin D → Type u}
    {G : ∀ i : Fin D, SimpleGraph (V i)} (hT : ∀ i : Fin D, (G i).IsTree)
    (v₀ : ∀ i : Fin D, V i) {r : ℕ} (hr : 2 ≤ r)
    (K : Set (PiTree D fun i ↦ Metric.TreeRealization (hT i) (v₀ i))) :
    HierarchicalForestDecomp ↥K ((r : ℝ) - 1) D
      ((fun P ↦ (Subtype.val : ↥K → _) ⁻¹' P) '' treeProductJetHypercubes hT v₀ r) :=
  (hierarchicalTreeDecomp_piTreeRealization hT v₀ hr).toForest.restrict K

/-- **Trailing-empty coordinate vector** (`NotRef{NBBBB}`): `x : ∀ i : Fin D, Option (ι i)` where
`none` (unconstrained factor) propagates to all larger indices `j ≥ i`. -/
@[ext]
structure TrailingEmptyVector {D : ℕ} (ι : Fin D → Type*) where
  /-- Optional cover index at each coordinate `i : Fin D`. -/
  toFun : ∀ i : Fin D, Option (ι i)
  /-- Once `none` appears at coordinate `i`, all larger coordinates `j ≥ i` are `none`. -/
  none_propagates : ∀ ⦃i j : Fin D⦄, i ≤ j → toFun i = none → toFun j = none

instance {D : ℕ} (ι : Fin D → Type*) :
    DFunLike (TrailingEmptyVector ι) (Fin D) (fun i ↦ Option (ι i)) where
  coe := TrailingEmptyVector.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- The $1$-based highest nonempty coordinate index $d(x) \in \{0, \dots, D\}$ (`NotRef{NBBBB}`). -/
def maxNonemptyIndex {D : ℕ} {ι : Fin D → Type*} (x : TrailingEmptyVector ι) : ℕ :=
  (Finset.univ.filter fun i : Fin D ↦ (x i).isSome).card

theorem maxNonemptyIndex_le {D : ℕ} {ι : Fin D → Type*} (x : TrailingEmptyVector ι) :
    maxNonemptyIndex x ≤ D := (Finset.card_filter_le Finset.univ _).trans (by simp)

theorem isSome_iff_lt_maxNonemptyIndex {D : ℕ} {ι : Fin D → Type*}
    (x : TrailingEmptyVector ι) (i : Fin D) : (x i).isSome ↔ i.1 < maxNonemptyIndex x := by
  rw [maxNonemptyIndex, ← Fintype.card_subtype]
  rcases i with ⟨i, hi_lt⟩
  constructor
  · intro hi
    let f : Fin (i + 1) → {j : Fin D // (x j).isSome} := fun ⟨k, hk_lt⟩ ↦
      have hk_le : k ≤ i := Nat.lt_succ_iff.mp hk_lt
      ⟨⟨k, by omega⟩, by
        cases hxk : x ⟨k, by omega⟩ with
        | none =>
          have hle : (⟨k, by omega⟩ : Fin D) ≤ ⟨i, hi_lt⟩ := Fin.le_def.mpr hk_le
          have hxi : x ⟨i, hi_lt⟩ = none := x.none_propagates hle hxk
          rw [hxi] at hi; exact absurd hi Bool.false_ne_true
        | some _ => rfl⟩
    simpa using Fintype.card_le_of_injective f fun ⟨k₁, _⟩ ⟨k₂, _⟩ h ↦
      Fin.ext (by simpa [f, Fin.ext_iff] using congrArg Subtype.val h)
  · intro hlt; by_contra hnot
    have hnone : x ⟨i, hi_lt⟩ = none := by
      cases hxi : x ⟨i, hi_lt⟩ with
      | none => rfl
      | some _ => rw [hxi] at hnot; exact absurd rfl hnot
    let g : {j : Fin D // (x j).isSome} → Fin i := fun ⟨⟨j, hj_lt⟩, hj⟩ ↦
      ⟨j, by
        by_contra hge
        have hle : (⟨i, hi_lt⟩ : Fin D) ≤ ⟨j, hj_lt⟩ := Fin.le_def.mpr (Nat.le_of_not_lt hge)
        have hxj : x ⟨j, hj_lt⟩ = none := x.none_propagates hle hnone
        rw [hxj] at hj; exact absurd hj Bool.false_ne_true⟩
    set c := Fintype.card {j : Fin D // (x j).isSome}
    have hle : c ≤ i := by
      simpa [Fintype.card_fin] using (Fintype.card_le_of_injective g
        fun ⟨⟨j₁, _⟩, _⟩ ⟨⟨j₂, _⟩, _⟩ h ↦ Subtype.ext (Fin.ext (by simpa [g, Fin.ext_iff] using h)))
    exact Nat.not_lt_of_ge hle hlt

theorem eq_none_iff_maxNonemptyIndex_le {D : ℕ} {ι : Fin D → Type*}
    (x : TrailingEmptyVector ι) (i : Fin D) : x i = none ↔ maxNonemptyIndex x ≤ i.1 := by
  have h := (isSome_iff_lt_maxNonemptyIndex x i).not
  cases hxi : x i <;> simp [hxi] at h ⊢ <;> omega

private def prefixTrailingVector {D : ℕ} {ι : Fin D → Type*} {m : ℕ}
    (f : ∀ i : Fin D, i.1 < m → ι i) : TrailingEmptyVector ι where
  toFun i := if h : i.1 < m then some (f i h) else none
  none_propagates {i j} hij hnone := by
    have hi_lt := i.2; have hj_lt := j.2
    have hnot : ¬ (i.1 < m) := fun hlt ↦ by simp [hlt] at hnone
    have hij' : i.1 ≤ j.1 := hij; simp [show ¬ (j.1 < m) by omega]

private lemma maxNonemptyIndex_prefix {D : ℕ} {ι : Fin D → Type*} {m : ℕ} (hm : m ≤ D)
    (f : ∀ i : Fin D, i.1 < m → ι i) : maxNonemptyIndex (prefixTrailingVector f) = m := by
  rw [maxNonemptyIndex]
  have hfilt : (Finset.univ.filter fun i : Fin D ↦ (prefixTrailingVector f i).isSome) =
      Finset.univ.filter fun i : Fin D ↦ i.1 < m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if h : i.1 < m then some (f i h) else none).isSome = true ↔ i.1 < m
    split_ifs with hlt <;> simp [hlt]
  rw [hfilt, ← Fintype.card_subtype]
  let e : {i : Fin D // i.1 < m} ≃ Fin m :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, invFun := fun k ↦ ⟨⟨k.1, by omega⟩, k.2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Index layer $X(s) = \{x \mid D - d(x) = s\}$ (`NotRef{NBBBB}`). -/
def indexLayer {D : ℕ} (ι : Fin D → Type*) (s : ℕ) : Set (TrailingEmptyVector ι) :=
  {x : TrailingEmptyVector ι | D - maxNonemptyIndex x = s}

@[simp] theorem mem_indexLayer_iff {D : ℕ} (ι : Fin D → Type*) (s : ℕ)
    (x : TrailingEmptyVector ι) : x ∈ indexLayer ι s ↔ D - maxNonemptyIndex x = s := Iff.rfl

/-- Factor subset assigned to an optional index: `some a` selects `U a` and `none` gives
`Set.univ`. -/
def optionFactorSet {X ι : Type*} (U : ι → Set X) : Option ι → Set X
  | none => Set.univ
  | some a => U a

@[simp] theorem optionFactorSet_none {X ι : Type*} (U : ι → Set X) :
    optionFactorSet U none = Set.univ := rfl

@[simp] theorem optionFactorSet_some {X ι : Type*} (U : ι → Set X) (a : ι) :
    optionFactorSet U (some a) = U a := rfl

/-- Hypercube $C_x = \bigcap_{i < D} \pi_i^{-1}(V_{i, x_i})$ associated to $x$ (`NotRef{NBBBB}`). -/
def trailingHypercube {D : ℕ} {T : Fin D → Type*} {ι : Fin D → Type*}
    (U : ∀ i : Fin D, ι i → Set (T i)) (x : TrailingEmptyVector ι) : Set (PiTree D T) :=
  hypercube fun i ↦ optionFactorSet (U i) (x i)

/-- The layer covering $\mathcal{C}(s) = \{C_x \mid x \in X(s)\}$ (`NotRef{NBBBB}`). -/
def layerHypercubes {D : ℕ} {T : Fin D → Type*} {ι : Fin D → Type*}
    (U : ∀ i : Fin D, ι i → Set (T i)) (s : ℕ) : indexLayer ι s → Set (PiTree D T) :=
  fun x ↦ trailingHypercube U x.1

/-- For every $s \le D$ and $r > 1$, `layerHypercubes _ s` covers `PiTree D T`. -/
theorem isCoverFamily_layerHypercubes {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) {s : ℕ} (hs : s ≤ D) :
    Metric.IsCoverFamily (Set.range (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s)) := by
  classical
  refine Metric.isCoverFamily_range.mpr fun p ↦ ?_
  have hcov : ∀ i : Fin D, ∃ a : JetCoverIndex (v₀ i) r, p i ∈ jetCover (v₀ i) r a := fun i ↦ by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := isCoverFamily_jetCover (v₀ i) hr (p i); exact ⟨a, ha⟩
  choose a ha using hcov
  let x := prefixTrailingVector (m := D - s) (fun i _ ↦ a i)
  refine ⟨⟨x, by rw [mem_indexLayer_iff, maxNonemptyIndex_prefix (by omega)]; omega⟩, ?_⟩
  rw [layerHypercubes, trailingHypercube, mem_hypercube]; intro i
  change p i ∈ optionFactorSet (jetCover (v₀ i) r) (if h : i.1 < D - s then some (a i) else none)
  split_ifs with hlt <;> [exact ha i; simp]

theorem isCoverFamily_layerHypercubes_inter {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) {s : ℕ} (hs : s ≤ D) (K : Set (PiTree D T)) :
    Metric.IsCoverFamily (Set.range fun x ↦
      (Subtype.val : ↥K → PiTree D T) ⁻¹' layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x) :=
  Metric.isCoverFamily_range.mpr fun p ↦
    let ⟨_, ⟨x, rfl⟩, hx⟩ := isCoverFamily_layerHypercubes T v₀ hr hs p.1; ⟨x, hx⟩

private lemma encard_mem_thicken_layerHypercubes_le {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r m : ℝ} (hr : 1 < r) (hm0 : 0 ≤ m) (hm : m ≤ r - 1)
    {s : ℕ} (hs : s ≤ D) (z : PiTree D T) :
    {x : indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s |
      z ∈ Metric.thicken m (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x)}.encard ≤
      2 ^ (D - s) := by
  classical
  let A : ∀ i : Fin D, Set (JetCoverIndex (v₀ i) r) :=
    fun i ↦ {a | z i ∈ Metric.thicken m (jetCover (v₀ i) r a)}
  have hA_fin : ∀ i : Fin D, (A i).Finite := fun i ↦ by
    by_contra hinf
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    exact no_triple_thicken_jetCover (v₀ i) hr hm t (by omega)
      ⟨z i, Set.mem_iInter₂.mpr fun a ha ↦ ht_sub ha⟩
  have : ∀ i : Fin D, Fintype ↥(A i) := fun i ↦ (hA_fin i).fintype
  have hA_card : ∀ i : Fin D, Fintype.card ↥(A i) ≤ 2 := fun i ↦ by
    by_contra hgt
    have h3 : 3 ≤ (Finset.univ : Finset ↥(A i)).card := by rw [Finset.card_univ]; omega
    let t : Finset (JetCoverIndex (v₀ i) r) := (Finset.univ : Finset ↥(A i)).image Subtype.val
    refine no_triple_thicken_jetCover (v₀ i) hr hm t
      (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact h3) ⟨z i, ?_⟩
    simp only [t, Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨a, rfl⟩; exact a.2
  let ι := indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s
  let S : Set ι := {x : ι | z ∈ Metric.thicken m (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x)}
  let B := ∀ k : Fin (D - s), ↥(A ⟨k.1, by have hk := k.2; omega⟩)
  have hB_card : Fintype.card B ≤ 2 ^ (D - s) := by
    calc Fintype.card B
        = ∏ k : Fin (D - s), Fintype.card ↥(A ⟨k.1, by have hk := k.2; omega⟩) := Fintype.card_pi
      _ ≤ ∏ _k : Fin (D - s), 2 :=
          Finset.prod_le_prod fun k _ ↦ hA_card ⟨k.1, by have hk := k.2; omega⟩
      _ = 2 ^ (D - s) := by simp
  let φ : ↥S → B := fun ⟨x, hx⟩ k ↦ by
    have hk := k.2
    have hx' : z ∈ Metric.thicken m (hypercube fun i ↦
        optionFactorSet (jetCover (v₀ i) r) (x.1 i)) := hx
    rw [thicken_hypercube_eq hm0, mem_hypercube] at hx'
    have hzk := hx' ⟨k.1, by omega⟩
    have hmax : maxNonemptyIndex x.1 = D - s := by
      have h1 := x.2; rw [mem_indexLayer_iff] at h1; have h2 := maxNonemptyIndex_le x.1; omega
    have hsome : (x.1 ⟨k.1, by omega⟩).isSome :=
      (isSome_iff_lt_maxNonemptyIndex x.1 ⟨k.1, by omega⟩).mpr (by rw [hmax]; exact k.2)
    have hget : x.1 ⟨k.1, by omega⟩ = some ((x.1 ⟨k.1, by omega⟩).get hsome) :=
      (Option.some_get hsome).symm
    refine ⟨(x.1 ⟨k.1, by omega⟩).get hsome, ?_⟩; rw [hget] at hzk; exact hzk
  have hinj : Function.Injective φ := by
    rintro ⟨⟨x₁, hx₁⟩, _⟩ ⟨⟨x₂, hx₂⟩, _⟩ heq
    have hmax₁ : maxNonemptyIndex x₁ = D - s := by
      have h2 := maxNonemptyIndex_le x₁; rw [mem_indexLayer_iff] at hx₁; omega
    have hmax₂ : maxNonemptyIndex x₂ = D - s := by
      have h2 := maxNonemptyIndex_le x₂; rw [mem_indexLayer_iff] at hx₂; omega
    refine Subtype.ext (Subtype.ext (DFunLike.ext x₁ x₂ fun i ↦ ?_))
    by_cases hi : i.1 < D - s
    · have hk := congrArg Subtype.val (congrFun heq ⟨i.1, hi⟩); dsimp only [φ] at hk
      have hs1 : (x₁ i).isSome := (isSome_iff_lt_maxNonemptyIndex x₁ i).mpr (by omega)
      have hs2 : (x₂ i).isSome := (isSome_iff_lt_maxNonemptyIndex x₂ i).mpr (by omega)
      rw [← Option.some_get hs1, ← Option.some_get hs2, hk]
    · rw [(eq_none_iff_maxNonemptyIndex_le x₁ i).mpr (by omega),
        (eq_none_iff_maxNonemptyIndex_le x₂ i).mpr (by omega)]
  have hS_fin : Finite ↥S := Finite.of_injective φ hinj
  have : Fintype ↥S := Fintype.ofFinite ↥S
  have hS_card : Fintype.card ↥S ≤ 2 ^ (D - s) :=
    (Fintype.card_le_of_injective φ hinj).trans hB_card
  have hS_eq : (((Finset.univ : Finset ↥S).image Subtype.val : Finset ι) : Set ι) = S := by
    ext x; simp [S]
  change S.encard ≤ 2 ^ (D - s)
  rw [← hS_eq, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  exact_mod_cast hS_card

theorem hasPointMultiplicityLE_thicken_layerHypercubes {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r m : ℝ} (hr : 1 < r) (hm0 : 0 ≤ m) (hm : m ≤ r - 1)
    {s : ℕ} (hs : s ≤ D) :
    Metric.HasPointMultiplicityLE (2 ^ (D - s))
      (Metric.thicken m '' Set.range (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s)) := by
  rw [← Set.range_comp]
  exact Metric.hasPointMultiplicityLE_range_of_indexed
    (encard_mem_thicken_layerHypercubes_le T v₀ hr hm0 hm hs)

theorem hasScaleMultiplicityLE_layerHypercubes {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) {s : ℕ} (hs : s ≤ D) :
    Metric.HasScaleMultiplicityLE (r - 1) (2 ^ (D - s))
      (Set.range (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s)) := by
  refine Metric.hasScaleMultiplicityLE_range_of_indexed fun z ↦ ?_
  have heq : {x : indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s |
        (Metric.closedBall z (r - 1) ∩
          layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x).Nonempty} =
      {x : indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s |
        z ∈ Metric.thicken (r - 1) (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Metric.mem_closedBall,
      Metric.mem_thicken]
    exact ⟨fun ⟨y, hyB, hyU⟩ ↦ ⟨y, hyU, dist_comm y z ▸ hyB⟩,
      fun ⟨y, hyU, hyB⟩ ↦ ⟨y, dist_comm z y ▸ hyB, hyU⟩⟩
  rw [heq]; exact encard_mem_thicken_layerHypercubes_le T v₀ hr (by linarith) le_rfl hs z

theorem hasScaleMultiplicityLE_layerHypercubes_inter {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) {s : ℕ} (hs : s ≤ D) (K : Set (PiTree D T)) :
    Metric.HasScaleMultiplicityLE (r - 1) (2 ^ (D - s))
      (Set.range fun x ↦ (Subtype.val : ↥K → PiTree D T) ⁻¹'
        layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x) := by
  refine Metric.hasScaleMultiplicityLE_range_of_indexed fun z ↦ ?_
  have hsub : {x : indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s |
        (Metric.closedBall z (r - 1) ∩ ((Subtype.val : ↥K → PiTree D T) ⁻¹'
          layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x)).Nonempty} ⊆
      {x : indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s |
        z.1 ∈ Metric.thicken (r - 1) (layerHypercubes (fun i ↦ jetCover (v₀ i) r) s x)} := by
    rintro x ⟨y, hyB, hyU⟩; exact ⟨y.1, hyU, dist_comm y.1 z.1 ▸ Metric.mem_closedBall.mp hyB⟩
  exact (Set.encard_mono hsub).trans
    (encard_mem_thicken_layerHypercubes_le T v₀ hr (by linarith) le_rfl hs z.1)

private lemma isTreeLikeDecomp_of_surjective_coord {Y T₀ : Type*} [MetricSpace Y]
    [MetricSpace T₀] [Metric.IsRealTree T₀]
    (v₀ : T₀) {r : ℝ} (hr : 1 < r) (π : Y → T₀) (hsurj : Function.Surjective π)
    (hthick : ∀ a : JetCoverIndex v₀ r,
      Metric.thicken (r - 1) (π ⁻¹' jetCover v₀ r a) =
        π ⁻¹' Metric.thicken (r - 1) (jetCover v₀ r a))
    {ι : Type*} (e : ι ≃ JetCoverIndex v₀ r) (U : ι → Set Y)
    (hU : ∀ x : ι, U x = π ⁻¹' jetCover v₀ r (e x)) : IsTreeLikeDecomp Y (r - 1) U := by
  have h0 := isTreeLikeDecomp_jetCover v₀ hr (by linarith) le_rfl
  have hslice : IsTreeLikeDecomp Y (r - 1) (fun a ↦ π ⁻¹' jetCover v₀ r a) := by
    refine ⟨Metric.isCoverFamily_range.mpr fun y ↦ ?_, ?_⟩
    · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h0.1 (π y); exact ⟨a, ha⟩
    · simp_rw [hthick]; exact h0.2.preimage_of_surjective hsurj
  have hcov : Metric.IsCoverFamily (Set.range U) := Metric.isCoverFamily_range.mpr fun y ↦ by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hslice.1 y
    exact ⟨e.symm a, by rw [hU, e.apply_symm_apply]; exact ha⟩
  exact isTreeLikeDecomp_of_equiv e hcov hslice hU

private def headCoordVector {D : ℕ} (ι : Fin D → Type*) (i₀ : Fin D) (hi₀ : i₀.1 = 0)
    (a : ι i₀) : TrailingEmptyVector ι where
  toFun i := if h : i = i₀ then some (h ▸ a) else none
  none_propagates {i j} hij hnone := by
    by_cases hi : i = i₀
    · simp [hi] at hnone
    · have hij' : i.1 ≤ j.1 := hij
      have hj : j ≠ i₀ := fun h ↦ hi (Fin.ext (by rw [Fin.ext_iff] at h; omega))
      simp [hj]

private lemma maxNonemptyIndex_headCoordVector {D : ℕ} (ι : Fin D → Type*)
    (i₀ : Fin D) (hi₀ : i₀.1 = 0) (a : ι i₀) :
    maxNonemptyIndex (headCoordVector ι i₀ hi₀ a) = 1 := by
  rw [maxNonemptyIndex]
  have hfilt : (Finset.univ.filter fun i : Fin D ↦
      (headCoordVector ι i₀ hi₀ a i).isSome) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change (if h : i = i₀ then some (h ▸ a) else none).isSome = true ↔ i = i₀
    split_ifs with h <;> simp [h]
  rw [hfilt, Finset.card_singleton]

/-- For $D \ge 1$, the top strip layer $s = D - 1$ (`layerHypercubes _ (D - 1)`) is a tree-like
decomposition of `PiTree D T` with margin $r - 1$. -/
theorem isTreeLikeDecomp_layerHypercubes_top {D : ℕ} (hD : 1 ≤ D) (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) :
    IsTreeLikeDecomp (PiTree D T) (r - 1)
      (layerHypercubes (fun i ↦ jetCover (v₀ i) r) (D - 1)) := by
  classical
  let i₀ : Fin D := ⟨0, by omega⟩
  have hi₀ : i₀.1 = 0 := rfl
  let ι₀ := fun i : Fin D ↦ JetCoverIndex (v₀ i) r
  let ι := indexLayer ι₀ (D - 1)
  let mkVec : ι₀ i₀ → ι := fun a ↦
    ⟨headCoordVector ι₀ i₀ hi₀ a,
      by rw [mem_indexLayer_iff, maxNonemptyIndex_headCoordVector ι₀ i₀ hi₀ a]⟩
  let getIdx : ι → ι₀ i₀ := fun ⟨x, hx⟩ ↦
    have hmax : maxNonemptyIndex x = 1 := by
      have h2 := maxNonemptyIndex_le x; rw [mem_indexLayer_iff] at hx; omega
    (x i₀).get ((isSome_iff_lt_maxNonemptyIndex x i₀).mpr (by omega))
  let e : ι ≃ ι₀ i₀ :=
    { toFun := getIdx, invFun := mkVec
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hmax : maxNonemptyIndex x = 1 := by
          have h2 := maxNonemptyIndex_le x; rw [mem_indexLayer_iff] at hx; omega
        have hget : x i₀ = some (getIdx ⟨x, hx⟩) :=
          (Option.some_get ((isSome_iff_lt_maxNonemptyIndex x i₀).mpr (by omega))).symm
        refine Subtype.ext (DFunLike.ext _ x fun i ↦ ?_)
        change (if h : i = i₀ then some (h ▸ getIdx ⟨x, hx⟩) else none) = x i
        split_ifs with hi
        · subst hi; simp [hget]
        · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          exact ((eq_none_iff_maxNonemptyIndex_le x i).mpr (by omega)).symm
      right_inv := fun a ↦ by
        have hmax := maxNonemptyIndex_headCoordVector ι₀ i₀ hi₀ a
        have hlt0 : i₀.1 < maxNonemptyIndex (mkVec a).1 := by
          change i₀.1 < maxNonemptyIndex (headCoordVector ι₀ i₀ hi₀ a)
          rw [hmax, hi₀]; exact Nat.zero_lt_one
        have hsome : ((mkVec a).1 i₀).isSome :=
          (isSome_iff_lt_maxNonemptyIndex _ i₀).mpr hlt0
        have hval : (mkVec a).1 i₀ = some a := by
          change (if h : i₀ = i₀ then some (h ▸ a) else none) = some a
          simp
        exact Option.some.inj ((Option.some_get hsome).symm.trans hval) }
  refine isTreeLikeDecomp_of_surjective_coord (v₀ i₀) hr (fun p : PiTree D T ↦ p i₀)
    (fun a ↦ ⟨Function.update v₀ i₀ a, by simp⟩)
    (fun a ↦ thicken_coordSlice_eq (by linarith) i₀ (jetCover (v₀ i₀) r a)) e _ fun x ↦ ?_
  ext p; simp only [layerHypercubes, trailingHypercube, mem_hypercube, Set.mem_preimage]
  have hmax : maxNonemptyIndex x.1 = 1 := by
    have h2 := maxNonemptyIndex_le x.1; have hx := x.2; rw [mem_indexLayer_iff] at hx; omega
  have hget : x.1 i₀ = some (e x) :=
    (Option.some_get ((isSome_iff_lt_maxNonemptyIndex x.1 i₀).mpr (by omega))).symm
  refine ⟨fun hp ↦ by simpa [hget] using hp i₀, fun hp i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; simpa [hget] using hp
  · have hi_ge : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); omega
    simp [(eq_none_iff_maxNonemptyIndex_le x.1 i).mpr (by omega)]

/-- Extend a `TrailingEmptyVector` `y` at its first `none` coordinate `k`
(`k.1 = maxNonemptyIndex y`) by value `a`. -/
def extendTrailingVector {D : ℕ} {ι : Fin D → Type*}
    (y : TrailingEmptyVector ι) (k : Fin D) (hk : k.1 = maxNonemptyIndex y) (a : ι k) :
    TrailingEmptyVector ι where
  toFun i := if h : i = k then some (h ▸ a) else y i
  none_propagates {i j} hij hnone := by
    by_cases hi : i = k
    · simp [hi] at hnone
    · have hyi : y i = none := by by_contra hne; simp [hi, hne] at hnone
      have hyj : y j = none := y.none_propagates hij hyi
      by_cases hj : j = k
      · subst hj
        have hij' : i.1 ≤ j.1 := hij
        have hik : i.1 ≠ j.1 := fun hval ↦ hi (Fin.ext hval)
        have hsome := (isSome_iff_lt_maxNonemptyIndex y i).mpr (by omega)
        rw [hyi] at hsome; exact absurd hsome Bool.false_ne_true
      · simp [hj, hyj]

/-- Extending a vector in `indexLayer ι (s + 1)` at coordinate `D - 1 - s` lands in
`indexLayer ι s`. -/
theorem mem_indexLayer_extendTrailingVector {D : ℕ} {ι : Fin D → Type*} {s : ℕ}
    (hs : s < D) (y : indexLayer ι (s + 1))
    (hk : (⟨D - 1 - s, by omega⟩ : Fin D).1 = maxNonemptyIndex y.1)
    (a : ι ⟨D - 1 - s, by omega⟩) :
    extendTrailingVector y.1 ⟨D - 1 - s, by omega⟩ hk a ∈ indexLayer ι s := by
  let k : Fin D := ⟨D - 1 - s, by omega⟩
  have hk_val : k.1 = D - 1 - s := rfl
  rw [mem_indexLayer_iff, maxNonemptyIndex]
  have hfilt : (Finset.univ.filter fun i : Fin D ↦
      (extendTrailingVector y.1 k hk a i).isSome) =
      Finset.univ.filter fun i : Fin D ↦ i.1 < D - s := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if h : i = k then some (h ▸ a) else y.1 i).isSome = true ↔ i.1 < D - s
    by_cases hi : i = k
    · subst hi; simp [show k.1 < D - s by omega]
    · simp only [hi, ↓reduceDIte, isSome_iff_lt_maxNonemptyIndex, ← hk]
      have hik : i.1 ≠ k.1 := fun hval ↦ hi (Fin.ext hval)
      omega
  rw [hfilt, ← Fintype.card_subtype]
  let e : {i : Fin D // i.1 < D - s} ≃ Fin (D - s) :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, invFun := fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]; omega

/-- Inductive fiber step between layers $s + 1$ and $s$ ($s < D$): fixing a nonempty parent
hypercube `y ∈ indexLayer _ (s + 1)`, extending `y` along coordinate $k = D - 1 - s$ yields a
tree-like decomposition of `↥(trailingHypercube _ y)` with margin $r - 1$. -/
theorem isTreeLikeDecomp_layerHypercubes_fiber {D : ℕ} (T : Fin D → Type*)
    [∀ i, MetricSpace (T i)] [∀ i, Metric.IsRealTree (T i)]
    (v₀ : PiTree D T) {r : ℝ} (hr : 1 < r) {s : ℕ} (hs : s < D)
    (y : indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) (s + 1))
    (hy_ne : (trailingHypercube (fun i ↦ jetCover (v₀ i) r) y.1).Nonempty) :
    let k : Fin D := ⟨D - 1 - s, by omega⟩
    let hk : k.1 = maxNonemptyIndex y.1 := by
      have h1 := y.2; rw [mem_indexLayer_iff] at h1; have h2 := maxNonemptyIndex_le y.1
      change D - 1 - s = maxNonemptyIndex y.1; omega
    let extVec : JetCoverIndex (v₀ k) r →
        indexLayer (fun i ↦ JetCoverIndex (v₀ i) r) s := fun a ↦
      ⟨extendTrailingVector y.1 k hk a, mem_indexLayer_extendTrailingVector hs y hk a⟩
    IsTreeLikeDecomp ↥(trailingHypercube (fun i ↦ jetCover (v₀ i) r) y.1) (r - 1)
      (fun a ↦ (Subtype.val : ↥(trailingHypercube (fun i ↦ jetCover (v₀ i) r) y.1) →
        PiTree D T) ⁻¹' layerHypercubes (fun i ↦ jetCover (v₀ i) r) s (extVec a)) := by
  classical
  intro k hk extVec
  let Y := trailingHypercube (fun i ↦ jetCover (v₀ i) r) y.1
  have hy_k_none : y.1 k = none := (eq_none_iff_maxNonemptyIndex_le y.1 k).mpr (by omega)
  have hupd_mem : ∀ (p : PiTree D T) (hp : p ∈ Y) (qk : T k), Function.update p k qk ∈ Y := by
    intro p hp qk; dsimp only [Y] at hp ⊢; rw [trailingHypercube, mem_hypercube] at hp ⊢
    intro i; by_cases hi : i = k
    · subst hi; simp [hy_k_none]
    · simpa [hi] using hp i
  refine isTreeLikeDecomp_of_surjective_coord (v₀ k) hr (fun p : ↥Y ↦ p.1 k)
    (fun qk ↦ let ⟨p₀, hp₀⟩ := hy_ne; ⟨⟨Function.update p₀ k qk, hupd_mem p₀ hp₀ qk⟩, by simp⟩)
    (fun a ↦ ?_) (Equiv.refl _) _ (fun a ↦ ?_)
  · ext ⟨p, hp⟩; simp only [Metric.mem_thicken, Set.mem_preimage]
    refine ⟨fun ⟨⟨q, _⟩, hqa, hpq⟩ ↦ ⟨q k, hqa, (dist_le_pi_dist p q k).trans hpq⟩,
      fun ⟨qk, hqa, hpk⟩ ↦ ⟨⟨Function.update p k qk, hupd_mem p hp qk⟩, by simpa using hqa,
        (dist_pi_le_iff (by linarith)).mpr fun i ↦ by
          by_cases hi : i = k
          · subst hi; simpa using hpk
          · simp [hi, show (0 : ℝ) ≤ r - 1 by linarith]⟩⟩
  · ext ⟨p, hp⟩
    rw [Set.mem_preimage, layerHypercubes, trailingHypercube, mem_hypercube]
    simp only [Equiv.refl_apply]
    constructor
    · intro h; have hk' := h k
      change p k ∈ optionFactorSet (jetCover (v₀ k) r)
        (if h : k = k then some (h ▸ a) else y.1 k) at hk'
      simpa using hk'
    · intro ha i
      change p i ∈ optionFactorSet (jetCover (v₀ i) r)
        (if h : i = k then some (h ▸ a) else y.1 i)
      split_ifs with hi
      · subst hi; simpa using ha
      · exact (mem_hypercube _ p).mp hp i

end ProductTreesAndLayers

end Papers.arxiv_2111_09295
