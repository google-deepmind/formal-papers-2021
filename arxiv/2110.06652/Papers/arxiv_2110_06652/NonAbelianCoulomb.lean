module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06652.CutsAndRCharge
public import Papers.arxiv_2110_06652.DenefEquations

/-!
# Non-Abelian Coulomb Branch Cut Constraints and Biconnectedness Preservation

This module formalizes the non-Abelian Coulomb branch weak-cut constraints on the totally
Abelianized quiver $Q^d$, the lifted simple-cycle subset $p^{-1}(Q_2)$, unconditional liftedness on
3-node cyclic quivers with a unit-dimension node, and preservation of biconnectedness under
Abelianization from Section 2.5 and Appendix A.4 of Pierre Descombes and Boris Pioline, *On the
existence of scaling multi-centered black holes* (`arXiv:2110.06652v3`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2110_06652.IsLiftedSimpleCycle`,
  `Papers.arxiv_2110_06652.isLiftedSimpleCycle_iff_forall_mapPath_isCycle`,
  `Papers.arxiv_2110_06652.pullbackArrows`, `Papers.arxiv_2110_06652.pullbackCutSign`:
  lifted simple cycles $p^{-1}(Q_2)$ in $Q^d$ and arrow pullbacks $p^{-1}(I)$.
* `Papers.arxiv_2110_06652.nonneg_sum_pullbackCutSign_div_scalingCurrent`,
  `Papers.arxiv_2110_06652.nonneg_sum_pullbackCutSign_div_attractorCurrent`,
  `Papers.arxiv_2110_06652.weakCut_weighted_sum_le_compl_of_isScalingSolution`,
  `Papers.arxiv_2110_06652.weakCut_weighted_sum_le_compl_of_isAttractorSolution`:
  the lifted-cycle polygon inequality (Eq. (2.19)) and the dimension-weighted weak-cut
  inequality $\sum_{(a : i \to j) \in I} d_i d_j \le \sum_{(a : i \to j) \in Q_1 \setminus I}
  d_i d_j$ (Eq. (2.20)) under non-negative lifted-cycle current decomposition.
* `Papers.arxiv_2110_06652.TriangularNode`,
  `Papers.arxiv_2110_06652.isBiconnectedQuiver_triangularNode`,
  `Papers.arxiv_2110_06652.all_simpleCycles_lifted_of_cyclic3_unit`: unconditional verification
  of $p^{-1}(Q_2) = Q^d_2$ and Eq. (2.20) on 3-node cyclic quivers when $d_0 = 1$.
* `Papers.arxiv_2110_06652.isBiconnectedQuiver_abelianized`: preservation of biconnectedness
  under Abelianization when $|Q_0| \ge 3$ and $d_i \ge 1$.
* `Papers.arxiv_2110_06652.triangularWitnessDim`,
  `Papers.arxiv_2110_06652.triangularWitnessCut`,
  `Papers.arxiv_2110_06652.triangularWitnessScalingPos`,
  `Papers.arxiv_2110_06652.triangularWitnessAttractorPos`,
  `Papers.arxiv_2110_06652.nonvacuity_nonAbelian_triangularWitness`: unconditional joint
  non-Abelian non-vacuity witness on `TriangularNode 1 1 1` at $d = (1, 2, 1)$.

## Source correspondence

* Section 2.5 (Eq. (2.18), Eq. (2.19), Eq. (2.20)), Appendix A.4
  (Lemma A.7).

## Formalization notes

* Relative to Section 2.5 (`refscaling.tex`, line 1163), `isBiconnectedQuiver_abelianized`
  includes `3 ≤ Fintype.card V`. Without $|Q_0| \ge 3$ (or antisymmetry), the 2-node
  bidirectional 2-cycle quiver `TwoCycleNode` ($0 \rightleftarrows 1$) is biconnected, while
  splitting node `0` via $d = (2, 1)$ produces a 3-node chain failing biconnectedness
  (`not_isBiconnectedQuiver_abelianized_twoCycle_split` in `LiftedCycleDecomposition.lean`). See
  `Papers/arxiv_2110_06652/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

/-! ### 1. Lifted Simple Cycles $p^{-1}(Q_2)$ and Weak-Cut Constraints (Eqs. (2.19)–(2.20)) -/

private theorem toTotalList_mapPath {Q : Type*} [Quiver Q] {R : Type*} [Quiver R] (φ : Q ⥤q R) :
    ∀ {a b : Q} (p : Path a b), (φ.mapPath p).toTotalList = p.toTotalList.map φ.mapTotal
  | _, _, .nil => by simp [Path.toTotalList_nil]
  | _, _, .cons q e => by
    simp [Path.toTotalList_cons, toTotalList_mapPath φ q, Prefunctor.mapTotal_mk]

private theorem injOn_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) : Set.InjOn f {x | x ∈ l} := by
  intro x hx y hy hxy
  change x ∈ l at hx; change y ∈ l at hy
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (h.1 (hxy ▸ List.mem_map_of_mem hy')).elim
    · exact (h.1 (hxy.symm ▸ List.mem_map_of_mem hx')).elim
    · exact ih h.2 hx' hy'

private theorem exists_arrow_left_eq_right {W : Type*} [Quiver W] (w : SimpleCycle W)
    {e : Total W} (he : e ∈ w.arrows) : ∃ f ∈ w.arrows, f.left = e.right := by
  obtain ⟨q, ⟨_, hmem⟩, -⟩ := w.existsUnique_complPath he
  by_cases hlr : e.right = e.left
  · exact ⟨e, he, hlr.symm⟩
  · have hqlen : 0 < q.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hlr (q.eq_of_length_zero h0)
    have hqne : 0 < q.toTotalList.length := by rw [Path.length_toTotalList]; exact hqlen
    have hhead : q.toTotalList.head (List.ne_nil_of_length_pos hqne) ∈ q.toTotalList :=
      List.head_mem _
    refine ⟨q.toTotalList.head (List.ne_nil_of_length_pos hqne),
      (hmem _).mpr (by rw [Path.toTotalList_comp]; exact List.mem_append_right _ hhead), ?_⟩
    have hmap := map_left_toTotalList q
    have h0 : (q.toTotalList.map Total.left)[0]'(by simp [hqlen]) =
        q.vertices.dropLast[0]'(by rw [← hmap]; simp [hqlen]) := by simp [hmap]
    rw [List.getElem_map, List.getElem_zero, List.getElem_dropLast] at h0
    exact h0.trans q.getElem_vertices_zero

section LiftedCycles

variable {V : Type u} [Quiver.{v} V] {d : V → ℕ}

/-- A simple cycle $w$ of `AbelianizedNode V d` is a *lifted simple cycle* ($w \in p^{-1}(Q_2)$)
if `abelianizedProj V d` maps `w.arrows` injectively into the arrow set of a simple cycle of `V`. -/
@[expose]
def IsLiftedSimpleCycle (w : SimpleCycle (AbelianizedNode V d)) : Prop :=
  ∃ w₀ : SimpleCycle V,
    (∀ e ∈ w.arrows, (abelianizedProj V d).mapTotal e ∈ w₀.arrows) ∧
      Set.InjOn (abelianizedProj V d).mapTotal (w.arrows : Set (Total (AbelianizedNode V d)))

/-- Equivalence characterization of `IsLiftedSimpleCycle`. -/
@[grind =]
theorem isLiftedSimpleCycle_iff (w : SimpleCycle (AbelianizedNode V d)) :
    IsLiftedSimpleCycle w ↔
      ∃ w₀ : SimpleCycle V,
        (∀ e ∈ w.arrows, (abelianizedProj V d).mapTotal e ∈ w₀.arrows) ∧
          Set.InjOn (abelianizedProj V d).mapTotal
            (w.arrows : Set (Total (AbelianizedNode V d))) := by rfl

/-- A simple cycle `w` of `AbelianizedNode V d` is a lifted simple cycle if and only if every
closed cycle path representing `w` projects under `abelianizedProj V d` to a vertex-simple cycle
in `V`. -/
theorem isLiftedSimpleCycle_iff_forall_mapPath_isCycle
    (w : SimpleCycle (AbelianizedNode V d)) :
    IsLiftedSimpleCycle w ↔
      ∀ {x : AbelianizedNode V d} {c : Path x x}, c.IsCycle →
        (∀ e, e ∈ w.arrows ↔ e ∈ c.toTotalList) →
        ((abelianizedProj V d).mapPath c).IsCycle := by
  constructor
  · rintro ⟨w₀, hsub, hinj⟩ x c hc hmem
    refine ⟨by rw [Prefunctor.length_mapPath]; exact hc.1, ?_⟩
    rw [← map_left_toTotalList, toTotalList_mapPath]
    have hnd_c : c.toTotalList.Nodup := nodup_toTotalList_of_isCycle hc
    have hnd_map : (c.toTotalList.map (abelianizedProj V d).mapTotal).Nodup :=
      hnd_c.map_on fun a ha b hb hab ↦ hinj ((hmem a).mpr ha) ((hmem b).mpr hb) hab
    refine hnd_map.map_on fun a ha b hb hab ↦ ?_
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact w₀.left_injOn (hsub a' ((hmem a').mpr ha')) (hsub b' ((hmem b').mpr hb')) hab
  · intro hall
    rcases w.isSimpleCycle with ⟨x, c, hc, hmem⟩
    have hc₀ : ((abelianizedProj V d).mapPath c).IsCycle := hall hc hmem
    refine ⟨SimpleCycle.ofPath ((abelianizedProj V d).mapPath c) hc₀, fun e he ↦ ?_, ?_⟩
    · rw [SimpleCycle.mem_arrows_ofPath, toTotalList_mapPath]
      exact List.mem_map_of_mem ((hmem e).mp he)
    · have hnd₀ := nodup_toTotalList_of_isCycle hc₀
      rw [toTotalList_mapPath] at hnd₀
      intro a ha b hb hab
      exact injOn_of_nodup_map hnd₀ ((hmem a).mp ha) ((hmem b).mp hb) hab

/-- For a vertex-simple closed path `c` in `AbelianizedNode V d`, `SimpleCycle.ofPath c hc` is a
lifted simple cycle if and only if `(abelianizedProj V d).mapPath c` is a vertex-simple cycle. -/
theorem isLiftedSimpleCycle_ofPath_iff {x : AbelianizedNode V d} (c : Path x x)
    (hc : c.IsCycle) :
    IsLiftedSimpleCycle (SimpleCycle.ofPath c hc) ↔
      ((abelianizedProj V d).mapPath c).IsCycle := by
  rw [isLiftedSimpleCycle_iff_forall_mapPath_isCycle]
  refine ⟨fun h ↦ h hc (SimpleCycle.mem_arrows_ofPath c hc), fun hc₀ y c' hc' hmem ↦ ?_⟩
  obtain ⟨p₁, p₂, rfl, rfl⟩ :=
    (SimpleCycle.ofPath c hc).exists_cyclic_rotation
      hc (SimpleCycle.mem_arrows_ofPath c hc) hc' hmem
  refine ⟨by rw [Prefunctor.length_mapPath]; exact hc'.1, ?_⟩
  have hnd := hc₀.2
  rw [← map_left_toTotalList, toTotalList_mapPath, Path.toTotalList_comp, List.map_append,
    List.map_append] at hnd ⊢
  exact (List.perm_append_comm.nodup_iff).mpr hnd

/-- A simple cycle `w` of `AbelianizedNode V d` is a lifted simple cycle if and only if the base
source-node map `e ↦ e.left.node` is injective on `w.arrows`. -/
theorem isLiftedSimpleCycle_iff_left_node_injOn (w : SimpleCycle (AbelianizedNode V d)) :
    IsLiftedSimpleCycle w ↔
      Set.InjOn (fun e : Total (AbelianizedNode V d) ↦ e.left.node)
        (w.arrows : Set (Total (AbelianizedNode V d))) := by
  constructor
  · rintro ⟨w₀, hsub, hinj⟩ e₁ he₁ e₂ he₂ heq
    exact hinj he₁ he₂ (w₀.left_injOn (hsub e₁ he₁) (hsub e₂ he₂) heq)
  · intro hinj
    rw [isLiftedSimpleCycle_iff_forall_mapPath_isCycle]
    intro x c hc hmem
    refine ⟨by rw [Prefunctor.length_mapPath]; exact hc.1, ?_⟩
    rw [← map_left_toTotalList, toTotalList_mapPath, List.map_map]
    exact (nodup_toTotalList_of_isCycle hc).map_on fun a ha b hb hab ↦
      hinj ((hmem a).mpr ha) ((hmem b).mpr hb) hab

/-- Pullback finite arrow set $p^{-1}(I) \subseteq Q^d_1$ of a finite arrow subset $I \subseteq Q_1$
along `abelianizedProj V d`. -/
def pullbackArrows (d : V → ℕ) (I : Finset (Total V)) :
    Finset (Total (AbelianizedNode V d)) :=
  (I.sigma fun a ↦ (Finset.univ : Finset (Fin (d a.left) × Fin (d a.right)))).map
    (totalAbelianizedEquiv V d).symm.toEmbedding

/-- Membership in `pullbackArrows d I` holds iff the projected arrow lies in `I`. -/
@[simp, grind =]
theorem mem_pullbackArrows (d : V → ℕ) (I : Finset (Total V))
    (e : Total (AbelianizedNode V d)) :
    e ∈ pullbackArrows d I ↔ (abelianizedProj V d).mapTotal e ∈ I := by
  simp only [pullbackArrows, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨⟨u, v, f⟩, _⟩, hs, rfl⟩
    exact (Finset.mem_sigma.mp hs).1
  · intro he
    exact ⟨totalAbelianizedEquiv V d e,
      Finset.mem_sigma.mpr ⟨he, Finset.mem_univ _⟩, (totalAbelianizedEquiv V d).symm_apply_apply e⟩

/-- Cardinality formula $|p^{-1}(I)| = \sum_{(a : i \to j) \in I} d_i d_j$. -/
@[simp]
theorem card_pullbackArrows (d : V → ℕ) (I : Finset (Total V)) :
    (pullbackArrows d I).card = ∑ a ∈ I, d a.left * d a.right := by
  rw [pullbackArrows, Finset.card_map, Finset.card_sigma]
  simp [Fintype.card_prod]

/-- Cardinality of the complement $Q^d_1 \setminus p^{-1}(I)$ on a finite quiver. -/
theorem card_compl_pullbackArrows [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    (d : V → ℕ) (I : Finset (Total V)) :
    (Finset.univ \ pullbackArrows d I).card = ∑ a ∈ Finset.univ \ I, d a.left * d a.right := by
  have heq : Finset.univ \ pullbackArrows d I = pullbackArrows d (Finset.univ \ I) := by
    ext e; simp
  rw [heq, card_pullbackArrows]

/-- Cut sign $\epsilon^{p^{-1}(I)}_e \in \{-1, +1\}$ associated to the pullback arrow set
`pullbackArrows d I`, equal to `-1` on `pullbackArrows d I` and `+1` outside. -/
noncomputable def pullbackCutSign (d : V → ℕ) (I : Finset (Total V))
    (e : Total (AbelianizedNode V d)) : ℝ :=
  let _ := Classical.decEq V
  let _ := fun x y : V ↦ Classical.decEq (x ⟶ y)
  if e ∈ pullbackArrows d I then -1 else 1

/-- Pointwise evaluation of `pullbackCutSign`. -/
@[grind =]
theorem pullbackCutSign_apply [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (d : V → ℕ) (I : Finset (Total V)) (e : Total (AbelianizedNode V d)) :
    pullbackCutSign d I e = if e ∈ pullbackArrows d I then -1 else 1 := by
  dsimp only [pullbackCutSign]
  by_cases h : e ∈ pullbackArrows d I <;> simp [h]

/-- For any weak cut `I` of `V` and any lifted simple cycle `w` of `AbelianizedNode V d`, `w`
contains at most one arrow of `pullbackArrows d I`. -/
theorem card_inter_pullbackArrows_le_one [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {I : Finset (Total V)} (hI : IsWeakCut I) {w : SimpleCycle (AbelianizedNode V d)}
    (hw : IsLiftedSimpleCycle w) :
    (w.arrows ∩ pullbackArrows d I).card ≤ 1 := by
  rcases hw with ⟨w₀, hsub, hinj⟩
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_inter, mem_pullbackArrows] at he₁ he₂
  exact hinj he₁.1 he₂.1 (hI w₀ _ (hsub e₁ he₁.1) he₁.2 _ (hsub e₂ he₂.1) he₂.2)

end LiftedCycles

section PolygonAndWeakCutInequalities

private theorem norm_sub_le_sum_path {W : Type*} [Quiver W] (r : W → Space3) :
    ∀ {x y : W} (p : Path x y), ‖r x - r y‖ ≤ (p.toTotalList.map (arrowDist r)).sum
  | _, _, .nil => by simp
  | x, _, .cons (b := y) (c := z) q e => by
    rw [Path.toTotalList_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    calc ‖r x - r z‖ = ‖(r x - r y) + (r y - r z)‖ := by congr 1; abel
      _ ≤ ‖r x - r y‖ + ‖r y - r z‖ := norm_add_le _ _
      _ ≤ (q.toTotalList.map (arrowDist r)).sum + arrowDist r ⟨y, z, e⟩ :=
        add_le_add (norm_sub_le_sum_path r q) (le_of_eq (arrowDist_apply r ⟨y, z, e⟩).symm)

private theorem arrowDist_le_sum_erase_cycle {W : Type*} [Quiver W] [DecidableEq W]
    [∀ a b : W, DecidableEq (a ⟶ b)] (r : W → Space3) (w : SimpleCycle W) {a : Total W}
    (ha : a ∈ w.arrows) :
    arrowDist r a ≤ ∑ b ∈ w.arrows.erase a, arrowDist r b := by
  obtain ⟨q, ⟨hqc, hqmem⟩, -⟩ := w.existsUnique_complPath ha
  have hnd := nodup_toTotalList_of_isCycle hqc
  rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
    List.nodup_cons] at hnd
  have herase : w.arrows.erase a = q.toTotalList.toFinset := by
    ext b
    simp only [Finset.mem_erase, List.mem_toFinset, hqmem, Path.toTotalList_comp,
      Path.toTotalList_toPath, List.singleton_append, List.mem_cons]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hb ↦ ⟨fun h ↦ hnd.1 (h ▸ hb), Or.inr hb⟩⟩
  rw [herase, List.sum_toFinset _ hnd.2, arrowDist_apply, norm_sub_rev]
  exact norm_sub_le_sum_path r q

private theorem inv_attractorCurrent_le_sum_erase_cycle {W : Type*} [Quiver W] [DecidableEq W]
    [∀ a b : W, DecidableEq (a ⟶ b)] {r : W → Space3} (hsep : IsSeparatedOnArrows r)
    (w : SimpleCycle W) {a : Total W} (ha : a ∈ w.arrows) :
    1 / attractorCurrent r a ≤ ∑ b ∈ w.arrows.erase a, 1 / attractorCurrent r b := by
  have hpos : ∀ e : Total W, 0 < arrowDist r e := fun e ↦ hsep.arrowDist_pos e
  have hrew : ∀ e : Total W, 1 / attractorCurrent r e = arrowDist r e / (1 + arrowDist r e) := by
    intro e
    have he : arrowDist r e ≠ 0 := ne_of_gt (hpos e)
    rw [attractorCurrent_apply]; field_simp; ring
  simp_rw [hrew]
  let S : ℝ := ∑ b ∈ w.arrows.erase a, arrowDist r b
  have hleS : arrowDist r a ≤ S := arrowDist_le_sum_erase_cycle r w ha
  have hSpos : 0 < 1 + S := by linarith [hpos a]
  have hrapos : 0 < 1 + arrowDist r a := by linarith [hpos a]
  have hstep1 : arrowDist r a / (1 + arrowDist r a) ≤ S / (1 + S) := by
    rw [div_le_div_iff₀ hrapos hSpos]; nlinarith
  have hstep2 : S / (1 + S) ≤ ∑ b ∈ w.arrows.erase a, arrowDist r b / (1 + arrowDist r b) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    have hb_le : arrowDist r b ≤ S :=
      Finset.single_le_sum (fun c _ ↦ arrowDist_nonneg r c) hb
    exact div_le_div_of_nonneg_left (le_of_lt (hpos b)) (by linarith [hpos b]) (by linarith)
  exact hstep1.trans hstep2

private theorem nonneg_sum_pullbackCutSign_of_inv_le {V : Type u} [Quiver.{v} V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {d : V → ℕ}
    {lam : Total (AbelianizedNode V d) → ℝ} (hpos : ∀ e, 0 < lam e)
    {w : SimpleCycle (AbelianizedNode V d)}
    (hinv : ∀ a ∈ w.arrows, 1 / lam a ≤ ∑ b ∈ w.arrows.erase a, 1 / lam b)
    {I : Finset (Total V)} (hI : IsWeakCut I) (hw : IsLiftedSimpleCycle w) :
    0 ≤ ∑ e ∈ w.arrows, pullbackCutSign d I e / lam e := by
  have hcard := card_inter_pullbackArrows_le_one hI hw
  by_cases hne : (w.arrows ∩ pullbackArrows d I).Nonempty
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp
      (le_antisymm hcard (Finset.card_pos.mpr hne))
    have ha_mem : a ∈ w.arrows ∧ a ∈ pullbackArrows d I :=
      Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)
    rw [← Finset.add_sum_erase _ _ ha_mem.1]
    have ha_sgn : pullbackCutSign d I a / lam a = -(1 / lam a) := by
      rw [pullbackCutSign_apply]; simp only [ha_mem.2, ↓reduceIte]; ring
    have hb_sgn : ∑ b ∈ w.arrows.erase a, pullbackCutSign d I b / lam b =
        ∑ b ∈ w.arrows.erase a, 1 / lam b := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_not : b ∉ pullbackArrows d I := fun hbI ↦ (Finset.mem_erase.mp hb).1
        (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hb).2, hbI⟩))
      rw [pullbackCutSign_apply]; simp only [hb_not, ↓reduceIte]
    rw [ha_sgn, hb_sgn]
    linarith [hinv a ha_mem.1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine Finset.sum_nonneg fun e he ↦ ?_
    have he_not : e ∉ pullbackArrows d I := fun heI ↦
      Finset.notMem_empty e (hne ▸ Finset.mem_inter.mpr ⟨he, heI⟩)
    rw [pullbackCutSign_apply]; simp only [he_not, ↓reduceIte]
    exact le_of_lt (div_pos zero_lt_one (hpos e))

/-- For any non-Abelian scaling solution `r` on `AbelianizedNode V d`, weak cut `I` of `V`, and
lifted simple cycle `w`, the signed inverse-current sum along `w` is non-negative. -/
theorem nonneg_sum_pullbackCutSign_div_scalingCurrent {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    {r : AbelianizedNode V d → Space3} (hr : IsScalingSolution r) {I : Finset (Total V)}
    (hI : IsWeakCut I) {w : SimpleCycle (AbelianizedNode V d)} (hw : IsLiftedSimpleCycle w) :
    0 ≤ ∑ e ∈ w.arrows, pullbackCutSign d I e / scalingCurrent r e := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ x y : V, DecidableEq (x ⟶ y) := fun x y ↦ Classical.decEq (x ⟶ y)
  refine nonneg_sum_pullbackCutSign_of_inv_le hr.isPosConservedCurrent.2 (fun a ha ↦ ?_) hI hw
  have hrew : ∀ e, 1 / scalingCurrent r e = arrowDist r e := fun e ↦ by
    rw [scalingCurrent_apply, one_div_one_div]
  simp_rw [hrew]
  exact arrowDist_le_sum_erase_cycle r w ha

/-- For any non-Abelian attractor solution `r` on `AbelianizedNode V d`, weak cut `I` of `V`, and
lifted simple cycle `w`, the signed inverse-current sum along `w` is non-negative. -/
theorem nonneg_sum_pullbackCutSign_div_attractorCurrent {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    {r : AbelianizedNode V d → Space3} (hr : IsAttractorSolution r) {I : Finset (Total V)}
    (hI : IsWeakCut I) {w : SimpleCycle (AbelianizedNode V d)} (hw : IsLiftedSimpleCycle w) :
    0 ≤ ∑ e ∈ w.arrows, pullbackCutSign d I e / attractorCurrent r e := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ x y : V, DecidableEq (x ⟶ y) := fun x y ↦ Classical.decEq (x ⟶ y)
  have hsep : IsSeparatedOnArrows r := (isAttractorSolution_iff r).mp hr |>.isSeparatedOnArrows
  exact nonneg_sum_pullbackCutSign_of_inv_le hr.isPosConservedCurrent.2
    (fun _ ha ↦ inv_attractorCurrent_le_sum_erase_cycle hsep w ha) hI hw

private theorem sum_pullbackCutSign_univ {V : Type u} [Quiver.{v} V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    (d : V → ℕ) (I : Finset (Total V)) :
    (∑ e : Total (AbelianizedNode V d), pullbackCutSign d I e) =
      ((∑ a ∈ Finset.univ \ I, d a.left * d a.right : ℕ) : ℝ) -
        ((∑ a ∈ I, d a.left * d a.right : ℕ) : ℝ) := by
  have huniv : (Finset.univ : Finset (Total (AbelianizedNode V d))) =
      pullbackArrows d I ∪ (Finset.univ \ pullbackArrows d I) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  conv_lhs => rw [huniv]
  rw [Finset.sum_union disjoint_sdiff_self_right]
  have h1 : (∑ e ∈ pullbackArrows d I, pullbackCutSign d I e) =
      -((pullbackArrows d I).card : ℝ) := by
    have hcongr : (∑ e ∈ pullbackArrows d I, pullbackCutSign d I e) =
        ∑ _e ∈ pullbackArrows d I, (-1 : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [pullbackCutSign_apply]; simp only [he, ↓reduceIte]
    rw [hcongr]; simp
  have h2 : (∑ e ∈ Finset.univ \ pullbackArrows d I, pullbackCutSign d I e) =
      ((Finset.univ \ pullbackArrows d I).card : ℝ) := by
    have hcongr : (∑ e ∈ Finset.univ \ pullbackArrows d I, pullbackCutSign d I e) =
        ∑ _e ∈ Finset.univ \ pullbackArrows d I, (1 : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [pullbackCutSign_apply]; simp only [(Finset.mem_sdiff.mp he).2, ↓reduceIte]
    rw [hcongr]; simp
  rw [h1, h2, card_pullbackArrows, card_compl_pullbackArrows]; ring

private theorem weighted_weakCut_le_of_lifted_decomp {V : Type u} [Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d : V → ℕ} {lam : Total (AbelianizedNode V d) → ℝ} (hpos : ∀ e, 0 < lam e)
    (hcycle : ∀ {I : Finset (Total V)}, IsWeakCut I →
      ∀ {w : SimpleCycle (AbelianizedNode V d)}, IsLiftedSimpleCycle w →
        0 ≤ ∑ e ∈ w.arrows, pullbackCutSign d I e / lam e)
    (hμ : ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, 0 ≤ μ w) ∧ (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
        boundaryMap₂ (AbelianizedNode V d) μ = lam)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right := by
  obtain ⟨μ, hμ_nonneg, hμ_supp, hμ_eq⟩ := hμ
  let f : Total (AbelianizedNode V d) → ℝ := fun e ↦ pullbackCutSign d I e / lam e
  have hnonneg : 0 ≤ ∑ w : SimpleCycle (AbelianizedNode V d), μ w * cycleCharge f w := by
    refine Finset.sum_nonneg fun w _ ↦ ?_
    by_cases hw0 : μ w = 0
    · simp [hw0]
    · rw [cycleCharge_def]
      exact mul_nonneg (hμ_nonneg w) (hcycle hI (hμ_supp w hw0))
  rw [← sum_mul_boundaryMap₂ f μ, hμ_eq] at hnonneg
  have hcancel : (∑ e : Total (AbelianizedNode V d), f e * lam e) =
      ∑ e : Total (AbelianizedNode V d), pullbackCutSign d I e :=
    Finset.sum_congr rfl fun e _ ↦ div_mul_cancel₀ _ (ne_of_gt (hpos e))
  rw [hcancel, sum_pullbackCutSign_univ] at hnonneg
  exact_mod_cast (by linarith : ((∑ a ∈ I, d a.left * d a.right : ℕ) : ℝ) ≤
    ((∑ a ∈ Finset.univ \ I, d a.left * d a.right : ℕ) : ℝ))

/-- Non-Abelian weak-cut inequality for scaling solutions whose current admits a non-negative
decomposition supported on lifted simple cycles. -/
theorem weakCut_weighted_sum_le_compl_of_isScalingSolution {V : Type u} [Quiver.{v} V]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d : V → ℕ} {r : AbelianizedNode V d → Space3} (hr : IsScalingSolution r)
    (hμ : ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, 0 ≤ μ w) ∧ (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
        boundaryMap₂ (AbelianizedNode V d) μ = scalingCurrent r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right :=
  weighted_weakCut_le_of_lifted_decomp hr.isPosConservedCurrent.2
    (fun hI' _ hw ↦ nonneg_sum_pullbackCutSign_div_scalingCurrent hr hI' hw) hμ hI

/-- Non-Abelian weak-cut inequality for attractor solutions whose current admits a non-negative
decomposition supported on lifted simple cycles. -/
theorem weakCut_weighted_sum_le_compl_of_isAttractorSolution {V : Type u} [Quiver.{v} V]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d : V → ℕ} {r : AbelianizedNode V d → Space3} (hr : IsAttractorSolution r)
    (hμ : ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, 0 ≤ μ w) ∧ (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
        boundaryMap₂ (AbelianizedNode V d) μ = attractorCurrent r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right :=
  weighted_weakCut_le_of_lifted_decomp hr.isPosConservedCurrent.2
    (fun hI' _ hw ↦ nonneg_sum_pullbackCutSign_div_attractorCurrent hr hI' hw) hμ hI

/-- When every simple cycle of `AbelianizedNode V d` is a lifted simple cycle, every non-negative
conserved current decomposes non-negatively over lifted simple cycles. -/
theorem exists_nonneg_liftedCycle_decomposition_of_forall_lifted {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (hlift : ∀ w : SimpleCycle (AbelianizedNode V d), IsLiftedSimpleCycle w)
    {lam : Total (AbelianizedNode V d) → ℝ} (hcons : IsConservedCurrent lam)
    (hnonneg : ∀ e, 0 ≤ lam e) :
    ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, 0 ≤ μ w) ∧ (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
        boundaryMap₂ (AbelianizedNode V d) μ = lam := by
  obtain ⟨μ, hμ, heq⟩ := exists_nonneg_cycle_decomposition hcons hnonneg
  exact ⟨μ, hμ, fun w _ ↦ hlift w, heq⟩

/-- When every simple cycle of `AbelianizedNode V d` is a lifted simple cycle, every strictly
positive conserved current decomposes with strictly positive weights over lifted simple cycles. -/
theorem exists_pos_liftedCycle_decomposition_of_forall_lifted {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (hlift : ∀ w : SimpleCycle (AbelianizedNode V d), IsLiftedSimpleCycle w)
    {lam : Total (AbelianizedNode V d) → ℝ} (hlam : IsPosConservedCurrent lam) :
    ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, 0 < μ w) ∧ (∀ w : SimpleCycle (AbelianizedNode V d), IsLiftedSimpleCycle w) ∧
        boundaryMap₂ (AbelianizedNode V d) μ = lam := by
  obtain ⟨μ, hμ, heq⟩ := exists_pos_cycle_decomposition hlam
  exact ⟨μ, hμ, hlift, heq⟩

/-- Unconditional dimension-weighted weak-cut inequality for non-Abelian scaling solutions when
every simple cycle of `AbelianizedNode V d` projects to a simple cycle of `V`. -/
theorem weakCut_weighted_sum_le_compl_of_isScalingSolution_of_forall_lifted
    {V : Type u} [Quiver.{v} V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] {d : V → ℕ}
    (hlift : ∀ w : SimpleCycle (AbelianizedNode V d), IsLiftedSimpleCycle w)
    {r : AbelianizedNode V d → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right := by
  have hpos := hr.isPosConservedCurrent
  exact weakCut_weighted_sum_le_compl_of_isScalingSolution hr
    (exists_nonneg_liftedCycle_decomposition_of_forall_lifted hlift hpos.1
      fun e ↦ le_of_lt (hpos.2 e)) hI

/-- Unconditional dimension-weighted weak-cut inequality for non-Abelian attractor solutions when
every simple cycle of `AbelianizedNode V d` projects to a simple cycle of `V`. -/
theorem weakCut_weighted_sum_le_compl_of_isAttractorSolution_of_forall_lifted
    {V : Type u} [Quiver.{v} V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] {d : V → ℕ}
    (hlift : ∀ w : SimpleCycle (AbelianizedNode V d), IsLiftedSimpleCycle w)
    {r : AbelianizedNode V d → Space3} (hr : IsAttractorSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right := by
  have hpos := hr.isPosConservedCurrent
  exact weakCut_weighted_sum_le_compl_of_isAttractorSolution hr
    (exists_nonneg_liftedCycle_decomposition_of_forall_lifted hlift hpos.1
      fun e ↦ le_of_lt (hpos.2 e)) hI

/-- On any antisymmetric quiver `V` with at most three vertices, if one vertex `i₀` has dimension
`d i₀ ≤ 1`, then every simple cycle of `AbelianizedNode V d` projects to a simple cycle of `V`. -/
theorem all_simpleCycles_lifted_of_isAntisymmetric_of_card_le_three
    {V : Type u} [Quiver.{v} V] [Fintype V] (hanti : IsAntisymmetricQuiver V)
    (hcard : Fintype.card V ≤ 3) {d : V → ℕ} {i₀ : V} (hd₀ : d i₀ ≤ 1)
    (w : SimpleCycle (AbelianizedNode V d)) : IsLiftedSimpleCycle w := by
  classical
  rw [isLiftedSimpleCycle_iff_left_node_injOn]
  intro e₁ he₁ e₂ he₂ hu
  by_contra hne
  let u : V := e₁.left.node
  have hsub_i₀ : ∀ x y : AbelianizedNode V d, x.node = i₀ → y.node = i₀ → x = y := by
    rintro ⟨n₁, c₁, hc₁⟩ ⟨n₂, c₂, hc₂⟩ hn₁ hn₂
    dsimp at hn₁ hn₂; subst hn₁; subst hn₂
    congr 1; exact Fin.ext (by omega)
  have hu_ne_i₀ : u ≠ i₀ := fun hui₀ ↦
    hne (w.left_injOn he₁ he₂ (hsub_i₀ _ _ hui₀ (hu.symm.trans hui₀)))
  have hnot_both_right_i₀ : ¬ (e₁.right.node = i₀ ∧ e₂.right.node = i₀) := fun ⟨hr₁, hr₂⟩ ↦
    hne (w.right_injOn he₁ he₂ (hsub_i₀ _ _ hr₁ hr₂))
  have h_aux : ∀ a b : Total (AbelianizedNode V d), a ∈ w.arrows → b ∈ w.arrows → a ≠ b →
      a.left.node = u → b.left.node = u → a.right.node ≠ i₀ → False := by
    intro a b haw hbw hab hal hbl har_ne
    let v : V := a.right.node
    have hv_ne_i₀ : v ≠ i₀ := har_ne
    have hv_ne_u : v ≠ u := fun hvu ↦
      hanti.isLoopless.left_ne_right ((abelianizedProj V d).mapTotal a) (hal.trans hvu.symm)
    have hcover : ∀ z : V, z = i₀ ∨ z = u ∨ z = v := by
      intro z; by_contra hz; push Not at hz
      have hsub : ({i₀, u, v, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [hu_ne_i₀.symm, hv_ne_i₀.symm, hz.1.symm]),
        Finset.card_insert_of_notMem (by simp [hv_ne_u.symm, hz.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hz.2.2.symm]), Finset.card_singleton] at hsub
      omega
    have hfrom_v : ∀ f : Total (AbelianizedNode V d), f.left.node = v → f.right.node = i₀ := by
      intro f hfl
      rcases hcover f.right.node with h | h | h
      · exact h
      · exfalso
        exact (hanti u v ⟨hal ▸ a.hom⟩).false (hfl ▸ h ▸ f.hom)
      · exact (hanti.isLoopless.left_ne_right ((abelianizedProj V d).mapTotal f)
          (hfl.trans h.symm)).elim
    obtain ⟨f₁, hf₁w, hf₁l⟩ := exists_arrow_left_eq_right w haw
    have hf₁r : f₁.right.node = i₀ := hfrom_v f₁ (congrArg AbelianizedNode.node hf₁l)
    have hbr_eq_v : b.right.node = v := by
      rcases hcover b.right.node with h | h | h
      · exfalso
        have hbf₁ : b = f₁ := w.right_injOn hbw hf₁w (hsub_i₀ _ _ h hf₁r)
        exact hv_ne_u ((congrArg AbelianizedNode.node hf₁l).symm.trans (hbf₁ ▸ hbl))
      · exact (hanti.isLoopless.left_ne_right ((abelianizedProj V d).mapTotal b)
          (hbl.trans h.symm)).elim
      · exact h
    obtain ⟨f₂, hf₂w, hf₂l⟩ := exists_arrow_left_eq_right w hbw
    have hf₂r : f₂.right.node = i₀ :=
      hfrom_v f₂ ((congrArg AbelianizedNode.node hf₂l).trans hbr_eq_v)
    have hf₁₂ : f₁ = f₂ := w.right_injOn hf₁w hf₂w (hsub_i₀ _ _ hf₁r hf₂r)
    have har_eq : a.right = b.right := hf₁l.symm.trans ((congrArg Total.left hf₁₂).trans hf₂l)
    exact hab (w.right_injOn haw hbw har_eq)
  by_cases hr₁ : e₁.right.node = i₀
  · exact h_aux e₂ e₁ he₂ he₁ (Ne.symm hne) hu.symm rfl (fun hr₂ ↦ hnot_both_right_i₀ ⟨hr₁, hr₂⟩)
  · exact h_aux e₁ e₂ he₁ he₂ hne rfl hu.symm hr₁

/-- Node type of the 3-node cyclic quiver $0 \to 1 \to 2 \to 0$ with arrow multiplicities
`(k₀₁, k₁₂, k₂₀)`. -/
@[ext]
structure TriangularNode (k₀₁ k₁₂ k₂₀ : ℕ) where
  /-- Cyclic vertex index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Finiteness of `TriangularNode k₀₁ k₁₂ k₂₀`. -/
@[instance_reducible]
def instFintypeTriangularNode (k₀₁ k₁₂ k₂₀ : ℕ) :
    Fintype (TriangularNode k₀₁ k₁₂ k₂₀) :=
  Fintype.ofEquiv (Fin 3) ⟨TriangularNode.mk, TriangularNode.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Quiver structure on `TriangularNode k₀₁ k₁₂ k₂₀` with `k₀₁` arrows `0 → 1`, `k₁₂` arrows
`1 → 2`, and `k₂₀` arrows `2 → 0`. -/
@[expose, instance_reducible]
def instQuiverTriangularNode (k₀₁ k₁₂ k₂₀ : ℕ) :
    Quiver.{0} (TriangularNode k₀₁ k₁₂ k₂₀) where
  Hom u v := Fin (if u.val = 0 ∧ v.val = 1 then k₀₁
    else if u.val = 1 ∧ v.val = 2 then k₁₂
    else if u.val = 2 ∧ v.val = 0 then k₂₀ else 0)

scoped[Papers.arxiv_2110_06652] attribute [instance]
  instFintypeTriangularNode instQuiverTriangularNode

/-- Finiteness of hom-types on `TriangularNode k₀₁ k₁₂ k₂₀`. -/
@[expose, instance_reducible]
def instFintypeTriangularHom (k₀₁ k₁₂ k₂₀ : ℕ) (u v : TriangularNode k₀₁ k₁₂ k₂₀) :
    Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (Fin _))

/-- Decidable equality on hom-types of `TriangularNode k₀₁ k₁₂ k₂₀`. -/
@[instance_reducible]
def instDecidableEqTriangularHom (k₀₁ k₁₂ k₂₀ : ℕ)
    (u v : TriangularNode k₀₁ k₁₂ k₂₀) : DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (Fin _))

scoped[Papers.arxiv_2110_06652] attribute [instance]
  instFintypeTriangularHom instDecidableEqTriangularHom

/-- Cardinality of `TriangularNode k₀₁ k₁₂ k₂₀` is `3`. -/
@[simp]
theorem card_triangularNode (k₀₁ k₁₂ k₂₀ : ℕ) :
    Fintype.card (TriangularNode k₀₁ k₁₂ k₂₀) = 3 :=
  Fintype.card_congr ⟨TriangularNode.val, TriangularNode.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The 3-node cyclic quiver `TriangularNode k₀₁ k₁₂ k₂₀` is antisymmetric. -/
theorem isAntisymmetricQuiver_triangularNode (k₀₁ k₁₂ k₂₀ : ℕ) :
    IsAntisymmetricQuiver (TriangularNode k₀₁ k₁₂ k₂₀) := by
  rintro ⟨i⟩ ⟨j⟩ ⟨f⟩
  refine ⟨fun g ↦ ?_⟩
  have hf := f.isLt
  have hg := g.isLt
  fin_cases i <;> fin_cases j <;> simp at hf hg

/-- When all three cyclic multiplicities are positive, `TriangularNode k₀₁ k₁₂ k₂₀` is
biconnected. -/
theorem isBiconnectedQuiver_triangularNode {k₀₁ k₁₂ k₂₀ : ℕ} (h₀₁ : 1 ≤ k₀₁) (h₁₂ : 1 ≤ k₁₂)
    (h₂₀ : 1 ≤ k₂₀) : IsBiconnectedQuiver (TriangularNode k₀₁ k₁₂ k₂₀) := by
  have hadj : ∀ u v : TriangularNode k₀₁ k₁₂ k₂₀, u ≠ v →
      (TauCeti.Quiver.underlyingGraph (TriangularNode k₀₁ k₁₂ k₂₀)).Adj u v := by
    rintro ⟨u⟩ ⟨v⟩ huv
    rw [TauCeti.Quiver.underlyingGraph_adj]
    refine ⟨huv, ?_⟩
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · exact Or.inl ⟨(⟨0, h₀₁⟩ : Fin k₀₁)⟩
    · exact Or.inr ⟨(⟨0, h₂₀⟩ : Fin k₂₀)⟩
    · exact Or.inr ⟨(⟨0, h₀₁⟩ : Fin k₀₁)⟩
    · exact (huv rfl).elim
    · exact Or.inl ⟨(⟨0, h₁₂⟩ : Fin k₁₂)⟩
    · exact Or.inl ⟨(⟨0, h₂₀⟩ : Fin k₂₀)⟩
    · exact Or.inr ⟨(⟨0, h₁₂⟩ : Fin k₁₂)⟩
    · exact (huv rfl).elim
  have hnt : Nontrivial (TriangularNode k₀₁ k₁₂ k₂₀) :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ Fin.zero_ne_one (congrArg TriangularNode.val h)⟩⟩
  rw [isBiconnectedQuiver_iff_compl_isWeaklyConnected]
  simp_rw [isWeaklyConnected_def]
  refine ⟨⟨fun u v ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases h : u = v
    · exact h ▸ .rfl
    · exact (hadj u v h).reachable
  · obtain ⟨j, hji⟩ := exists_ne i
    have : Nonempty {x : TriangularNode k₀₁ k₁₂ k₂₀ // x ≠ i} := ⟨⟨j, hji⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · exact hxy ▸ .rfl
    · exact SimpleGraph.Adj.reachable (by
        rw [underlyingGraph_subtype_eq_induce, SimpleGraph.induce_adj]
        exact hadj x.1 y.1 fun h ↦ hxy (Subtype.ext h))

/-- On the 3-node cyclic quiver `TriangularNode k₀₁ k₁₂ k₂₀`, whenever node `0` carries unit
dimension `d ⟨0⟩ = 1`, every simple cycle of `AbelianizedNode (TriangularNode k₀₁ k₁₂ k₂₀) d`
projects to a simple cycle of `TriangularNode k₀₁ k₁₂ k₂₀`. -/
theorem all_simpleCycles_lifted_of_cyclic3_unit {k₀₁ k₁₂ k₂₀ : ℕ}
    {d : TriangularNode k₀₁ k₁₂ k₂₀ → ℕ} (hd₀ : d ⟨0⟩ = 1)
    (w : SimpleCycle (AbelianizedNode (TriangularNode k₀₁ k₁₂ k₂₀) d)) :
    IsLiftedSimpleCycle w :=
  all_simpleCycles_lifted_of_isAntisymmetric_of_card_le_three
    (isAntisymmetricQuiver_triangularNode k₀₁ k₁₂ k₂₀)
    (by rw [card_triangularNode]) (i₀ := ⟨0⟩) (by omega) w

/-- Unconditional dimension-weighted weak-cut inequality for non-Abelian scaling solutions on the
3-node cyclic quiver `TriangularNode k₀₁ k₁₂ k₂₀` when `d ⟨0⟩ = 1`. -/
theorem weakCut_weighted_sum_le_compl_of_cyclic3_scaling {k₀₁ k₁₂ k₂₀ : ℕ}
    {d : TriangularNode k₀₁ k₁₂ k₂₀ → ℕ} (hd₀ : d ⟨0⟩ = 1)
    {r : AbelianizedNode (TriangularNode k₀₁ k₁₂ k₂₀) d → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total (TriangularNode k₀₁ k₁₂ k₂₀))} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right :=
  weakCut_weighted_sum_le_compl_of_isScalingSolution_of_forall_lifted
    (all_simpleCycles_lifted_of_cyclic3_unit hd₀) hr hI

/-- Unconditional dimension-weighted weak-cut inequality for non-Abelian attractor solutions on the
3-node cyclic quiver `TriangularNode k₀₁ k₁₂ k₂₀` when `d ⟨0⟩ = 1`. -/
theorem weakCut_weighted_sum_le_compl_of_cyclic3_attractor {k₀₁ k₁₂ k₂₀ : ℕ}
    {d : TriangularNode k₀₁ k₁₂ k₂₀ → ℕ} (hd₀ : d ⟨0⟩ = 1)
    {r : AbelianizedNode (TriangularNode k₀₁ k₁₂ k₂₀) d → Space3} (hr : IsAttractorSolution r)
    {I : Finset (Total (TriangularNode k₀₁ k₁₂ k₂₀))} (hI : IsWeakCut I) :
    ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right :=
  weakCut_weighted_sum_le_compl_of_isAttractorSolution_of_forall_lifted
    (all_simpleCycles_lifted_of_cyclic3_unit hd₀) hr hI

end PolygonAndWeakCutInequalities

/-! ### 2. Preservation of Biconnectedness Under Abelianization -/

/-- If `V` is a finite biconnected quiver with at least three vertices and `d i ≥ 1` for every
`i : V`, then the totally Abelianized quiver `AbelianizedNode V d` is biconnected. -/
theorem isBiconnectedQuiver_abelianized {V : Type u} [Quiver.{v} V] [Fintype V]
    (hbi : IsBiconnectedQuiver V) (hcard : 3 ≤ Fintype.card V) {d : V → ℕ}
    (hd : ∀ i : V, 1 ≤ d i) :
    IsBiconnectedQuiver (AbelianizedNode V d) := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isBiconnectedQuiver_iff_preconnected_compl]
  refine ⟨(isWeaklyConnected_abelianized_iff hd).mpr hbi.isWeaklyConnected, fun x₀ ↦ ?_⟩
  let i₀ : V := x₀.node
  let U := {y : AbelianizedNode V d // y ≠ x₀}
  let G := TauCeti.Quiver.underlyingGraph V
  let GU := TauCeti.Quiver.underlyingGraph U
  have hadjU : ∀ {u v : U}, G.Adj u.1.node v.1.node → GU.Adj u v := by
    intro u v h
    rw [TauCeti.Quiver.underlyingGraph_adj] at h ⊢
    exact ⟨fun e ↦ h.1 (congrArg (fun z : U ↦ z.1.node) e), h.2⟩
  let rep : {j : V // j ≠ i₀} → U := fun j ↦
    ⟨⟨j.1, ⟨0, hd j.1⟩⟩, fun h ↦ j.2 (congrArg AbelianizedNode.node h)⟩
  have hcompl_conn : IsWeaklyConnected {j : V // j ≠ i₀} := hbi.isWeaklyConnected_compl i₀
  have hcompl_nt : Nontrivial {j : V // j ≠ i₀} := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    have hc : Fintype.card {j : V // j ≠ i₀} = Fintype.card V - 1 := by
      simp [Fintype.card_subtype_compl]
    omega
  have hwalk_rep : ∀ {j₁ j₂ : {j : V // j ≠ i₀}},
      (TauCeti.Quiver.underlyingGraph {j : V // j ≠ i₀}).Walk j₁ j₂ →
      GU.Reachable (rep j₁) (rep j₂) := by
    intro j₁ j₂ w
    induction w with
    | nil => exact .rfl
    | @cons a b _ hadj _ ih =>
      rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
      have hadjG : G.Adj a.1 b.1 :=
        TauCeti.Quiver.underlyingGraph_adj.mpr ⟨fun e ↦ hadj.1 (Subtype.ext e), hadj.2⟩
      exact (hadjU hadjG).reachable.trans ih
  have hto_rep : ∀ y : U, ∃ j : {j : V // j ≠ i₀}, GU.Reachable y (rep j) := by
    intro y
    by_cases hy : y.1.node = i₀
    · obtain ⟨w₀, hw₀⟩ := exists_ne i₀
      obtain ⟨wk⟩ := hbi.isWeaklyConnected.preconnected i₀ w₀
      cases wk with
      | nil => exact (hw₀ rfl).elim
      | @cons _ w _ hadj _ =>
        have hwi₀ : w ≠ i₀ := hadj.ne.symm
        have hadj' : G.Adj y.1.node (rep ⟨w, hwi₀⟩).1.node := by
          change G.Adj y.1.node w
          rwa [hy]
        exact ⟨⟨w, hwi₀⟩, (hadjU hadj').reachable⟩
    · let y' : {j : V // j ≠ i₀} := ⟨y.1.node, hy⟩
      obtain ⟨z', hz'⟩ := exists_ne y'
      obtain ⟨wk⟩ := hcompl_conn.preconnected y' z'
      cases wk with
      | nil => exact (hz' rfl).elim
      | @cons _ w' _ hadj _ =>
        rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
        have hadjG : G.Adj y.1.node w'.1 :=
          TauCeti.Quiver.underlyingGraph_adj.mpr ⟨fun e ↦ hadj.1 (Subtype.ext e), hadj.2⟩
        exact ⟨w', (hadjU hadjG).reachable⟩
  intro y₁ y₂
  obtain ⟨j₁, hj₁⟩ := hto_rep y₁
  obtain ⟨j₂, hj₂⟩ := hto_rep y₂
  obtain ⟨wk⟩ := hcompl_conn.preconnected j₁ j₂
  exact hj₁.trans ((hwalk_rep wk).trans hj₂.symm)

/-! ### 3. Unconditional Joint Non-Abelian Witness on `TriangularNode 1 1 1` -/

section TriangularWitness

/-- Non-Abelian dimension vector $d = (1, 2, 1)$ on `TriangularNode 1 1 1`. -/
@[expose]
def triangularWitnessDim (i : TriangularNode 1 1 1) : ℕ :=
  if i.val = 1 then 2 else 1

/-- Agreement of `triangularWitnessDim` with `fun i ↦ if i = ⟨1⟩ then 2 else 1`. -/
theorem triangularWitnessDim_eq :
    triangularWitnessDim = fun i : TriangularNode 1 1 1 ↦ if i = ⟨1⟩ then 2 else 1 := by
  funext ⟨i⟩
  simp [triangularWitnessDim, TriangularNode.ext_iff]

/-- Every vertex carries dimension at least `1` under `triangularWitnessDim`. -/
theorem one_le_triangularWitnessDim (i : TriangularNode 1 1 1) : 1 ≤ triangularWitnessDim i := by
  dsimp only [triangularWitnessDim]
  split_ifs <;> omega

/-- Vertex `⟨1⟩` carries non-Abelian dimension `2` under `triangularWitnessDim`. -/
theorem exists_two_le_triangularWitnessDim :
    ∃ i : TriangularNode 1 1 1, 2 ≤ triangularWitnessDim i :=
  ⟨⟨1⟩, by decide⟩

/-- Vertex `⟨0⟩` carries unit dimension `1` under `triangularWitnessDim`. -/
theorem triangularWitnessDim_zero : triangularWitnessDim ⟨0⟩ = 1 := rfl

/-- Single-arrow cut `{(0 → 1)}` on `TriangularNode 1 1 1` with dimension weight `2 ≤ 3`. -/
def triangularWitnessCut : Finset (Total (TriangularNode 1 1 1)) :=
  {⟨⟨0⟩, ⟨1⟩, (⟨0, Nat.one_pos⟩ : Fin 1)⟩}

/-- `triangularWitnessCut` is non-empty. -/
theorem triangularWitnessCut_nonempty : triangularWitnessCut.Nonempty :=
  ⟨_, Finset.mem_singleton_self _⟩

/-- The complement of `triangularWitnessCut` in `Total (TriangularNode 1 1 1)` is non-empty. -/
theorem triangularWitnessCut_compl_nonempty :
    (Finset.univ \ triangularWitnessCut).Nonempty := by
  refine ⟨⟨⟨1⟩, ⟨2⟩, (⟨0, Nat.one_pos⟩ : Fin 1)⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [triangularWitnessCut]

/-- `triangularWitnessCut` is a weak cut of `TriangularNode 1 1 1`. -/
theorem isWeakCut_triangularWitnessCut : IsWeakCut triangularWitnessCut := by
  intro w a _ haI b _ hbI
  rw [triangularWitnessCut, Finset.mem_singleton] at haI hbI
  exact haI.trans hbI.symm

private theorem univ_total_triangular111 :
    (Finset.univ : Finset (Total (TriangularNode 1 1 1))) =
      {⟨⟨0⟩, ⟨1⟩, (⟨0, Nat.one_pos⟩ : Fin 1)⟩,
       ⟨⟨1⟩, ⟨2⟩, (⟨0, Nat.one_pos⟩ : Fin 1)⟩,
       ⟨⟨2⟩, ⟨0⟩, (⟨0, Nat.one_pos⟩ : Fin 1)⟩} := by
  ext ⟨⟨u⟩, ⟨v⟩, a⟩
  change Fin (if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 1
    else if u = 2 ∧ v = 0 then 1 else 0) at a
  rcases a with ⟨k, hk⟩
  fin_cases u <;> fin_cases v <;> simp at hk
  all_goals first
    | omega
    | (have hk0 : k = 0 := by omega
       subst hk0
       simp)

/-- Dimension-weighted sum along `triangularWitnessCut` equals `2`. -/
theorem sum_triangularWitnessCut_dim :
    (∑ a ∈ triangularWitnessCut, triangularWitnessDim a.left * triangularWitnessDim a.right) =
      2 := by
  rw [triangularWitnessCut, Finset.sum_singleton]
  decide

/-- Dimension-weighted sum outside `triangularWitnessCut` equals `3`. -/
theorem sum_compl_triangularWitnessCut_dim :
    (∑ a ∈ Finset.univ \ triangularWitnessCut,
      triangularWitnessDim a.left * triangularWitnessDim a.right) = 3 := by
  have hpart := Finset.sum_sdiff
    (f := fun a : Total (TriangularNode 1 1 1) ↦
      triangularWitnessDim a.left * triangularWitnessDim a.right)
    (Finset.subset_univ triangularWitnessCut)
  have htot : (∑ a : Total (TriangularNode 1 1 1),
      triangularWitnessDim a.left * triangularWitnessDim a.right) = 5 := by
    rw [univ_total_triangular111,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    decide
  rw [sum_triangularWitnessCut_dim, htot] at hpart
  omega

/-- The totally Abelianized quiver `AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim`
is biconnected. -/
theorem isBiconnectedQuiver_abelianized_triangularWitness :
    IsBiconnectedQuiver (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) :=
  isBiconnectedQuiver_abelianized
    (isBiconnectedQuiver_triangularNode (by decide) (by decide) (by decide))
    (by rw [card_triangularNode]) one_le_triangularWitnessDim

private noncomputable def triangularPlanePt (x y : ℝ) : Space3 :=
  x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ)

private theorem norm_triangularPlanePt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖triangularPlanePt x₁ y₁ - triangularPlanePt x₂ y₂‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hdiff : triangularPlanePt x₁ y₁ - triangularPlanePt x₂ y₂ =
      (x₁ - x₂) • EuclideanSpace.single 0 (1 : ℝ) +
        (y₁ - y₂) • EuclideanSpace.single 1 (1 : ℝ) := by
    dsimp [triangularPlanePt]
    rw [sub_smul, sub_smul]
    abel
  have hsq : ‖triangularPlanePt x₁ y₁ - triangularPlanePt x₂ y₂‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      horth.1 0, horth.1 1, mul_one, mul_one, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, horth.2 (by decide : (0 : Fin 3) ≠ 1)]
    simp
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (by rw [hsq])

/-- Non-Abelian scaling configuration in `Space3` on
`AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim`, placing `(0, 0)` at `(0, 0, 0)`,
`(1, 0)` at `(1/2, √15/2, 0)`, `(1, 1)` at `(1/2, -√15/2, 0)`, and `(2, 0)` at `(1, 0, 0)`. -/
noncomputable def triangularWitnessScalingPos
    (z : AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) : Space3 :=
  if z.node.val = 0 then triangularPlanePt 0 0
  else if z.node.val = 1 then
    if z.copy.val = 0 then triangularPlanePt (1 / 2) (Real.sqrt 15 / 2)
    else triangularPlanePt (1 / 2) (-(Real.sqrt 15 / 2))
  else triangularPlanePt 1 0

/-- Non-Abelian attractor configuration in `Space3` on
`AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim`, placing `(0, 0)` at `(0, 0, 0)`,
`(1, 0)` at `(1/4, √63/4, 0)`, `(1, 1)` at `(1/4, -√63/4, 0)`, and `(2, 0)` at `(1/2, 0, 0)`. -/
noncomputable def triangularWitnessAttractorPos
    (z : AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) : Space3 :=
  if z.node.val = 0 then triangularPlanePt 0 0
  else if z.node.val = 1 then
    if z.copy.val = 0 then triangularPlanePt (1 / 4) (Real.sqrt 63 / 4)
    else triangularPlanePt (1 / 4) (-(Real.sqrt 63 / 4))
  else triangularPlanePt (1 / 2) 0

private def twV0 : AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim :=
  ⟨⟨0⟩, ⟨0, by decide⟩⟩
private def twV10 : AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim :=
  ⟨⟨1⟩, ⟨0, by decide⟩⟩
private def twV11 : AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim :=
  ⟨⟨1⟩, ⟨1, by decide⟩⟩
private def twV2 : AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim :=
  ⟨⟨2⟩, ⟨0, by decide⟩⟩

private def twA010 : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) :=
  ⟨twV0, twV10, (⟨0, Nat.one_pos⟩ : Fin 1)⟩
private def twA011 : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) :=
  ⟨twV0, twV11, (⟨0, Nat.one_pos⟩ : Fin 1)⟩
private def twA102 : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) :=
  ⟨twV10, twV2, (⟨0, Nat.one_pos⟩ : Fin 1)⟩
private def twA112 : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) :=
  ⟨twV11, twV2, (⟨0, Nat.one_pos⟩ : Fin 1)⟩
private def twA20 : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) :=
  ⟨twV2, twV0, (⟨0, Nat.one_pos⟩ : Fin 1)⟩

private theorem mem_total_triangularWitness
    (a : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim)) :
    a = twA010 ∨ a = twA011 ∨ a = twA102 ∨ a = twA112 ∨ a = twA20 := by
  let s := totalAbelianizedEquiv (TriangularNode 1 1 1) triangularWitnessDim a
  have ha : a = (totalAbelianizedEquiv (TriangularNode 1 1 1) triangularWitnessDim).symm s :=
    ((totalAbelianizedEquiv (TriangularNode 1 1 1) triangularWitnessDim).symm_apply_apply a).symm
  rcases s with ⟨e, k₁, k₂⟩
  have he : e ∈ (Finset.univ : Finset (Total (TriangularNode 1 1 1))) := Finset.mem_univ e
  rw [univ_total_triangular111, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · fin_cases k₁; fin_cases k₂
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
  · fin_cases k₁
    · fin_cases k₂; exact Or.inr (Or.inr (Or.inl ha))
    · fin_cases k₂; exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
  · fin_cases k₁; fin_cases k₂
    exact Or.inr (Or.inr (Or.inr (Or.inr ha)))

private theorem sum_total_triangularWitness {M : Type*} [AddCommMonoid M]
    (g : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) → M) :
    (∑ a : Total (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim), g a) =
      g twA010 + g twA011 + g twA102 + g twA112 + g twA20 := by
  have h0 (f : Fin (triangularWitnessDim ⟨0⟩) → M) : (∑ i, f i) = f ⟨0, by decide⟩ :=
    Fin.sum_univ_one f
  have h1 (f : Fin (triangularWitnessDim ⟨1⟩) → M) :
      (∑ i, f i) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    Fin.sum_univ_two f
  have h2 (f : Fin (triangularWitnessDim ⟨2⟩) → M) : (∑ i, f i) = f ⟨0, by decide⟩ :=
    Fin.sum_univ_one f
  rw [← Equiv.sum_comp (totalAbelianizedEquiv (TriangularNode 1 1 1) triangularWitnessDim).symm,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, univ_total_triangular111,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  simp_rw [h0, h1, h2]
  change (g twA010 + g twA011) + ((g twA102 + g twA112) + g twA20) = _
  abel

private theorem arrowDist_triangularWitnessScalingPos :
    arrowDist triangularWitnessScalingPos twA010 = 2 ∧
    arrowDist triangularWitnessScalingPos twA011 = 2 ∧
    arrowDist triangularWitnessScalingPos twA102 = 2 ∧
    arrowDist triangularWitnessScalingPos twA112 = 2 ∧
    arrowDist triangularWitnessScalingPos twA20 = 1 := by
  have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [arrowDist_apply, triangularWitnessScalingPos, twA010, twA011, twA102, twA112,
      twA20, twV0, twV10, twV11, twV2, Fin.isValue, one_ne_zero, ↓reduceIte,
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
     rw [norm_triangularPlanePt_sub])
  · rw [show (0 - 1 / 2 : ℝ) ^ 2 + (0 - Real.sqrt 15 / 2) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (0 - 1 / 2 : ℝ) ^ 2 + (0 - -(Real.sqrt 15 / 2)) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (1 / 2 - 1 : ℝ) ^ 2 + (Real.sqrt 15 / 2 - 0) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (1 / 2 - 1 : ℝ) ^ 2 + (-(Real.sqrt 15 / 2) - 0) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem arrowDist_triangularWitnessAttractorPos :
    arrowDist triangularWitnessAttractorPos twA010 = 2 ∧
    arrowDist triangularWitnessAttractorPos twA011 = 2 ∧
    arrowDist triangularWitnessAttractorPos twA102 = 2 ∧
    arrowDist triangularWitnessAttractorPos twA112 = 2 ∧
    arrowDist triangularWitnessAttractorPos twA20 = 1 / 2 := by
  have hsq63 : Real.sqrt 63 ^ 2 = 63 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [arrowDist_apply, triangularWitnessAttractorPos, twA010, twA011, twA102, twA112,
      twA20, twV0, twV10, twV11, twV2, Fin.isValue, one_ne_zero, ↓reduceIte,
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
     rw [norm_triangularPlanePt_sub])
  · rw [show (0 - 1 / 4 : ℝ) ^ 2 + (0 - Real.sqrt 63 / 4) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (0 - 1 / 4 : ℝ) ^ 2 + (0 - -(Real.sqrt 63 / 4)) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (1 / 4 - 1 / 2 : ℝ) ^ 2 + (Real.sqrt 63 / 4 - 0) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (1 / 4 - 1 / 2 : ℝ) ^ 2 + (-(Real.sqrt 63 / 4) - 0) ^ 2 = 2 ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  · rw [show (1 / 2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- `triangularWitnessScalingPos` solves `IsScalingSolution` on
`AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim`. -/
theorem isScalingSolution_triangularWitnessScalingPos :
    IsScalingSolution triangularWitnessScalingPos := by
  classical
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := arrowDist_triangularWitnessScalingPos
  have hsep : IsSeparatedOnArrows triangularWitnessScalingPos := by
    intro a
    refine norm_sub_pos_iff.mp ?_
    rw [← arrowDist_apply]
    rcases mem_total_triangularWitness a with rfl | rfl | rfl | rfl | rfl <;> linarith
  rw [isScalingSolution_iff_isConservedCurrent]
  refine ⟨hsep, ?_⟩
  rw [isConservedCurrent_iff]
  ext z
  rw [boundaryMap₁_apply, Pi.zero_apply, sum_total_triangularWitness, sum_total_triangularWitness]
  simp only [scalingCurrent_apply, hd1, hd2, hd3, hd4, hd5]
  rcases z with ⟨⟨zv⟩, ⟨zc, hzc⟩⟩
  fin_cases zv
  · have hzc0 : zc = 0 := by simp [triangularWitnessDim] at hzc; omega
    subst hzc0
    change _ - _ = (0 : ℝ)
    simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
    norm_num
  · have hzc2 : zc = 0 ∨ zc = 1 := by simp [triangularWitnessDim] at hzc; omega
    rcases hzc2 with rfl | rfl
    · simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
    · simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
  · have hzc0 : zc = 0 := by simp [triangularWitnessDim] at hzc; omega
    subst hzc0
    simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
    norm_num

/-- `triangularWitnessAttractorPos` solves `IsAttractorSolution` on
`AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim`. -/
theorem isAttractorSolution_triangularWitnessAttractorPos :
    IsAttractorSolution triangularWitnessAttractorPos := by
  classical
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := arrowDist_triangularWitnessAttractorPos
  have hsep : IsSeparatedOnArrows triangularWitnessAttractorPos := by
    intro a
    refine norm_sub_pos_iff.mp ?_
    rw [← arrowDist_apply]
    rcases mem_total_triangularWitness a with rfl | rfl | rfl | rfl | rfl <;> linarith
  rw [isAttractorSolution_iff_isConservedCurrent]
  refine ⟨hsep, ?_⟩
  rw [isConservedCurrent_iff]
  ext z
  rw [boundaryMap₁_apply, Pi.zero_apply, sum_total_triangularWitness, sum_total_triangularWitness]
  simp only [attractorCurrent_apply, hd1, hd2, hd3, hd4, hd5]
  rcases z with ⟨⟨zv⟩, ⟨zc, hzc⟩⟩
  fin_cases zv
  · have hzc0 : zc = 0 := by simp [triangularWitnessDim] at hzc; omega
    subst hzc0
    simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
    norm_num
  · have hzc2 : zc = 0 ∨ zc = 1 := by simp [triangularWitnessDim] at hzc; omega
    rcases hzc2 with rfl | rfl
    · simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
    · simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
  · have hzc0 : zc = 0 := by simp [triangularWitnessDim] at hzc; omega
    subst hzc0
    simp [twA010, twA011, twA102, twA112, twA20, twV0, twV10, twV11, twV2]
    norm_num

/-- Explicit instantiation of `weakCut_weighted_sum_le_compl_of_cyclic3_scaling` on
`TriangularNode 1 1 1`, `triangularWitnessDim`, `triangularWitnessScalingPos`, and
`triangularWitnessCut`. -/
theorem weakCut_weighted_sum_triangularWitness_scaling :
    ∑ a ∈ triangularWitnessCut, triangularWitnessDim a.left * triangularWitnessDim a.right ≤
      ∑ a ∈ Finset.univ \ triangularWitnessCut,
        triangularWitnessDim a.left * triangularWitnessDim a.right :=
  weakCut_weighted_sum_le_compl_of_cyclic3_scaling triangularWitnessDim_zero
    isScalingSolution_triangularWitnessScalingPos isWeakCut_triangularWitnessCut

/-- Explicit instantiation of `weakCut_weighted_sum_le_compl_of_cyclic3_attractor` on
`TriangularNode 1 1 1`, `triangularWitnessDim`, `triangularWitnessAttractorPos`, and
`triangularWitnessCut`. -/
theorem weakCut_weighted_sum_triangularWitness_attractor :
    ∑ a ∈ triangularWitnessCut, triangularWitnessDim a.left * triangularWitnessDim a.right ≤
      ∑ a ∈ Finset.univ \ triangularWitnessCut,
        triangularWitnessDim a.left * triangularWitnessDim a.right :=
  weakCut_weighted_sum_le_compl_of_cyclic3_attractor triangularWitnessDim_zero
    isAttractorSolution_triangularWitnessAttractorPos isWeakCut_triangularWitnessCut

/-- Unconditional joint non-Abelian non-vacuity witness on `TriangularNode 1 1 1` with
$d = (1, 2, 1)$, simultaneously witnessing biconnectedness of $Q$ and $Q^d$, antisymmetry,
$|Q_0| \ge 3$, $d_i \ge 1$ with $\exists i, 2 \le d_i$ and $d_0 = 1$, explicit non-Abelian
scaling and attractor solutions, a nontrivial weak cut $I$ with $\sum_{a \in I} d_{s(a)} d_{t(a)}
= 2 \le 3 = \sum_{a \in Q_1 \setminus I} d_{s(a)} d_{t(a)}$, and the weak-cut inequality
instantiated from `weakCut_weighted_sum_le_compl_of_cyclic3_scaling` and
`weakCut_weighted_sum_le_compl_of_cyclic3_attractor`. -/
theorem nonvacuity_nonAbelian_triangularWitness :
    ∃ (d : TriangularNode 1 1 1 → ℕ)
      (r_scal r_attr : AbelianizedNode (TriangularNode 1 1 1) d → Space3)
      (I : Finset (Total (TriangularNode 1 1 1))),
      IsBiconnectedQuiver (TriangularNode 1 1 1) ∧
      IsAntisymmetricQuiver (TriangularNode 1 1 1) ∧
      3 ≤ Fintype.card (TriangularNode 1 1 1) ∧
      (∀ i, 1 ≤ d i) ∧
      (∃ i, 2 ≤ d i) ∧
      d ⟨0⟩ = 1 ∧
      IsBiconnectedQuiver (AbelianizedNode (TriangularNode 1 1 1) d) ∧
      IsScalingSolution r_scal ∧
      IsAttractorSolution r_attr ∧
      IsWeakCut I ∧
      I.Nonempty ∧
      (Finset.univ \ I).Nonempty ∧
      ∑ a ∈ I, d a.left * d a.right ≤ ∑ a ∈ Finset.univ \ I, d a.left * d a.right :=
  ⟨triangularWitnessDim, triangularWitnessScalingPos, triangularWitnessAttractorPos,
    triangularWitnessCut,
    isBiconnectedQuiver_triangularNode (by decide) (by decide) (by decide),
    isAntisymmetricQuiver_triangularNode 1 1 1,
    by rw [card_triangularNode],
    one_le_triangularWitnessDim,
    exists_two_le_triangularWitnessDim,
    triangularWitnessDim_zero,
    isBiconnectedQuiver_abelianized_triangularWitness,
    isScalingSolution_triangularWitnessScalingPos,
    isAttractorSolution_triangularWitnessAttractorPos,
    isWeakCut_triangularWitnessCut,
    triangularWitnessCut_nonempty,
    triangularWitnessCut_compl_nonempty,
    weakCut_weighted_sum_triangularWitness_scaling⟩

end TriangularWitness

end Papers.arxiv_2110_06652
