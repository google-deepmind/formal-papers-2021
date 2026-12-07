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

public import Papers.arxiv_2110_06652.NonAbelianCoulomb

/-!
# Lifted-Cycle Current Decomposition for Non-Abelian Quivers

This module formalizes the elementary node-splitting argument and inductive lifted-cycle current
decomposition for biconnected quivers from Section 2.5 and Appendix A.4 of Pierre Descombes and
Boris Pioline, *On the existence of scaling multi-centered black holes* (`arXiv:2110.06652v3`),
together with a sharpness counterexample on the 2-node bidirectional 2-cycle at $d = (2, 2)$,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.splitDim`, `Papers.arxiv_2110_06652.one_le_splitDim`,
  `Papers.arxiv_2110_06652.liftedCycleSpan`, `Papers.arxiv_2110_06652.mem_liftedCycleSpan_iff`:
  elementary node-splitting dimension vectors and the submodule $\partial_2(\mathbb{R}
  ^{p^{-1}(Q_2)})$ spanned by lifted simple cycles.
* `Papers.arxiv_2110_06652.cycleCurrent_mem_liftedCycleSpan_splitDim`,
  `Papers.arxiv_2110_06652.exists_liftedCycle_decomposition_splitDim`,
  `Papers.arxiv_2110_06652.cycleCurrent_mem_liftedCycleSpan_of_three_le_card`,
  `Papers.arxiv_2110_06652.exists_liftedCycle_decomposition_of_three_le_card`,
  `Papers.arxiv_2110_06652.exists_liftedCycle_decomposition_of_isAntisymmetricQuiver`,
  `Papers.arxiv_2110_06652.exists_liftedCycle_decomposition_triangularWitness_scaling`,
  `Papers.arxiv_2110_06652.exists_liftedCycle_decomposition_triangularWitness_attractor`:
  elementary and inductive lifted-cycle decompositions (Lemma A.7, Appendix A.4),
  proved unconditionally for antisymmetric quivers and for loopless quivers
  with $|Q_0| \ge 3$, together with non-Abelian witness instantiations on `TriangularNode 1 1 1`.
* `Papers.arxiv_2110_06652.TwoCycleNode`,
  `Papers.arxiv_2110_06652.not_isBiconnectedQuiver_abelianized_twoCycle_split`,
  `Papers.arxiv_2110_06652.exists_posConservedCurrent_not_in_liftedSpan_twoCycle`:
  2-node bidirectional 2-cycle counterexample at $d = (2, 2)$ showing why $|Q_0| \ge 3$ (or
  antisymmetry) is sharp when bidirectional 2-cycles are allowed.

## Source correspondence

* Section 2.5 (Eq. (2.20)), Appendix A.4 (Lemma A.7).

## Formalization notes

* On a non-antisymmetric 2-node quiver $0 \rightleftarrows 1$ (`TwoCycleNode`), splitting one node
  produces a 3-node chain $0_0 \rightleftarrows 1_0 \rightleftarrows 0_1$ failing biconnectedness,
  and at $d = (2, 2)$ a strictly positive conserved current need not lie in $\partial_2(\mathbb{R}
  ^{p^{-1}(Q_2)})$ (`exists_posConservedCurrent_not_in_liftedSpan_twoCycle`). Under the standing
  antisymmetric-quiver setting of Denef's equations (`DSZCenter`), every biconnected quiver with a
  strictly positive conserved current and at least one arrow automatically has $|Q_0| \ge 3$, so
  Lemma A.7 holds unconditionally (`exists_liftedCycle_decomposition_of_isAntisymmetricQuiver`).
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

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

private theorem total_abelianized_eq_of_eq {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    {e₁ e₂ : Total (AbelianizedNode V d)}
    (hl : e₁.left = e₂.left) (hr : e₁.right = e₂.right)
    (hp : (abelianizedProj V d).mapTotal e₁ = (abelianizedProj V d).mapTotal e₂) :
    e₁ = e₂ := by
  rcases e₁ with ⟨x₁, y₁, f₁⟩
  rcases e₂ with ⟨x₂, y₂, f₂⟩
  dsimp at hl hr
  subst hl; subst hr
  dsimp only [mapTotal_abelianizedProj] at hp
  have hf : f₁ = f₂ := eq_of_heq (Total.mk.inj hp).2.2
  subst hf; rfl

private def castHom {V : Type u} [Quiver.{v} V] {a b a' b' : V}
    (ha : a = a') (hb : b = b') (g : a ⟶ b) : a' ⟶ b' :=
  Eq.mp (congrArg₂ Quiver.Hom ha hb) g

private theorem total_mk_castHom {V : Type u} [Quiver.{v} V] {a b a' b' : V}
    (ha : a = a') (hb : b = b') (g : a ⟶ b) :
    (⟨a', b', castHom ha hb g⟩ : Total V) = ⟨a, b, g⟩ := by
  subst ha; subst hb; rfl

/-! ### 1. Elementary Node Splitting and Lifted-Cycle Span (Appendix A.4) -/

/-- Elementary node-splitting dimension vector assigning dimension `2` to `i₀` and `1` to all
other vertices of `V`. -/
def splitDim {V : Type u} [DecidableEq V] (i₀ : V) (j : V) : ℕ :=
  if j = i₀ then 2 else 1

/-- Every entry of `splitDim i₀` is at least `1`. -/
theorem one_le_splitDim {V : Type u} [DecidableEq V] (i₀ j : V) : 1 ≤ splitDim i₀ j := by
  dsimp only [splitDim]; split_ifs <;> omega

/-- Submodule of arrow currents on `AbelianizedNode V d` spanned by `cycleCurrent` of lifted
simple cycles. -/
noncomputable def liftedCycleSpan (V : Type u) [Quiver.{v} V] (d : V → ℕ) :
    Submodule ℝ (Total (AbelianizedNode V d) → ℝ) :=
  Submodule.span ℝ {f | ∃ w : SimpleCycle (AbelianizedNode V d),
    IsLiftedSimpleCycle w ∧ cycleCurrent (AbelianizedNode V d) w = f}

/-- An arrow current on `AbelianizedNode V d` belongs to `liftedCycleSpan V d` if and only if it is
the boundary `boundaryMap₂ _ μ` of a cycle-weight vector supported on lifted simple cycles. -/
theorem mem_liftedCycleSpan_iff {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (f : Total (AbelianizedNode V d) → ℝ) :
    f ∈ liftedCycleSpan V d ↔
      ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
        (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧ boundaryMap₂ (AbelianizedNode V d) μ = f := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ a b : V, DecidableEq (a ⟶ b) := fun a b ↦ Classical.decEq (a ⟶ b)
  let S : Submodule ℝ (Total (AbelianizedNode V d) → ℝ) :=
    { carrier := {g | ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
        (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧ boundaryMap₂ (AbelianizedNode V d) μ = g}
      zero_mem' := ⟨0, fun _ h ↦ (h rfl).elim, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨μ₁, h₁, rfl⟩ ⟨μ₂, h₂, rfl⟩
        refine ⟨μ₁ + μ₂, fun w hw ↦ ?_, map_add _ _ _⟩
        by_cases h : μ₁ w = 0
        · exact h₂ w (by simpa [h] using hw)
        · exact h₁ w h
      smul_mem' := by
        rintro c _ ⟨μ, hμ, rfl⟩
        exact ⟨c • μ, fun w hw ↦ hμ w (fun h0 ↦ hw (by simp [h0])), map_smul _ _ _⟩ }
  constructor
  · intro hf
    change f ∈ S
    refine Submodule.span_le.mpr ?_ hf
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨Pi.single w 1, fun w' hw' ↦ by
      by_cases h : w' = w
      · exact h ▸ hw
      · exact (hw' (Pi.single_eq_of_ne h 1)).elim, by simp⟩
  · rintro ⟨μ, hμ, rfl⟩
    rw [boundaryMap₂_eq_sum_cycleCurrent]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    by_cases hw : μ w = 0
    · simp [hw]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hμ w hw, rfl⟩)

section SplitNodes

variable {V : Type u} [DecidableEq V]

private abbrev liftSplitNode (i₀ : V) (k : Fin 2) (j : V) : AbelianizedNode V (splitDim i₀) :=
  ⟨j, ⟨if j = i₀ then k.val else 0, by split_ifs with h <;> simp [splitDim, h, k.isLt]⟩⟩

private theorem liftSplitNode_eq_of_ne (i₀ : V) {j : V} (hj : j ≠ i₀) :
    liftSplitNode i₀ 0 j = liftSplitNode i₀ 1 j := by
  ext <;> simp [liftSplitNode, hj]

private theorem eq_liftSplitNode_of_ne (i₀ : V) {x : AbelianizedNode V (splitDim i₀)}
    (hx : x.node ≠ i₀) (k : Fin 2) :
    x = liftSplitNode i₀ k x.node := by
  rcases x with ⟨j, ⟨c, hc⟩⟩
  dsimp at hx
  have hc0 : c = 0 := by simp [splitDim, hx] at hc; omega
  ext <;> simp [liftSplitNode, hx, hc0]

private theorem splitNode_dichotomy (i₀ : V) (x : AbelianizedNode V (splitDim i₀)) :
    x.node = i₀ → x = liftSplitNode i₀ 0 i₀ ∨ x = liftSplitNode i₀ 1 i₀ := by
  rcases x with ⟨j, ⟨c, hc⟩⟩
  intro hj; dsimp at hj; subst hj
  simp only [splitDim, ↓reduceIte] at hc
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact Or.inl (by ext <;> simp [liftSplitNode])
  · exact Or.inr (by ext <;> simp [liftSplitNode])

private theorem liftSplitNode_zero_ne_one (i₀ : V) :
    liftSplitNode i₀ 0 i₀ ≠ liftSplitNode i₀ 1 i₀ := by
  intro h
  have hc := congrArg (fun x ↦ x.copy.val) h
  simp at hc

end SplitNodes

private def projPath {V : Type u} [Quiver.{v} V] {d : V → ℕ} :
    ∀ {x y : AbelianizedNode V d}, Path x y → Path x.node y.node
  | _, _, .nil => .nil
  | _, _, .cons q e => (projPath q).cons e

private theorem length_projPath {V : Type u} [Quiver.{v} V] {d : V → ℕ} :
    ∀ {x y : AbelianizedNode V d} (p : Path x y), (projPath p).length = p.length
  | _, _, .nil => by simp [projPath]
  | _, _, .cons q _ => by simp [projPath, length_projPath q]

private theorem toTotalList_projPath {V : Type u} [Quiver.{v} V] {d : V → ℕ} :
    ∀ {x y : AbelianizedNode V d} (p : Path x y),
      (projPath p).toTotalList = p.toTotalList.map (abelianizedProj V d).mapTotal
  | _, _, .nil => by simp [projPath, Path.toTotalList_nil]
  | _, _, .cons q e => by simp [projPath, Path.toTotalList_cons, toTotalList_projPath q]

section ElementarySplit

variable {V : Type u} [Quiver.{v} V] [DecidableEq V]

private def liftSplitPrefunctor (i₀ : V) (k : Fin 2) :
    V ⥤q AbelianizedNode V (splitDim i₀) where
  obj := liftSplitNode i₀ k
  map f := f

private theorem mapTotal_proj_liftSplit (i₀ : V) (k : Fin 2) (e : Total V) :
    (abelianizedProj V (splitDim i₀)).mapTotal ((liftSplitPrefunctor i₀ k).mapTotal e) = e := rfl

private theorem mapPath_proj_liftSplit (i₀ : V) (k : Fin 2) {x y : V} (p : Path x y) :
    (abelianizedProj V (splitDim i₀)).mapPath ((liftSplitPrefunctor i₀ k).mapPath p) = p := by
  induction p with
  | nil => rfl
  | cons q e ih => exact congrArg (fun r ↦ Path.cons r e) ih

private theorem mapTotal_liftSplit_injective (i₀ : V) (k : Fin 2) :
    Function.Injective (liftSplitPrefunctor i₀ k).mapTotal :=
  Function.LeftInverse.injective (mapTotal_proj_liftSplit i₀ k)

private theorem mapTotal_liftSplit_eq_of_ne (i₀ : V) {e : Total V}
    (hl : e.left ≠ i₀) (hr : e.right ≠ i₀) :
    (liftSplitPrefunctor i₀ 0).mapTotal e = (liftSplitPrefunctor i₀ 1).mapTotal e :=
  total_abelianized_eq_of_eq (liftSplitNode_eq_of_ne i₀ hl) (liftSplitNode_eq_of_ne i₀ hr) rfl

private theorem isCycle_liftSplit_mapPath (i₀ : V) (k : Fin 2) {x : V} {c : Path x x}
    (hc : c.IsCycle) :
    ((liftSplitPrefunctor i₀ k).mapPath c).IsCycle := by
  refine ⟨by rw [Prefunctor.length_mapPath]; exact hc.1, ?_⟩
  have htot : ((liftSplitPrefunctor i₀ k).mapPath c).toTotalList.map
      (abelianizedProj V (splitDim i₀)).mapTotal = c.toTotalList := by
    rw [← toTotalList_mapPath, mapPath_proj_liftSplit]; rfl
  have hmap : ((liftSplitPrefunctor i₀ k).mapPath c).vertices.dropLast.map AbelianizedNode.node =
      c.vertices.dropLast := by
    rw [← map_left_toTotalList, ← map_left_toTotalList, ← htot, List.map_map, List.map_map]
    rfl
  exact List.Nodup.of_map AbelianizedNode.node (hmap ▸ hc.2)

private def liftSplitCycle (i₀ : V) (k : Fin 2) (w₀ : SimpleCycle V) :
    SimpleCycle (AbelianizedNode V (splitDim i₀)) where
  arrows := w₀.arrows.map ⟨(liftSplitPrefunctor i₀ k).mapTotal,
    mapTotal_liftSplit_injective i₀ k⟩
  isSimpleCycle := by
    rcases w₀.isSimpleCycle with ⟨x, c, hc, hmem⟩
    refine ⟨(liftSplitPrefunctor i₀ k).obj x, (liftSplitPrefunctor i₀ k).mapPath c,
      isCycle_liftSplit_mapPath i₀ k hc, fun e ↦ ?_⟩
    rw [Finset.mem_map, Function.Embedding.coeFn_mk, toTotalList_mapPath, List.mem_map]
    exact exists_congr fun a ↦ and_congr_left fun _ ↦ hmem a

private theorem mem_arrows_liftSplitCycle (i₀ : V) (k : Fin 2) (w₀ : SimpleCycle V)
    (e : Total (AbelianizedNode V (splitDim i₀))) :
    e ∈ (liftSplitCycle i₀ k w₀).arrows ↔
      ∃ a ∈ w₀.arrows, (liftSplitPrefunctor i₀ k).mapTotal a = e := by
  simp [liftSplitCycle]

private theorem isLiftedSimpleCycle_liftSplitCycle (i₀ : V) (k : Fin 2) (w₀ : SimpleCycle V) :
    IsLiftedSimpleCycle (liftSplitCycle i₀ k w₀) := by
  refine ⟨w₀, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_arrows_liftSplitCycle i₀ k w₀ e).mp he
    exact ha
  · obtain ⟨a₁, _, rfl⟩ := (mem_arrows_liftSplitCycle i₀ k w₀ e₁).mp he₁
    obtain ⟨a₂, _, rfl⟩ := (mem_arrows_liftSplitCycle i₀ k w₀ e₂).mp he₂
    exact congrArg (liftSplitPrefunctor i₀ k).mapTotal heq

private theorem cycleCurrent_liftSplitCycle [∀ a b : V, DecidableEq (a ⟶ b)]
    (i₀ : V) (k : Fin 2) (w₀ : SimpleCycle V) :
    cycleCurrent (AbelianizedNode V (splitDim i₀)) (liftSplitCycle i₀ k w₀) =
      ∑ a ∈ w₀.arrows, Pi.single ((liftSplitPrefunctor i₀ k).mapTotal a) (1 : ℝ) := by
  ext e
  rw [cycleCurrent_apply, Finset.sum_apply]
  simp only [mem_arrows_liftSplitCycle]
  by_cases h : ∃ a ∈ w₀.arrows, (liftSplitPrefunctor i₀ k).mapTotal a = e
  · simp only [h, ↓reduceIte]
    rcases h with ⟨a, ha, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      exact Pi.single_eq_of_ne
        (fun heq ↦ hba (mapTotal_liftSplit_injective i₀ k heq.symm)) 1
    · intro hnot; exact (hnot ha).elim
  · simp only [h, ↓reduceIte]
    push Not at h
    exact (Finset.sum_eq_zero fun a ha ↦
      Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Ne.symm (h a ha)) 1).symm

private noncomputable def arrowJump [∀ a b : V, DecidableEq (a ⟶ b)] (i₀ : V) (a : Total V) :
    Total (AbelianizedNode V (splitDim i₀)) → ℝ :=
  Pi.single ((liftSplitPrefunctor i₀ 1).mapTotal a) 1 -
    Pi.single ((liftSplitPrefunctor i₀ 0).mapTotal a) 1

private theorem arrowJump_eq_zero_of_ne [∀ a b : V, DecidableEq (a ⟶ b)] (i₀ : V) {a : Total V}
    (hl : a.left ≠ i₀) (hr : a.right ≠ i₀) :
    arrowJump i₀ a = 0 := by
  rw [arrowJump, mapTotal_liftSplit_eq_of_ne i₀ hl hr, sub_self]

private noncomputable def signedJump [∀ a b : V, DecidableEq (a ⟶ b)] (i₀ : V)
    (x : IncidentArrow V i₀) : Total (AbelianizedNode V (splitDim i₀)) → ℝ :=
  if x.1.left = i₀ then arrowJump i₀ x.1 else -arrowJump i₀ x.1

private theorem signedJump_sub_mem_liftedCycleSpan [∀ a b : V, DecidableEq (a ⟶ b)]
    (hloop : IsLoopless V) (i₀ : V) {x y : IncidentArrow V i₀}
    (heqv : IncidentCycleEquiv V i₀ x y) :
    signedJump i₀ x - signedJump i₀ y ∈ liftedCycleSpan V (splitDim i₀) := by
  rw [incidentCycleEquiv_def] at heqv
  induction heqv with
  | rel a b hstep =>
    rw [incidentCycleStep_def] at hstep
    rcases hstep with ⟨hal, hbr, w₀, haw, hbw⟩
    have hbl_ne : b.1.left ≠ i₀ := fun hbl ↦ hloop.left_ne_right b.1 (hbl.trans hbr.symm)
    have hab_ne : a.1 ≠ b.1 := fun hab ↦ hbl_ne (hab ▸ hal)
    have hdiff : cycleCurrent _ (liftSplitCycle i₀ 1 w₀) -
        cycleCurrent _ (liftSplitCycle i₀ 0 w₀) = signedJump i₀ a - signedJump i₀ b := by
      rw [cycleCurrent_liftSplitCycle, cycleCurrent_liftSplitCycle, ← Finset.sum_sub_distrib]
      change (∑ e ∈ w₀.arrows, arrowJump i₀ e) = _
      rw [← Finset.add_sum_erase _ _ haw,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne.symm, hbw⟩)]
      have hrest : ∑ e ∈ (w₀.arrows.erase a.1).erase b.1, arrowJump i₀ e = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ arrowJump_eq_zero_of_ne i₀ ?_ ?_
        · intro hel
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
            (w₀.left_injOn (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2 haw
              (hel.trans hal.symm))
        · intro her
          exact (Finset.mem_erase.mp he).1
            (w₀.right_injOn (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2 hbw
              (her.trans hbr.symm))
      rw [hrest, add_zero]
      simp only [signedJump, hal, hbl_ne, ↓reduceIte, sub_neg_eq_add]
    rw [← hdiff]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨_, isLiftedSimpleCycle_liftSplitCycle i₀ 1 w₀, rfl⟩)
      (Submodule.subset_span ⟨_, isLiftedSimpleCycle_liftSplitCycle i₀ 0 w₀, rfl⟩)
  | refl a => rw [sub_self]; exact Submodule.zero_mem _
  | symm a b _ ih => rw [← neg_sub]; exact Submodule.neg_mem _ ih
  | trans a b c _ _ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel (signedJump i₀ a) (signedJump i₀ b) (signedJump i₀ c)]
    exact Submodule.add_mem _ ih₁ ih₂

private theorem path_arrow_endpoints_mem {W : Type*} [Quiver W] {u v : W} {p : Path u v}
    {e : Total W} (he : e ∈ p.toTotalList) :
    e.left ∈ p.vertices.dropLast ∧ e.right ∈ p.vertices.tail := by
  induction p with
  | nil => simp at he
  | @cons y z q f ih =>
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨hl, hr⟩ := ih he
      refine ⟨?_, ?_⟩
      · rw [Path.vertices_cons, List.concat_eq_append,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil z []), List.dropLast_singleton,
          List.append_nil, ← q.dropLast_append_end_eq]
        exact List.mem_append_left _ hl
      · rw [Path.vertices_cons, List.concat_eq_append,
          List.tail_append_of_ne_nil q.vertices_ne_nil]
        exact List.mem_append_left _ hr
    · refine ⟨?_, ?_⟩
      · rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
        exact q.end_mem_vertices
      · rw [Path.vertices_cons, List.concat_eq_append,
          List.tail_append_of_ne_nil q.vertices_ne_nil]
        exact List.mem_append_right _ (List.mem_singleton_self z)

private theorem isCycle_proj_halfPath (i₀ : V) {k₁ k₂ : Fin 2} (hk : k₁ ≠ k₂)
    {C : Path (liftSplitNode i₀ k₁ i₀) (liftSplitNode i₀ k₂ i₀)}
    (hlen : 0 < C.length) (hnd : C.vertices.dropLast.Nodup)
    (havoid : liftSplitNode i₀ k₂ i₀ ∉ C.vertices.dropLast) :
    (projPath C).IsCycle := by
  refine ⟨by rw [length_projPath]; exact hlen, ?_⟩
  rw [← map_left_toTotalList, toTotalList_projPath, List.map_map]
  have hnd_tot : C.toTotalList.Nodup := by
    refine List.Nodup.of_map Total.left ?_
    rwa [map_left_toTotalList]
  refine hnd_tot.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
  dsimp at heq
  have hleft_eq : ∀ {e : Total (AbelianizedNode V (splitDim i₀))}, e.left.node = i₀ →
      e.left ∈ C.vertices.dropLast → e.left = liftSplitNode i₀ k₁ i₀ := fun {e} hei hl ↦ by
    rcases splitNode_dichotomy i₀ e.left hei with h0 | h1
    · fin_cases k₁ <;> fin_cases k₂
      · exact (hk rfl).elim
      · exact h0
      · rw [h0] at hl; exact (havoid hl).elim
      · exact (hk rfl).elim
    · fin_cases k₁ <;> fin_cases k₂
      · exact (hk rfl).elim
      · rw [h1] at hl; exact (havoid hl).elim
      · exact h1
      · exact (hk rfl).elim
  have heq_node : e₁.left = e₂.left := by
    by_cases hi : e₁.left.node = i₀
    · exact (hleft_eq hi (path_arrow_endpoints_mem he₁).1).trans
        (hleft_eq (heq.symm.trans hi) (path_arrow_endpoints_mem he₂).1).symm
    · rw [eq_liftSplitNode_of_ne i₀ hi 0,
        eq_liftSplitNode_of_ne i₀ (fun h ↦ hi (heq.trans h)) 0, heq]
  exact injOn_of_nodup_map (by rwa [map_left_toTotalList]) he₁ he₂ heq_node

end ElementarySplit

/-- **Elementary node-splitting step**: on a loopless biconnected strongly connected quiver `V`,
for every vertex `i₀ : V` and every simple cycle `w` of `AbelianizedNode V (splitDim i₀)`,
`cycleCurrent _ w` lies in `liftedCycleSpan V (splitDim i₀)`. -/
theorem cycleCurrent_mem_liftedCycleSpan_splitDim {V : Type u} [Quiver.{v} V] [DecidableEq V]
    (hloop : IsLoopless V) (hbi : IsBiconnectedQuiver V) (hsc : IsStronglyConnected V)
    (i₀ : V) (w : SimpleCycle (AbelianizedNode V (splitDim i₀))) :
    cycleCurrent (AbelianizedNode V (splitDim i₀)) w ∈ liftedCycleSpan V (splitDim i₀) := by
  let _ : ∀ a b : V, DecidableEq (a ⟶ b) := fun a b ↦ Classical.decEq (a ⟶ b)
  by_cases hw : IsLiftedSimpleCycle w
  · exact Submodule.subset_span ⟨w, hw, rfl⟩
  · let d₀ := splitDim i₀
    let W := AbelianizedNode V d₀
    let n0 : W := liftSplitNode i₀ 0 i₀
    let n1 : W := liftSplitNode i₀ 1 i₀
    have hn01 : n0 ≠ n1 := liftSplitNode_zero_ne_one i₀
    have hnot_inj : ¬ Set.InjOn (fun e : Total W ↦ e.left.node) (w.arrows : Set (Total W)) :=
      (isLiftedSimpleCycle_iff_left_node_injOn w).not.mp hw
    rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
    obtain ⟨e₁, he₁, e₂, he₂, heq_node, hne_e⟩ := hnot_inj
    have hi₀_eq : e₁.left.node = i₀ := by
      by_contra hni
      exact hne_e (w.left_injOn he₁ he₂ <|
        (eq_liftSplitNode_of_ne i₀ hni 0).trans <| by
          rw [heq_node]; exact (eq_liftSplitNode_of_ne i₀ (heq_node ▸ hni) 0).symm)
    have hex_n0_n1 : (∃ a ∈ w.arrows, a.left = n0) ∧ (∃ c ∈ w.arrows, c.left = n1) := by
      have hne_l : e₁.left ≠ e₂.left := fun hl ↦ hne_e (w.left_injOn he₁ he₂ hl)
      rcases splitNode_dichotomy i₀ e₁.left hi₀_eq with h1 | h1 <;>
        rcases splitNode_dichotomy i₀ e₂.left (heq_node.symm.trans hi₀_eq) with h2 | h2
      · exact (hne_l (h1.trans h2.symm)).elim
      · exact ⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩
      · exact ⟨⟨e₂, he₂, h2⟩, ⟨e₁, he₁, h1⟩⟩
      · exact (hne_l (h1.trans h2.symm)).elim
    obtain ⟨⟨aW, haW, haWl⟩, ⟨cW, hcW, hcWl⟩⟩ := hex_n0_n1
    obtain ⟨q, ⟨hqc, hqmem⟩, -⟩ := w.existsUnique_complPath haW
    have hac_ne : cW ≠ aW := fun h ↦ hn01 (haWl.symm.trans (h ▸ hcWl))
    have hcW_q : cW ∈ q.toTotalList := by
      have hm := (hqmem cW).mp hcW
      rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
        List.mem_cons] at hm
      exact hm.resolve_left hac_ne
    obtain ⟨p₁, p₂, hq_eq⟩ := exists_path_split_of_mem_toTotalList hcW_q
    rcases aW with ⟨al, ar, ahom⟩; dsimp at haWl; subst haWl
    rcases cW with ⟨cl, cr, chom⟩; dsimp at hcWl; subst hcWl
    dsimp at q p₁ p₂ hq_eq hqc hqmem
    subst hq_eq
    let C₁ : Path n0 n1 := ahom.toPath.comp p₁
    let C₂ : Path n1 n0 := chom.toPath.comp p₂
    let C : Path n0 n0 := C₁.comp C₂
    have hC_eq : ahom.toPath.comp (p₁.comp (chom.toPath.comp p₂)) = C := by
      simp [C, C₁, C₂, Path.comp_assoc]
    have hC_cyc : C.IsCycle := hC_eq ▸ hqc
    have hC_mem : ∀ e : Total W, e ∈ w.arrows ↔ e ∈ C.toTotalList := fun e ↦ hC_eq ▸ hqmem e
    have hdrop_C : C.vertices.dropLast = C₁.vertices.dropLast ++ C₂.vertices.dropLast := by
      simp only [C, Path.vertices_comp]
      rw [List.dropLast_append_of_ne_nil C₂.vertices_ne_nil]
    have hnd_C : (C₁.vertices.dropLast ++ C₂.vertices.dropLast).Nodup := hdrop_C ▸ hC_cyc.2
    rw [List.nodup_append] at hnd_C
    have hlt₁ : 0 < C₁.vertices.dropLast.length := by
      rw [List.length_dropLast, Path.vertices_length]; simp [C₁]
    have hn0_C₁ : n0 ∈ C₁.vertices.dropLast := by
      have hmem : C₁.vertices.dropLast[0]'hlt₁ ∈ C₁.vertices.dropLast := List.getElem_mem hlt₁
      have h0 : C₁.vertices.dropLast[0]'hlt₁ = n0 := by
        rw [List.getElem_dropLast]; exact C₁.getElem_vertices_zero
      rwa [h0] at hmem
    have hlt₂ : 0 < C₂.vertices.dropLast.length := by
      rw [List.length_dropLast, Path.vertices_length]; simp [C₂]
    have hn1_C₂ : n1 ∈ C₂.vertices.dropLast := by
      have hmem : C₂.vertices.dropLast[0]'hlt₂ ∈ C₂.vertices.dropLast := List.getElem_mem hlt₂
      have h0 : C₂.vertices.dropLast[0]'hlt₂ = n1 := by
        rw [List.getElem_dropLast]; exact C₂.getElem_vertices_zero
      rwa [h0] at hmem
    have hn1_not_C₁ : n1 ∉ C₁.vertices.dropLast := fun h ↦ hnd_C.2.2 n1 h n1 hn1_C₂ rfl
    have hn0_not_C₂ : n0 ∉ C₂.vertices.dropLast := fun h ↦ hnd_C.2.2 n0 hn0_C₁ n0 h rfl
    let Cp₁ : Path i₀ i₀ := projPath C₁
    let Cp₂ : Path i₀ i₀ := projPath C₂
    have hγ₁ : Cp₁.IsCycle :=
      isCycle_proj_halfPath i₀ (by decide) (by simp [C₁]) hnd_C.1 hn1_not_C₁
    have hγ₂ : Cp₂.IsCycle :=
      isCycle_proj_halfPath i₀ (by decide) (by simp [C₂]) hnd_C.2.1 hn0_not_C₂
    let w₁ : SimpleCycle V := SimpleCycle.ofPath Cp₁ hγ₁
    let w₂ : SimpleCycle V := SimpleCycle.ofPath Cp₂ hγ₂
    have hp₁_ne : p₁.length ≠ 0 := fun h0 ↦
      hloop.ne_of_hom ahom (congrArg AbelianizedNode.node (p₁.eq_of_length_zero h0)).symm
    have hlast_p₁ : ∃ (u : W) (q₁ : Path ar u) (bhom : u ⟶ n1), p₁ = q₁.cons bhom := by
      cases p₁ with
      | nil => exact (hp₁_ne rfl).elim
      | cons q₁ bhom => exact ⟨_, q₁, bhom, rfl⟩
    obtain ⟨u, q₁, bhom, rfl⟩ := hlast_p₁
    let bW : Total W := ⟨u, n1, bhom⟩
    let b0 : Total V := (abelianizedProj V d₀).mapTotal bW
    let c0 : Total V := (abelianizedProj V d₀).mapTotal ⟨n1, cr, chom⟩
    have hb0_r : b0.right = i₀ := rfl
    have hc0_l : c0.left = i₀ := rfl
    have hbW_mem : bW ∈ w.arrows := (hC_mem bW).mpr (by simp [C, C₁, bW, Path.toTotalList_cons])
    have hcW_mem : (⟨n1, cr, chom⟩ : Total W) ∈ w.arrows :=
      (hC_mem _).mpr (by simp [C, C₂])
    have hcur_C : cycleCurrent W w = pathCurrent C₁ + pathCurrent C₂ := by
      rw [← pathCurrent_eq_cycleCurrent hC_cyc hC_mem, pathCurrent_comp]
    have hC₁_cur : pathCurrent C₁ =
        cycleCurrent W (liftSplitCycle i₀ 0 w₁) + arrowJump i₀ b0 := by
      have hnd₁ : C₁.toTotalList.Nodup := by
        refine List.Nodup.of_map Total.left ?_
        rw [map_left_toTotalList]; exact hnd_C.1
      have hw₁_arrows : w₁.arrows =
          C₁.toTotalList.toFinset.image (abelianizedProj V d₀).mapTotal := by
        ext e
        simp only [w₁, Cp₁, SimpleCycle.mem_arrows_ofPath, toTotalList_projPath, List.mem_map,
          Finset.mem_image, List.mem_toFinset]
      have hinj₁ : Set.InjOn (abelianizedProj V d₀).mapTotal
          (C₁.toTotalList.toFinset : Set (Total W)) := by
        have hnd_p := nodup_toTotalList_of_isCycle hγ₁
        rw [toTotalList_projPath] at hnd_p
        intro x hx y hy hxy
        exact injOn_of_nodup_map hnd_p (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy
      have hpath_sum : pathCurrent C₁ = ∑ e ∈ C₁.toTotalList.toFinset, Pi.single e (1 : ℝ) := by
        ext x
        rw [pathCurrent_apply, Finset.sum_apply]
        by_cases hx : x ∈ C₁.toTotalList
        · rw [Finset.sum_eq_single x (fun y _ hy ↦ Pi.single_eq_of_ne hy.symm 1)
            (fun h ↦ (h (List.mem_toFinset.mpr hx)).elim), Pi.single_eq_same,
            Nat.cast_eq_one.mpr (List.count_eq_one_of_mem hnd₁ hx)]
        · rw [List.count_eq_zero.mpr hx, Nat.cast_zero]
          exact (Finset.sum_eq_zero fun y hy ↦
            Pi.single_eq_of_ne (fun h ↦ hx (by rw [h]; exact List.mem_toFinset.mp hy)) 1).symm
      rw [hpath_sum, cycleCurrent_liftSplitCycle, hw₁_arrows, Finset.sum_image hinj₁]
      have hbW_C₁ : bW ∈ C₁.toTotalList.toFinset := by
        simp [C₁, bW, Path.toTotalList_cons]
      rw [← Finset.add_sum_erase _ _ hbW_C₁,
        ← Finset.add_sum_erase (a := bW) (s := C₁.toTotalList.toFinset) _ hbW_C₁]
      have hother₁ : ∀ e ∈ C₁.toTotalList.toFinset.erase bW,
          (liftSplitPrefunctor i₀ 0).mapTotal ((abelianizedProj V d₀).mapTotal e) = e := by
        intro e he
        obtain ⟨hne_b, he_in⟩ := Finset.mem_erase.mp he
        rw [List.mem_toFinset] at he_in
        have hl_not_n1 : e.left ≠ n1 := fun h ↦ by
          have hl := (path_arrow_endpoints_mem he_in).1
          rw [h] at hl; exact hn1_not_C₁ hl
        have hl_eq : liftSplitNode i₀ 0 e.left.node = e.left := by
          by_cases hi : e.left.node = i₀
          · rw [hi]; exact ((splitNode_dichotomy i₀ e.left hi).resolve_right hl_not_n1).symm
          · exact (eq_liftSplitNode_of_ne i₀ hi 0).symm
        have he_w : e ∈ w.arrows := (hC_mem e).mpr <| by
          rw [Path.toTotalList_comp]
          exact List.mem_append_left _ he_in
        have hr_not_n1 : e.right ≠ n1 := fun hr ↦ hne_b (w.right_injOn he_w hbW_mem hr)
        have hr_not_n0 : e.right ≠ n0 := by
          intro hr
          have hmem_tail := (path_arrow_endpoints_mem he_in).2
          have hhead : C₁.vertices = n0 :: C₁.vertices.tail := by
            cases hv : C₁.vertices with
            | nil => exact (C₁.vertices_ne_nil hv).elim
            | cons hd tl =>
              have hhd : hd = n0 := by simpa [hv] using C₁.getElem_vertices_zero
              subst hhd; rfl
          have hnd_full : C₁.vertices.Nodup := by
            rw [← C₁.dropLast_append_end_eq, List.nodup_append]
            exact ⟨hnd_C.1, List.nodup_singleton n1, fun x hx y hy hxy ↦
              hn1_not_C₁ (by rwa [hxy, List.mem_singleton.mp hy] at hx)⟩
          rw [hhead, List.nodup_cons] at hnd_full
          rw [hr] at hmem_tail
          exact hnd_full.1 hmem_tail
        have hr_eq : liftSplitNode i₀ 0 e.right.node = e.right := by
          have hni : e.right.node ≠ i₀ := fun hi ↦
            (splitNode_dichotomy i₀ e.right hi).elim hr_not_n0 hr_not_n1
          exact (eq_liftSplitNode_of_ne i₀ hni 0).symm
        exact total_abelianized_eq_of_eq hl_eq hr_eq rfl
      have hbW_eq1 : (liftSplitPrefunctor i₀ 1).mapTotal b0 = bW := by
        have hun : u.node ≠ i₀ := hloop.ne_of_hom bhom
        have hul : liftSplitNode i₀ 1 u.node = u := (eq_liftSplitNode_of_ne i₀ hun 1).symm
        exact total_abelianized_eq_of_eq hul rfl rfl
      have hsum₁ :
          (∑ e ∈ C₁.toTotalList.toFinset.erase bW,
            Pi.single ((liftSplitPrefunctor i₀ 0).mapTotal
              ((abelianizedProj V d₀).mapTotal e)) (1 : ℝ)) =
            ∑ e ∈ C₁.toTotalList.toFinset.erase bW, Pi.single e (1 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hother₁ e he]
      rw [hsum₁, arrowJump, hbW_eq1]
      abel
    have hC₂_cur : pathCurrent C₂ =
        cycleCurrent W (liftSplitCycle i₀ 0 w₂) + arrowJump i₀ c0 := by
      have hnd₂ : C₂.toTotalList.Nodup := by
        refine List.Nodup.of_map Total.left ?_
        rw [map_left_toTotalList]; exact hnd_C.2.1
      have hw₂_arrows : w₂.arrows =
          C₂.toTotalList.toFinset.image (abelianizedProj V d₀).mapTotal := by
        ext e
        simp only [w₂, Cp₂, SimpleCycle.mem_arrows_ofPath, toTotalList_projPath, List.mem_map,
          Finset.mem_image, List.mem_toFinset]
      have hinj₂ : Set.InjOn (abelianizedProj V d₀).mapTotal
          (C₂.toTotalList.toFinset : Set (Total W)) := by
        have hnd_p := nodup_toTotalList_of_isCycle hγ₂
        rw [toTotalList_projPath] at hnd_p
        intro x hx y hy hxy
        exact injOn_of_nodup_map hnd_p (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy
      have hpath_sum : pathCurrent C₂ = ∑ e ∈ C₂.toTotalList.toFinset, Pi.single e (1 : ℝ) := by
        ext x
        rw [pathCurrent_apply, Finset.sum_apply]
        by_cases hx : x ∈ C₂.toTotalList
        · rw [Finset.sum_eq_single x (fun y _ hy ↦ Pi.single_eq_of_ne hy.symm 1)
            (fun h ↦ (h (List.mem_toFinset.mpr hx)).elim), Pi.single_eq_same,
            Nat.cast_eq_one.mpr (List.count_eq_one_of_mem hnd₂ hx)]
        · rw [List.count_eq_zero.mpr hx, Nat.cast_zero]
          exact (Finset.sum_eq_zero fun y hy ↦
            Pi.single_eq_of_ne (fun h ↦ hx (by rw [h]; exact List.mem_toFinset.mp hy)) 1).symm
      let cW' : Total W := ⟨n1, cr, chom⟩
      have hcW_C₂ : cW' ∈ C₂.toTotalList.toFinset := by simp [C₂, cW']
      rw [hpath_sum, cycleCurrent_liftSplitCycle, hw₂_arrows, Finset.sum_image hinj₂,
        ← Finset.add_sum_erase _ _ hcW_C₂,
        ← Finset.add_sum_erase (a := cW') (s := C₂.toTotalList.toFinset) _ hcW_C₂]
      have hother₂ : ∀ e ∈ C₂.toTotalList.toFinset.erase cW',
          (liftSplitPrefunctor i₀ 0).mapTotal ((abelianizedProj V d₀).mapTotal e) = e := by
        intro e he
        obtain ⟨hne_c, he_in⟩ := Finset.mem_erase.mp he
        rw [List.mem_toFinset] at he_in
        have he_w : e ∈ w.arrows := (hC_mem e).mpr <| by
          rw [Path.toTotalList_comp]
          exact List.mem_append_right _ he_in
        have hl_not_n1 : e.left ≠ n1 := fun hl ↦ hne_c (w.left_injOn he_w hcW_mem hl)
        have hl_eq : liftSplitNode i₀ 0 e.left.node = e.left := by
          by_cases hi : e.left.node = i₀
          · rw [hi]; exact ((splitNode_dichotomy i₀ e.left hi).resolve_right hl_not_n1).symm
          · exact (eq_liftSplitNode_of_ne i₀ hi 0).symm
        have hr_not_n1 : e.right ≠ n1 := by
          intro hr
          have hmem_tail := (path_arrow_endpoints_mem he_in).2
          have hhead : C₂.vertices = n1 :: C₂.vertices.tail := by
            cases hv : C₂.vertices with
            | nil => exact (C₂.vertices_ne_nil hv).elim
            | cons hd tl =>
              have hhd : hd = n1 := by simpa [hv] using C₂.getElem_vertices_zero
              subst hhd; rfl
          have hnd_full : C₂.vertices.Nodup := by
            rw [← C₂.dropLast_append_end_eq, List.nodup_append]
            exact ⟨hnd_C.2.1, List.nodup_singleton n0, fun x hx y hy hxy ↦
              hn0_not_C₂ (by rwa [hxy, List.mem_singleton.mp hy] at hx)⟩
          rw [hhead, List.nodup_cons] at hnd_full
          rw [hr] at hmem_tail
          exact hnd_full.1 hmem_tail
        have hr_eq : liftSplitNode i₀ 0 e.right.node = e.right := by
          by_cases hi : e.right.node = i₀
          · rw [hi]; exact ((splitNode_dichotomy i₀ e.right hi).resolve_right hr_not_n1).symm
          · exact (eq_liftSplitNode_of_ne i₀ hi 0).symm
        exact total_abelianized_eq_of_eq hl_eq hr_eq rfl
      have hcW_eq1 : (liftSplitPrefunctor i₀ 1).mapTotal c0 = cW' := by
        have hcrn : cr.node ≠ i₀ := (hloop.ne_of_hom chom).symm
        have hcr : liftSplitNode i₀ 1 cr.node = cr := (eq_liftSplitNode_of_ne i₀ hcrn 1).symm
        exact total_abelianized_eq_of_eq rfl hcr rfl
      have hsum₂ :
          (∑ e ∈ C₂.toTotalList.toFinset.erase cW',
            Pi.single ((liftSplitPrefunctor i₀ 0).mapTotal
              ((abelianizedProj V d₀).mapTotal e)) (1 : ℝ)) =
            ∑ e ∈ C₂.toTotalList.toFinset.erase cW', Pi.single e (1 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hother₂ e he]
      rw [hsum₂, arrowJump, hcW_eq1]
      abel
    let c_inc : IncidentArrow V i₀ := ⟨c0, Or.inl hc0_l⟩
    let b_inc : IncidentArrow V i₀ := ⟨b0, Or.inr hb0_r⟩
    have hb0_l_ne : b0.left ≠ i₀ := hloop.ne_of_hom bhom
    have hsgn : arrowJump i₀ c0 + arrowJump i₀ b0 =
        signedJump i₀ c_inc - signedJump i₀ b_inc := by
      simp [signedJump, c_inc, b_inc, hc0_l, hb0_l_ne, sub_neg_eq_add]
    have heq_tot : cycleCurrent W w =
        cycleCurrent W (liftSplitCycle i₀ 0 w₁) + cycleCurrent W (liftSplitCycle i₀ 0 w₂) +
          (signedJump i₀ c_inc - signedJump i₀ b_inc) := by
      rw [hcur_C, hC₁_cur, hC₂_cur, ← hsgn]; abel
    rw [heq_tot]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
      (signedJump_sub_mem_liftedCycleSpan hloop i₀
        (incidentCycleEquiv_of_isBiconnected_of_isStronglyConnected hloop hbi hsc i₀ c_inc b_inc))
    · exact Submodule.subset_span ⟨_, isLiftedSimpleCycle_liftSplitCycle i₀ 0 w₁, rfl⟩
    · exact Submodule.subset_span ⟨_, isLiftedSimpleCycle_liftSplitCycle i₀ 0 w₂, rfl⟩

/-- **Elementary node-splitting decomposition**: on a finite loopless biconnected strongly
connected quiver `V`, every simple cycle `w` of `AbelianizedNode V (splitDim i₀)` can be written as
`boundaryMap₂ _ μ` for weights `μ` supported on lifted simple cycles. -/
theorem exists_liftedCycle_decomposition_splitDim {V : Type u} [Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : IsLoopless V) (hbi : IsBiconnectedQuiver V) (hsc : IsStronglyConnected V)
    (i₀ : V) (w : SimpleCycle (AbelianizedNode V (splitDim i₀))) :
    ∃ μ : SimpleCycle (AbelianizedNode V (splitDim i₀)) → ℝ,
      (∀ z, μ z ≠ 0 → IsLiftedSimpleCycle z) ∧
        boundaryMap₂ (AbelianizedNode V (splitDim i₀)) μ =
          cycleCurrent (AbelianizedNode V (splitDim i₀)) w :=
  (mem_liftedCycleSpan_iff _).mp (cycleCurrent_mem_liftedCycleSpan_splitDim hloop hbi hsc i₀ w)

/-! ### 2. Inductive Node Splitting and Lemma A.7 (Appendix A.4) -/

section InductiveSplit

private theorem abelianizedNode_eq {W : Type*} {d : W → ℕ} {x y : AbelianizedNode W d}
    (hn : x.node = y.node) (hc : x.copy.val = y.copy.val) : x = y := by
  rcases x with ⟨nx, cx⟩; rcases y with ⟨ny, cy⟩
  dsimp at hn hc; subst hn; exact congrArg (AbelianizedNode.mk nx) (Fin.ext hc)

private def decDim {V : Type u} [DecidableEq V] (d : V → ℕ) (i₀ : V) : V → ℕ :=
  Function.update d i₀ (d i₀ - 1)

private def splitBaseNode {V : Type u} [DecidableEq V] {d : V → ℕ} {i₀ : V}
    (hd₀ : 2 ≤ d i₀) : AbelianizedNode V (decDim d i₀) :=
  ⟨i₀, ⟨0, by simp [decDim]; omega⟩⟩

private def stepToFun {V : Type u} [DecidableEq V] {d : V → ℕ} {i₀ : V} (hd₀ : 2 ≤ d i₀) :
    AbelianizedNode (AbelianizedNode V (decDim d i₀)) (splitDim (splitBaseNode hd₀)) →
      AbelianizedNode V d :=
  fun ⟨⟨j, ⟨r, hr⟩⟩, ⟨s, hs⟩⟩ ↦
    if hj : j = i₀ then
      if hr0 : r = 0 then
        ⟨i₀, ⟨s, by
          subst hj; subst hr0
          have hbase : (⟨j, ⟨0, hr⟩⟩ : AbelianizedNode V (decDim d j)) = splitBaseNode hd₀ :=
            abelianizedNode_eq rfl rfl
          rw [hbase] at hs
          simp [splitDim] at hs; omega⟩⟩
      else
        ⟨i₀, ⟨r + 1, by subst hj; simp [decDim] at hr; omega⟩⟩
    else
      ⟨j, ⟨r, by simpa [decDim, hj] using hr⟩⟩

private def stepInvFun {V : Type u} [DecidableEq V] {d : V → ℕ} {i₀ : V} (hd₀ : 2 ≤ d i₀) :
    AbelianizedNode V d →
      AbelianizedNode (AbelianizedNode V (decDim d i₀)) (splitDim (splitBaseNode hd₀)) :=
  fun ⟨j, ⟨t, ht⟩⟩ ↦
    if hj : j = i₀ then
      if ht1 : t ≤ 1 then
        ⟨splitBaseNode hd₀, ⟨t, by simp [splitDim]; omega⟩⟩
      else
        ⟨⟨i₀, ⟨t - 1, by subst hj; simp [decDim]; omega⟩⟩, ⟨0, one_le_splitDim _ _⟩⟩
    else
      ⟨⟨j, ⟨t, by simpa [decDim, hj] using ht⟩⟩, ⟨0, one_le_splitDim _ _⟩⟩

private def stepSplitToAbelianized {V : Type u} [DecidableEq V] {d : V → ℕ} {i₀ : V}
    (hd₀ : 2 ≤ d i₀) :
    AbelianizedNode (AbelianizedNode V (decDim d i₀)) (splitDim (splitBaseNode hd₀)) ≃
      AbelianizedNode V d where
  toFun := stepToFun hd₀
  invFun := stepInvFun hd₀
  left_inv := fun ⟨⟨j, ⟨r, hr⟩⟩, ⟨s, hs⟩⟩ ↦ by
    by_cases hj : j = i₀
    · subst hj
      by_cases hr0 : r = 0
      · subst hr0
        have hbase : (⟨j, ⟨0, hr⟩⟩ : AbelianizedNode V (decDim d j)) = splitBaseNode hd₀ :=
          abelianizedNode_eq rfl rfl
        have hs1 : s ≤ 1 := by rw [hbase] at hs; simp [splitDim] at hs; omega
        have hto : stepToFun hd₀ ⟨⟨j, ⟨0, hr⟩⟩, ⟨s, hs⟩⟩ = ⟨j, ⟨s, by omega⟩⟩ := by
          dsimp [stepToFun]; simp only [↓reduceDIte]
        rw [hto]; dsimp [stepInvFun, splitBaseNode]; simp only [↓reduceDIte, hs1]
      · have hne : (⟨j, ⟨r, hr⟩⟩ : AbelianizedNode V (decDim d j)) ≠ splitBaseNode hd₀ :=
          fun heq ↦ hr0 (congrArg (fun z ↦ z.copy.val) heq)
        have hs0 : s = 0 := by simp [splitDim, hne] at hs; omega
        subst hs0
        have hlt : r + 1 < d j := by simp [decDim] at hr; omega
        have hto : stepToFun hd₀ ⟨⟨j, ⟨r, hr⟩⟩, ⟨0, hs⟩⟩ = ⟨j, ⟨r + 1, hlt⟩⟩ := by
          dsimp [stepToFun]; simp only [↓reduceDIte, hr0]
        have hnotle : ¬ (r + 1 ≤ 1) := by omega
        rw [hto]; dsimp [stepInvFun]; simp only [↓reduceDIte, hnotle]
    · have hne : (⟨j, ⟨r, hr⟩⟩ : AbelianizedNode V (decDim d i₀)) ≠ splitBaseNode hd₀ :=
        fun heq ↦ hj (congrArg AbelianizedNode.node heq)
      have hs0 : s = 0 := by simp [splitDim, hne] at hs; omega
      subst hs0
      have hlt : r < d j := by simpa [decDim, hj] using hr
      have hto : stepToFun hd₀ ⟨⟨j, ⟨r, hr⟩⟩, ⟨0, hs⟩⟩ = ⟨j, ⟨r, hlt⟩⟩ := by
        dsimp [stepToFun]; simp only [hj, ↓reduceDIte]
      rw [hto]; dsimp [stepInvFun]; simp only [hj, ↓reduceDIte]
  right_inv := fun ⟨j, ⟨t, ht⟩⟩ ↦ by
    by_cases hj : j = i₀
    · subst hj
      by_cases ht1 : t ≤ 1
      · have hinv : stepInvFun hd₀ ⟨j, ⟨t, ht⟩⟩ =
            ⟨splitBaseNode hd₀, ⟨t, by simp [splitDim]; omega⟩⟩ := by
          dsimp [stepInvFun]; simp only [↓reduceDIte, ht1]
        rw [hinv]; dsimp [stepToFun, splitBaseNode]; simp only [↓reduceDIte]
      · have hinv : stepInvFun hd₀ ⟨j, ⟨t, ht⟩⟩ =
            ⟨⟨j, ⟨t - 1, by simp [decDim]; omega⟩⟩, ⟨0, one_le_splitDim _ _⟩⟩ := by
          dsimp [stepInvFun]; simp only [↓reduceDIte, ht1]
        have hne0 : t - 1 ≠ 0 := by omega
        rw [hinv]; dsimp [stepToFun]; simp only [↓reduceDIte, hne0]
        exact abelianizedNode_eq rfl (by dsimp; omega)
    · have hinv : stepInvFun hd₀ ⟨j, ⟨t, ht⟩⟩ =
          ⟨⟨j, ⟨t, by simpa [decDim, hj] using ht⟩⟩, ⟨0, one_le_splitDim _ _⟩⟩ := by
        dsimp [stepInvFun]; simp only [hj, ↓reduceDIte]
      rw [hinv]; dsimp [stepToFun]; simp only [hj, ↓reduceDIte]

private theorem stepSplitToAbelianized_node {V : Type u} [DecidableEq V] {d : V → ℕ} {i₀ : V}
    (hd₀ : 2 ≤ d i₀)
    (u : AbelianizedNode (AbelianizedNode V (decDim d i₀)) (splitDim (splitBaseNode hd₀))) :
    (stepSplitToAbelianized hd₀ u).node = u.node.node := by
  rcases u with ⟨⟨j, ⟨r, hr⟩⟩, ⟨s, hs⟩⟩
  dsimp only [stepSplitToAbelianized, stepToFun, Equiv.coe_fn_mk]
  split_ifs with hj hr0
  · exact hj.symm
  · exact hj.symm
  · rfl

private theorem stepSplitToAbelianized_symm_node {V : Type u} [DecidableEq V] {d : V → ℕ} {i₀ : V}
    (hd₀ : 2 ≤ d i₀) (y : AbelianizedNode V d) :
    ((stepSplitToAbelianized hd₀).symm y).node.node = y.node := by
  have h := stepSplitToAbelianized_node hd₀ ((stepSplitToAbelianized hd₀).symm y)
  rw [(stepSplitToAbelianized hd₀).apply_symm_apply] at h
  exact h.symm

private def mapSimpleCycleOfInj {W₁ W₂ : Type*} [Quiver W₁] [Quiver W₂] (φ : W₁ ⥤q W₂)
    (hinj_obj : Function.Injective φ.obj) (hinj_tot : Function.Injective φ.mapTotal)
    (w : SimpleCycle W₁) : SimpleCycle W₂ where
  arrows := w.arrows.map ⟨φ.mapTotal, hinj_tot⟩
  isSimpleCycle := by
    rcases w.isSimpleCycle with ⟨x, c, hc, hmem⟩
    have hc' : (φ.mapPath c).IsCycle := by
      refine ⟨by rw [Prefunctor.length_mapPath]; exact hc.1, ?_⟩
      have hdrop : (φ.mapPath c).vertices.dropLast = c.vertices.dropLast.map φ.obj := by
        rw [← map_left_toTotalList, ← map_left_toTotalList, toTotalList_mapPath, List.map_map,
          List.map_map]
        rfl
      rw [hdrop]
      exact hc.2.map hinj_obj
    refine ⟨φ.obj x, φ.mapPath c, hc', fun e ↦ ?_⟩
    rw [Finset.mem_map, Function.Embedding.coeFn_mk, toTotalList_mapPath, List.mem_map]
    exact exists_congr fun a ↦ and_congr_left fun _ ↦ hmem a

private theorem mem_arrows_mapSimpleCycleOfInj {W₁ W₂ : Type*} [Quiver W₁] [Quiver W₂]
    (φ : W₁ ⥤q W₂) (hinj_obj : Function.Injective φ.obj)
    (hinj_tot : Function.Injective φ.mapTotal) (w : SimpleCycle W₁) (e : Total W₂) :
    e ∈ (mapSimpleCycleOfInj φ hinj_obj hinj_tot w).arrows ↔
      ∃ a ∈ w.arrows, φ.mapTotal a = e := by
  simp [mapSimpleCycleOfInj]

private def baseInjPrefunctor {V : Type u} [Quiver.{v} V] {d₁ d₂ : V → ℕ}
    (f : AbelianizedNode V d₁ → AbelianizedNode V d₂) (hnode : ∀ x, (f x).node = x.node) :
    AbelianizedNode V d₁ ⥤q AbelianizedNode V d₂ where
  obj := f
  map {x y} g := castHom (V := V) (hnode x).symm (hnode y).symm g

private theorem mapTotal_baseInj_proj {V : Type u} [Quiver.{v} V] {d₁ d₂ : V → ℕ}
    (f : AbelianizedNode V d₁ → AbelianizedNode V d₂) (hnode : ∀ x, (f x).node = x.node)
    (e : Total (AbelianizedNode V d₁)) :
    (abelianizedProj V d₂).mapTotal ((baseInjPrefunctor f hnode).mapTotal e) =
      (abelianizedProj V d₁).mapTotal e := by
  rcases e with ⟨x, y, g⟩
  exact total_mk_castHom (V := V) (hnode x).symm (hnode y).symm g

private theorem mapTotal_baseInj_injective {V : Type u} [Quiver.{v} V] {d₁ d₂ : V → ℕ}
    (f : AbelianizedNode V d₁ → AbelianizedNode V d₂) (hnode : ∀ x, (f x).node = x.node)
    (hinj : Function.Injective f) :
    Function.Injective (baseInjPrefunctor f hnode).mapTotal := by
  intro a₁ a₂ heq
  refine total_abelianized_eq_of_eq (hinj (congrArg Total.left heq))
    (hinj (congrArg Total.right heq)) ?_
  rw [← mapTotal_baseInj_proj f hnode a₁, ← mapTotal_baseInj_proj f hnode a₂, heq]

private def pushCycleAlongBaseInj {V : Type u} [Quiver.{v} V]
    {d₁ d₂ : V → ℕ} (f : AbelianizedNode V d₁ → AbelianizedNode V d₂)
    (hnode : ∀ x, (f x).node = x.node) (hinj : Function.Injective f)
    (w : SimpleCycle (AbelianizedNode V d₁)) : SimpleCycle (AbelianizedNode V d₂) :=
  mapSimpleCycleOfInj (baseInjPrefunctor f hnode) hinj (mapTotal_baseInj_injective f hnode hinj) w

private theorem isLiftedSimpleCycle_pushCycleAlongBaseInj {V : Type u} [Quiver.{v} V]
    {d₁ d₂ : V → ℕ} (f : AbelianizedNode V d₁ → AbelianizedNode V d₂)
    (hnode : ∀ x, (f x).node = x.node) (hinj : Function.Injective f)
    {w : SimpleCycle (AbelianizedNode V d₁)} (hw : IsLiftedSimpleCycle w) :
    IsLiftedSimpleCycle (pushCycleAlongBaseInj f hnode hinj w) := by
  rw [isLiftedSimpleCycle_iff_left_node_injOn] at hw ⊢
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨a₁, ha₁, rfl⟩ := (mem_arrows_mapSimpleCycleOfInj _ _ _ w e₁).mp he₁
  obtain ⟨a₂, ha₂, rfl⟩ := (mem_arrows_mapSimpleCycleOfInj _ _ _ w e₂).mp he₂
  have hl₁ : ((baseInjPrefunctor f hnode).mapTotal a₁).left.node = a₁.left.node := hnode a₁.left
  have hl₂ : ((baseInjPrefunctor f hnode).mapTotal a₂).left.node = a₂.left.node := hnode a₂.left
  rw [hw ha₁ ha₂ (hl₁.symm.trans (heq.trans hl₂))]

private noncomputable def pushCurrentAlongBaseInj {V : Type u} [Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d₁ d₂ : V → ℕ} (f : AbelianizedNode V d₁ → AbelianizedNode V d₂)
    (hnode : ∀ x, (f x).node = x.node) :
    (Total (AbelianizedNode V d₁) → ℝ) →ₗ[ℝ] (Total (AbelianizedNode V d₂) → ℝ) where
  toFun J := ∑ a : Total (AbelianizedNode V d₁),
    J a • Pi.single ((baseInjPrefunctor f hnode).mapTotal a) 1
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

private theorem pushCurrentAlongBaseInj_cycleCurrent {V : Type u} [Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d₁ d₂ : V → ℕ} (f : AbelianizedNode V d₁ → AbelianizedNode V d₂)
    (hnode : ∀ x, (f x).node = x.node) (hinj : Function.Injective f)
    (w : SimpleCycle (AbelianizedNode V d₁)) :
    pushCurrentAlongBaseInj f hnode (cycleCurrent (AbelianizedNode V d₁) w) =
      cycleCurrent (AbelianizedNode V d₂) (pushCycleAlongBaseInj f hnode hinj w) := by
  let φ := baseInjPrefunctor f hnode
  ext e
  rw [pushCurrentAlongBaseInj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  have hmem : e ∈ (pushCycleAlongBaseInj f hnode hinj w).arrows ↔
      ∃ a ∈ w.arrows, φ.mapTotal a = e :=
    mem_arrows_mapSimpleCycleOfInj φ hinj (mapTotal_baseInj_injective f hnode hinj) w e
  by_cases h : ∃ a ∈ w.arrows, φ.mapTotal a = e
  · have he : e ∈ (pushCycleAlongBaseInj f hnode hinj w).arrows := hmem.mpr h
    simp only [cycleCurrent_apply, he, ↓reduceIte]
    rcases h with ⟨a, ha, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp [ha, φ]
    · intro b _ hba
      have hne : φ.mapTotal b ≠ φ.mapTotal a :=
        fun heq ↦ hba (mapTotal_baseInj_injective f hnode hinj heq)
      simp [Pi.single_eq_of_ne hne.symm, φ]
    · intro hnot; exact (hnot (Finset.mem_univ a)).elim
  · have he : e ∉ (pushCycleAlongBaseInj f hnode hinj w).arrows := mt hmem.mp h
    simp only [cycleCurrent_apply, he, ↓reduceIte]
    push Not at h
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a ∈ w.arrows
    · simp [Pi.single_eq_of_ne (Ne.symm (h a ha)), φ]
    · simp [ha]

private theorem pushCurrentAlongBaseInj_mem_liftedCycleSpan {V : Type u} [Quiver.{v} V]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d₁ d₂ : V → ℕ} (f : AbelianizedNode V d₁ → AbelianizedNode V d₂)
    (hnode : ∀ x, (f x).node = x.node) (hinj : Function.Injective f)
    {J : Total (AbelianizedNode V d₁) → ℝ} (hJ : J ∈ liftedCycleSpan V d₁) :
    pushCurrentAlongBaseInj f hnode J ∈ liftedCycleSpan V d₂ := by
  rw [mem_liftedCycleSpan_iff] at hJ
  rcases hJ with ⟨μ, hμ, rfl⟩
  rw [boundaryMap₂_eq_sum_cycleCurrent, map_sum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  by_cases hw : μ w = 0
  · simp [hw]
  · rw [map_smul, pushCurrentAlongBaseInj_cycleCurrent f hnode hinj w]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, isLiftedSimpleCycle_pushCycleAlongBaseInj f hnode hinj (hμ w hw),
        rfl⟩)

end InductiveSplit

/-- On a finite loopless biconnected strongly connected quiver `V` with at least three vertices and
`d i ≥ 1` for every `i : V`, every simple cycle of `AbelianizedNode V d` belongs to
`liftedCycleSpan V d`. -/
theorem cycleCurrent_mem_liftedCycleSpan_of_three_le_card {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Finite (a ⟶ b)]
    (hloop : IsLoopless V) (hbi : IsBiconnectedQuiver V) (hsc : IsStronglyConnected V)
    (hcard : 3 ≤ Fintype.card V) {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    (w : SimpleCycle (AbelianizedNode V d)) :
    cycleCurrent (AbelianizedNode V d) w ∈ liftedCycleSpan V d := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ a b : V, DecidableEq (a ⟶ b) := fun a b ↦ Classical.decEq (a ⟶ b)
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  suffices ∀ (N : ℕ) (d : V → ℕ), (∀ i : V, 1 ≤ d i) → (∑ i : V, (d i - 1)) = N →
      ∀ w : SimpleCycle (AbelianizedNode V d),
        cycleCurrent (AbelianizedNode V d) w ∈ liftedCycleSpan V d from
    this (∑ i : V, (d i - 1)) d hd rfl w
  intro N
  induction N with
  | zero =>
    intro d hd hsum w
    have hd1 : ∀ i : V, d i = 1 := fun i ↦ by
      have h0 : d i - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      have := hd i; omega
    refine Submodule.subset_span ⟨w, (isLiftedSimpleCycle_iff_left_node_injOn w).mpr ?_, rfl⟩
    intro e₁ he₁ e₂ he₂ heq
    refine w.left_injOn he₁ he₂ (abelianizedNode_eq heq ?_)
    have h1 := e₁.left.copy.isLt
    have h2 := e₂.left.copy.isLt
    have := hd1 e₁.left.node
    have := hd1 e₂.left.node
    omega
  | succ m ih =>
    intro d hd hsum w
    have hex : ∃ i₀ : V, 2 ≤ d i₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : V, (d i - 1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    obtain ⟨i₀, hd₀⟩ := hex
    let d' : V → ℕ := decDim d i₀
    have hd' : ∀ i : V, 1 ≤ d' i := fun i ↦ by
      dsimp [d', decDim]; rw [Function.update_apply]; split_ifs with h
      · subst h; omega
      · exact hd i
    have hsum' : (∑ i : V, (d' i - 1)) = m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum ⊢
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (d' i - 1) =
          ∑ i ∈ Finset.univ.erase i₀, (d i - 1) :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp [d', decDim]
          rw [Function.update_apply]; simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
      rw [hrest]; dsimp [d', decDim]; rw [Function.update_self]; omega
    let V' := AbelianizedNode V d'
    let x₀ : V' := splitBaseNode hd₀
    let V'' := AbelianizedNode V' (splitDim x₀)
    have hloop' : IsLoopless V' := hloop.abelianized
    have hbi' : IsBiconnectedQuiver V' := isBiconnectedQuiver_abelianized hbi hcard hd'
    have hsc' : IsStronglyConnected V' := (isStronglyConnected_abelianized_iff hd').mpr hsc
    let eqv : V'' ≃ AbelianizedNode V d := stepSplitToAbelianized hd₀
    have hnode : ∀ u : V'', (eqv u).node = u.node.node := stepSplitToAbelianized_node hd₀
    have hnode_symm : ∀ y : AbelianizedNode V d, (eqv.symm y).node.node = y.node :=
      stepSplitToAbelianized_symm_node hd₀
    let φ_inv : AbelianizedNode V d ⥤q V'' :=
      { obj := eqv.symm
        map := fun {x y} g ↦ castHom (V := V) (hnode_symm x).symm (hnode_symm y).symm g }
    let φ_fwd : V'' ⥤q AbelianizedNode V d :=
      { obj := eqv
        map := fun {x y} g ↦ castHom (V := V) (hnode x).symm (hnode y).symm g }
    have hfwd_proj : ∀ e : Total V'',
        (abelianizedProj V d).mapTotal (φ_fwd.mapTotal e) =
          ⟨e.left.node.node, e.right.node.node, e.hom⟩ := by
      rintro ⟨u, v, g⟩
      exact total_mk_castHom (V := V) (hnode u).symm (hnode v).symm g
    have hinv_proj : ∀ a : Total (AbelianizedNode V d),
        (⟨(φ_inv.mapTotal a).left.node.node, (φ_inv.mapTotal a).right.node.node,
          (φ_inv.mapTotal a).hom⟩ : Total V) = (abelianizedProj V d).mapTotal a := by
      rintro ⟨x, y, g⟩
      exact total_mk_castHom (V := V) (hnode_symm x).symm (hnode_symm y).symm g
    have hcomp_tot : ∀ a : Total (AbelianizedNode V d), φ_fwd.mapTotal (φ_inv.mapTotal a) = a :=
      fun a ↦ total_abelianized_eq_of_eq (eqv.apply_symm_apply a.left)
        (eqv.apply_symm_apply a.right) (by rw [hfwd_proj, hinv_proj])
    have hinj_inv_tot : Function.Injective φ_inv.mapTotal :=
      Function.LeftInverse.injective hcomp_tot
    have hcomp_tot' : ∀ e : Total V'', φ_inv.mapTotal (φ_fwd.mapTotal e) = e := by
      intro e
      have hl : eqv.symm (eqv e.left) = e.left := eqv.symm_apply_apply e.left
      have hr : eqv.symm (eqv e.right) = e.right := eqv.symm_apply_apply e.right
      have hproj2 : ∀ u : Total V'',
          (abelianizedProj V d').mapTotal ((abelianizedProj V' (splitDim x₀)).mapTotal u) =
            ⟨u.left.node.node, u.right.node.node, u.hom⟩ := fun _ ↦ rfl
      have hp' : (abelianizedProj V d').mapTotal
          ((abelianizedProj V' (splitDim x₀)).mapTotal (φ_inv.mapTotal (φ_fwd.mapTotal e))) =
          (abelianizedProj V d').mapTotal ((abelianizedProj V' (splitDim x₀)).mapTotal e) := by
        rw [hproj2, hinv_proj, hfwd_proj, hproj2]
      exact total_abelianized_eq_of_eq hl hr
        (total_abelianized_eq_of_eq (congrArg AbelianizedNode.node hl)
          (congrArg AbelianizedNode.node hr) hp')
    have hinj_fwd_tot : Function.Injective φ_fwd.mapTotal :=
      Function.LeftInverse.injective hcomp_tot'
    let w'' : SimpleCycle V'' := mapSimpleCycleOfInj φ_inv eqv.symm.injective hinj_inv_tot w
    let L_fwd : (Total V'' → ℝ) →ₗ[ℝ] (Total (AbelianizedNode V d) → ℝ) :=
      { toFun := fun J ↦ ∑ e : Total V'', J e • Pi.single (φ_fwd.mapTotal e) 1
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
    have hL_w'' : L_fwd (cycleCurrent V'' w'') = cycleCurrent (AbelianizedNode V d) w := by
      ext a
      rw [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, cycleCurrent_apply]
      rw [Finset.sum_eq_single (φ_inv.mapTotal a)]
      · simp only [Pi.smul_apply, hcomp_tot a, Pi.single_eq_same, smul_eq_mul, mul_one,
          cycleCurrent_apply, w'', mem_arrows_mapSimpleCycleOfInj]
        by_cases ha : a ∈ w.arrows
        · have hex : ∃ b ∈ w.arrows, φ_inv.mapTotal b = φ_inv.mapTotal a := ⟨a, ha, rfl⟩
          simp [ha, hex]
        · have hnot : ¬ ∃ b ∈ w.arrows, φ_inv.mapTotal b = φ_inv.mapTotal a := by
            rintro ⟨b, hb, heq⟩; exact ha (hinj_inv_tot heq ▸ hb)
          simp [ha, hnot]
      · intro e _ hne
        have hne' : φ_fwd.mapTotal e ≠ a :=
          fun h ↦ hne (hinj_fwd_tot (h.trans (hcomp_tot a).symm))
        simp [Pi.single_eq_of_ne hne'.symm]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    obtain ⟨μ, hμ_supp, hμ_eq⟩ := exists_liftedCycle_decomposition_splitDim hloop' hbi' hsc' x₀ w''
    rw [← hL_w'', ← hμ_eq, boundaryMap₂_eq_sum_cycleCurrent, map_sum]
    refine Submodule.sum_mem _ fun z _ ↦ ?_
    by_cases hz0 : μ z = 0
    · simp [hz0]
    · rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hz : IsLiftedSimpleCycle z := hμ_supp z hz0
      have havoid_one : (∀ e ∈ z.arrows, e.left ≠ liftSplitNode x₀ 1 x₀) ∨
          (∀ e ∈ z.arrows, e.left ≠ liftSplitNode x₀ 0 x₀) := by
        by_contra hboth; push Not at hboth
        obtain ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩ := hboth
        have hinj_z := (isLiftedSimpleCycle_iff_left_node_injOn z).mp hz
        have heq_e : e₁ = e₂ := hinj_z he₁ he₂ (by dsimp; rw [hl₁, hl₂])
        exact liftSplitNode_zero_ne_one x₀ (hl₂.symm.trans (heq_e ▸ hl₁))
      have hex_k : ∃ (k : Fin 2) (w' : SimpleCycle V'), z = liftSplitCycle x₀ k w' := by
        have hcase : ∀ (k k' : Fin 2), k ≠ k' →
            (∀ e ∈ z.arrows, e.left ≠ liftSplitNode x₀ k' x₀) →
            ∃ w' : SimpleCycle V', z = liftSplitCycle x₀ k w' := by
          intro k k' hkk' hno_l
          have hno_r : ∀ e ∈ z.arrows, e.right ≠ liftSplitNode x₀ k' x₀ := by
            intro e he hr
            obtain ⟨f, hfw, hfl⟩ := exists_arrow_left_eq_right z he
            exact hno_l f hfw (hfl.trans hr)
          have hroundtrip : ∀ e ∈ z.arrows,
              (liftSplitPrefunctor x₀ k).mapTotal
                ((abelianizedProj V' (splitDim x₀)).mapTotal e) = e := by
            intro e he
            have hl_eq : liftSplitNode x₀ k e.left.node = e.left := by
              by_cases hx : e.left.node = x₀
              · rw [hx]
                rcases splitNode_dichotomy x₀ e.left hx with h0 | h1
                · fin_cases k <;> fin_cases k'
                  · exact (hkk' rfl).elim
                  · exact h0.symm
                  · exact (hno_l e he h0).elim
                  · exact (hkk' rfl).elim
                · fin_cases k <;> fin_cases k'
                  · exact (hkk' rfl).elim
                  · exact (hno_l e he h1).elim
                  · exact h1.symm
                  · exact (hkk' rfl).elim
              · exact (eq_liftSplitNode_of_ne x₀ hx k).symm
            have hr_eq : liftSplitNode x₀ k e.right.node = e.right := by
              by_cases hx : e.right.node = x₀
              · rw [hx]
                rcases splitNode_dichotomy x₀ e.right hx with h0 | h1
                · fin_cases k <;> fin_cases k'
                  · exact (hkk' rfl).elim
                  · exact h0.symm
                  · exact (hno_r e he h0).elim
                  · exact (hkk' rfl).elim
                · fin_cases k <;> fin_cases k'
                  · exact (hkk' rfl).elim
                  · exact (hno_r e he h1).elim
                  · exact h1.symm
                  · exact (hkk' rfl).elim
              · exact (eq_liftSplitNode_of_ne x₀ hx k).symm
            exact total_abelianized_eq_of_eq hl_eq hr_eq rfl
          rcases z.isSimpleCycle with ⟨uz, cz, hcz, hcz_mem⟩
          have hc' : ((abelianizedProj V' (splitDim x₀)).mapPath cz).IsCycle :=
            (isLiftedSimpleCycle_iff_forall_mapPath_isCycle z).mp hz hcz hcz_mem
          let w' : SimpleCycle V' :=
            SimpleCycle.ofPath ((abelianizedProj V' (splitDim x₀)).mapPath cz) hc'
          refine ⟨w', SimpleCycle.ext ?_⟩
          ext e
          rw [mem_arrows_liftSplitCycle]
          constructor
          · intro he
            refine ⟨(abelianizedProj V' (splitDim x₀)).mapTotal e, ?_, hroundtrip e he⟩
            rw [SimpleCycle.mem_arrows_ofPath, toTotalList_mapPath]
            exact List.mem_map_of_mem ((hcz_mem e).mp he)
          · rintro ⟨a, ha, rfl⟩
            rw [SimpleCycle.mem_arrows_ofPath, toTotalList_mapPath, List.mem_map] at ha
            obtain ⟨e', he'_cz, rfl⟩ := ha
            have he'_z : e' ∈ z.arrows := (hcz_mem e').mpr he'_cz
            rwa [hroundtrip e' he'_z]
        rcases havoid_one with h0 | h1
        · exact ⟨0, hcase 0 1 (by decide) h0⟩
        · exact ⟨1, hcase 1 0 (by decide) h1⟩
      obtain ⟨k, w', rfl⟩ := hex_k
      let fk : V' → AbelianizedNode V d := fun y ↦ eqv (liftSplitNode x₀ k y)
      have hfk_node : ∀ y : V', (fk y).node = y.node := fun y ↦ hnode (liftSplitNode x₀ k y)
      have hfk_inj : Function.Injective fk := fun y₁ y₂ h ↦
        congrArg AbelianizedNode.node (eqv.injective h)
      have hL_eq : L_fwd (cycleCurrent V'' (liftSplitCycle x₀ k w')) =
          pushCurrentAlongBaseInj fk hfk_node (cycleCurrent V' w') := by
        rw [cycleCurrent_liftSplitCycle, map_sum]
        have h1 : ∀ a ∈ w'.arrows,
            L_fwd (Pi.single ((liftSplitPrefunctor x₀ k).mapTotal a) (1 : ℝ)) =
              Pi.single (φ_fwd.mapTotal ((liftSplitPrefunctor x₀ k).mapTotal a)) (1 : ℝ) := by
          intro a _
          dsimp [L_fwd]
          rw [Finset.sum_eq_single ((liftSplitPrefunctor x₀ k).mapTotal a)]
          · simp
          · intro e _ hne; simp [Pi.single_eq_of_ne hne]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl h1]
        dsimp [pushCurrentAlongBaseInj]
        rw [← Finset.sum_subset (Finset.subset_univ w'.arrows)]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [cycleCurrent_apply, ha, ↓reduceIte, one_smul]
          rfl
        · intro a _ ha; simp [cycleCurrent_apply, ha]
      rw [hL_eq]
      exact pushCurrentAlongBaseInj_mem_liftedCycleSpan fk hfk_node hfk_inj (ih d' hd' hsum' w')

/-- On a finite loopless biconnected quiver `V` with at least three vertices and `d i ≥ 1` for
every `i : V`, every strictly positive conserved current on `AbelianizedNode V d` decomposes as a
signed sum of currents circulating on lifted simple cycles. -/
theorem exists_liftedCycle_decomposition_of_three_le_card {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hloop : IsLoopless V) (hbi : IsBiconnectedQuiver V)
    (hcard : 3 ≤ Fintype.card V) {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    {lam : Total (AbelianizedNode V d) → ℝ} (hlam : IsPosConservedCurrent lam) :
    ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧ boundaryMap₂ (AbelianizedNode V d) μ = lam := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ a b : V, DecidableEq (a ⟶ b) := fun a b ↦ Classical.decEq (a ⟶ b)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hscA : IsStronglyConnected (AbelianizedNode V d) :=
    isStronglyConnected_of_isPosConservedCurrent
      ((isWeaklyConnected_abelianized_iff hd).mpr hbi.isWeaklyConnected) hlam
  have hsc : IsStronglyConnected V := isStronglyConnected_of_abelianized hd hscA
  obtain ⟨ν, _, hν_eq⟩ := exists_pos_cycle_decomposition hlam
  rw [← mem_liftedCycleSpan_iff, ← hν_eq, boundaryMap₂_eq_sum_cycleCurrent]
  exact Submodule.sum_mem _ fun w _ ↦
    Submodule.smul_mem _ _ (cycleCurrent_mem_liftedCycleSpan_of_three_le_card hloop hbi hsc hcard
      hd w)

/-- On any finite antisymmetric biconnected quiver `V` with `d i ≥ 1` for every `i : V`, every
strictly positive conserved current on `AbelianizedNode V d` decomposes unconditionally as a signed
sum of currents circulating on lifted simple cycles. -/
theorem exists_liftedCycle_decomposition_of_isAntisymmetricQuiver {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (hanti : IsAntisymmetricQuiver V)
    (hbi : IsBiconnectedQuiver V) {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    {lam : Total (AbelianizedNode V d) → ℝ} (hlam : IsPosConservedCurrent lam) :
    ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
      (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧ boundaryMap₂ (AbelianizedNode V d) μ = lam := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ a b : V, DecidableEq (a ⟶ b) := fun a b ↦ Classical.decEq (a ⟶ b)
  by_cases hQ1 : Nonempty (Total V)
  · obtain ⟨a₀⟩ := hQ1
    have hnt : Nontrivial V := ⟨⟨a₀.left, a₀.right, hanti.isLoopless.left_ne_right a₀⟩⟩
    have hscA : IsStronglyConnected (AbelianizedNode V d) :=
      isStronglyConnected_of_isPosConservedCurrent
        ((isWeaklyConnected_abelianized_iff hd).mpr hbi.isWeaklyConnected) hlam
    have hsc : IsStronglyConnected V := isStronglyConnected_of_abelianized hd hscA
    obtain ⟨w₀, _⟩ := hsc.exists_simpleCycle_mem a₀
    have h3w : 3 ≤ w₀.arrows.card := hanti.three_le_card_arrows w₀
    have hcard : 3 ≤ Fintype.card V := by
      have hle : (w₀.arrows.image Total.left).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_image_of_injOn w₀.left_injOn] at hle
      exact h3w.trans hle
    exact exists_liftedCycle_decomposition_of_three_le_card hanti.isLoopless hbi hcard hd hlam
  · have hemp : IsEmpty (Total V) := not_nonempty_iff.mp hQ1
    refine ⟨0, fun _ h ↦ (h rfl).elim, ?_⟩
    ext e
    exact (hemp.false ((abelianizedProj V d).mapTotal e)).elim

/-- Non-Abelian ($d = (1, 2, 1)$) witness for `exists_liftedCycle_decomposition_of_three_le_card`
on `TriangularNode 1 1 1` with `scalingCurrent triangularWitnessScalingPos`. -/
theorem exists_liftedCycle_decomposition_triangularWitness_scaling :
    IsLoopless (TriangularNode 1 1 1) ∧ IsBiconnectedQuiver (TriangularNode 1 1 1) ∧
    3 ≤ Fintype.card (TriangularNode 1 1 1) ∧ (∀ i, 1 ≤ triangularWitnessDim i) ∧
    (∃ i, 2 ≤ triangularWitnessDim i) ∧
    IsPosConservedCurrent (scalingCurrent triangularWitnessScalingPos) ∧
    ∃ μ : SimpleCycle (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) → ℝ,
      (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
        boundaryMap₂ _ μ = scalingCurrent triangularWitnessScalingPos := by
  have hloop := (isAntisymmetricQuiver_triangularNode 1 1 1).isLoopless
  have hbi := isBiconnectedQuiver_triangularNode (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
  have hcard : 3 ≤ Fintype.card (TriangularNode 1 1 1) := by rw [card_triangularNode]
  have hlam := isScalingSolution_triangularWitnessScalingPos.isPosConservedCurrent
  exact ⟨hloop, hbi, hcard, one_le_triangularWitnessDim, exists_two_le_triangularWitnessDim,
    hlam, exists_liftedCycle_decomposition_of_three_le_card hloop hbi hcard
      one_le_triangularWitnessDim hlam⟩

/-- Non-Abelian ($d = (1, 2, 1)$) witness for
`exists_liftedCycle_decomposition_of_isAntisymmetricQuiver` with `triangularWitnessAttractorPos`. -/
theorem exists_liftedCycle_decomposition_triangularWitness_attractor :
    IsAntisymmetricQuiver (TriangularNode 1 1 1) ∧ IsBiconnectedQuiver (TriangularNode 1 1 1) ∧
    (∀ i, 1 ≤ triangularWitnessDim i) ∧ (∃ i, 2 ≤ triangularWitnessDim i) ∧
    IsPosConservedCurrent (attractorCurrent triangularWitnessAttractorPos) ∧
    ∃ μ : SimpleCycle (AbelianizedNode (TriangularNode 1 1 1) triangularWitnessDim) → ℝ,
      (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
        boundaryMap₂ _ μ = attractorCurrent triangularWitnessAttractorPos := by
  have hanti := isAntisymmetricQuiver_triangularNode 1 1 1
  have hbi := isBiconnectedQuiver_triangularNode (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
  have hlam := isAttractorSolution_triangularWitnessAttractorPos.isPosConservedCurrent
  exact ⟨hanti, hbi, one_le_triangularWitnessDim, exists_two_le_triangularWitnessDim, hlam,
    exists_liftedCycle_decomposition_of_isAntisymmetricQuiver hanti hbi
      one_le_triangularWitnessDim hlam⟩

/-! ### 3. Counterexample on the 2-Node Bidirectional 2-Cycle at $d = (2, 2)$ -/

/-- Node type of the 2-node bidirectional 2-cycle quiver $0 \rightleftarrows 1$. -/
@[ext]
structure TwoCycleNode where
  /-- Underlying vertex index in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- Finiteness of `TwoCycleNode`. -/
scoped instance instFintypeTwoCycleNode : Fintype TwoCycleNode :=
  Fintype.ofEquiv (Fin 2) ⟨TwoCycleNode.mk, TwoCycleNode.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Quiver structure on `TwoCycleNode` with one arrow `0 → 1` and one arrow `1 → 0`. -/
scoped instance instQuiverTwoCycleNode : Quiver.{0} TwoCycleNode where
  Hom u v := PLift (u.val ≠ v.val)

/-- Decidable equality on hom-types of `TwoCycleNode`. -/
scoped instance instDecidableEqTwoCycleHom (u v : TwoCycleNode) : DecidableEq (u ⟶ v) :=
  fun a b ↦ isTrue (by cases a; cases b; rfl)

/-- Finiteness of hom-types on `TwoCycleNode`. -/
scoped instance instFintypeTwoCycleHom (u v : TwoCycleNode) : Fintype (u ⟶ v) :=
  if h : u.val ≠ v.val then ⟨{PLift.up h}, fun ⟨_⟩ ↦ by simp⟩
  else ⟨∅, fun x ↦ (h x.down).elim⟩

/-- `TwoCycleNode` has no self-loops. -/
theorem isLoopless_twoCycleNode : IsLoopless TwoCycleNode :=
  fun _ ↦ ⟨fun h ↦ h.down rfl⟩

/-- `TwoCycleNode` is strongly connected. -/
theorem isStronglyConnected_twoCycleNode : IsStronglyConnected TwoCycleNode :=
  (isStronglyConnected_iff _).mpr ⟨⟨⟨0⟩⟩, fun i j ↦
    if h : i = j then ⟨h ▸ Path.nil⟩
    else ⟨Quiver.Hom.toPath (V := TwoCycleNode) (a := i) (b := j)
      (PLift.up (fun hv ↦ h (TwoCycleNode.ext hv)))⟩⟩

/-- `TwoCycleNode` is biconnected. -/
theorem isBiconnectedQuiver_twoCycleNode : IsBiconnectedQuiver TwoCycleNode := by
  rw [isBiconnectedQuiver_iff_compl_connected_or_subsingleton]
  refine ⟨isStronglyConnected_twoCycleNode.isWeaklyConnected, fun ⟨i⟩ ↦ Or.inr ⟨?_⟩⟩
  rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩
  revert ha hb
  fin_cases i <;> fin_cases a <;> fin_cases b <;> decide

/-- Splitting a single node of `TwoCycleNode` via `d = (2, 1)` fails biconnectedness because
removing the unsplit vertex disconnects the two copies of node `0`. -/
theorem not_isBiconnectedQuiver_abelianized_twoCycle_split :
    ¬ IsBiconnectedQuiver
      (AbelianizedNode TwoCycleNode (fun i ↦ if i.val = 0 then 2 else 1)) := by
  intro hbi
  rw [isBiconnectedQuiver_iff_preconnected_compl] at hbi
  let d₁ : TwoCycleNode → ℕ := fun i ↦ if i.val = 0 then 2 else 1
  let x₁ : AbelianizedNode TwoCycleNode d₁ := ⟨⟨1⟩, ⟨0, by decide⟩⟩
  let U := {y : AbelianizedNode TwoCycleNode d₁ // y ≠ x₁}
  let y₀ : U := ⟨⟨⟨0⟩, ⟨0, by decide⟩⟩, by decide⟩
  let y₁ : U := ⟨⟨⟨0⟩, ⟨1, by decide⟩⟩, by decide⟩
  have hnode0 : ∀ z : U, z.1.node = ⟨0⟩ := by
    rintro ⟨⟨⟨v⟩, ⟨c, hc⟩⟩, hne⟩
    fin_cases v
    · rfl
    · have hc0 : c = 0 := by simp [d₁] at hc; omega
      subst hc0
      exact (hne rfl).elim
  have hno_adj : ∀ u v : U, ¬ (TauCeti.Quiver.underlyingGraph U).Adj u v := by
    intro u v hadj
    rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
    rcases hadj.2 with ⟨⟨hf⟩⟩ | ⟨⟨hf⟩⟩
    · exact PLift.down hf (by rw [hnode0 u, hnode0 v])
    · exact PLift.down hf (by rw [hnode0 v, hnode0 u])
  have hwalk_eq : ∀ u v : U, (TauCeti.Quiver.underlyingGraph U).Walk u v → u = v := by
    intro u v wk
    cases wk with
    | nil => rfl
    | @cons _ z _ hadj _ => exact (hno_adj u z hadj).elim
  obtain ⟨wk⟩ := hbi.2 x₁ y₀ y₁
  exact absurd (hwalk_eq y₀ y₁ wk) (by decide)

/-- On `TwoCycleNode` with dimension vector `d = (2, 2)`, there exists a strictly positive
conserved current that cannot be expressed as a linear combination of lifted simple cycles. -/
theorem exists_posConservedCurrent_not_in_liftedSpan_twoCycle :
    ∃ lam : Total (AbelianizedNode TwoCycleNode (fun _ ↦ 2)) → ℝ,
      IsPosConservedCurrent lam ∧
        ¬ ∃ μ : SimpleCycle (AbelianizedNode TwoCycleNode (fun _ ↦ 2)) → ℝ,
          (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
            boundaryMap₂ (AbelianizedNode TwoCycleNode (fun _ ↦ 2)) μ = lam := by
  let W₂ := AbelianizedNode TwoCycleNode (fun _ ↦ 2)
  let e01 : Total W₂ := ⟨⟨⟨0⟩, 0⟩, ⟨⟨1⟩, 0⟩, PLift.up (by decide)⟩
  let e10 : Total W₂ := ⟨⟨⟨1⟩, 0⟩, ⟨⟨0⟩, 0⟩, PLift.up (by decide)⟩
  let lam : Total W₂ → ℝ := fun e ↦
    if e.left.node.val = 0 then
      if e.left.copy.val = e.right.copy.val then 2 else 1
    else
      if e.left.copy.val = e.right.copy.val then 1 else 2
  have hpos : ∀ e : Total W₂, 0 < lam e := fun e ↦ by
    dsimp only [lam]; split_ifs <;> norm_num
  have hcons : IsConservedCurrent lam := by
    rw [isConservedCurrent_iff]
    ext x
    rw [boundaryMap₁_apply, Pi.zero_apply]
    let eqvTot : (Σ a : Total TwoCycleNode, Fin 2 × Fin 2) ≃ Total W₂ :=
      ⟨fun s ↦ ⟨⟨s.1.left, s.2.1⟩, ⟨s.1.right, s.2.2⟩, s.1.hom⟩,
       fun e ↦ ⟨⟨e.left.node, e.right.node, e.hom⟩, (e.left.copy, e.right.copy)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hmk : ∀ (a b : TwoCycleNode) (c₁ c₂ : Fin 2),
        (⟨a, c₁⟩ : W₂) = ⟨b, c₂⟩ ↔ a.val = b.val ∧ c₁ = c₂ :=
      fun ⟨_⟩ ⟨_⟩ _ _ ↦ by simp
    rw [← Equiv.sum_comp eqvTot, ← Equiv.sum_comp eqvTot]
    rcases x with ⟨⟨xv⟩, ⟨xc, hxc⟩⟩
    fin_cases xv <;> (have : xc = 0 ∨ xc = 1 := by omega) <;> rcases this with rfl | rfl <;>
    · rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_sigma]
      have huniv_tot : (Finset.univ : Finset (Total TwoCycleNode)) =
          {⟨⟨0⟩, ⟨1⟩, PLift.up (by decide)⟩, ⟨⟨1⟩, ⟨0⟩, PLift.up (by decide)⟩} := by
        ext ⟨⟨u⟩, ⟨v⟩, ⟨huv⟩⟩
        revert huv
        fin_cases u <;> fin_cases v <;> decide
      rw [huniv_tot]
      simp [eqvTot, lam, hmk, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
  have hlifted_symm : ∀ w : SimpleCycle W₂, IsLiftedSimpleCycle w →
      cycleCurrent W₂ w e01 = cycleCurrent W₂ w e10 := by
    intro w hw
    have hinj := (isLiftedSimpleCycle_iff_left_node_injOn w).mp hw
    have heqv : e01 ∈ w.arrows ↔ e10 ∈ w.arrows := by
      constructor
      · intro he
        obtain ⟨f, hfw, hfl⟩ := exists_arrow_left_eq_right w he
        have hfr_node : f.right.node = ⟨0⟩ := by
          rcases hf : f.right.node with ⟨rv⟩
          fin_cases rv
          · rfl
          · exfalso
            have hfl_node : f.left.node = ⟨1⟩ := congrArg AbelianizedNode.node hfl
            exact f.hom.down (by rw [hfl_node, hf]; rfl)
        have hfr_copy : f.right = ⟨⟨0⟩, 0⟩ := by
          rcases hfr : f.right with ⟨⟨rv⟩, ⟨rc, hrc⟩⟩
          rw [hfr] at hfr_node
          have hrv : rv = 0 := congrArg TwoCycleNode.val hfr_node
          subst hrv
          rcases (by omega : rc = 0 ∨ rc = 1) with rfl | rfl
          · rfl
          · exfalso
            obtain ⟨g, hgw, hgl⟩ := exists_arrow_left_eq_right w hfw
            have hge : g = e01 := hinj hgw he (by dsimp; rw [hgl, hfr])
            have heq01 : (⟨⟨0⟩, ⟨1, hrc⟩⟩ : W₂) = ⟨⟨0⟩, 0⟩ :=
              hfr.symm.trans (hgl.symm.trans (congrArg Total.left hge))
            have hcontr : (1 : ℕ) = 0 := congrArg (fun z : W₂ ↦ z.copy.val) heq01
            omega
        have hfeq : f = e10 := by
          rcases f with ⟨fl, fr, ⟨fhom⟩⟩
          dsimp at hfl hfr_copy; subst hfl; subst hfr_copy; rfl
        exact hfeq ▸ hfw
      · intro he
        obtain ⟨f, hfw, hfl⟩ := exists_arrow_left_eq_right w he
        have hfr_node : f.right.node = ⟨1⟩ := by
          rcases hf : f.right.node with ⟨rv⟩
          fin_cases rv
          · exfalso
            have hfl_node : f.left.node = ⟨0⟩ := congrArg AbelianizedNode.node hfl
            exact f.hom.down (by rw [hfl_node, hf]; rfl)
          · rfl
        have hfr_copy : f.right = ⟨⟨1⟩, 0⟩ := by
          rcases hfr : f.right with ⟨⟨rv⟩, ⟨rc, hrc⟩⟩
          rw [hfr] at hfr_node
          have hrv : rv = 1 := congrArg TwoCycleNode.val hfr_node
          subst hrv
          rcases (by omega : rc = 0 ∨ rc = 1) with rfl | rfl
          · rfl
          · exfalso
            obtain ⟨g, hgw, hgl⟩ := exists_arrow_left_eq_right w hfw
            have hge : g = e10 := hinj hgw he (by dsimp; rw [hgl, hfr])
            have heq01 : (⟨⟨1⟩, ⟨1, hrc⟩⟩ : W₂) = ⟨⟨1⟩, 0⟩ :=
              hfr.symm.trans (hgl.symm.trans (congrArg Total.left hge))
            have hcontr : (1 : ℕ) = 0 := congrArg (fun z : W₂ ↦ z.copy.val) heq01
            omega
        have hfeq : f = e01 := by
          rcases f with ⟨fl, fr, ⟨fhom⟩⟩
          dsimp at hfl hfr_copy; subst hfl; subst hfr_copy; rfl
        exact hfeq ▸ hfw
    simp [cycleCurrent_apply, heqv]
  refine ⟨lam, ⟨hcons, hpos⟩, ?_⟩
  rintro ⟨μ, hμ_supp, hμ_eq⟩
  have heq_eval : boundaryMap₂ W₂ μ e01 = boundaryMap₂ W₂ μ e10 := by
    rw [boundaryMap₂_eq_sum_cycleCurrent, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw0 : μ w = 0
    · simp [hw0]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hlifted_symm w (hμ_supp w hw0)]
  rw [hμ_eq] at heq_eval
  have hlam01 : lam e01 = 2 := by simp [lam, e01]
  have hlam10 : lam e10 = 1 := by simp [lam, e10]
  linarith

/-- Literal negation of the unconditioned Appendix A.4 statement (Lemma A.7):
biconnectedness and `1 ≤ d i` alone (without `3 ≤ Fintype.card V` or `IsAntisymmetricQuiver V`)
do not guarantee that every strictly positive conserved current on `AbelianizedNode V d` lies in
the span of lifted simple cycles. -/
theorem not_lemnonab_general :
    ¬ ∀ (V : Type) [Quiver.{0} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)],
      IsLoopless V → IsBiconnectedQuiver V → ∀ d : V → ℕ, (∀ i : V, 1 ≤ d i) →
        ∀ lam : Total (AbelianizedNode V d) → ℝ, IsPosConservedCurrent lam →
          ∃ μ : SimpleCycle (AbelianizedNode V d) → ℝ,
            (∀ w, μ w ≠ 0 → IsLiftedSimpleCycle w) ∧
              boundaryMap₂ (AbelianizedNode V d) μ = lam := by
  intro h
  obtain ⟨lam, hpos, hnot⟩ := exists_posConservedCurrent_not_in_liftedSpan_twoCycle
  exact hnot (h TwoCycleNode isLoopless_twoCycleNode isBiconnectedQuiver_twoCycleNode
    (fun _ ↦ 2) (fun _ ↦ by decide) lam hpos)

end Papers.arxiv_2110_06652
