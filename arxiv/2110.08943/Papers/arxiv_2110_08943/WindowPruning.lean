module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.BroadcastPacking
public import Papers.arxiv_2110_08943.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Window Pruning Rules for Strip Sub-Broadcasts

Soundness of the three non-inductive pruning criteria eliminating candidate core sub-broadcasts
on finite strips $G \mathbin{\square} P_k$ extracted from optimal $2$-limited dominating
broadcasts on cylindrical or toroidal products $G \mathbin{\square} C_{n_0}$, proved under
standard Lean axioms:
1. **Interior domination and clamping retraction**: every induced core window sub-broadcast of a
   $2$-limited dominating broadcast on $G \mathbin{\square} C_{n_0}$ dominates `gridInnerCols V k`,
   and clamping outer columns onto the interior $k - 12$ columns yields a lower bound of
   $\gamma_{b,2}(G \mathbin{\square} P_{k - 12})$ on its broadcast cost.
2. **Forbidden local patterns**: choosing an optimal $2$-limited dominating broadcast whose
   strength-$1$ vertices form a $2$-packing and stay at distance at least $2$ from strength-$2$
   vertices eliminates adjacent $(2, 1)$ pairs, adjacent $(1, 1)$ pairs, and distinct strength-$1$
   vertices with a common neighbor on every $k$-column window.
3. **Range-optimality**: no window sub-broadcast supported in $0$-indexed columns $2 \dots k - 3$
   of an optimal $2$-limited dominating broadcast on $G \mathbin{\square} C_{n_0}$ can have its
   strip broadcast range dominated on $G \mathbin{\square} P_k$ at strictly smaller broadcast cost.

## Main declarations

- **Interior domination requirement**: `Papers.arxiv_2110_08943.GridDoesNotDominate`,
  `Papers.arxiv_2110_08943.not_gridDoesNotDominate_of_dominating`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_strip_sub_twelve_le`.
- **Forbidden broadcast patterns**: `Papers.arxiv_2110_08943.GridForbiddenBroadcast`,
  `Papers.arxiv_2110_08943.not_gridForbiddenBroadcast_of_two_packing`,
  `Papers.arxiv_2110_08943.exists_optimal_not_gridForbiddenBroadcast`.
- **Range-optimality requirement**: `Papers.arxiv_2110_08943.GridHasBroadcast`,
  `Papers.arxiv_2110_08943.broadcastCost_le_of_dominates_broadcastRange_of_optimal`,
  `Papers.arxiv_2110_08943.not_gridHasBroadcast_lt_of_optimal`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943v4`):
- ``, ``, ``: `GridDoesNotDominate`,
  `not_gridDoesNotDominate_of_dominating`, `limitedBroadcastDomNum_strip_sub_twelve_le`.
- ``, ``: `GridForbiddenBroadcast`,
  `not_gridForbiddenBroadcast_of_two_packing`, `exists_optimal_not_gridForbiddenBroadcast`.
- ``, ``: `GridHasBroadcast`,
  `broadcastCost_le_of_dominates_broadcastRange_of_optimal`, `not_gridHasBroadcast_lt_of_optimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Interior Domination Requirement and Clamping Retraction Bound -/

section DominationRequirement

/-- Elimination predicate expressing that `g` fails to dominate the interior column set
`gridInnerCols V k` (`0`-indexed columns `6 .. k - 7`) in `G □ pathGraph k`. -/
def GridDoesNotDominate {V : Type*} (G : SimpleGraph V) (k : ℕ) (g : V × Fin k → ℕ) : Prop :=
  ¬ (G □ pathGraph k).BroadcastDominates g (gridInnerCols V k)

lemma gridDoesNotDominate_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (g : V × Fin k → ℕ) :
    GridDoesNotDominate G k g = ¬ (G □ pathGraph k).BroadcastDominates g (gridInnerCols V k) :=
  Eq.symm rfl

@[simp, grind =] lemma gridDoesNotDominate_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : V × Fin k → ℕ} :
    GridDoesNotDominate G k g ↔ ¬ (G □ pathGraph k).BroadcastDominates g (gridInnerCols V k) :=
  Iff.rfl

/-- If `f` is a `2`-limited dominating broadcast on `G □ cycleGraph n₀` (`k ≤ n₀`), then the core
sub-broadcast induced on `gridCoreCols V k` from any `k`-column window of `f` dominates
`gridInnerCols V k`. -/
theorem not_gridDoesNotDominate_of_dominating {V : Type*} {G : SimpleGraph V} {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f) :
    ¬ GridDoesNotDominate G k (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) := by
  rw [gridDoesNotDominate_iff, Classical.not_not, broadcastDominates_iff]
  intro x hx
  rw [mem_gridInnerCols] at hx
  obtain ⟨hdom, hlim⟩ := (isLimitedDominatingBroadcast_iff.mp hf).symm
  obtain ⟨z, hz⟩ := isDominatingBroadcast_iff.mp hdom (stripEmbed V j₀ x)
  rw [broadcastHears_iff] at hz
  have hf_le2 : f z ≤ 2 := isLimitedBroadcast_iff.mp hlim z
  have hdist_symm : (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z ≤ 2 := by
    rw [edist_comm]
    exact hz.2.trans (Nat.cast_le.mpr hf_le2)
  obtain ⟨y, rfl, hedist⟩ :=
    exists_stripEmbed_eq_and_edist_eq_of_edist_le_two G hk j₀ ⟨by omega, by omega⟩ hdist_symm
  have hy_dist : (G □ pathGraph k).edist y x ≤ f (stripEmbed V j₀ y) := by
    rw [edist_comm, hedist, edist_comm]
    exact hz.2
  have hy_col : Int.natAbs ((y.2.val : ℤ) - (x.2.val : ℤ)) ≤ 2 := by
    have hbox : ((pathGraph k).edist y.2 x.2 : ℕ∞) ≤ 2 := by
      have htot := hy_dist.trans (Nat.cast_le.mpr hf_le2)
      rw [edist_boxProd] at htot
      exact le_add_self.trans htot
    rw [edist_pathGraph] at hbox
    exact_mod_cast hbox
  have hy_core : y ∈ gridCoreCols V k := by
    rw [mem_gridCoreCols]; omega
  refine ⟨y, ?_⟩
  rw [broadcastHears_iff, broadcastInduce_of_mem _ hy_core]
  exact ⟨hz.1, hy_dist⟩

private def clampInnerCol {k : ℕ} (hk : 13 ≤ k) (j : Fin k) : Fin (k - 12) :=
  ⟨min (j.val - 6) (k - 13), by omega⟩

private lemma edist_clampInnerCol_le {k : ℕ} (hk : 13 ≤ k) (a b : Fin k) :
    (pathGraph (k - 12)).edist (clampInnerCol hk a) (clampInnerCol hk b) ≤
      (pathGraph k).edist a b := by
  rw [edist_pathGraph, edist_pathGraph, Nat.cast_le]
  dsimp [clampInnerCol]
  omega

/-- Clamping retraction lower bound: for `13 ≤ k`, every `2`-limited broadcast `g` on `V × Fin k`
that dominates `gridInnerCols V k` has cost at least
`(G □ pathGraph (k - 12)).limitedBroadcastDomNum 2`. -/
theorem limitedBroadcastDomNum_strip_sub_twelve_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 13 ≤ k) {g : V × Fin k → ℕ} (hlim : IsLimitedBroadcast 2 g)
    (hdom : (G □ pathGraph k).BroadcastDominates g (gridInnerCols V k)) :
    (G □ pathGraph (k - 12)).limitedBroadcastDomNum 2 ≤ broadcastCost g := by
  let g₀ : V × Fin (k - 12) → ℕ := fun y ↦
    min 2 (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ clampInnerCol hk j = y.2), g (y.1, j))
  have hg₀_lim : IsLimitedBroadcast 2 g₀ :=
    isLimitedBroadcast_iff.mpr fun _ ↦ min_le_left 2 _
  have hg₀_dom : (G □ pathGraph (k - 12)).IsDominatingBroadcast g₀ := by
    rw [isDominatingBroadcast_iff]
    intro y
    let x : V × Fin k := (y.1, ⟨y.2.val + 6, by omega⟩)
    have hx : x ∈ gridInnerCols V k := by
      rw [mem_gridInnerCols]; dsimp [x]; omega
    obtain ⟨u, hu⟩ := broadcastDominates_iff.mp hdom x hx
    rw [broadcastHears_iff] at hu
    let u' : V × Fin (k - 12) := (u.1, clampInnerCol hk u.2)
    have hgu_le2 : g u ≤ 2 := isLimitedBroadcast_iff.mp hlim u
    have hgu_sum : g u ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ clampInnerCol hk j = u'.2), g (u'.1, j) :=
      Finset.single_le_sum (f := fun j ↦ g (u.1, j)) (fun _ _ ↦ Nat.zero_le _)
        (by simp [u'])
    have hgu_le_g₀ : g u ≤ g₀ u' := le_min hgu_le2 hgu_sum
    have hclamp_x : clampInnerCol hk x.2 = y.2 := by
      ext; dsimp [clampInnerCol, x]; omega
    have hdist : (G □ pathGraph (k - 12)).edist u' y ≤ (G □ pathGraph k).edist u x := by
      rw [edist_boxProd, edist_boxProd, ← hclamp_x]
      exact add_le_add le_rfl (edist_clampInnerCol_le hk u.2 x.2)
    exact ⟨u', broadcastHears_iff.mpr ⟨hu.1.trans_le hgu_le_g₀,
      hdist.trans (hu.2.trans (Nat.cast_le.mpr hgu_le_g₀))⟩⟩
  have hg₀_cost : broadcastCost g₀ ≤ broadcastCost g := by
    rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc ∑ i : Fin (k - 12), g₀ (v, i)
        ≤ ∑ i : Fin (k - 12),
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ clampInnerCol hk j = i), g (v, j) :=
          Finset.sum_le_sum fun i _ ↦ min_le_right 2 _
      _ = ∑ j : Fin k, g (v, j) :=
          Finset.sum_fiberwise Finset.univ (clampInnerCol hk) (fun j ↦ g (v, j))
  exact ((G □ pathGraph (k - 12)).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
    (isLimitedDominatingBroadcast_iff.mpr ⟨hg₀_lim, hg₀_dom⟩)).trans hg₀_cost

end DominationRequirement

/-! ### 2. Forbidden Broadcast Configurations -/

section ForbiddenBroadcasts

/-- Elimination predicate expressing that `g` contains an adjacent `(2, 1)` pair, two distinct
strength-`1` vertices sharing a common neighbor, or two adjacent strength-`1` vertices in
`G □ pathGraph k`. -/
def GridForbiddenBroadcast {V : Type*} (G : SimpleGraph V) (k : ℕ) (g : V × Fin k → ℕ) : Prop :=
  (∃ u v, (G □ pathGraph k).Adj u v ∧ g u = 2 ∧ g v = 1) ∨
    (∃ u w v, u ≠ v ∧ (G □ pathGraph k).Adj w u ∧ (G □ pathGraph k).Adj w v ∧
      g u = 1 ∧ g v = 1) ∨
    (∃ u v, (G □ pathGraph k).Adj u v ∧ g u = 1 ∧ g v = 1)

lemma gridForbiddenBroadcast_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (g : V × Fin k → ℕ) :
    GridForbiddenBroadcast G k g =
      ((∃ u v, (G □ pathGraph k).Adj u v ∧ g u = 2 ∧ g v = 1) ∨
        (∃ u w v, u ≠ v ∧ (G □ pathGraph k).Adj w u ∧ (G □ pathGraph k).Adj w v ∧
          g u = 1 ∧ g v = 1) ∨
        (∃ u v, (G □ pathGraph k).Adj u v ∧ g u = 1 ∧ g v = 1)) := Eq.symm rfl

@[simp, grind =] lemma gridForbiddenBroadcast_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : V × Fin k → ℕ} :
    GridForbiddenBroadcast G k g ↔
      (∃ u v, (G □ pathGraph k).Adj u v ∧ g u = 2 ∧ g v = 1) ∨
        (∃ u w v, u ≠ v ∧ (G □ pathGraph k).Adj w u ∧ (G □ pathGraph k).Adj w v ∧
          g u = 1 ∧ g v = 1) ∨
        (∃ u v, (G □ pathGraph k).Adj u v ∧ g u = 1 ∧ g v = 1) := Iff.rfl

/-- Any sub-broadcast `g` of a `k`-column window (`k ≤ n₀`) of a `2`-packing-structured broadcast
`f` on `G □ cycleGraph n₀` is free of `GridForbiddenBroadcast` configurations. -/
theorem not_gridForbiddenBroadcast_of_two_packing {V : Type*} {G : SimpleGraph V} {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hpack : (G □ cycleGraph n₀).IsTwoPacking {z | f z = 1})
    (h21 : ∀ u v, f u = 2 → f v = 1 → 2 ≤ (G □ cycleGraph n₀).edist u v)
    {g : V × Fin k → ℕ} (hg : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x)) :
    ¬ GridForbiddenBroadcast G k g := by
  have hinj := stripEmbed_injective V hk j₀
  have hpack' := (isTwoPacking_iff_three_le_edist (G □ cycleGraph n₀) {z | f z = 1}).mp hpack
  have hf_eq : ∀ {x : V × Fin k} {c : ℕ}, c ≠ 0 → g x = c → f (stripEmbed V j₀ x) = c := by
    intro x c hc hgx
    rcases hg x with h0 | heq
    · exact (hc (hgx.symm.trans h0)).elim
    · exact heq.symm.trans hgx
  rw [gridForbiddenBroadcast_iff]
  rintro (⟨u, v, hadj, hu2, hv1⟩ | ⟨u, w, v, hne, hwu, hwv, hu1, hv1⟩ | ⟨u, v, hadj, hu1, hv1⟩)
  · have hge2 := h21 _ _ (hf_eq (by decide) hu2) (hf_eq (by decide) hv1)
    have hle1 : (G □ cycleGraph n₀).edist (stripEmbed V j₀ u) (stripEmbed V j₀ v) ≤ 1 :=
      (edist_stripEmbed_le G j₀ u v).trans (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))
    have hbad : (2 : ℕ∞) ≤ 1 := hge2.trans hle1
    exact absurd hbad (by decide)
  · have hge3 := hpack' (hf_eq (by decide) hu1) (hf_eq (by decide) hv1) (hinj.ne hne)
    have hle2 : (G □ pathGraph k).edist u v ≤ 2 := edist_le (.cons hwu.symm (.cons hwv .nil))
    have hbad : (3 : ℕ∞) ≤ 2 := hge3.trans ((edist_stripEmbed_le G j₀ u v).trans hle2)
    exact absurd hbad (by decide)
  · have hge3 := hpack' (hf_eq (by decide) hu1) (hf_eq (by decide) hv1) (hinj.ne hadj.ne)
    have hle1 : (G □ cycleGraph n₀).edist (stripEmbed V j₀ u) (stripEmbed V j₀ v) ≤ 1 :=
      (edist_stripEmbed_le G j₀ u v).trans (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))
    have hbad : (3 : ℕ∞) ≤ 1 := hge3.trans hle1
    exact absurd hbad (by decide)

/-- When `k ≤ n₀`, `G □ cycleGraph n₀` admits an optimal `2`-limited dominating broadcast `f`
such that no sub-broadcast `g` of any `k`-column window of `f` exhibits
`GridForbiddenBroadcast`. -/
theorem exists_optimal_not_gridForbiddenBroadcast {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k n₀ : ℕ} (hk : k ≤ n₀) :
    ∃ f : V × Fin n₀ → ℕ,
      (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f ∧
      broadcastCost f = (G □ cycleGraph n₀).limitedBroadcastDomNum 2 ∧
      (∀ (j₀ : Fin n₀) (g : V × Fin k → ℕ),
        (∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x)) → ¬ GridForbiddenBroadcast G k g) := by
  obtain ⟨f, hf, hopt, hpack, h21, -⟩ :=
    (G □ cycleGraph n₀).exists_optimal_isLimitedDominatingBroadcast_two_packing
  exact ⟨f, hf, hopt, fun j₀ g hg ↦ not_gridForbiddenBroadcast_of_two_packing hk j₀ hpack h21 hg⟩

end ForbiddenBroadcasts

/-! ### 3. Range-Optimality Requirement -/

section OptimalityRequirement

/-- Existence of a `2`-limited broadcast `h` on `G □ pathGraph k` dominating `R` with
`broadcastCost h ≤ x`. -/
def GridHasBroadcast {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (R : Set (V × Fin k))
    (x : ℕ) : Prop :=
  ∃ h : V × Fin k → ℕ, IsLimitedBroadcast 2 h ∧
    (G □ pathGraph k).BroadcastDominates h R ∧ broadcastCost h ≤ x

lemma gridHasBroadcast_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (R : Set (V × Fin k)) (x : ℕ) :
    GridHasBroadcast G k R x =
      (∃ h : V × Fin k → ℕ, IsLimitedBroadcast 2 h ∧
        (G □ pathGraph k).BroadcastDominates h R ∧ broadcastCost h ≤ x) := Eq.symm rfl

@[simp, grind =] lemma gridHasBroadcast_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {R : Set (V × Fin k)} {x : ℕ} :
    GridHasBroadcast G k R x ↔
      ∃ h : V × Fin k → ℕ, IsLimitedBroadcast 2 h ∧
        (G □ pathGraph k).BroadcastDominates h R ∧ broadcastCost h ≤ x := Iff.rfl

/-- Range-optimality of window sub-broadcasts: if `f` is an optimal `2`-limited dominating
broadcast on `G □ cycleGraph n₀` (`k ≤ n₀`) and `g` is a sub-broadcast of a `k`-column window of
`f` supported in `0`-indexed columns `2 .. k - 3`, then every `2`-limited broadcast `h` on
`G □ pathGraph k` dominating `(G □ pathGraph k).broadcastRange g` satisfies
`broadcastCost g ≤ broadcastCost h`. -/
theorem broadcastCost_le_of_dominates_broadcastRange_of_optimal {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f)
    (hopt : broadcastCost f = (G □ cycleGraph n₀).limitedBroadcastDomNum 2)
    {g h : V × Fin k → ℕ} (hg_sub : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x))
    (hg_supp : ∀ x, 0 < g x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k)
    (hh_lim : IsLimitedBroadcast 2 h)
    (hh_dom : (G □ pathGraph k).BroadcastDominates h ((G □ pathGraph k).broadcastRange g)) :
    broadcastCost g ≤ broadcastCost h := by
  obtain ⟨hf_lim, hf_dom⟩ := isLimitedDominatingBroadcast_iff.mp hf
  have hg_lim : IsLimitedBroadcast 2 g := isLimitedBroadcast_iff.mpr fun x ↦ by
    rcases hg_sub x with h0 | heq
    · omega
    · exact heq ▸ isLimitedBroadcast_iff.mp hf_lim (stripEmbed V j₀ x)
  let gCyc := stripPush V j₀ g
  let hCyc := stripPush V j₀ h
  have hgCyc_sub : ∀ z, gCyc z = 0 ∨ gCyc z = f z := stripPush_eq_zero_or_eq hk j₀ hg_sub
  have hrange_eq : (G □ cycleGraph n₀).broadcastRange gCyc =
      stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g) :=
    broadcastRange_stripPush_eq_image G hk j₀ hg_lim hg_supp
  have hhCyc_dom : (G □ cycleGraph n₀).BroadcastDominates hCyc
      ((G □ cycleGraph n₀).broadcastRange gCyc) := by
    rw [broadcastDominates_iff_subset_broadcastRange, hrange_eq]
    exact (Set.image_mono (broadcastDominates_iff_subset_broadcastRange _ _ _ |>.mp hh_dom)).trans
      (image_broadcastRange_subset_stripPush G hk j₀ h)
  have hmask_dom : (G □ cycleGraph n₀).BroadcastDominates (broadcastMaskSub f gCyc)
      (Set.univ \ (G □ cycleGraph n₀).broadcastRange gCyc) :=
    (isDominatingBroadcast_def _ _ ▸ hf_dom).of_broadcastMaskSub_sdiff hgCyc_sub
  have huniv : Set.univ \ (G □ cycleGraph n₀).broadcastRange gCyc ∪
      (G □ cycleGraph n₀).broadcastRange gCyc = Set.univ := Set.sdiff_union_self.trans (by simp)
  have hcomb_dom : (G □ cycleGraph n₀).IsDominatingBroadcast
      (broadcastSup (broadcastMaskSub f gCyc) hCyc) := by
    rw [isDominatingBroadcast_def, ← huniv]
    exact hmask_dom.broadcastSup_union hhCyc_dom
  have hcomb_lim : IsLimitedBroadcast 2 (broadcastSup (broadcastMaskSub f gCyc) hCyc) :=
    isLimitedBroadcast_broadcastSup_iff.mpr
      ⟨hf_lim.broadcastMaskSub gCyc, stripPush_isLimitedBroadcast hh_lim j₀⟩
  have hle_dom := (G □ cycleGraph n₀).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
    (isLimitedDominatingBroadcast_iff.mpr ⟨hcomb_lim, hcomb_dom⟩)
  have hle_sup := broadcastCost_broadcastSup_le (broadcastMaskSub f gCyc) hCyc
  have hpart := broadcastCost_add_broadcastMaskSub_of_eq_zero_or_eq hgCyc_sub
  have hcost_g : broadcastCost gCyc = broadcastCost g := broadcastCost_stripPush hk j₀ g
  have hcost_h : broadcastCost hCyc = broadcastCost h := broadcastCost_stripPush hk j₀ h
  omega

/-- No sub-broadcast `g` of a `k`-column window of an optimal `2`-limited dominating broadcast `f`
on `G □ cycleGraph n₀` (`k ≤ n₀`) supported in `0`-indexed columns `2 .. k - 3` can have its
broadcast range dominated on `G □ pathGraph k` at cost strictly below `broadcastCost g`. -/
theorem not_gridHasBroadcast_lt_of_optimal {V : Type*} [Fintype V] {G : SimpleGraph V} {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f)
    (hopt : broadcastCost f = (G □ cycleGraph n₀).limitedBroadcastDomNum 2)
    {g : V × Fin k → ℕ} (hg_sub : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x))
    (hg_supp : ∀ x, 0 < g x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k) :
    ¬ (0 < broadcastCost g ∧
      GridHasBroadcast G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g - 1)) := by
  rintro ⟨hpos, h, hh_lim, hh_dom, hh_cost⟩
  have hge := broadcastCost_le_of_dominates_broadcastRange_of_optimal hk j₀ hf hopt hg_sub hg_supp
    hh_lim hh_dom
  omega

end OptimalityRequirement

end Papers.arxiv_2110_08943
