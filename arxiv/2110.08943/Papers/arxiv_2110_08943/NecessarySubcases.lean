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

public import Papers.arxiv_2110_08943.InductiveCheck
public import Papers.arxiv_2110_08943.WindowPruning

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Forced Boundary Broadcasters and Subcase Enumeration on Grid Windows

Forced boundary extension (`gridNecessaryExt`), single-step necessary-broadcast pruning
(`GridNecessaryBroadcast`), and exhaustive boundary-subcase pruning (`GridAllSubcases`) for core
strip sub-broadcasts on $G \mathbin{\square} P_k$, proved under standard Lean axioms:
1. **Forced strength-`2` boundary extension (`gridNecessaryExt`)**: whenever a vertex $(v, 5)$ or
   $(v, k - 6)$ is undominated by a core sub-broadcast $g$ extracted from a $2$-limited dominating
   broadcast $f$ on $G \mathbin{\square} C_{n_0}$, $f$ must assign strength $2$ to the unique
   outer vertex $(v, 3)$ or $(v, k - 4)$ within distance $2$ outside the core.
2. **Necessary-broadcast check (`GridNecessaryBroadcast`)**: tests whether the forced extension
   $g'$ either violates range-optimality (`GridHasBroadcast`) or satisfies the inductive
   column-deletion check (`GridInductiveArgument`).
3. **Boundary-subcase enumeration (`GridSubcaseExt`, `GridAllSubcases`)**: shows that if $g'$ is
   range-optimal and $f$ is an optimal $2$-packing-structured broadcast on
   $G \mathbin{\square} C_{n_0}$, then trimming redundant outer broadcasters on columns
   $\{2, 3\}$ and $\{k - 4, k - 3\}$ produces a valid subcase extension $g''$ of $f$, so verifying
   `GridInductiveArgument` on all such extensions establishes
   $B(n_0) \le \gamma_{b,2}(G \mathbin{\square} C_{n_0})$.

## Main declarations

- **Forced boundary extension**: `Papers.arxiv_2110_08943.gridNecessaryExt`,
  `Papers.arxiv_2110_08943.gridNecessaryExt_def`,
  `Papers.arxiv_2110_08943.gridNecessaryExt_of_thirteen_le`,
  `Papers.arxiv_2110_08943.gridNecessaryExt_isLimitedBroadcast`,
  `Papers.arxiv_2110_08943.gridNecessaryExt_supp`,
  `Papers.arxiv_2110_08943.gridNecessaryExt_subbroadcast_of_dominating`.
- **Necessary-broadcast pruning**: `Papers.arxiv_2110_08943.GridNecessaryBroadcast`,
  `Papers.arxiv_2110_08943.gridNecessaryBroadcast_def`,
  `Papers.arxiv_2110_08943.gridNecessaryBroadcast_iff`,
  `Papers.arxiv_2110_08943.le_limitedBroadcastDomNum_of_gridNecessaryBroadcast`.
- **Boundary-subcase pruning**: `Papers.arxiv_2110_08943.GridSubcaseExt`,
  `Papers.arxiv_2110_08943.gridSubcaseExt_def`,
  `Papers.arxiv_2110_08943.gridSubcaseExt_iff`,
  `Papers.arxiv_2110_08943.GridAllSubcases`,
  `Papers.arxiv_2110_08943.gridAllSubcases_def`,
  `Papers.arxiv_2110_08943.gridAllSubcases_iff`,
  `Papers.arxiv_2110_08943.le_limitedBroadcastDomNum_of_gridAllSubcases`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943v4`):
- ``, ``: `gridNecessaryExt`,
  `gridNecessaryExt_subbroadcast_of_dominating`, `GridNecessaryBroadcast`,
  `le_limitedBroadcastDomNum_of_gridNecessaryBroadcast`.
- ``: `GridSubcaseExt`, `GridAllSubcases`,
  `le_limitedBroadcastDomNum_of_gridAllSubcases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

section NecessaryAndSubcases

/-- Forced boundary extension of `g : V × Fin k → ℕ`: when `13 ≤ k`, assigns strength `2` to
`(v, 3)` whenever `(v, 5)` lies outside `(G □ pathGraph k).broadcastRange g`, assigns strength `2`
to `(v, k - 4)` whenever `(v, k - 6)` lies outside `(G □ pathGraph k).broadcastRange g`, and
preserves `g` elsewhere. -/
noncomputable def gridNecessaryExt {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (g : V × Fin k → ℕ) (x : V × Fin k) : ℕ :=
  let _ := Classical.decPred (· ∈ (G □ pathGraph k).broadcastRange g)
  if hk : 13 ≤ k then
    if x.2.val = 3 ∧
        (x.1, ⟨5, Nat.lt_of_lt_of_le (by decide) hk⟩) ∉
          (G □ pathGraph k).broadcastRange g then 2
    else if x.2.val = k - 4 ∧
        (x.1, ⟨k - 6, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) (by decide)⟩) ∉
          (G □ pathGraph k).broadcastRange g then 2
    else g x
  else g x

lemma gridNecessaryExt_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (g : V × Fin k → ℕ)
    (x : V × Fin k) :
    gridNecessaryExt G k g x =
      (let _ := Classical.decPred (· ∈ (G □ pathGraph k).broadcastRange g)
      if hk : 13 ≤ k then
        if x.2.val = 3 ∧
            (x.1, ⟨5, Nat.lt_of_lt_of_le (by decide) hk⟩) ∉
              (G □ pathGraph k).broadcastRange g then 2
        else if x.2.val = k - 4 ∧
            (x.1, ⟨k - 6, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) (by decide)⟩) ∉
              (G □ pathGraph k).broadcastRange g then 2
        else g x
      else g x) := Eq.symm rfl

lemma gridNecessaryExt_of_thirteen_le {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 13 ≤ k)
    (g : V × Fin k → ℕ) [DecidablePred (· ∈ (G □ pathGraph k).broadcastRange g)]
    (x : V × Fin k) :
    gridNecessaryExt G k g x =
      if x.2.val = 3 ∧
          (x.1, ⟨5, Nat.lt_of_lt_of_le (by decide) hk⟩) ∉
            (G □ pathGraph k).broadcastRange g then 2
      else if x.2.val = k - 4 ∧
          (x.1, ⟨k - 6, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) (by decide)⟩) ∉
            (G □ pathGraph k).broadcastRange g then 2
      else g x := by
  dsimp [gridNecessaryExt]
  split_ifs <;> rfl

lemma gridNecessaryExt_isLimitedBroadcast {V : Type*} (G : SimpleGraph V) {k : ℕ}
    {g : V × Fin k → ℕ} (hg : IsLimitedBroadcast 2 g) :
    IsLimitedBroadcast 2 (gridNecessaryExt G k g) := by
  classical
  rw [isLimitedBroadcast_iff] at hg ⊢
  intro x
  dsimp [gridNecessaryExt]
  split_ifs <;> simp [hg x]

lemma gridNecessaryExt_supp {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 13 ≤ k)
    {g : V × Fin k → ℕ} (hsupp : ∀ x, 0 < g x → x ∈ gridCoreCols V k)
    {x : V × Fin k} (hx : 0 < gridNecessaryExt G k g x) :
    3 ≤ x.2.val ∧ x.2.val + 4 ≤ k := by
  classical
  dsimp [gridNecessaryExt] at hx
  split_ifs at hx with h1 h2
  · omega
  · omega
  · have hcore := mem_gridCoreCols.mp (hsupp x hx)
    omega

private lemma gridNecessaryExt_eq_of_mem_gridCoreCols {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (g : V × Fin k → ℕ) {x : V × Fin k} (hx : x ∈ gridCoreCols V k) :
    gridNecessaryExt G k g x = g x := by
  classical
  have hcore := mem_gridCoreCols.mp hx
  dsimp [gridNecessaryExt]
  split_ifs <;> first | rfl | omega

private lemma le_gridNecessaryExt_of_supp_core {V : Type*} (G : SimpleGraph V) {k : ℕ}
    {g : V × Fin k → ℕ} (hsupp : ∀ x, 0 < g x → x ∈ gridCoreCols V k) (x : V × Fin k) :
    g x ≤ gridNecessaryExt G k g x := by
  by_cases hx : x ∈ gridCoreCols V k
  · rw [gridNecessaryExt_eq_of_mem_gridCoreCols G g hx]
  · have hg0 : g x = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hx (hsupp x hpos)
    omega

/-- If `f` is a `2`-limited dominating broadcast on `G □ cycleGraph n₀` with `13 ≤ k` and
`k + 3 ≤ n₀`, and `g = broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)`, then
`gridNecessaryExt G k g` remains a sub-broadcast of `f ∘ stripEmbed V j₀`. -/
theorem gridNecessaryExt_subbroadcast_of_dominating {V : Type*} {G : SimpleGraph V} {k n₀ : ℕ}
    (hk : 13 ≤ k) (hn₀ : k + 3 ≤ n₀) (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f) (x : V × Fin k) :
    gridNecessaryExt G k (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) x = 0 ∨
      gridNecessaryExt G k (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) x =
        f (stripEmbed V j₀ x) := by
  classical
  have hk_le_n₀ : k ≤ n₀ := by omega
  obtain ⟨hf_lim, hf_dom⟩ := isLimitedDominatingBroadcast_iff.mp hf
  let g := broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)
  change gridNecessaryExt G k g x = 0 ∨ gridNecessaryExt G k g x = f (stripEmbed V j₀ x)
  have hforced : ∀ (v : V) (jTarget jSrc : Fin k),
      (jTarget.val = 5 ∧ jSrc.val = 3 ∨ jTarget.val = k - 6 ∧ jSrc.val = k - 4) →
      (v, jTarget) ∉ (G □ pathGraph k).broadcastRange g →
      f (stripEmbed V j₀ (v, jSrc)) = 2 := by
    intro v jTarget jSrc hjCase hnotR
    have hjT_bnd : 2 ≤ jTarget.val ∧ jTarget.val + 3 ≤ k := by
      rcases hjCase with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    obtain ⟨z, hz⟩ := isDominatingBroadcast_iff.mp hf_dom (stripEmbed V j₀ (v, jTarget))
    rw [broadcastHears_iff] at hz
    have hf_le2 : f z ≤ 2 := isLimitedBroadcast_iff.mp hf_lim z
    have hdist2 : (G □ cycleGraph n₀).edist (stripEmbed V j₀ (v, jTarget)) z ≤ 2 := by
      rw [SimpleGraph.edist_comm]; exact hz.2.trans (Nat.cast_le.mpr hf_le2)
    obtain ⟨u, rfl, hedist⟩ :=
      exists_stripEmbed_eq_and_edist_eq_of_edist_le_two G hk_le_n₀ j₀ hjT_bnd hdist2
    have hu_dist : (G □ pathGraph k).edist u (v, jTarget) ≤ f (stripEmbed V j₀ u) := by
      rw [SimpleGraph.edist_comm, hedist, SimpleGraph.edist_comm]; exact hz.2
    have hu_notCore : u ∉ gridCoreCols V k := by
      intro huCore
      apply hnotR
      rw [mem_broadcastRange]
      refine ⟨u, broadcastHears_iff.mpr ?_⟩
      dsimp only [g]
      rw [broadcastInduce_of_mem _ huCore]
      exact ⟨hz.1, hu_dist⟩
    have hu_col_dist : Int.natAbs ((u.2.val : ℤ) - (jTarget.val : ℤ)) ≤ 2 := by
      have hbox : (pathGraph k).edist u.2 jTarget ≤ 2 := by
        have htot := hu_dist.trans (Nat.cast_le.mpr hf_le2)
        rw [edist_boxProd] at htot
        exact le_add_self.trans htot
      rw [edist_pathGraph] at hbox
      exact_mod_cast hbox
    rw [mem_gridCoreCols] at hu_notCore
    have hpath2 : (2 : ℕ∞) ≤ (pathGraph k).edist u.2 jTarget := by
      rw [edist_pathGraph, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
      rcases hjCase with ⟨hT, hS⟩ | ⟨hT, hS⟩ <;> omega
    have hu_f2 : f (stripEmbed V j₀ u) = 2 := by
      have htot : (2 : ℕ∞) ≤ f (stripEmbed V j₀ u) := by
        have hbox : (pathGraph k).edist u.2 jTarget ≤ f (stripEmbed V j₀ u) := by
          rw [edist_boxProd] at hu_dist
          exact le_add_self.trans hu_dist
        exact hpath2.trans hbox
      have hge2 : 2 ≤ f (stripEmbed V j₀ u) := by exact_mod_cast htot
      have hle2 := isLimitedBroadcast_iff.mp hf_lim (stripEmbed V j₀ u)
      omega
    have hrow : u.1 = v := by
      have htot := hu_dist.trans (Nat.cast_le.mpr hf_le2)
      rw [edist_boxProd] at htot
      rcases eq_or_ne (G.edist u.1 v) 0 with hG0 | hne0
      · exact SimpleGraph.edist_eq_zero_iff.mp hG0
      · have hpos : (1 : ℕ∞) ≤ G.edist u.1 v := Order.one_le_iff_ne_zero.mpr hne0
        have hbad : (3 : ℕ∞) ≤ 2 :=
          (show (3 : ℕ∞) = 1 + 2 from rfl) ▸ (add_le_add hpos hpath2).trans htot
        exact absurd hbad (by decide)
    have hcol : u.2 = jSrc := by
      apply Fin.ext
      rcases hjCase with ⟨hT, hS⟩ | ⟨hT, hS⟩ <;> omega
    have hu_eq : u = (v, jSrc) := Prod.ext hrow hcol
    exact hu_eq ▸ hu_f2
  dsimp [gridNecessaryExt]
  split_ifs with h1 h2
  · right
    have hx_eq : x = (x.1, (⟨3, by omega⟩ : Fin k)) := Prod.ext rfl (Fin.ext h1.1)
    rw [hx_eq]
    exact (hforced x.1 ⟨5, by omega⟩ ⟨3, by omega⟩ (Or.inl ⟨rfl, rfl⟩) h1.2).symm
  · right
    have hx_eq : x = (x.1, (⟨k - 4, by omega⟩ : Fin k)) := Prod.ext rfl (Fin.ext h2.1)
    rw [hx_eq]
    exact (hforced x.1 ⟨k - 6, by omega⟩ ⟨k - 4, by omega⟩ (Or.inr ⟨rfl, rfl⟩) h2.2).symm
  · exact broadcastInduce_eq_zero_or_eq (gridCoreCols V k) (f ∘ stripEmbed V j₀) x

/-- Necessary-broadcast pruning predicate: forming `g' = gridNecessaryExt G k g` and
`R' = (G □ pathGraph k).broadcastRange g'`, either `g'` admits a strictly cheaper strip cover
(`GridHasBroadcast`) or `g'` satisfies `GridInductiveArgument`. -/
noncomputable def GridNecessaryBroadcast {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (g : V × Fin k → ℕ) (mStep : ℕ → ℕ∞) : Prop :=
  let g' := gridNecessaryExt G k g
  let R' := (G □ pathGraph k).broadcastRange g'
  (0 < broadcastCost g' ∧ GridHasBroadcast G k R' (broadcastCost g' - 1)) ∨
    GridInductiveArgument G k R' (broadcastCost g') mStep

lemma gridNecessaryBroadcast_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (g : V × Fin k → ℕ) (mStep : ℕ → ℕ∞) :
    GridNecessaryBroadcast G k g mStep =
      ((0 < broadcastCost (gridNecessaryExt G k g) ∧
        GridHasBroadcast G k ((G □ pathGraph k).broadcastRange (gridNecessaryExt G k g))
          (broadcastCost (gridNecessaryExt G k g) - 1)) ∨
      GridInductiveArgument G k ((G □ pathGraph k).broadcastRange (gridNecessaryExt G k g))
        (broadcastCost (gridNecessaryExt G k g)) mStep) := Eq.symm rfl

@[simp, grind =] lemma gridNecessaryBroadcast_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : V × Fin k → ℕ} {mStep : ℕ → ℕ∞} :
    GridNecessaryBroadcast G k g mStep ↔
      (0 < broadcastCost (gridNecessaryExt G k g) ∧
        GridHasBroadcast G k ((G □ pathGraph k).broadcastRange (gridNecessaryExt G k g))
          (broadcastCost (gridNecessaryExt G k g) - 1)) ∨
      GridInductiveArgument G k ((G □ pathGraph k).broadcastRange (gridNecessaryExt G k g))
        (broadcastCost (gridNecessaryExt G k g)) mStep := Iff.rfl

lemma GridNecessaryBroadcast.mono_step {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {g : V × Fin k → ℕ} {mStep₁ mStep₂ : ℕ → ℕ∞}
    (h : GridNecessaryBroadcast G k g mStep₁) (hle : ∀ i, mStep₂ i ≤ mStep₁ i) :
    GridNecessaryBroadcast G k g mStep₂ := by
  rw [gridNecessaryBroadcast_iff] at h ⊢
  exact h.imp id fun hind ↦ hind.mono_step hle

/-- Soundness of `GridNecessaryBroadcast`: if `13 ≤ k`, `k + 3 ≤ n₀`, `hbase` holds below `n₀`,
and `f` is an optimal `2`-limited dominating broadcast on `G □ cycleGraph n₀` whose core window
sub-broadcast satisfies `GridNecessaryBroadcast G k g (boundStepMax B n₀)`, then
`B n₀ ≤ (G □ cycleGraph n₀).limitedBroadcastDomNum 2`. -/
theorem le_limitedBroadcastDomNum_of_gridNecessaryBroadcast {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : ℕ → ℕ} {k n₀ : ℕ} (hk : 13 ≤ k) (hn₀ : k + 3 ≤ n₀)
    (hbase : ∀ n, 3 ≤ n → n < n₀ → B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2)
    (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f)
    (hopt : broadcastCost f = (G □ cycleGraph n₀).limitedBroadcastDomNum 2)
    (hnec : GridNecessaryBroadcast G k
      (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) (boundStepMax B n₀)) :
    B n₀ ≤ (G □ cycleGraph n₀).limitedBroadcastDomNum 2 := by
  have hk_le_n₀ : k ≤ n₀ := by omega
  obtain ⟨hf_lim, _⟩ := isLimitedDominatingBroadcast_iff.mp hf
  let g := broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)
  let g' := gridNecessaryExt G k g
  have hg'_sub : ∀ x, g' x = 0 ∨ g' x = f (stripEmbed V j₀ x) :=
    gridNecessaryExt_subbroadcast_of_dominating hk hn₀ j₀ hf
  have hg'_lim : IsLimitedBroadcast 2 g' :=
    gridNecessaryExt_isLimitedBroadcast G
      (broadcastInduce_isLimitedBroadcast
        (isLimitedBroadcast_iff.mpr fun x ↦ isLimitedBroadcast_iff.mp hf_lim (stripEmbed V j₀ x)))
  have hg'_supp : ∀ x, 0 < g' x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k := by
    intro x hx
    have h1 := gridNecessaryExt_supp G hk
      (fun y hy ↦ by
        by_contra hynot
        simp only [g, broadcastInduce_of_notMem _ hynot] at hy
        exact Nat.lt_irrefl 0 hy) hx
    omega
  rw [gridNecessaryBroadcast_iff] at hnec
  rcases hnec with hhas | hind
  · exact absurd hhas (not_gridHasBroadcast_lt_of_optimal hk_le_n₀ j₀ hf hopt hg'_sub hg'_supp)
  · have hrange := broadcastRange_stripPush_eq_image G hk_le_n₀ j₀ hg'_lim hg'_supp
    exact le_limitedBroadcastDomNum_of_gridInductiveArgument hn₀ hbase j₀ hf hopt hg'_sub
      hrange hind

/-- Non-redundant boundary-subcase extension `g''` of `g' = gridNecessaryExt G k g`: `g''` is a
`2`-limited broadcast agreeing with `g'` outside `0`-indexed columns `{2, 3, k - 4, k - 3}`,
dominates `gridCoreCols V k`, avoids `GridForbiddenBroadcast`, and contains no newly added left
or right broadcaster whose coverage of undominated vertices in column `4` or `k - 5` is subsumed
by another newly added broadcaster on the same side. -/
def GridSubcaseExt {V : Type*} (G : SimpleGraph V) (k : ℕ) (g g'' : V × Fin k → ℕ) : Prop :=
  let g' := gridNecessaryExt G k g
  let R' := (G □ pathGraph k).broadcastRange g'
  let addLeft := {u : V × Fin k | g' u = 0 ∧ 0 < g'' u ∧ (u.2.val = 2 ∨ u.2.val = 3)}
  let addRight := {u : V × Fin k | g' u = 0 ∧ 0 < g'' u ∧ (u.2.val = k - 4 ∨ u.2.val = k - 3)}
  IsLimitedBroadcast 2 g'' ∧
  (∀ x, g'' x = g' x ∨
    (g' x = 0 ∧ (x.2.val = 2 ∨ x.2.val = 3 ∨ x.2.val = k - 4 ∨ x.2.val = k - 3))) ∧
  (G □ pathGraph k).BroadcastDominates g'' (gridCoreCols V k) ∧
  ¬ GridForbiddenBroadcast G k g'' ∧
  (∀ u ∈ addLeft, ∀ v ∈ addLeft, u ≠ v →
    ¬ ({w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' u w} ⊆
      {w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' v w})) ∧
  (∀ u ∈ addRight, ∀ v ∈ addRight, u ≠ v →
    ¬ ({w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' u w} ⊆
      {w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' v w}))

lemma gridSubcaseExt_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (g g'' : V × Fin k → ℕ) :
    GridSubcaseExt G k g g'' =
      (let g' := gridNecessaryExt G k g
      let R' := (G □ pathGraph k).broadcastRange g'
      let addLeft := {u : V × Fin k | g' u = 0 ∧ 0 < g'' u ∧ (u.2.val = 2 ∨ u.2.val = 3)}
      let addRight := {u : V × Fin k | g' u = 0 ∧ 0 < g'' u ∧ (u.2.val = k - 4 ∨ u.2.val = k - 3)}
      IsLimitedBroadcast 2 g'' ∧
      (∀ x, g'' x = g' x ∨
        (g' x = 0 ∧ (x.2.val = 2 ∨ x.2.val = 3 ∨ x.2.val = k - 4 ∨ x.2.val = k - 3))) ∧
      (G □ pathGraph k).BroadcastDominates g'' (gridCoreCols V k) ∧
      ¬ GridForbiddenBroadcast G k g'' ∧
      (∀ u ∈ addLeft, ∀ v ∈ addLeft, u ≠ v →
        ¬ ({w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' u w} ⊆
          {w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' v w})) ∧
      (∀ u ∈ addRight, ∀ v ∈ addRight, u ≠ v →
        ¬ ({w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧
            (G □ pathGraph k).BroadcastHears g'' u w} ⊆
          {w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧
            (G □ pathGraph k).BroadcastHears g'' v w}))) := Eq.symm rfl

@[simp, grind =] lemma gridSubcaseExt_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g g'' : V × Fin k → ℕ} :
    GridSubcaseExt G k g g'' ↔
      let g' := gridNecessaryExt G k g
      let R' := (G □ pathGraph k).broadcastRange g'
      let addLeft := {u : V × Fin k | g' u = 0 ∧ 0 < g'' u ∧ (u.2.val = 2 ∨ u.2.val = 3)}
      let addRight := {u : V × Fin k | g' u = 0 ∧ 0 < g'' u ∧ (u.2.val = k - 4 ∨ u.2.val = k - 3)}
      IsLimitedBroadcast 2 g'' ∧
      (∀ x, g'' x = g' x ∨
        (g' x = 0 ∧ (x.2.val = 2 ∨ x.2.val = 3 ∨ x.2.val = k - 4 ∨ x.2.val = k - 3))) ∧
      (G □ pathGraph k).BroadcastDominates g'' (gridCoreCols V k) ∧
      ¬ GridForbiddenBroadcast G k g'' ∧
      (∀ u ∈ addLeft, ∀ v ∈ addLeft, u ≠ v →
        ¬ ({w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' u w} ⊆
          {w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧ (G □ pathGraph k).BroadcastHears g'' v w})) ∧
      (∀ u ∈ addRight, ∀ v ∈ addRight, u ≠ v →
        ¬ ({w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧
            (G □ pathGraph k).BroadcastHears g'' u w} ⊆
          {w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧
            (G □ pathGraph k).BroadcastHears g'' v w})) := Iff.rfl

/-- Exhaustive boundary-subcase pruning predicate: either `gridNecessaryExt G k g` admits a
strictly cheaper strip cover (`GridHasBroadcast`), or every non-redundant boundary extension `g''`
satisfying `GridSubcaseExt G k g g''` passes `GridInductiveArgument`. -/
noncomputable def GridAllSubcases {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (g : V × Fin k → ℕ) (mStep : ℕ → ℕ∞) : Prop :=
  let g' := gridNecessaryExt G k g
  let R' := (G □ pathGraph k).broadcastRange g'
  (0 < broadcastCost g' ∧ GridHasBroadcast G k R' (broadcastCost g' - 1)) ∨
    ∀ g'' : V × Fin k → ℕ, GridSubcaseExt G k g g'' →
      GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g'')
        (broadcastCost g'') mStep

lemma gridAllSubcases_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (g : V × Fin k → ℕ) (mStep : ℕ → ℕ∞) :
    GridAllSubcases G k g mStep =
      ((0 < broadcastCost (gridNecessaryExt G k g) ∧
        GridHasBroadcast G k ((G □ pathGraph k).broadcastRange (gridNecessaryExt G k g))
          (broadcastCost (gridNecessaryExt G k g) - 1)) ∨
      ∀ g'' : V × Fin k → ℕ, GridSubcaseExt G k g g'' →
        GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g'')
          (broadcastCost g'') mStep) := Eq.symm rfl

@[simp, grind =] lemma gridAllSubcases_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {g : V × Fin k → ℕ} {mStep : ℕ → ℕ∞} :
    GridAllSubcases G k g mStep ↔
      (0 < broadcastCost (gridNecessaryExt G k g) ∧
        GridHasBroadcast G k ((G □ pathGraph k).broadcastRange (gridNecessaryExt G k g))
          (broadcastCost (gridNecessaryExt G k g) - 1)) ∨
      ∀ g'' : V × Fin k → ℕ, GridSubcaseExt G k g g'' →
        GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g'')
          (broadcastCost g'') mStep := Iff.rfl

lemma GridAllSubcases.mono_step {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {g : V × Fin k → ℕ} {mStep₁ mStep₂ : ℕ → ℕ∞}
    (h : GridAllSubcases G k g mStep₁) (hle : ∀ i, mStep₂ i ≤ mStep₁ i) :
    GridAllSubcases G k g mStep₂ := by
  rw [gridAllSubcases_iff] at h ⊢
  exact h.imp id fun hfor g'' hg'' ↦ (hfor g'' hg'').mono_step hle

private lemma exists_irredundant_cover_subfinset {α β : Type*} [DecidableEq β]
    (B : Finset β) (cov : α → Finset β) (S : Finset α)
    (hcov : B ⊆ S.biUnion cov) :
    ∃ T ⊆ S, B ⊆ T.biUnion cov ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ (B ∩ cov u ⊆ B ∩ cov v) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ T ⊆ S, T.card = m ∧ B ⊆ T.biUnion cov
  have hex : ∃ m, P m := ⟨S.card, S, Finset.Subset.rfl, rfl, hcov⟩
  let m := Nat.find hex
  obtain ⟨T, hTS, hTm, hTcov⟩ := Nat.find_spec hex
  have hmin : ∀ T' ⊆ S, B ⊆ T'.biUnion cov → m ≤ T'.card := fun T' hT'S hT'cov ↦
    Nat.find_min' hex ⟨T', hT'S, rfl, hT'cov⟩
  refine ⟨T, hTS, hTcov, fun u hu v hv huv hsub ↦ ?_⟩
  let T' := T.erase u
  have hT'S : T' ⊆ S := (Finset.erase_subset u T).trans hTS
  have hT'cov : B ⊆ T'.biUnion cov := by
    intro w hwB
    rcases Finset.mem_biUnion.mp (hTcov hwB) with ⟨a, haT, hwcov⟩
    by_cases hau : a = u
    · subst a
      have hwv := hsub (Finset.mem_inter.mpr ⟨hwB, hwcov⟩)
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv⟩,
        (Finset.mem_inter.mp hwv).2⟩
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hau, haT⟩, hwcov⟩
  have hcard : T'.card < m := by
    rw [Finset.card_erase_of_mem hu, hTm]
    have : 0 < T.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  exact absurd (hmin T' hT'S hT'cov) (not_le_of_gt hcard)

/-- Soundness of `GridAllSubcases`: when `13 ≤ k`, `k + 3 ≤ n₀`, `f` is an optimal `2`-limited
dominating broadcast on `G □ cycleGraph n₀` in `2`-packing normal form, and
`g = broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)` dominates `gridInnerCols V k` and
satisfies `GridAllSubcases G k g (boundStepMax B n₀)`, then
`B n₀ ≤ (G □ cycleGraph n₀).limitedBroadcastDomNum 2`. -/
theorem le_limitedBroadcastDomNum_of_gridAllSubcases {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : ℕ → ℕ} {k n₀ : ℕ} (hk : 13 ≤ k) (hn₀ : k + 3 ≤ n₀)
    (hbase : ∀ n, 3 ≤ n → n < n₀ → B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2)
    (j₀ : Fin n₀) {f : V × Fin n₀ → ℕ}
    (hf : (G □ cycleGraph n₀).IsLimitedDominatingBroadcast 2 f)
    (hopt : broadcastCost f = (G □ cycleGraph n₀).limitedBroadcastDomNum 2)
    (hpack : (G □ cycleGraph n₀).IsTwoPacking {z | f z = 1})
    (h21 : ∀ u v, f u = 2 → f v = 1 → 2 ≤ (G □ cycleGraph n₀).edist u v)
    (hdomInner : (G □ pathGraph k).BroadcastDominates
      (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) (gridInnerCols V k))
    (hall : GridAllSubcases G k
      (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) (boundStepMax B n₀)) :
    B n₀ ≤ (G □ cycleGraph n₀).limitedBroadcastDomNum 2 := by
  classical
  have hk_le_n₀ : k ≤ n₀ := by omega
  obtain ⟨hf_lim, hf_dom⟩ := isLimitedDominatingBroadcast_iff.mp hf
  let g := broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)
  have hg_supp_core : ∀ y, 0 < g y → y ∈ gridCoreCols V k := fun y hy ↦ by
    by_contra hynot
    simp only [g, broadcastInduce_of_notMem _ hynot] at hy
    exact Nat.lt_irrefl 0 hy
  let g' := gridNecessaryExt G k g
  have hle_g' : ∀ x, g x ≤ g' x := le_gridNecessaryExt_of_supp_core G hg_supp_core
  have hg'_sub : ∀ x, g' x = 0 ∨ g' x = f (stripEmbed V j₀ x) :=
    gridNecessaryExt_subbroadcast_of_dominating hk hn₀ j₀ hf
  have hg'_lim : IsLimitedBroadcast 2 g' :=
    gridNecessaryExt_isLimitedBroadcast G
      (broadcastInduce_isLimitedBroadcast
        (isLimitedBroadcast_iff.mpr fun x ↦ isLimitedBroadcast_iff.mp hf_lim (stripEmbed V j₀ x)))
  have hg'_supp : ∀ x, 0 < g' x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k := fun x hx ↦ by
    have h1 := gridNecessaryExt_supp G hk hg_supp_core hx
    omega
  rw [gridAllSubcases_iff] at hall
  rcases hall with hhas | hsubcases
  · exact absurd hhas (not_gridHasBroadcast_lt_of_optimal hk_le_n₀ j₀ hf hopt hg'_sub hg'_supp)
  · let R' := (G □ pathGraph k).broadcastRange g'
    let SLeft : Finset (V × Fin k) := Finset.univ.filter fun u ↦
      g' u = 0 ∧ 0 < f (stripEmbed V j₀ u) ∧ (u.2.val = 2 ∨ u.2.val = 3)
    let SRight : Finset (V × Fin k) := Finset.univ.filter fun u ↦
      g' u = 0 ∧ 0 < f (stripEmbed V j₀ u) ∧ (u.2.val = k - 4 ∨ u.2.val = k - 3)
    let BLeft : Finset (V × Fin k) := Finset.univ.filter fun w ↦ w.2.val = 4 ∧ w ∉ R'
    let BRight : Finset (V × Fin k) := Finset.univ.filter fun w ↦ w.2.val + 5 = k ∧ w ∉ R'
    let cov (u : V × Fin k) : Finset (V × Fin k) := Finset.univ.filter fun w ↦
      0 < f (stripEmbed V j₀ u) ∧ (G □ pathGraph k).edist u w ≤ f (stripEmbed V j₀ u)
    have hBLeft_cov : BLeft ⊆ SLeft.biUnion cov := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hw_col4 := hw.2.1
      have hw_notR' := hw.2.2
      obtain ⟨z, hz⟩ := isDominatingBroadcast_iff.mp hf_dom (stripEmbed V j₀ w)
      rw [broadcastHears_iff] at hz
      have hf_le2 : f z ≤ 2 := isLimitedBroadcast_iff.mp hf_lim z
      have hdist2 : (G □ cycleGraph n₀).edist (stripEmbed V j₀ w) z ≤ 2 := by
        rw [SimpleGraph.edist_comm]; exact hz.2.trans (Nat.cast_le.mpr hf_le2)
      obtain ⟨u, rfl, hedist⟩ :=
        exists_stripEmbed_eq_and_edist_eq_of_edist_le_two G hk_le_n₀ j₀
          ⟨by omega, by omega⟩ hdist2
      have hu_dist : (G □ pathGraph k).edist u w ≤ f (stripEmbed V j₀ u) := by
        rw [SimpleGraph.edist_comm, hedist, SimpleGraph.edist_comm]; exact hz.2
      have hu_g'0 : g' u = 0 := by
        by_contra hne0
        apply hw_notR'
        rw [mem_broadcastRange]
        refine ⟨u, broadcastHears_iff.mpr ⟨Nat.pos_of_ne_zero hne0, ?_⟩⟩
        rcases hg'_sub u with h0 | heq
        · exact absurd h0 hne0
        · exact heq.symm ▸ hu_dist
      have hu_notCore : u ∉ gridCoreCols V k := by
        intro huCore
        have hgu : g u = f (stripEmbed V j₀ u) := broadcastInduce_of_mem _ huCore
        have hg'u : g' u = g u := gridNecessaryExt_eq_of_mem_gridCoreCols G g huCore
        rw [hg'u, hgu] at hu_g'0
        omega
      have hu_col_dist : Int.natAbs ((u.2.val : ℤ) - (w.2.val : ℤ)) ≤ 2 := by
        have hbox : (pathGraph k).edist u.2 w.2 ≤ 2 := by
          have htot := hu_dist.trans (Nat.cast_le.mpr hf_le2)
          rw [edist_boxProd] at htot; exact le_add_self.trans htot
        rw [edist_pathGraph] at hbox; exact_mod_cast hbox
      rw [mem_gridCoreCols] at hu_notCore
      have hu_col23 : u.2.val = 2 ∨ u.2.val = 3 := by omega
      exact Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_g'0, hz.1, hu_col23⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hz.1, hu_dist⟩⟩
    have hBRight_cov : BRight ⊆ SRight.biUnion cov := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hw_colR := hw.2.1
      have hw_notR' := hw.2.2
      obtain ⟨z, hz⟩ := isDominatingBroadcast_iff.mp hf_dom (stripEmbed V j₀ w)
      rw [broadcastHears_iff] at hz
      have hf_le2 : f z ≤ 2 := isLimitedBroadcast_iff.mp hf_lim z
      have hdist2 : (G □ cycleGraph n₀).edist (stripEmbed V j₀ w) z ≤ 2 := by
        rw [SimpleGraph.edist_comm]; exact hz.2.trans (Nat.cast_le.mpr hf_le2)
      obtain ⟨u, rfl, hedist⟩ :=
        exists_stripEmbed_eq_and_edist_eq_of_edist_le_two G hk_le_n₀ j₀
          ⟨by omega, by omega⟩ hdist2
      have hu_dist : (G □ pathGraph k).edist u w ≤ f (stripEmbed V j₀ u) := by
        rw [SimpleGraph.edist_comm, hedist, SimpleGraph.edist_comm]; exact hz.2
      have hu_g'0 : g' u = 0 := by
        by_contra hne0
        apply hw_notR'
        rw [mem_broadcastRange]
        refine ⟨u, broadcastHears_iff.mpr ⟨Nat.pos_of_ne_zero hne0, ?_⟩⟩
        rcases hg'_sub u with h0 | heq
        · exact absurd h0 hne0
        · exact heq.symm ▸ hu_dist
      have hu_notCore : u ∉ gridCoreCols V k := by
        intro huCore
        have hgu : g u = f (stripEmbed V j₀ u) := broadcastInduce_of_mem _ huCore
        have hg'u : g' u = g u := gridNecessaryExt_eq_of_mem_gridCoreCols G g huCore
        rw [hg'u, hgu] at hu_g'0
        omega
      have hu_col_dist : Int.natAbs ((u.2.val : ℤ) - (w.2.val : ℤ)) ≤ 2 := by
        have hbox : (pathGraph k).edist u.2 w.2 ≤ 2 := by
          have htot := hu_dist.trans (Nat.cast_le.mpr hf_le2)
          rw [edist_boxProd] at htot; exact le_add_self.trans htot
        rw [edist_pathGraph] at hbox; exact_mod_cast hbox
      rw [mem_gridCoreCols] at hu_notCore
      have hu_colR : u.2.val = k - 4 ∨ u.2.val = k - 3 := by omega
      exact Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_g'0, hz.1, hu_colR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hz.1, hu_dist⟩⟩
    obtain ⟨TLeft, hTLeftS, hTLeft_cov, hTLeft_irred⟩ :=
      exists_irredundant_cover_subfinset BLeft cov SLeft hBLeft_cov
    obtain ⟨TRight, hTRightS, hTRight_cov, hTRight_irred⟩ :=
      exists_irredundant_cover_subfinset BRight cov SRight hBRight_cov
    let g'' : V × Fin k → ℕ := fun x ↦
      if x ∈ TLeft ∨ x ∈ TRight then f (stripEmbed V j₀ x) else g' x
    have hg''_sub : ∀ x, g'' x = 0 ∨ g'' x = f (stripEmbed V j₀ x) := by
      intro x; dsimp [g'']
      split_ifs
      · exact Or.inr rfl
      · exact hg'_sub x
    have hg''_eq_f_of_mem : ∀ {x}, (x ∈ TLeft ∨ x ∈ TRight) → g'' x = f (stripEmbed V j₀ x) := by
      intro x hx; dsimp [g'']
      simp only [hx, ↓reduceIte]
    have hg''_lim : IsLimitedBroadcast 2 g'' := by
      rw [isLimitedBroadcast_iff]; intro x
      rcases hg''_sub x with h0 | heq
      · omega
      · exact heq ▸ isLimitedBroadcast_iff.mp hf_lim (stripEmbed V j₀ x)
    have hg''_supp : ∀ x, 0 < g'' x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k := by
      intro x hx; dsimp [g''] at hx
      split_ifs at hx with hLR
      · rcases hLR with hxL | hxR
        · have hxSL := (Finset.mem_filter.mp (hTLeftS hxL)).2.2.2
          omega
        · have hxSR := (Finset.mem_filter.mp (hTRightS hxR)).2.2.2
          omega
      · exact hg'_supp x hx
    have hg''_ge_g' : ∀ x, g' x ≤ g'' x := by
      intro x; dsimp [g'']
      split_ifs with hLR
      · rcases hLR with hxL | hxR
        · have h0 := (Finset.mem_filter.mp (hTLeftS hxL)).2.1; omega
        · have h0 := (Finset.mem_filter.mp (hTRightS hxR)).2.1; omega
      · exact le_rfl
    have hSubcase : GridSubcaseExt G k g g'' := by
      rw [gridSubcaseExt_iff]
      refine ⟨hg''_lim, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; dsimp [g'']
        split_ifs with hLR
        · rcases hLR with hxL | hxR
          · have hmem := (Finset.mem_filter.mp (hTLeftS hxL)).2
            refine Or.inr ⟨hmem.1, ?_⟩
            rcases hmem.2.2 with h2 | h3
            · exact Or.inl h2
            · exact Or.inr (Or.inl h3)
          · have hmem := (Finset.mem_filter.mp (hTRightS hxR)).2
            refine Or.inr ⟨hmem.1, ?_⟩
            rcases hmem.2.2 with h4 | h3
            · exact Or.inr (Or.inr (Or.inl h4))
            · exact Or.inr (Or.inr (Or.inr h3))
        · exact Or.inl rfl
      · rw [broadcastDominates_iff]
        intro w hwCore
        by_cases hwR' : w ∈ R'
        · obtain ⟨u, hu⟩ := (mem_broadcastRange _ _ _).mp hwR'
          exact ⟨u, hu.mono_broadcast (hg''_ge_g' u)⟩
        · have hw_core := mem_gridCoreCols.mp hwCore
          rcases (show w.2.val = 4 ∨ w.2.val = 5 ∨
              (6 ≤ w.2.val ∧ w.2.val + 7 ≤ k) ∨ w.2.val = k - 6 ∨ w.2.val + 5 = k by omega) with
            hw4 | hw5 | hwIn | hw6 | hwR
          · have hwB : w ∈ BLeft := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw4, hwR'⟩
            rcases Finset.mem_biUnion.mp (hTLeft_cov hwB) with ⟨u, huT, hwcov⟩
            rw [Finset.mem_filter] at hwcov
            refine ⟨u, broadcastHears_iff.mpr ?_⟩
            rw [hg''_eq_f_of_mem (Or.inl huT)]
            exact ⟨hwcov.2.1, hwcov.2.2⟩
          · exfalso; apply hwR'
            have hw6 : (w.1, (⟨5, by omega⟩ : Fin k)) ∉ (G □ pathGraph k).broadcastRange g := by
              intro hwR
              apply hwR'
              have hw_eq : w = (w.1, (⟨5, by omega⟩ : Fin k)) := Prod.ext rfl (Fin.ext hw5)
              exact broadcastRange_mono_broadcast (G := G □ pathGraph k) hle_g' (hw_eq ▸ hwR)
            refine (mem_broadcastRange _ _ _).mpr ⟨(w.1, ⟨3, by omega⟩), ?_⟩
            rw [broadcastHears_iff]
            have hval : g' (w.1, ⟨3, by omega⟩) = 2 := by
              dsimp [g', gridNecessaryExt]
              split_ifs with h1
              · rfl
              · exact (h1 ⟨rfl, hw6⟩).elim
              · exact (h1 ⟨rfl, hw6⟩).elim
            refine ⟨by omega, ?_⟩
            rw [hval, edist_boxProd, SimpleGraph.edist_self, zero_add, edist_pathGraph]
            exact_mod_cast (by omega : Int.natAbs ((3 : ℤ) - (w.2.val : ℤ)) ≤ 2)
          · have hw_in : w ∈ gridInnerCols V k := mem_gridInnerCols.mpr hwIn
            obtain ⟨u, hu⟩ := broadcastDominates_iff.mp hdomInner w hw_in
            exact ⟨u, hu.mono_broadcast ((hle_g' u).trans (hg''_ge_g' u))⟩
          · exfalso; apply hwR'
            have hw6' :
                (w.1, (⟨k - 6, by omega⟩ : Fin k)) ∉ (G □ pathGraph k).broadcastRange g := by
              intro hwR
              apply hwR'
              have hw_eq : w = (w.1, (⟨k - 6, by omega⟩ : Fin k)) := Prod.ext rfl (Fin.ext hw6)
              exact broadcastRange_mono_broadcast (G := G □ pathGraph k) hle_g' (hw_eq ▸ hwR)
            refine (mem_broadcastRange _ _ _).mpr ⟨(w.1, ⟨k - 4, by omega⟩), ?_⟩
            rw [broadcastHears_iff]
            have hval : g' (w.1, ⟨k - 4, by omega⟩) = 2 := by
              dsimp [g', gridNecessaryExt]
              split_ifs with h1 h2
              · rfl
              · rfl
              · exact (h2 ⟨rfl, hw6'⟩).elim
            refine ⟨by omega, ?_⟩
            rw [hval, edist_boxProd, SimpleGraph.edist_self, zero_add, edist_pathGraph]
            exact_mod_cast (by omega : Int.natAbs (((k - 4 : ℕ) : ℤ) - (w.2.val : ℤ)) ≤ 2)
          · have hwB : w ∈ BRight := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwR, hwR'⟩
            rcases Finset.mem_biUnion.mp (hTRight_cov hwB) with ⟨u, huT, hwcov⟩
            rw [Finset.mem_filter] at hwcov
            refine ⟨u, broadcastHears_iff.mpr ?_⟩
            rw [hg''_eq_f_of_mem (Or.inr huT)]
            exact ⟨hwcov.2.1, hwcov.2.2⟩
      · exact not_gridForbiddenBroadcast_of_two_packing hk_le_n₀ j₀ hpack h21 hg''_sub
      · intro u hu v hv huv hsub
        have huT : u ∈ TLeft := by
          rcases hu with ⟨hu0, hupos, hu23⟩
          dsimp [g''] at hupos
          split_ifs at hupos with hLR
          · rcases hLR with huL | huR
            · exact huL
            · exfalso; have hmem := (Finset.mem_filter.mp (hTRightS huR)).2.2.2; omega
          · exact absurd hu0 (ne_of_gt hupos)
        have hvT : v ∈ TLeft := by
          rcases hv with ⟨hv0, hvpos, hv23⟩
          dsimp [g''] at hvpos
          split_ifs at hvpos with hLR
          · rcases hLR with hvL | hvR
            · exact hvL
            · exfalso; have hmem := (Finset.mem_filter.mp (hTRightS hvR)).2.2.2; omega
          · exact absurd hv0 (ne_of_gt hvpos)
        refine hTLeft_irred u huT v hvT huv fun w hw ↦ ?_
        rw [Finset.mem_inter] at hw
        have hw1 := Finset.mem_filter.mp hw.1
        have hw2 := Finset.mem_filter.mp hw.2
        have hw_mem : w ∈ {w : V × Fin k | w.2.val = 4 ∧ w ∉ R' ∧
            (G □ pathGraph k).BroadcastHears g'' u w} := by
          refine ⟨hw1.2.1, hw1.2.2, ?_⟩
          rw [broadcastHears_iff, hg''_eq_f_of_mem (Or.inl huT)]
          exact hw2.2
        rcases hsub hw_mem with ⟨-, -, hw_hears⟩
        rw [broadcastHears_iff, hg''_eq_f_of_mem (Or.inl hvT)] at hw_hears
        exact Finset.mem_inter.mpr ⟨hw.1, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_hears⟩⟩
      · intro u hu v hv huv hsub
        have huT : u ∈ TRight := by
          rcases hu with ⟨hu0, hupos, hu43⟩
          dsimp [g''] at hupos
          split_ifs at hupos with hLR
          · rcases hLR with huL | huR
            · exfalso; have hmem := (Finset.mem_filter.mp (hTLeftS huL)).2.2.2; omega
            · exact huR
          · exact absurd hu0 (ne_of_gt hupos)
        have hvT : v ∈ TRight := by
          rcases hv with ⟨hv0, hvpos, hv43⟩
          dsimp [g''] at hvpos
          split_ifs at hvpos with hLR
          · rcases hLR with hvL | hvR
            · exfalso; have hmem := (Finset.mem_filter.mp (hTLeftS hvL)).2.2.2; omega
            · exact hvR
          · exact absurd hv0 (ne_of_gt hvpos)
        refine hTRight_irred u huT v hvT huv fun w hw ↦ ?_
        rw [Finset.mem_inter] at hw
        have hw1 := Finset.mem_filter.mp hw.1
        have hw2 := Finset.mem_filter.mp hw.2
        have hw_mem : w ∈ {w : V × Fin k | w.2.val + 5 = k ∧ w ∉ R' ∧
            (G □ pathGraph k).BroadcastHears g'' u w} := by
          refine ⟨hw1.2.1, hw1.2.2, ?_⟩
          rw [broadcastHears_iff, hg''_eq_f_of_mem (Or.inr huT)]
          exact hw2.2
        rcases hsub hw_mem with ⟨-, -, hw_hears⟩
        rw [broadcastHears_iff, hg''_eq_f_of_mem (Or.inr hvT)] at hw_hears
        exact Finset.mem_inter.mpr ⟨hw.1, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_hears⟩⟩
    have hind := hsubcases g'' hSubcase
    have hrange := broadcastRange_stripPush_eq_image G hk_le_n₀ j₀ hg''_lim hg''_supp
    exact le_limitedBroadcastDomNum_of_gridInductiveArgument hn₀ hbase j₀ hf hopt hg''_sub
      hrange hind

end NecessaryAndSubcases

end Papers.arxiv_2110_08943
