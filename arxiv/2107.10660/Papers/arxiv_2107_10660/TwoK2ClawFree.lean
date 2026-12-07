module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hany Ibrahim, "Characterisations for split
   graphs and unbalanced split graphs" (source metadata: "Characterizations for split graphs and
   unbalanced split graphs"), arXiv:2107.10660v2, https://arxiv.org/abs/2107.10660. Original paper
   copyright (c) 2021 Hany Ibrahim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Papers.arxiv_2107_10660.SplitChar

/-!
# ($2K_2$, Claw)-Free Graphs with Independence Number at Least Three

Complete formalization of Section 3 (`splitGraphs.tex:433-582`) of Hany Ibrahim's
`arXiv:2107.10660v2`, including the cited Strong Perfect Graph Theorem characterization, the
Brause–Randerath–Schiermeyer–Vumar perfection theorem, and the edge-contraction proof under
standard Lean axioms that every finite connected ($2K_2$, claw)-free simple graph $G$ with
$\alpha(G) \ge 3$ is split.

## Main declarations

- **Contraction preservation and lifting claims**:
  `Papers.arxiv_2107_10660.claim5_2k2_claw`,
  `Papers.arxiv_2107_10660.claim6_2k2_claw`.
- **$C_6$-freeness and elementary $C_5$-freeness**:
  `Papers.arxiv_2107_10660.isEmpty_cycleGraph_six_of_isEmpty_twoK2`,
  `Papers.arxiv_2107_10660.isEmpty_cycleGraph_five_of_isEmpty_twoK2_claw_three_le_indepNum`,
  `Papers.arxiv_2107_10660.claim7_2k2_claw`.
- **$C_4$ neighborhood and independent-set exclusion claims**:
  `Papers.arxiv_2107_10660.claim8_2k2_claw`,
  `Papers.arxiv_2107_10660.claim9_2k2_claw`,
  `Papers.arxiv_2107_10660.claim10_2k2_claw`,
  `Papers.arxiv_2107_10660.claim11_2k2_claw`,
  `Papers.arxiv_2107_10660.claim12_2k2_claw`,
  `Papers.arxiv_2107_10660.claim13_2k2_claw`,
  `Papers.arxiv_2107_10660.claim14_2k2_claw`,
  `Papers.arxiv_2107_10660.claim15_2k2_claw`.
- **Strong Perfect Graph Theorem, splitness, and perfection theorems**:
  `Papers.arxiv_2107_10660.strongPerfectGraph_characterisation`,
  `Papers.arxiv_2107_10660.isSplit_of_isEmpty_twoK2_claw_three_le_indepNum`,
  `Papers.arxiv_2107_10660.isSplit_of_isEmpty_twoK2_isClawFree_three_le_indepNum`,
  `Papers.arxiv_2107_10660.isPerfect_of_isEmpty_twoK2_claw_three_le_indepNum`,
  `Papers.arxiv_2107_10660.isPerfect_of_isEmpty_twoK2_isClawFree_three_le_indepNum`.

## Source correspondence

- Theorem 10 (Strong Perfect Graph Theorem, `splitGraphs.tex:437-439`, citing
  Chudnovsky–Robertson–Seymour–Thomas 2006): `strongPerfectGraph_characterisation`.
- Claims 12.5–12.15 in the proof of Theorem 12 (`splitGraphs.tex:477-558`):
  `claim5_2k2_claw` through `claim15_2k2_claw` (together with elementary $C_6$-freeness
  `isEmpty_cycleGraph_six_of_isEmpty_twoK2` and elementary $C_5$-freeness
  `isEmpty_cycleGraph_five_of_isEmpty_twoK2_claw_three_le_indepNum` used in Claim 12.7).
- Theorem 12 (`splitGraphs.tex:446-448`):
  `isSplit_of_isEmpty_twoK2_claw_three_le_indepNum`,
  `isSplit_of_isEmpty_twoK2_isClawFree_three_le_indepNum`.
- Theorem 11 (`splitGraphs.tex:441-443`):
  `isPerfect_of_isEmpty_twoK2_claw_three_le_indepNum`,
  `isPerfect_of_isEmpty_twoK2_isClawFree_three_le_indepNum`.

## Formalization notes

None. Claims 12.7–12.15 are stated inside the proof of Theorem 12 under the standing hypothesis
that $G$ is connected (`G.Connected`), and Claim 12.10 tacitly takes `u` and `v` to be distinct
outside vertices (`u ≠ v`).
-/

public section

namespace Papers.arxiv_2107_10660

open SimpleGraph

/-! ### 1. Contraction Lifting Helpers and Claims 5–6 -/

section ContractionLifts

private lemma contractProj_right_eq_left {V : Type*} (u v : V) :
    contractProj s(u, v) v = contractProj s(u, v) u :=
  contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)

private lemma out_ne_left_of_ne_proj {V : Type*} {u v : V}
    {c : Quotient (edgeSetoid s(u, v))} (hc : c ≠ contractProj s(u, v) u) :
    c.out ≠ u :=
  fun h ↦ hc ((Quotient.out_eq c).symm.trans (congrArg (contractProj s(u, v)) h))

private lemma out_ne_right_of_ne_proj {V : Type*} {u v : V}
    {c : Quotient (edgeSetoid s(u, v))} (hc : c ≠ contractProj s(u, v) u) :
    c.out ≠ v :=
  fun h ↦ hc ((Quotient.out_eq c).symm.trans
    ((congrArg (contractProj s(u, v)) h).trans (contractProj_right_eq_left u v)))

private lemma eq_out_of_contractProj_eq {V : Type*} {u v z : V}
    {c : Quotient (edgeSetoid s(u, v))} (hc : c ≠ contractProj s(u, v) u)
    (hz : contractProj s(u, v) z = c) :
    z = c.out := by
  have hzc : contractProj s(u, v) z = contractProj s(u, v) c.out :=
    hz.trans (Quotient.out_eq c).symm
  rcases contractProj_eq_iff.mp hzc with h | hpair
  · exact h
  · rcases Sym2.eq_iff.mp hpair with ⟨_, hcv⟩ | ⟨_, hcu⟩
    · exact absurd hcv (out_ne_right_of_ne_proj hc)
    · exact absurd hcu (out_ne_left_of_ne_proj hc)

private lemma contractEdge_adj_out_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {c₁ c₂ : Quotient (edgeSetoid s(u, v))}
    (hc₁ : c₁ ≠ contractProj s(u, v) u) (hc₂ : c₂ ≠ contractProj s(u, v) u) :
    (G.contractEdge s(u, v)).Adj c₁ c₂ ↔ G.Adj c₁.out c₂.out := by
  rw [contractEdge_adj_iff]
  refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_,
    fun hadj ↦ ⟨fun h ↦ hadj.ne (congrArg Quotient.out h),
      c₁.out, c₂.out, hadj, Quotient.out_eq c₁, Quotient.out_eq c₂⟩⟩
  rwa [eq_out_of_contractProj_eq hc₁ hx, eq_out_of_contractProj_eq hc₂ hy] at hxy

private lemma contractEdge_adj_proj_out_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : Quotient (edgeSetoid s(u, v))} (hc : c ≠ contractProj s(u, v) u) :
    (G.contractEdge s(u, v)).Adj (contractProj s(u, v) u) c ↔ G.Adj u c.out ∨ G.Adj v c.out := by
  rw [contractEdge_adj_iff]
  refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_, fun h ↦ ⟨hc.symm, ?_⟩⟩
  · rw [eq_out_of_contractProj_eq hc hy] at hxy
    rcases contractProj_eq_iff.mp hx with rfl | hpair
    · exact Or.inl hxy
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inl hxy
      · exact Or.inr hxy
  · rcases h with hu_adj | hv_adj
    · exact ⟨u, c.out, hu_adj, rfl, Quotient.out_eq c⟩
    · exact ⟨v, c.out, hv_adj, contractProj_right_eq_left u v, Quotient.out_eq c⟩

private noncomputable def liftEmbeddingOfNotMemRange {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V} (g : H ↪g G.contractEdge s(u, v))
    (hnot : contractProj s(u, v) u ∉ Set.range g) :
    H ↪g G where
  toFun w := (g w).out
  inj' _ _ h := g.injective (Quotient.out_inj.mp h)
  map_rel_iff' {w₁ w₂} :=
    (contractEdge_adj_out_iff (fun h ↦ hnot ⟨w₁, h⟩) (fun h ↦ hnot ⟨w₂, h⟩)).symm.trans
      g.map_adj_iff

private def cycleShiftIso (n : ℕ) [NeZero n] (d : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := x + d
  invFun y := y - d
  left_inv x := add_sub_cancel_right x d
  right_inv y := sub_add_cancel y d
  map_rel_iff' {x y} := by
    change (cycleGraph n).Adj (x + d) (y + d) ↔ (cycleGraph n).Adj x y
    rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- If `G` is $2K_2$-free (`IsEmpty (twoK2Graph ↪g G)`), then every single-edge contraction
`G.contractEdge e` (`e ∈ G.edgeSet`) is also $2K_2$-free. -/
theorem claim5_2k2_claw {V : Type*} {G : SimpleGraph V}
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsEmpty (twoK2Graph ↪g G.contractEdge e) := by
  refine ⟨fun g ↦ ?_⟩
  induction e with | h u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  classical
  by_cases hmem : contractProj s(u, v) u ∈ Set.range g
  · obtain ⟨z, hz⟩ := hmem
    have hdisj_edge : ∀ {x y : Fin 2 ⊕ Fin 2},
        twoK2Graph.Adj x y → ¬ twoK2Graph.Adj z x → ¬ twoK2Graph.Adj z y →
        z ≠ x → z ≠ y → False := by
      intro x y hxy hzx hzy hnex hney
      have hgx : g x ≠ contractProj s(u, v) u := hz ▸ g.injective.ne hnex.symm
      have hgy : g y ≠ contractProj s(u, v) u := hz ▸ g.injective.ne hney.symm
      have hadj_xy : G.Adj (g x).out (g y).out :=
        (contractEdge_adj_out_iff hgx hgy).mp (g.map_adj_iff.mpr hxy)
      have hn_ux : ¬ (G.Adj u (g x).out ∨ G.Adj v (g x).out) := by
        rw [← contractEdge_adj_proj_out_iff hgx, ← hz]
        exact mt g.map_adj_iff.mp hzx
      have hn_uy : ¬ (G.Adj u (g y).out ∨ G.Adj v (g y).out) := by
        rw [← contractEdge_adj_proj_out_iff hgy, ← hz]
        exact mt g.map_adj_iff.mp hzy
      push Not at hn_ux hn_uy
      exact h2K2.false (twoK2EmbeddingOfEdges huv hadj_xy hn_ux.1 hn_uy.1 hn_ux.2 hn_uy.2)
    rcases z with i | j
    · exact hdisj_edge (x := .inr 0) (y := .inr 1) (by decide)
        (not_twoK2Graph_adj_inl_inr i 0) (not_twoK2Graph_adj_inl_inr i 1) (by simp) (by simp)
    · exact hdisj_edge (x := .inl 0) (y := .inl 1) (by decide)
        (not_twoK2Graph_adj_inr_inl j 0) (not_twoK2Graph_adj_inr_inl j 1) (by simp) (by simp)
  · exact h2K2.false (liftEmbeddingOfNotMemRange g hmem)

private lemma claim6_both_adj {V : Type*} {G : SimpleGraph V} {w₁ w₂ y₁ y₂ y₃ : V}
    (hw₁₂ : G.Adj w₁ w₂) (hw₁y₁ : G.Adj w₁ y₁) (hw₁y₃ : G.Adj w₁ y₃)
    (hy₁₂ : G.Adj y₁ y₂) (hy₂₃ : G.Adj y₂ y₃)
    (hn_w₁y₂ : ¬ G.Adj w₁ y₂) (hn_w₂y₂ : ¬ G.Adj w₂ y₂) (hn_y₁y₃ : ¬ G.Adj y₁ y₃)
    (hne_w₁y₂ : w₁ ≠ y₂) (hne_y₁y₃ : y₁ ≠ y₃)
    (hne_w₂y₁ : w₂ ≠ y₁) (hne_w₂y₂ : w₂ ≠ y₂) (hne_w₂y₃ : w₂ ≠ y₃) :
    ∃ f : cycleGraph 4 ↪g G,
      ∃ v ∉ Set.range f,
        (G.neighborSet v ∩ Set.range f).ncard = 1 ∨
          (∃ i : Fin 4, G.neighborSet v ∩ Set.range f = {f i, f (i + 1)}) ∨
          (G.neighborSet v ∩ Set.range f).ncard = 3 := by
  let f : cycleGraph 4 ↪g G :=
    cycleFourEmbeddingOfEdges hne_w₁y₂ hne_y₁y₃ hw₁y₁ hy₁₂ hy₂₃ hw₁y₃.symm hn_w₁y₂ hn_y₁y₃
  have hw₂_not : w₂ ∉ Set.range f := by
    rintro ⟨k, hk⟩
    fin_cases k
    exacts [hw₁₂.ne hk, hne_w₂y₁ hk.symm, hne_w₂y₂ hk.symm, hne_w₂y₃ hk.symm]
  refine ⟨f, w₂, hw₂_not, ?_⟩
  have hmem_iff : ∀ x : V, x ∈ G.neighborSet w₂ ∩ Set.range f ↔
      G.Adj w₂ x ∧ (x = f 0 ∨ x = f 1 ∨ x = f 2 ∨ x = f 3) := by
    intro x
    refine ⟨fun ⟨hadj, k, hk⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, hx⟩ ↦ ⟨hadj, ?_⟩⟩
    · subst hk; fin_cases k <;> simp
    · rcases hx with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  classical
  by_cases ha1 : G.Adj w₂ y₁ <;> by_cases ha3 : G.Adj w₂ y₃
  · have hset : G.neighborSet w₂ ∩ Set.range f = {f 0, f 1, f 3} := by
      ext x; rw [hmem_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hadj, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj hn_w₂y₂
        · exact Or.inr (Or.inr rfl)
      · rcases hx with rfl | rfl | rfl
        · exact ⟨hw₁₂.symm, Or.inl rfl⟩
        · exact ⟨ha1, Or.inr (Or.inl rfl)⟩
        · exact ⟨ha3, Or.inr (Or.inr (Or.inr rfl))⟩
    have hcard3 : ({f 0, f 1, f 3} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair (f.injective.ne (by decide))]
      rintro (h | h) <;> exact absurd (f.injective h) (by decide)
    exact Or.inr (Or.inr (hset ▸ hcard3))
  · refine Or.inr (Or.inl ⟨0, ?_⟩)
    ext x; rw [hmem_iff]
    change (G.Adj w₂ x ∧ (x = f 0 ∨ x = f 1 ∨ x = f 2 ∨ x = f 3)) ↔ x ∈ ({f 0, f 1} : Set V)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hadj, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hadj hn_w₂y₂
      · exact absurd hadj ha3
    · rcases hx with rfl | rfl
      · exact ⟨hw₁₂.symm, Or.inl rfl⟩
      · exact ⟨ha1, Or.inr (Or.inl rfl)⟩
  · refine Or.inr (Or.inl ⟨3, ?_⟩)
    ext x; rw [hmem_iff]
    change (G.Adj w₂ x ∧ (x = f 0 ∨ x = f 1 ∨ x = f 2 ∨ x = f 3)) ↔ x ∈ ({f 3, f 0} : Set V)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hadj, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj ha1
      · exact absurd hadj hn_w₂y₂
      · exact Or.inl rfl
    · rcases hx with rfl | rfl
      · exact ⟨ha3, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨hw₁₂.symm, Or.inl rfl⟩
  · have hset : G.neighborSet w₂ ∩ Set.range f = {f 0} := by
      ext x; rw [hmem_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hadj, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases hx with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hadj ha1
        · exact absurd hadj hn_w₂y₂
        · exact absurd hadj ha3
      · subst hx; exact ⟨hw₁₂.symm, Or.inl rfl⟩
    exact Or.inl (by rw [hset, Set.ncard_singleton])

/-- If an edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) contains an induced `cycleGraph 4`,
then `G` contains an induced `cycleGraph 4` or `cycleGraph 5`; furthermore, if `G` is $C_5$-free,
then `G` admits an induced `f : cycleGraph 4 ↪g G` such that either some vertex `v ∉ Set.range f`
has `1` neighbor, two adjacent neighbors, or `3` neighbors in `Set.range f`, or two adjacent
vertices lie outside `Set.range f`. -/
theorem claim6_2k2_claw {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hC4 : Nonempty (cycleGraph 4 ↪g G.contractEdge e)) :
    (Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (cycleGraph 5 ↪g G)) ∧
      (IsEmpty (cycleGraph 5 ↪g G) →
        ∃ f : cycleGraph 4 ↪g G,
          (∃ v ∉ Set.range f,
              (G.neighborSet v ∩ Set.range f).ncard = 1 ∨
                (∃ i : Fin 4, G.neighborSet v ∩ Set.range f = {f i, f (i + 1)}) ∨
                (G.neighborSet v ∩ Set.range f).ncard = 3) ∨
            (∃ u v : V, u ∉ Set.range f ∧ v ∉ Set.range f ∧ G.Adj u v)) := by
  suffices hmain : Nonempty (cycleGraph 5 ↪g G) ∨
      ∃ f : cycleGraph 4 ↪g G,
        (∃ v ∉ Set.range f,
            (G.neighborSet v ∩ Set.range f).ncard = 1 ∨
              (∃ i : Fin 4, G.neighborSet v ∩ Set.range f = {f i, f (i + 1)}) ∨
              (G.neighborSet v ∩ Set.range f).ncard = 3) ∨
          (∃ u v : V, u ∉ Set.range f ∧ v ∉ Set.range f ∧ G.Adj u v) by
    refine ⟨?_, fun hEmpty ↦ hmain.elim (fun ⟨f5⟩ ↦ (hEmpty.false f5).elim) id⟩
    exact hmain.elim Or.inr fun ⟨f4, _⟩ ↦ Or.inl ⟨f4⟩
  obtain ⟨g₀⟩ := hC4
  induction e with | h u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  classical
  by_cases hmem : contractProj s(u, v) u ∈ Set.range g₀
  · obtain ⟨k, hk⟩ := hmem
    let g : cycleGraph 4 ↪g G.contractEdge s(u, v) := g₀.comp (cycleShiftIso 4 k).toEmbedding
    have hg0 : g 0 = contractProj s(u, v) u := by
      change g₀ (0 + k) = contractProj s(u, v) u
      simpa using hk
    have hgi_ne : ∀ i : Fin 4, i ≠ 0 → g i ≠ contractProj s(u, v) u :=
      fun i hi h ↦ hi (g.injective (h.trans hg0.symm))
    have hg1 := hgi_ne 1 (by decide)
    have hg2 := hgi_ne 2 (by decide)
    have hg3 := hgi_ne 3 (by decide)
    let y₁ := (g 1).out; let y₂ := (g 2).out; let y₃ := (g 3).out
    have hy₁₂ : G.Adj y₁ y₂ :=
      (contractEdge_adj_out_iff hg1 hg2).mp (g.map_adj_iff.mpr (by decide))
    have hy₂₃ : G.Adj y₂ y₃ :=
      (contractEdge_adj_out_iff hg2 hg3).mp (g.map_adj_iff.mpr (by decide))
    have hn_y₁y₃ : ¬ G.Adj y₁ y₃ :=
      mt (contractEdge_adj_out_iff hg1 hg3).mpr (mt g.map_adj_iff.mp (by decide))
    have hne_y₁y₃ : y₁ ≠ y₃ :=
      fun h ↦ absurd (g.injective (Quotient.out_inj.mp h)) (by decide)
    have hadj_01 : G.Adj u y₁ ∨ G.Adj v y₁ :=
      (contractEdge_adj_proj_out_iff hg1).mp (hg0 ▸ g.map_adj_iff.mpr (by decide))
    have hadj_03 : G.Adj u y₃ ∨ G.Adj v y₃ :=
      (contractEdge_adj_proj_out_iff hg3).mp (hg0 ▸ g.map_adj_iff.mpr (by decide))
    have hn_02 : ¬ (G.Adj u y₂ ∨ G.Adj v y₂) := by
      rw [← contractEdge_adj_proj_out_iff hg2, ← hg0]
      exact mt g.map_adj_iff.mp (by decide)
    push Not at hn_02
    by_cases hu_both : G.Adj u y₁ ∧ G.Adj u y₃
    · obtain ⟨f, hf⟩ := claim6_both_adj huv hu_both.1 hu_both.2 hy₁₂ hy₂₃
        hn_02.1 hn_02.2 hn_y₁y₃
        (out_ne_left_of_ne_proj hg2).symm hne_y₁y₃
        (out_ne_right_of_ne_proj hg1).symm (out_ne_right_of_ne_proj hg2).symm
        (out_ne_right_of_ne_proj hg3).symm
      exact Or.inr ⟨f, Or.inl hf⟩
    · by_cases hv_both : G.Adj v y₁ ∧ G.Adj v y₃
      · obtain ⟨f, hf⟩ := claim6_both_adj huv.symm hv_both.1 hv_both.2 hy₁₂ hy₂₃
          hn_02.2 hn_02.1 hn_y₁y₃
          (out_ne_right_of_ne_proj hg2).symm hne_y₁y₃
          (out_ne_left_of_ne_proj hg1).symm (out_ne_left_of_ne_proj hg2).symm
          (out_ne_left_of_ne_proj hg3).symm
        exact Or.inr ⟨f, Or.inl hf⟩
      · by_cases huy₁ : G.Adj u y₁
        · have hn_uy₃ : ¬ G.Adj u y₃ := fun h ↦ hu_both ⟨huy₁, h⟩
          have hvy₃ : G.Adj v y₃ := hadj_03.resolve_left hn_uy₃
          have hn_vy₁ : ¬ G.Adj v y₁ := fun h ↦ hv_both ⟨h, hvy₃⟩
          exact Or.inl ⟨cycleFiveEmbeddingOfEdges huy₁ hy₁₂ hy₂₃ hvy₃.symm huv.symm
            hn_02.1 hn_uy₃ hn_y₁y₃ (fun h ↦ hn_vy₁ h.symm) (fun h ↦ hn_02.2 h.symm)⟩
        · have hvy₁ : G.Adj v y₁ := hadj_01.resolve_left huy₁
          have hn_vy₃ : ¬ G.Adj v y₃ := fun h ↦ hv_both ⟨hvy₁, h⟩
          have huy₃ : G.Adj u y₃ := hadj_03.resolve_right hn_vy₃
          exact Or.inl ⟨cycleFiveEmbeddingOfEdges hvy₁ hy₁₂ hy₂₃ huy₃.symm huv
            hn_02.2 hn_vy₃ hn_y₁y₃ (fun h ↦ huy₁ h.symm) (fun h ↦ hn_02.1 h.symm)⟩
  · let f : cycleGraph 4 ↪g G := liftEmbeddingOfNotMemRange g₀ hmem
    have hu_not : u ∉ Set.range f := fun ⟨i, hi⟩ ↦
      out_ne_left_of_ne_proj (fun h ↦ hmem ⟨i, h⟩) hi
    have hv_not : v ∉ Set.range f := fun ⟨i, hi⟩ ↦
      out_ne_right_of_ne_proj (fun h ↦ hmem ⟨i, h⟩) hi
    exact Or.inr ⟨f, Or.inr ⟨u, v, hu_not, hv_not, huv⟩⟩

end ContractionLifts

/-! ### 2. $C_6$-Freeness, Elementary $C_5$-Freeness, and Claim 7 -/

section CycleFiveAndSixFreeness

/-- Every $2K_2$-free simple graph is $C_6$-free (`IsEmpty (cycleGraph 6 ↪g G)`). -/
theorem isEmpty_cycleGraph_six_of_isEmpty_twoK2 {V : Type*} {G : SimpleGraph V}
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) : IsEmpty (cycleGraph 6 ↪g G) := by
  refine ⟨fun f ↦ h2K2.false (f.comp ?_)⟩
  exact twoK2EmbeddingOfEdges (G := cycleGraph 6) (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma walk_exists_adj_cycleFive {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 5 ↪g G) :
    ∀ {a b : V}, G.Walk a b →
      (a ∉ Set.range f ∧ ∀ i : Fin 5, ¬ G.Adj a (f i)) →
      ¬ (b ∉ Set.range f ∧ ∀ i : Fin 5, ¬ G.Adj b (f i)) →
      ∃ x w : V, x ∉ Set.range f ∧ (∀ i : Fin 5, ¬ G.Adj x (f i)) ∧
        w ∉ Set.range f ∧ G.Adj x w ∧ ∃ i : Fin 5, G.Adj w (f i)
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, .cons (v := m) hab q, ha, hb => by
    classical
    by_cases hm : m ∉ Set.range f ∧ ∀ i : Fin 5, ¬ G.Adj m (f i)
    · exact walk_exists_adj_cycleFive f q hm hb
    · have hm_not : m ∉ Set.range f := fun ⟨i, hi⟩ ↦ ha.2 i (hi ▸ hab)
      have hex : ∃ i : Fin 5, G.Adj m (f i) := by
        by_contra hnone; push Not at hnone; exact hm ⟨hm_not, hnone⟩
      exact ⟨a, m, ha.1, ha.2, hm_not, hab, hex⟩

private lemma exists_adj_cycleFive_of_notMem {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (f : cycleGraph 5 ↪g G)
    {x₀ : V} (hx₀ : x₀ ∉ Set.range f) :
    ∃ i : Fin 5, G.Adj x₀ (f i) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨p⟩ := hconn.preconnected x₀ (f 0)
  have hnb : ¬ (f 0 ∉ Set.range f ∧ ∀ i : Fin 5, ¬ G.Adj (f 0) (f i)) :=
    fun h ↦ h.1 ⟨0, rfl⟩
  obtain ⟨x, w, hx, hx_nadj, _, hxw, i, hwi⟩ :=
    walk_exists_adj_cycleFive f p ⟨hx₀, hnone⟩ hnb
  have hadj23 : G.Adj (f (i + 2)) (f (i + 3)) :=
    f.map_adj_iff.mpr (by fin_cases i <;> decide)
  have hn_i2 : ¬ G.Adj (f i) (f (i + 2)) :=
    mt f.map_adj_iff.mp (by fin_cases i <;> decide)
  have hn_i3 : ¬ G.Adj (f i) (f (i + 3)) :=
    mt f.map_adj_iff.mp (by fin_cases i <;> decide)
  classical
  by_cases hw2 : G.Adj w (f (i + 2))
  · exact hClaw.false (clawEmbeddingOfEdges (c := w) (x₁ := x) (x₂ := f i) (x₃ := f (i + 2))
      (fun h ↦ hx ⟨i, h.symm⟩) (fun h ↦ hx ⟨i + 2, h.symm⟩)
      (f.injective.ne (by fin_cases i <;> decide))
      hxw.symm hwi hw2 (hx_nadj i) (hx_nadj (i + 2)) hn_i2)
  · by_cases hw3 : G.Adj w (f (i + 3))
    · exact hClaw.false (clawEmbeddingOfEdges (c := w) (x₁ := x) (x₂ := f i) (x₃ := f (i + 3))
        (fun h ↦ hx ⟨i, h.symm⟩) (fun h ↦ hx ⟨i + 3, h.symm⟩)
        (f.injective.ne (by fin_cases i <;> decide))
        hxw.symm hwi hw3 (hx_nadj i) (hx_nadj (i + 3)) hn_i3)
    · exact h2K2.false (twoK2EmbeddingOfEdges hxw hadj23
        (hx_nadj (i + 2)) (hx_nadj (i + 3)) hw2 hw3)

private lemma fin5_at_most_one_false :
    ∀ p : Fin 5 → Bool,
      (∃ j : Fin 5, p j = true) →
      (∀ j : Fin 5, p j = true → p (j + 1) = true ∨ p (j + 4) = true) →
      (∀ j : Fin 5, p j = true → p (j + 2) = true ∨ p (j + 3) = true) →
      ∀ a b : Fin 5, p a = false → p b = false → a = b := by
  decide

private lemma eq_of_not_adj_cycleFive {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (f : cycleGraph 5 ↪g G)
    {x : V} (hx : x ∉ Set.range f) {a b : Fin 5}
    (ha : ¬ G.Adj x (f a)) (hb : ¬ G.Adj x (f b)) :
    a = b := by
  classical
  let p : Fin 5 → Bool := fun j ↦ decide (G.Adj x (f j))
  obtain ⟨j₀, hj₀⟩ := exists_adj_cycleFive_of_notMem hconn h2K2 hClaw f hx
  refine fin5_at_most_one_false p ⟨j₀, decide_eq_true hj₀⟩ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    a b (decide_eq_false ha) (decide_eq_false hb)
  · have hxj : G.Adj x (f j) := of_decide_eq_true hj
    by_contra hneither
    simp only [p, decide_eq_true_eq, not_or] at hneither
    exact hClaw.false (clawEmbeddingOfEdges (c := f j)
      (x₁ := f (j + 1)) (x₂ := f (j + 4)) (x₃ := x)
      (f.injective.ne (by fin_cases j <;> decide))
      (fun h ↦ hx ⟨j + 1, h⟩) (fun h ↦ hx ⟨j + 4, h⟩)
      (f.map_adj_iff.mpr (by fin_cases j <;> decide))
      (f.map_adj_iff.mpr (by fin_cases j <;> decide)) hxj.symm
      (mt f.map_adj_iff.mp (by fin_cases j <;> decide))
      (fun h ↦ hneither.1 h.symm) (fun h ↦ hneither.2 h.symm))
  · have hxj : G.Adj x (f j) := of_decide_eq_true hj
    by_contra hneither
    simp only [p, decide_eq_true_eq, not_or] at hneither
    exact h2K2.false (twoK2EmbeddingOfEdges hxj
      (f.map_adj_iff.mpr (by fin_cases j <;> decide))
      hneither.1 hneither.2
      (mt f.map_adj_iff.mp (by fin_cases j <;> decide))
      (mt f.map_adj_iff.mp (by fin_cases j <;> decide)))

private lemma exists_avoiding_miss_cycleFive {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (f : cycleGraph 5 ↪g G)
    {x : V} (hx : x ∉ Set.range f) :
    ∃ m : Fin 5, ∀ i : Fin 5, i ≠ m → G.Adj x (f i) := by
  classical
  by_cases hex : ∃ m : Fin 5, ¬ G.Adj x (f m)
  · obtain ⟨m, hm⟩ := hex
    exact ⟨m, fun i him ↦ by
      by_contra hni
      exact him (eq_of_not_adj_cycleFive hconn h2K2 hClaw f hx hni hm)⟩
  · push Not at hex
    exact ⟨0, fun i _ ↦ hex i⟩

/-- Every connected ($2K_2$, claw)-free simple graph `G` with $\alpha(G) \ge 3$ is $C_5$-free
(`IsEmpty (cycleGraph 5 ↪g G)`). -/
theorem isEmpty_cycleGraph_five_of_isEmpty_twoK2_claw_three_le_indepNum {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (hAlpha : 3 ≤ G.indepNum) :
    IsEmpty (cycleGraph 5 ↪g G) := by
  refine ⟨fun f ↦ ?_⟩
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hscard : 3 ≤ s.card := hs.card_eq.symm ▸ hAlpha
  obtain ⟨u, hu_s⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hs1 : 2 ≤ (s.erase u).card := by rw [Finset.card_erase_of_mem hu_s]; omega
  obtain ⟨v, hv_er, w, hw_er, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.erase u).card)
  have hv_s : v ∈ s := Finset.mem_of_mem_erase hv_er
  have hw_s : w ∈ s := Finset.mem_of_mem_erase hw_er
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv_er).symm
  have huw : u ≠ w := (Finset.ne_of_mem_erase hw_er).symm
  have hn_uv : ¬ G.Adj u v := hs.isIndepSet hu_s hv_s huv
  have hn_uw : ¬ G.Adj u w := hs.isIndepSet hu_s hw_s huw
  have hn_vw : ¬ G.Adj v w := hs.isIndepSet hv_s hw_s hvw
  have hnot_two_in : ∀ {x y z : V}, x ∉ Set.range f → y ∈ Set.range f → z ∈ Set.range f →
      y ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → False := by
    rintro x _ _ hx ⟨a, rfl⟩ ⟨b, rfl⟩ hyz hxy hxz
    exact hyz (congrArg f (eq_of_not_adj_cycleFive hconn h2K2 hClaw f hx hxy hxz))
  have hnot_one_in : ∀ {x y z : V}, x ∉ Set.range f → y ∉ Set.range f → z ∈ Set.range f →
      x ≠ y → ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False := by
    rintro x y _ hx hy ⟨a, rfl⟩ hxy hnxy hnxz hnyz
    obtain ⟨mx, hmx⟩ := exists_avoiding_miss_cycleFive hconn h2K2 hClaw f hx
    obtain ⟨my, hmy⟩ := exists_avoiding_miss_cycleFive hconn h2K2 hClaw f hy
    have hmx_a : mx = a := by by_contra h; exact hnxz (hmx a (Ne.symm h))
    have hmy_a : my = a := by by_contra h; exact hnyz (hmy a (Ne.symm h))
    have ha1 : a + 1 ≠ a := by fin_cases a <;> decide
    have hx1 : G.Adj x (f (a + 1)) := hmx (a + 1) (hmx_a ▸ ha1)
    have hy1 : G.Adj y (f (a + 1)) := hmy (a + 1) (hmy_a ▸ ha1)
    exact hClaw.false (clawEmbeddingOfEdges (c := f (a + 1)) (x₁ := f a) (x₂ := x) (x₃ := y)
      (fun h ↦ hx ⟨a, h⟩) (fun h ↦ hy ⟨a, h⟩) hxy
      (f.map_adj_iff.mpr (by fin_cases a <;> decide)) hx1.symm hy1.symm
      (fun h ↦ hnxz h.symm) (fun h ↦ hnyz h.symm) hnxy)
  by_cases hu : u ∈ Set.range f <;> by_cases hv : v ∈ Set.range f <;>
    by_cases hw : w ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    have hab : a ≠ b := fun h ↦ huv (congrArg f h)
    have hac : a ≠ c := fun h ↦ huw (congrArg f h)
    have hbc : b ≠ c := fun h ↦ hvw (congrArg f h)
    have hor : (cycleGraph 5).Adj a b ∨ (cycleGraph 5).Adj a c ∨ (cycleGraph 5).Adj b c :=
      (by decide : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
        (cycleGraph 5).Adj x y ∨ (cycleGraph 5).Adj x z ∨ (cycleGraph 5).Adj y z)
        a b c hab hac hbc
    rcases hor with h | h | h
    exacts [hn_uv (f.map_adj_iff.mpr h), hn_uw (f.map_adj_iff.mpr h),
      hn_vw (f.map_adj_iff.mpr h)]
  · exact hnot_two_in hw hu hv huv (fun h ↦ hn_uw h.symm) (fun h ↦ hn_vw h.symm)
  · exact hnot_two_in hv hu hw huw (fun h ↦ hn_uv h.symm) hn_vw
  · exact hnot_one_in hv hw hu hvw hn_vw (fun h ↦ hn_uv h.symm) (fun h ↦ hn_uw h.symm)
  · exact hnot_two_in hu hv hw hvw hn_uv hn_uw
  · exact hnot_one_in hu hw hv huw hn_uw hn_uv (fun h ↦ hn_vw h.symm)
  · exact hnot_one_in hu hv hw huv hn_uv hn_uw hn_vw
  · obtain ⟨mu, hmu⟩ := exists_avoiding_miss_cycleFive hconn h2K2 hClaw f hu
    obtain ⟨mv, hmv⟩ := exists_avoiding_miss_cycleFive hconn h2K2 hClaw f hv
    obtain ⟨mw, hmw⟩ := exists_avoiding_miss_cycleFive hconn h2K2 hClaw f hw
    obtain ⟨i, hiu, hiv, hiw⟩ : ∃ i : Fin 5, i ≠ mu ∧ i ≠ mv ∧ i ≠ mw :=
      (by decide : ∀ a b c : Fin 5, ∃ i : Fin 5, i ≠ a ∧ i ≠ b ∧ i ≠ c) mu mv mw
    exact hClaw.false (clawEmbeddingOfEdges (c := f i) (x₁ := u) (x₂ := v) (x₃ := w)
      huv huw hvw (hmu i hiu).symm (hmv i hiv).symm (hmw i hiw).symm hn_uv hn_uw hn_vw)

private lemma cycleFive_or_cycleSix_of_contractEdge {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hC5 : Nonempty (cycleGraph 5 ↪g G.contractEdge e)) :
    Nonempty (cycleGraph 5 ↪g G) ∨ Nonempty (cycleGraph 6 ↪g G) := by
  obtain ⟨g₀⟩ := hC5
  induction e with | h u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  classical
  by_cases hmem : contractProj s(u, v) u ∈ Set.range g₀
  · obtain ⟨k, hk⟩ := hmem
    let g : cycleGraph 5 ↪g G.contractEdge s(u, v) := g₀.comp (cycleShiftIso 5 k).toEmbedding
    have hg0 : g 0 = contractProj s(u, v) u := by
      change g₀ (0 + k) = contractProj s(u, v) u
      simpa using hk
    have hgi_ne : ∀ i : Fin 5, i ≠ 0 → g i ≠ contractProj s(u, v) u :=
      fun i hi h ↦ hi (g.injective (h.trans hg0.symm))
    have hg1 := hgi_ne 1 (by decide)
    have hg2 := hgi_ne 2 (by decide)
    have hg3 := hgi_ne 3 (by decide)
    have hg4 := hgi_ne 4 (by decide)
    let y₁ := (g 1).out; let y₂ := (g 2).out; let y₃ := (g 3).out; let y₄ := (g 4).out
    have hy₁₂ : G.Adj y₁ y₂ :=
      (contractEdge_adj_out_iff hg1 hg2).mp (g.map_adj_iff.mpr (by decide))
    have hy₂₃ : G.Adj y₂ y₃ :=
      (contractEdge_adj_out_iff hg2 hg3).mp (g.map_adj_iff.mpr (by decide))
    have hy₃₄ : G.Adj y₃ y₄ :=
      (contractEdge_adj_out_iff hg3 hg4).mp (g.map_adj_iff.mpr (by decide))
    have hn_y₁y₃ : ¬ G.Adj y₁ y₃ :=
      mt (contractEdge_adj_out_iff hg1 hg3).mpr (mt g.map_adj_iff.mp (by decide))
    have hn_y₁y₄ : ¬ G.Adj y₁ y₄ :=
      mt (contractEdge_adj_out_iff hg1 hg4).mpr (mt g.map_adj_iff.mp (by decide))
    have hn_y₂y₄ : ¬ G.Adj y₂ y₄ :=
      mt (contractEdge_adj_out_iff hg2 hg4).mpr (mt g.map_adj_iff.mp (by decide))
    have hadj_01 : G.Adj u y₁ ∨ G.Adj v y₁ :=
      (contractEdge_adj_proj_out_iff hg1).mp (hg0 ▸ g.map_adj_iff.mpr (by decide))
    have hadj_04 : G.Adj u y₄ ∨ G.Adj v y₄ :=
      (contractEdge_adj_proj_out_iff hg4).mp (hg0 ▸ g.map_adj_iff.mpr (by decide))
    have hn_02 : ¬ (G.Adj u y₂ ∨ G.Adj v y₂) := by
      rw [← contractEdge_adj_proj_out_iff hg2, ← hg0]
      exact mt g.map_adj_iff.mp (by decide)
    have hn_03 : ¬ (G.Adj u y₃ ∨ G.Adj v y₃) := by
      rw [← contractEdge_adj_proj_out_iff hg3, ← hg0]
      exact mt g.map_adj_iff.mp (by decide)
    push Not at hn_02 hn_03
    by_cases hu_both : G.Adj u y₁ ∧ G.Adj u y₄
    · exact Or.inl ⟨cycleFiveEmbeddingOfEdges hu_both.1 hy₁₂ hy₂₃ hy₃₄ hu_both.2.symm
        hn_02.1 hn_03.1 hn_y₁y₃ hn_y₁y₄ hn_y₂y₄⟩
    · by_cases hv_both : G.Adj v y₁ ∧ G.Adj v y₄
      · exact Or.inl ⟨cycleFiveEmbeddingOfEdges hv_both.1 hy₁₂ hy₂₃ hy₃₄ hv_both.2.symm
          hn_02.2 hn_03.2 hn_y₁y₃ hn_y₁y₄ hn_y₂y₄⟩
      · by_cases huy₁ : G.Adj u y₁
        · have hn_uy₄ : ¬ G.Adj u y₄ := fun h ↦ hu_both ⟨huy₁, h⟩
          have hvy₄ : G.Adj v y₄ := hadj_04.resolve_left hn_uy₄
          have hn_vy₁ : ¬ G.Adj v y₁ := fun h ↦ hv_both ⟨h, hvy₄⟩
          exact Or.inr ⟨cycleSixEmbeddingOfEdges huy₁ hy₁₂ hy₂₃ hy₃₄ hvy₄.symm huv.symm
            hn_02.1 hn_03.1 hn_uy₄ hn_y₁y₃ hn_y₁y₄ (fun h ↦ hn_vy₁ h.symm)
            hn_y₂y₄ (fun h ↦ hn_02.2 h.symm) (fun h ↦ hn_03.2 h.symm)⟩
        · have hvy₁ : G.Adj v y₁ := hadj_01.resolve_left huy₁
          have hn_vy₄ : ¬ G.Adj v y₄ := fun h ↦ hv_both ⟨hvy₁, h⟩
          have huy₄ : G.Adj u y₄ := hadj_04.resolve_right hn_vy₄
          exact Or.inr ⟨cycleSixEmbeddingOfEdges hvy₁ hy₁₂ hy₂₃ hy₃₄ huy₄.symm huv
            hn_02.2 hn_03.2 hn_vy₄ hn_y₁y₃ hn_y₁y₄ (fun h ↦ huy₁ h.symm)
            hn_y₂y₄ (fun h ↦ hn_02.1 h.symm) (fun h ↦ hn_03.1 h.symm)⟩
  · exact Or.inl ⟨liftEmbeddingOfNotMemRange g₀ hmem⟩

/-- If `G` is a connected ($2K_2$, claw)-free simple graph with $\alpha(G) \ge 3$, then every
single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is $C_5$-free. -/
theorem claim7_2k2_claw {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (hAlpha : 3 ≤ G.indepNum)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsEmpty (cycleGraph 5 ↪g G.contractEdge e) := by
  refine ⟨fun g ↦ ?_⟩
  rcases cycleFive_or_cycleSix_of_contractEdge he ⟨g⟩ with h5 | h6
  · obtain ⟨f5⟩ := h5
    exact (isEmpty_cycleGraph_five_of_isEmpty_twoK2_claw_three_le_indepNum
      hconn h2K2 hClaw hAlpha).false f5
  · obtain ⟨f6⟩ := h6
    exact (isEmpty_cycleGraph_six_of_isEmpty_twoK2 h2K2).false f6

end CycleFiveAndSixFreeness

/-! ### 3. $C_4$ Exclusion Claims (Claims 8–15) and Main Theorems (Theorems 10–12) -/

section CycleFourExclusionAndMainTheorems

private lemma ncard_range_cycleFour {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G) :
    (Set.range f).ncard = 4 := by
  rw [Set.ncard_range_of_injective f.injective, Nat.card_fin]

private lemma eq_adj_or_diag_of_ncard_two {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) {S : Set V} (hS : S ⊆ Set.range f) (hcard : S.ncard = 2) :
    (∃ i : Fin 4, S = {f i, f (i + 1)}) ∨ (∃ i : Fin 4, S = {f i, f (i + 2)}) := by
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hcard
  obtain ⟨a, rfl⟩ := hS (Set.mem_insert x {y})
  obtain ⟨b, rfl⟩ := hS (Set.mem_insert_of_mem (f a) rfl)
  have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
  have hcases : b = a + 1 ∨ a = b + 1 ∨ b = a + 2 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inl ⟨b, Set.pair_comm (f (b + 1)) (f b)⟩
  · exact Or.inr ⟨a, rfl⟩

/-- In a connected ($2K_2$, claw)-free simple graph `G`, the vertex set `Set.range f` of any
induced `f : cycleGraph 4 ↪g G` is a dominating set of `G`. -/
theorem claim8_2k2_claw {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) :
    G.IsDominatingSet (Set.range f) := by
  rw [G.isDominatingSet_iff]
  intro v hv
  by_contra hnone
  push Not at hnone
  obtain ⟨p⟩ := hconn.preconnected v (f 0)
  cases p with
  | nil => exact hv ⟨0, rfl⟩
  | @cons _ u _ hvu _ =>
    have hu_not : u ∉ Set.range f := fun hu ↦ hnone u hu hvu
    classical
    by_cases h02 : G.Adj u (f 0) ∧ G.Adj u (f 2)
    · exact hClaw.false (clawEmbeddingOfEdges (c := u) (x₁ := f 0) (x₂ := f 2) (x₃ := v)
        (f.injective.ne (by decide)) (fun h ↦ hv ⟨0, h⟩) (fun h ↦ hv ⟨2, h⟩)
        h02.1 h02.2 hvu.symm (mt f.map_adj_iff.mp (by decide))
        (fun h ↦ hnone (f 0) ⟨0, rfl⟩ h.symm) (fun h ↦ hnone (f 2) ⟨2, rfl⟩ h.symm))
    · by_cases h13 : G.Adj u (f 1) ∧ G.Adj u (f 3)
      · exact hClaw.false (clawEmbeddingOfEdges (c := u) (x₁ := f 1) (x₂ := f 3) (x₃ := v)
          (f.injective.ne (by decide)) (fun h ↦ hv ⟨1, h⟩) (fun h ↦ hv ⟨3, h⟩)
          h13.1 h13.2 hvu.symm (mt f.map_adj_iff.mp (by decide))
          (fun h ↦ hnone (f 1) ⟨1, rfl⟩ h.symm) (fun h ↦ hnone (f 3) ⟨3, rfl⟩ h.symm))
      · obtain ⟨i, hi_mem, hn_ui⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 2) ∧ ¬ G.Adj u (f i) := by
          by_cases hu0 : G.Adj u (f 0)
          · exact ⟨2, Or.inr rfl, fun hu2 ↦ h02 ⟨hu0, hu2⟩⟩
          · exact ⟨0, Or.inl rfl, hu0⟩
        obtain ⟨j, hj_mem, hn_uj⟩ : ∃ j : Fin 4, (j = 1 ∨ j = 3) ∧ ¬ G.Adj u (f j) := by
          by_cases hu1 : G.Adj u (f 1)
          · exact ⟨3, Or.inr rfl, fun hu3 ↦ h13 ⟨hu1, hu3⟩⟩
          · exact ⟨1, Or.inl rfl, hu1⟩
        have hadj_ij : G.Adj (f i) (f j) := by
          rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl <;>
            exact f.map_adj_iff.mpr (by decide)
        exact h2K2.false (twoK2EmbeddingOfEdges hvu hadj_ij
          (hnone (f i) ⟨i, rfl⟩) (hnone (f j) ⟨j, rfl⟩) hn_ui hn_uj)

/-- If `f : cycleGraph 4 ↪g G` and a vertex `v ∉ Set.range f` has `1` neighbor in `Set.range f` or
is adjacent to exactly two nonadjacent vertices `{f i, f (i + 2)}` in `Set.range f`, then `G` is
not claw-free. -/
theorem claim9_2k2_claw {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    {v : V} (hv : v ∉ Set.range f)
    (hN : (G.neighborSet v ∩ Set.range f).ncard = 1 ∨
      ∃ i : Fin 4, G.neighborSet v ∩ Set.range f = {f i, f (i + 2)}) :
    ¬ IsEmpty (clawGraph ↪g G) := by
  have hex : ∃ i : Fin 4, G.Adj v (f i) ∧ ¬ G.Adj v (f (i + 1)) ∧ ¬ G.Adj v (f (i + 3)) := by
    rcases hN with h1 | ⟨i, hi⟩
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      have hx_mem : x ∈ G.neighborSet v ∩ Set.range f := hx ▸ Set.mem_singleton x
      obtain ⟨i, rfl⟩ := hx_mem.2
      refine ⟨i, hx_mem.1, fun h1' ↦ ?_, fun h3' ↦ ?_⟩
      · have : f (i + 1) = f i := Set.mem_singleton_iff.mp (hx ▸ ⟨h1', ⟨i + 1, rfl⟩⟩)
        exact absurd (f.injective this) (by fin_cases i <;> decide)
      · have : f (i + 3) = f i := Set.mem_singleton_iff.mp (hx ▸ ⟨h3', ⟨i + 3, rfl⟩⟩)
        exact absurd (f.injective this) (by fin_cases i <;> decide)
    · have hmem_i : f i ∈ G.neighborSet v ∩ Set.range f :=
        hi ▸ Set.mem_insert (f i) {f (i + 2)}
      refine ⟨i, hmem_i.1, fun h1' ↦ ?_, fun h3' ↦ ?_⟩
      · rcases (hi ▸ ⟨h1', ⟨i + 1, rfl⟩⟩ : f (i + 1) ∈ ({f i, f (i + 2)} : Set V)) with h | h <;>
          exact absurd (f.injective h) (by fin_cases i <;> decide)
      · rcases (hi ▸ ⟨h3', ⟨i + 3, rfl⟩⟩ : f (i + 3) ∈ ({f i, f (i + 2)} : Set V)) with h | h <;>
          exact absurd (f.injective h) (by fin_cases i <;> decide)
  obtain ⟨i, hvi, hn1, hn3⟩ := hex
  exact not_isEmpty_iff.mpr ⟨clawEmbeddingOfEdges (c := f i)
    (x₁ := f (i + 1)) (x₂ := f (i + 3)) (x₃ := v)
    (f.injective.ne (by fin_cases i <;> decide))
    (fun h ↦ hv ⟨i + 1, h⟩) (fun h ↦ hv ⟨i + 3, h⟩)
    (f.map_adj_iff.mpr (by fin_cases i <;> decide))
    (f.map_adj_iff.mpr (by fin_cases i <;> decide)) hvi.symm
    (mt f.map_adj_iff.mp (by fin_cases i <;> decide))
    (fun h ↦ hn1 h.symm) (fun h ↦ hn3 h.symm)⟩

private lemma not_adj_of_pair_cycleFour {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) {x : V} {i k : Fin 4}
    (hxN : G.neighborSet x ∩ Set.range f = {f i, f (i + 1)})
    (hk0 : k ≠ i) (hk1 : k ≠ i + 1) :
    ¬ G.Adj x (f k) := fun hadj ↦ by
  rcases (hxN ▸ ⟨hadj, ⟨k, rfl⟩⟩ : f k ∈ ({f i, f (i + 1)} : Set V)) with h | h
  · exact hk0 (f.injective h)
  · exact hk1 (f.injective h)

/-- In a ($2K_2$, claw)-free simple graph `G` with `f : cycleGraph 4 ↪g G`, any two distinct
outside vertices `u, v ∉ Set.range f` that each have `2` neighbors in `Set.range f` are
adjacent. -/
theorem claim10_2k2_claw {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) (hClaw : IsEmpty (clawGraph ↪g G))
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hne : u ≠ v)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 2)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 2) :
    G.Adj u v := by
  by_contra hnuv
  obtain ⟨i, huN⟩ : ∃ i : Fin 4, G.neighborSet u ∩ Set.range f = {f i, f (i + 1)} :=
    (eq_adj_or_diag_of_ncard_two f Set.inter_subset_right hu_card).resolve_right
      fun hdiag ↦ claim9_2k2_claw f hu (Or.inr hdiag) hClaw
  obtain ⟨j, hvN⟩ : ∃ j : Fin 4, G.neighborSet v ∩ Set.range f = {f j, f (j + 1)} :=
    (eq_adj_or_diag_of_ncard_two f Set.inter_subset_right hv_card).resolve_right
      fun hdiag ↦ claim9_2k2_claw f hv (Or.inr hdiag) hClaw
  have hui : G.Adj u (f i) := (huN ▸ Set.mem_insert (f i) {f (i + 1)}).1
  have hui1 : G.Adj u (f (i + 1)) := (huN ▸ Set.mem_insert_of_mem (f i) rfl).1
  have hn_ui2 : ¬ G.Adj u (f (i + 2)) :=
    not_adj_of_pair_cycleFour f huN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hn_ui3 : ¬ G.Adj u (f (i + 3)) :=
    not_adj_of_pair_cycleFour f huN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hj_cases : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hj_cases with hj | hj | hj | hj <;> rw [hj] at hvN
  · have hvi : G.Adj v (f i) := (hvN ▸ Set.mem_insert (f i) {f (i + 1)}).1
    have hn_vi3 : ¬ G.Adj v (f (i + 3)) :=
      not_adj_of_pair_cycleFour f hvN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact hClaw.false (clawEmbeddingOfEdges (c := f i) (x₁ := f (i + 3)) (x₂ := u) (x₃ := v)
      (fun h ↦ hu ⟨i + 3, h⟩) (fun h ↦ hv ⟨i + 3, h⟩) hne
      (f.map_adj_iff.mpr (by fin_cases i <;> decide)) hui.symm hvi.symm
      (fun h ↦ hn_ui3 h.symm) (fun h ↦ hn_vi3 h.symm) hnuv)
  · have hvi2 : G.Adj v (f (i + 2)) := by
      have hmem : f ((i + 1) + 1) ∈ G.neighborSet v ∩ Set.range f :=
        hvN ▸ Set.mem_insert_of_mem (f (i + 1)) rfl
      simpa [add_assoc] using hmem.1
    have hn_vi : ¬ G.Adj v (f i) :=
      not_adj_of_pair_cycleFour f hvN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact h2K2.false (twoK2EmbeddingOfEdges hui hvi2
      hnuv hn_ui2 (fun h ↦ hn_vi h.symm) (mt f.map_adj_iff.mp (by fin_cases i <;> decide)))
  · have hvi2 : G.Adj v (f (i + 2)) := (hvN ▸ Set.mem_insert (f (i + 2)) {f ((i + 2) + 1)}).1
    have hn_vi : ¬ G.Adj v (f i) :=
      not_adj_of_pair_cycleFour f hvN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact h2K2.false (twoK2EmbeddingOfEdges hui hvi2
      hnuv hn_ui2 (fun h ↦ hn_vi h.symm) (mt f.map_adj_iff.mp (by fin_cases i <;> decide)))
  · have hvi3 : G.Adj v (f (i + 3)) := (hvN ▸ Set.mem_insert (f (i + 3)) {f ((i + 3) + 1)}).1
    have hn_vi1 : ¬ G.Adj v (f (i + 1)) :=
      not_adj_of_pair_cycleFour f hvN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact h2K2.false (twoK2EmbeddingOfEdges hui1 hvi3
      hnuv hn_ui3 (fun h ↦ hn_vi1 h.symm) (mt f.map_adj_iff.mp (by fin_cases i <;> decide)))

private lemma two_le_ncard_cycleFour_of_notMem {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) {x : V} (hx : x ∉ Set.range f) :
    2 ≤ (G.neighborSet x ∩ Set.range f).ncard ∧
      (G.neighborSet x ∩ Set.range f).ncard ≤ 4 := by
  have hdom := claim8_2k2_claw f hconn h2K2 hClaw
  obtain ⟨c, hc, hxc⟩ := (G.isDominatingSet_iff (Set.range f)).mp hdom x hx
  have hpos : 0 < (G.neighborSet x ∩ Set.range f).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hxc, hc⟩
  have hle4 : (G.neighborSet x ∩ Set.range f).ncard ≤ 4 := by
    have hle := Set.ncard_le_ncard
      (Set.inter_subset_right : G.neighborSet x ∩ Set.range f ⊆ Set.range f)
      (Set.finite_range f)
    rwa [ncard_range_cycleFour f] at hle
  have hne1 : (G.neighborSet x ∩ Set.range f).ncard ≠ 1 :=
    fun h1 ↦ claim9_2k2_claw f hx (Or.inl h1) hClaw
  omega

/-- In a finite connected ($2K_2$, claw)-free simple graph `G` with `f : cycleGraph 4 ↪g G`, every
independent set `S ⊆ V` of size at least `3` is disjoint from `Set.range f`
(`S ∩ Set.range f = ∅`). -/
theorem claim11_2k2_claw {V : Type*} [Finite V] {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) {S : Set V} (hS : G.IsIndepSet S)
    (hcard : 3 ≤ S.ncard) :
    S ∩ Set.range f = ∅ := by
  by_contra hne_empty
  have hne : (S ∩ Set.range f).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_empty
  have hpos : 0 < (S ∩ Set.range f).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hle2 : (S ∩ Set.range f).ncard ≤ 2 := by
    have h01 : (S ∩ {f 0, f 1}).ncard ≤ 1 := by
      by_contra! hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hgt
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
      · exact hxy rfl
      · exact hS hx.1 hy.1 hxy (f.map_adj_iff.mpr (by decide))
      · exact hS hx.1 hy.1 hxy (f.map_adj_iff.mpr (by decide))
      · exact hxy rfl
    have h23 : (S ∩ {f 2, f 3}).ncard ≤ 1 := by
      by_contra! hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hgt
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
      · exact hxy rfl
      · exact hS hx.1 hy.1 hxy (f.map_adj_iff.mpr (by decide))
      · exact hS hx.1 hy.1 hxy (f.map_adj_iff.mpr (by decide))
      · exact hxy rfl
    have hcov : S ∩ Set.range f ⊆ (S ∩ {f 0, f 1}) ∪ (S ∩ {f 2, f 3}) := by
      rintro z ⟨hzS, k, rfl⟩
      fin_cases k
      exacts [Or.inl ⟨hzS, Or.inl rfl⟩, Or.inl ⟨hzS, Or.inr rfl⟩,
        Or.inr ⟨hzS, Or.inl rfl⟩, Or.inr ⟨hzS, Or.inr rfl⟩]
    have hle := (Set.ncard_le_ncard hcov).trans (Set.ncard_union_le _ _)
    omega
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard S (Set.range f)
  have h12 : (S ∩ Set.range f).ncard = 1 ∨ (S ∩ Set.range f).ncard = 2 := by omega
  rcases h12 with hc1 | hc2
  · obtain ⟨p, hp_eq⟩ := Set.ncard_eq_one.mp hc1
    have hp_mem : p ∈ S ∩ Set.range f := hp_eq ▸ Set.mem_singleton p
    obtain ⟨i, rfl⟩ := hp_mem.2
    have hdiff2 : 2 ≤ (S \ Set.range f).ncard := by omega
    obtain ⟨u, ⟨huS, huC⟩, v, ⟨hvS, hvC⟩, huv⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (S \ Set.range f).ncard)
    have hnuv : ¬ G.Adj u v := hS huS hvS huv
    have hn_ufi : ¬ G.Adj u (f i) := hS huS hp_mem.1 fun h ↦ huC ⟨i, h.symm⟩
    have hn_vfi : ¬ G.Adj v (f i) := hS hvS hp_mem.1 fun h ↦ hvC ⟨i, h.symm⟩
    have hu_sub : G.neighborSet u ∩ Set.range f ⊆ {f (i + 1), f (i + 2), f (i + 3)} := by
      rintro _ ⟨hxu, k, rfl⟩
      have hki : k ≠ i := fun h ↦ hn_ufi (h ▸ hxu)
      have hk : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by
        fin_cases i <;> fin_cases k <;> first | exact absurd rfl hki | decide
      rcases hk with rfl | rfl | rfl <;> simp
    have hv_sub : G.neighborSet v ∩ Set.range f ⊆ {f (i + 1), f (i + 2), f (i + 3)} := by
      rintro _ ⟨hxv, k, rfl⟩
      have hki : k ≠ i := fun h ↦ hn_vfi (h ▸ hxv)
      have hk : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by
        fin_cases i <;> fin_cases k <;> first | exact absurd rfl hki | decide
      rcases hk with rfl | rfl | rfl <;> simp
    have h3card : ({f (i + 1), f (i + 2), f (i + 3)} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair (f.injective.ne (by fin_cases i <;> decide))]
      rintro (h | h) <;> exact absurd (f.injective h) (by fin_cases i <;> decide)
    have hu_le3 : (G.neighborSet u ∩ Set.range f).ncard ≤ 3 :=
      h3card ▸ Set.ncard_le_ncard hu_sub
    have hv_le3 : (G.neighborSet v ∩ Set.range f).ncard ≤ 3 :=
      h3card ▸ Set.ncard_le_ncard hv_sub
    have ⟨hu_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw huC
    have ⟨hv_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw hvC
    have hnot_both2 : ¬ ((G.neighborSet u ∩ Set.range f).ncard = 2 ∧
        (G.neighborSet v ∩ Set.range f).ncard = 2) :=
      fun ⟨hu2, hv2⟩ ↦ hnuv (claim10_2k2_claw f h2K2 hClaw huC hvC huv hu2 hv2)
    have hor3 : (G.neighborSet u ∩ Set.range f).ncard = 3 ∨
        (G.neighborSet v ∩ Set.range f).ncard = 3 := by omega
    have hclaw_of_3 : ∀ {x y : V}, x ∉ Set.range f → y ∉ Set.range f → x ≠ y → ¬ G.Adj x y →
        ¬ G.Adj x (f i) → ¬ G.Adj y (f i) →
        G.neighborSet x ∩ Set.range f ⊆ {f (i + 1), f (i + 2), f (i + 3)} →
        G.neighborSet y ∩ Set.range f ⊆ {f (i + 1), f (i + 2), f (i + 3)} →
        (G.neighborSet x ∩ Set.range f).ncard = 3 →
        2 ≤ (G.neighborSet y ∩ Set.range f).ncard → False := by
      intro x y hxC hyC hxy hnxy hnxfi hnyfi hx_sub hy_sub hx3 hy2
      have hx_eq : G.neighborSet x ∩ Set.range f = {f (i + 1), f (i + 2), f (i + 3)} :=
        Set.eq_of_subset_of_ncard_le hx_sub (by rw [hx3, h3card])
      have hx1 : G.Adj x (f (i + 1)) := (hx_eq ▸ Set.mem_insert _ _).1
      have hx3' : G.Adj x (f (i + 3)) :=
        (hx_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)).1
      have hy_13 : G.Adj y (f (i + 1)) ∨ G.Adj y (f (i + 3)) := by
        by_contra hneither; push Not at hneither
        have hsub1 : G.neighborSet y ∩ Set.range f ⊆ {f (i + 2)} := by
          intro z hz
          rcases hy_sub hz with rfl | rfl | rfl
          · exact absurd hz.1 hneither.1
          · rfl
          · exact absurd hz.1 hneither.2
        have hle1 : (G.neighborSet y ∩ Set.range f).ncard ≤ 1 :=
          Set.ncard_singleton (f (i + 2)) ▸ Set.ncard_le_ncard hsub1
        omega
      rcases hy_13 with hy1 | hy3'
      · exact hClaw.false (clawEmbeddingOfEdges (c := f (i + 1)) (x₁ := f i) (x₂ := x) (x₃ := y)
          (fun h ↦ hxC ⟨i, h⟩) (fun h ↦ hyC ⟨i, h⟩) hxy
          (f.map_adj_iff.mpr (by fin_cases i <;> decide)) hx1.symm hy1.symm
          (fun h ↦ hnxfi h.symm) (fun h ↦ hnyfi h.symm) hnxy)
      · exact hClaw.false (clawEmbeddingOfEdges (c := f (i + 3)) (x₁ := f i) (x₂ := x) (x₃ := y)
          (fun h ↦ hxC ⟨i, h⟩) (fun h ↦ hyC ⟨i, h⟩) hxy
          (f.map_adj_iff.mpr (by fin_cases i <;> decide)) hx3'.symm hy3'.symm
          (fun h ↦ hnxfi h.symm) (fun h ↦ hnyfi h.symm) hnxy)
    rcases hor3 with hu3 | hv3
    · exact hclaw_of_3 huC hvC huv hnuv hn_ufi hn_vfi hu_sub hv_sub hu3 hv_ge2
    · exact hclaw_of_3 hvC huC huv.symm (fun h ↦ hnuv h.symm) hn_vfi hn_ufi hv_sub hu_sub
        hv3 hu_ge2
  · obtain ⟨i, hi_eq⟩ : ∃ i : Fin 4, S ∩ Set.range f = {f i, f (i + 2)} := by
      rcases eq_adj_or_diag_of_ncard_two f Set.inter_subset_right hc2 with ⟨i, hadj_eq⟩ | hdiag
      · have hfi : f i ∈ S := (hadj_eq ▸ Set.mem_insert (f i) {f (i + 1)}).1
        have hfi1 : f (i + 1) ∈ S := (hadj_eq ▸ Set.mem_insert_of_mem (f i) rfl).1
        exact absurd (f.map_adj_iff.mpr (by fin_cases i <;> decide))
          (hS hfi hfi1 (f.injective.ne (by fin_cases i <;> decide)))
      · exact hdiag
    have hfi_S : f i ∈ S := (hi_eq ▸ Set.mem_insert (f i) {f (i + 2)}).1
    have hfi2_S : f (i + 2) ∈ S := (hi_eq ▸ Set.mem_insert_of_mem (f i) rfl).1
    obtain ⟨v, hvS, hvC⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (by omega : 0 < (S \ Set.range f).ncard)
    have hn_v0 : ¬ G.Adj v (f i) := hS hvS hfi_S fun h ↦ hvC ⟨i, h.symm⟩
    have hn_v2 : ¬ G.Adj v (f (i + 2)) := hS hvS hfi2_S fun h ↦ hvC ⟨i + 2, h.symm⟩
    have hv_sub : G.neighborSet v ∩ Set.range f ⊆ {f (i + 1), f (i + 3)} := by
      rintro _ ⟨hxv, k, rfl⟩
      have hki : k ≠ i := fun h ↦ hn_v0 (h ▸ hxv)
      have hki2 : k ≠ i + 2 := fun h ↦ hn_v2 (h ▸ hxv)
      have hk : k = i + 1 ∨ k = i + 3 := by
        fin_cases i <;> fin_cases k <;>
          first | exact absurd rfl hki | exact absurd rfl hki2 | decide
      rcases hk with rfl | rfl <;> simp
    have h2card : ({f (i + 1), f (i + 3)} : Set V).ncard = 2 :=
      Set.ncard_pair (f.injective.ne (by fin_cases i <;> decide))
    have ⟨hv_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw hvC
    have hv_le2 : (G.neighborSet v ∩ Set.range f).ncard ≤ 2 :=
      h2card ▸ Set.ncard_le_ncard hv_sub
    have hv_eq : G.neighborSet v ∩ Set.range f = {f (i + 1), f ((i + 1) + 2)} := by
      have heq := Set.eq_of_subset_of_ncard_le hv_sub (by omega)
      have h3 : i + 3 = (i + 1) + 2 := by fin_cases i <;> decide
      rwa [h3] at heq
    exact claim9_2k2_claw f hvC (Or.inr ⟨i + 1, hv_eq⟩) hClaw

private lemma exists_two_other_outside_of_mem {V : Type*} [Finite V] {C S : Set V} {v : V}
    (hdisj : S ∩ C = ∅) (hcard : 3 ≤ S.ncard) (hvS : v ∈ S) (hvC : v ∉ C) :
    ∃ u w : V, u ∈ S ∧ u ∉ C ∧ w ∈ S ∧ w ∉ C ∧ u ≠ v ∧ w ≠ v ∧ u ≠ w := by
  have hdiff_eq : S \ C = S := sdiff_eq_left.mpr (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
  have hv_mem : v ∈ S \ C := ⟨hvS, hvC⟩
  have h1 : 1 < ((S \ C) \ {v}).ncard := by
    have hadd := Set.ncard_sdiff_singleton_add_one hv_mem (Set.toFinite _)
    have hsc : (S \ C).ncard = S.ncard := congrArg Set.ncard hdiff_eq
    omega
  obtain ⟨u, ⟨⟨huS, huC⟩, huv⟩, w, ⟨⟨hwS, hwC⟩, hwv⟩, huw⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp h1
  exact ⟨u, w, huS, huC, hwS, hwC, Set.notMem_singleton_iff.mp huv,
    Set.notMem_singleton_iff.mp hwv, huw⟩

private lemma adj_or_adj_of_three_le_ncard_cycleFour {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) {x : V} (hx3 : 3 ≤ (G.neighborSet x ∩ Set.range f).ncard)
    {a b : Fin 4} (hab : a ≠ b) :
    G.Adj x (f a) ∨ G.Adj x (f b) := by
  by_contra hneither
  push Not at hneither
  have hsub : ({f a, f b} : Set V) ⊆ Set.range f \ (G.neighborSet x ∩ Set.range f) := by
    rintro _ (rfl | rfl)
    · exact ⟨⟨a, rfl⟩, fun h ↦ hneither.1 h.1⟩
    · exact ⟨⟨b, rfl⟩, fun h ↦ hneither.2 h.1⟩
  have h2 : 2 ≤ (Set.range f \ (G.neighborSet x ∩ Set.range f)).ncard :=
    Set.ncard_pair (f.injective.ne hab) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hadd := Set.ncard_sdiff_add_ncard_of_subset
    (s := G.neighborSet x ∩ Set.range f) (t := Set.range f)
    Set.inter_subset_right (Set.finite_range f)
  have h4 := ncard_range_cycleFour f
  omega

/-- In a finite connected ($2K_2$, claw)-free simple graph `G` with `f : cycleGraph 4 ↪g G`, if
`v ∉ Set.range f` has `2` neighbors in `Set.range f`, then `v` belongs to no independent set
`S ⊆ V` of size at least `3`. -/
theorem claim12_2k2_claw {V : Type*} [Finite V] {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) {v : V} (hv : v ∉ Set.range f)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 2)
    {S : Set V} (hS : G.IsIndepSet S) (hcard : 3 ≤ S.ncard) :
    v ∉ S := by
  intro hvS
  obtain ⟨i, hvN⟩ : ∃ i : Fin 4, G.neighborSet v ∩ Set.range f = {f i, f (i + 1)} :=
    (eq_adj_or_diag_of_ncard_two f Set.inter_subset_right hv_card).resolve_right
      fun hdiag ↦ claim9_2k2_claw f hv (Or.inr hdiag) hClaw
  have hvi : G.Adj v (f i) := (hvN ▸ Set.mem_insert (f i) {f (i + 1)}).1
  have hvi1 : G.Adj v (f (i + 1)) := (hvN ▸ Set.mem_insert_of_mem (f i) rfl).1
  have hn_vi2 : ¬ G.Adj v (f (i + 2)) :=
    not_adj_of_pair_cycleFour f hvN (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hdisj := claim11_2k2_claw f hconn h2K2 hClaw hS hcard
  obtain ⟨u, w, huS, huC, hwS, hwC, huv, hwv, huw⟩ :=
    exists_two_other_outside_of_mem hdisj hcard hvS hv
  have hnuv : ¬ G.Adj u v := hS huS hvS huv
  have hnwv : ¬ G.Adj w v := hS hwS hvS hwv
  have hnuw : ¬ G.Adj u w := hS huS hwS huw
  have ⟨hu_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw huC
  have ⟨hw_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw hwC
  have hu_ne2 : (G.neighborSet u ∩ Set.range f).ncard ≠ 2 :=
    fun hu2 ↦ hnuv (claim10_2k2_claw f h2K2 hClaw huC hv huv hu2 hv_card)
  have hw_ne2 : (G.neighborSet w ∩ Set.range f).ncard ≠ 2 :=
    fun hw2 ↦ hnwv (claim10_2k2_claw f h2K2 hClaw hwC hv hwv hw2 hv_card)
  have hu3 : 3 ≤ (G.neighborSet u ∩ Set.range f).ncard := by omega
  have hw3 : 3 ≤ (G.neighborSet w ∩ Set.range f).ncard := by omega
  have hu01 : G.Adj u (f i) ∨ G.Adj u (f (i + 1)) :=
    adj_or_adj_of_three_le_ncard_cycleFour f hu3 (by fin_cases i <;> decide)
  have hw01 : G.Adj w (f i) ∨ G.Adj w (f (i + 1)) :=
    adj_or_adj_of_three_le_ncard_cycleFour f hw3 (by fin_cases i <;> decide)
  rcases hu01 with hui | hui1 <;> rcases hw01 with hwi | hwi1
  · exact hClaw.false (clawEmbeddingOfEdges (c := f i) (x₁ := v) (x₂ := u) (x₃ := w)
      huv.symm hwv.symm huw hvi.symm hui.symm hwi.symm
      (fun h ↦ hnuv h.symm) (fun h ↦ hnwv h.symm) hnuw)
  · by_cases hn_wi : G.Adj w (f i)
    · exact hClaw.false (clawEmbeddingOfEdges (c := f i) (x₁ := v) (x₂ := u) (x₃ := w)
        huv.symm hwv.symm huw hvi.symm hui.symm hn_wi.symm
        (fun h ↦ hnuv h.symm) (fun h ↦ hnwv h.symm) hnuw)
    · have hwi2 : G.Adj w (f (i + 2)) :=
        (adj_or_adj_of_three_le_ncard_cycleFour f hw3 (by fin_cases i <;> decide)).resolve_left
          hn_wi
      exact h2K2.false (twoK2EmbeddingOfEdges hvi hwi2
        (fun h ↦ hnwv h.symm) hn_vi2 (fun h ↦ hn_wi h.symm)
        (mt f.map_adj_iff.mp (by fin_cases i <;> decide)))
  · by_cases hn_ui : G.Adj u (f i)
    · exact hClaw.false (clawEmbeddingOfEdges (c := f i) (x₁ := v) (x₂ := u) (x₃ := w)
        huv.symm hwv.symm huw hvi.symm hn_ui.symm hwi.symm
        (fun h ↦ hnuv h.symm) (fun h ↦ hnwv h.symm) hnuw)
    · have hui2 : G.Adj u (f (i + 2)) :=
        (adj_or_adj_of_three_le_ncard_cycleFour f hu3 (by fin_cases i <;> decide)).resolve_left
          hn_ui
      exact h2K2.false (twoK2EmbeddingOfEdges hvi hui2
        (fun h ↦ hnuv h.symm) hn_vi2 (fun h ↦ hn_ui h.symm)
        (mt f.map_adj_iff.mp (by fin_cases i <;> decide)))
  · exact hClaw.false (clawEmbeddingOfEdges (c := f (i + 1)) (x₁ := v) (x₂ := u) (x₃ := w)
      huv.symm hwv.symm huw hvi1.symm hui1.symm hwi1.symm
      (fun h ↦ hnuv h.symm) (fun h ↦ hnwv h.symm) hnuw)

private lemma exists_common_neighbor_of_three_le {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) {v u w : V}
    (hv3 : 3 ≤ (G.neighborSet v ∩ Set.range f).ncard)
    (hu3 : 3 ≤ (G.neighborSet u ∩ Set.range f).ncard)
    (hw3 : 3 ≤ (G.neighborSet w ∩ Set.range f).ncard) :
    ∃ k : Fin 4, G.Adj v (f k) ∧ G.Adj u (f k) ∧ G.Adj w (f k) := by
  have hex_miss : ∀ {x : V}, 3 ≤ (G.neighborSet x ∩ Set.range f).ncard →
      ∃ m : Fin 4, ∀ k : Fin 4, k ≠ m → G.Adj x (f k) := by
    intro x hx3
    classical
    by_cases hex : ∃ m : Fin 4, ¬ G.Adj x (f m)
    · obtain ⟨m, hm⟩ := hex
      refine ⟨m, fun k hkm ↦ ?_⟩
      exact (adj_or_adj_of_three_le_ncard_cycleFour f hx3 hkm).resolve_right hm
    · push Not at hex
      exact ⟨0, fun k _ ↦ hex k⟩
  obtain ⟨mv, hmv⟩ := hex_miss hv3
  obtain ⟨mu, hmu⟩ := hex_miss hu3
  obtain ⟨mw, hmw⟩ := hex_miss hw3
  obtain ⟨k, hkv, hku, hkw⟩ : ∃ k : Fin 4, k ≠ mv ∧ k ≠ mu ∧ k ≠ mw :=
    (by decide : ∀ a b c : Fin 4, ∃ k : Fin 4, k ≠ a ∧ k ≠ b ∧ k ≠ c) mv mu mw
  exact ⟨k, hmv k hkv, hmu k hku, hmw k hkw⟩

/-- In a finite connected ($2K_2$, claw)-free simple graph `G` with `f : cycleGraph 4 ↪g G`, if
`v ∉ Set.range f` has `3` neighbors in `Set.range f`, then `v` belongs to no independent set
`S ⊆ V` of size at least `3`. -/
theorem claim13_2k2_claw {V : Type*} [Finite V] {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) {v : V} (hv : v ∉ Set.range f)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 3)
    {S : Set V} (hS : G.IsIndepSet S) (hcard : 3 ≤ S.ncard) :
    v ∉ S := by
  intro hvS
  have hdisj := claim11_2k2_claw f hconn h2K2 hClaw hS hcard
  obtain ⟨u, w, huS, huC, hwS, hwC, huv, hwv, huw⟩ :=
    exists_two_other_outside_of_mem hdisj hcard hvS hv
  have ⟨hu_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw huC
  have ⟨hw_ge2, _⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw hwC
  have hu_ne2 : (G.neighborSet u ∩ Set.range f).ncard ≠ 2 :=
    fun hu2 ↦ claim12_2k2_claw f hconn h2K2 hClaw huC hu2 hS hcard huS
  have hw_ne2 : (G.neighborSet w ∩ Set.range f).ncard ≠ 2 :=
    fun hw2 ↦ claim12_2k2_claw f hconn h2K2 hClaw hwC hw2 hS hcard hwS
  obtain ⟨k, hvk, huk, hwk⟩ :=
    exists_common_neighbor_of_three_le f (v := v) (u := u) (w := w)
      (by omega) (by omega) (by omega)
  exact hClaw.false (clawEmbeddingOfEdges (c := f k) (x₁ := v) (x₂ := u) (x₃ := w)
    huv.symm hwv.symm huw hvk.symm huk.symm hwk.symm
    (hS hvS huS huv.symm) (hS hvS hwS hwv.symm) (hS huS hwS huw))

/-- In a finite connected ($2K_2$, claw)-free simple graph `G` with `f : cycleGraph 4 ↪g G`, if
`v ∉ Set.range f` has `4` neighbors in `Set.range f`, then `v` belongs to no independent set
`S ⊆ V` of size at least `3`. -/
theorem claim14_2k2_claw {V : Type*} [Finite V] {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) {v : V} (hv : v ∉ Set.range f)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 4)
    {S : Set V} (hS : G.IsIndepSet S) (hcard : 3 ≤ S.ncard) :
    v ∉ S := by
  intro hvS
  have hdisj := claim11_2k2_claw f hconn h2K2 hClaw hS hcard
  obtain ⟨u, w, huS, huC, hwS, hwC, huv, hwv, huw⟩ :=
    exists_two_other_outside_of_mem hdisj hcard hvS hv
  have ⟨hu_ge2, hu_le4⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw huC
  have ⟨hw_ge2, hw_le4⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw hwC
  have hu_ne2 : (G.neighborSet u ∩ Set.range f).ncard ≠ 2 :=
    fun hu2 ↦ claim12_2k2_claw f hconn h2K2 hClaw huC hu2 hS hcard huS
  have hw_ne2 : (G.neighborSet w ∩ Set.range f).ncard ≠ 2 :=
    fun hw2 ↦ claim12_2k2_claw f hconn h2K2 hClaw hwC hw2 hS hcard hwS
  have hu_ne3 : (G.neighborSet u ∩ Set.range f).ncard ≠ 3 :=
    fun hu3 ↦ claim13_2k2_claw f hconn h2K2 hClaw huC hu3 hS hcard huS
  have hw_ne3 : (G.neighborSet w ∩ Set.range f).ncard ≠ 3 :=
    fun hw3 ↦ claim13_2k2_claw f hconn h2K2 hClaw hwC hw3 hS hcard hwS
  obtain ⟨k, hvk, huk, hwk⟩ :=
    exists_common_neighbor_of_three_le f (v := v) (u := u) (w := w)
      (by omega) (by omega) (by omega)
  exact hClaw.false (clawEmbeddingOfEdges (c := f k) (x₁ := v) (x₂ := u) (x₃ := w)
    huv.symm hwv.symm huw hvk.symm huk.symm hwk.symm
    (hS hvS huS huv.symm) (hS hvS hwS hwv.symm) (hS huS hwS huw))

/-- If `G` is a finite connected ($2K_2$, claw)-free simple graph with $\alpha(G) \ge 3$, then
every single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is $C_4$-free. -/
theorem claim15_2k2_claw {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (hAlpha : 3 ≤ G.indepNum)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsEmpty (cycleGraph 4 ↪g G.contractEdge e) := by
  refine ⟨fun g ↦ ?_⟩
  have hC5_free :=
    isEmpty_cycleGraph_five_of_isEmpty_twoK2_claw_three_le_indepNum hconn h2K2 hClaw hAlpha
  obtain ⟨f, _⟩ := (claim6_2k2_claw he ⟨g⟩).2 hC5_free
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let S : Set V := (s : Set V)
  have hS : G.IsIndepSet S := hs.isIndepSet
  have hcard : 3 ≤ S.ncard := by
    rw [Set.ncard_coe_finset, hs.card_eq]
    exact hAlpha
  obtain ⟨v, hvS⟩ := (Set.ncard_pos (Set.toFinite S)).mp (by omega : 0 < S.ncard)
  have hdisj := claim11_2k2_claw f hconn h2K2 hClaw hS hcard
  have hvC : v ∉ Set.range f := fun hvC ↦
    Set.notMem_empty v (hdisj ▸ ⟨hvS, hvC⟩)
  have ⟨hv_ge2, hv_le4⟩ := two_le_ncard_cycleFour_of_notMem f hconn h2K2 hClaw hvC
  have hv_ne2 : (G.neighborSet v ∩ Set.range f).ncard ≠ 2 :=
    fun hv2 ↦ claim12_2k2_claw f hconn h2K2 hClaw hvC hv2 hS hcard hvS
  have hv_ne3 : (G.neighborSet v ∩ Set.range f).ncard ≠ 3 :=
    fun hv3 ↦ claim13_2k2_claw f hconn h2K2 hClaw hvC hv3 hS hcard hvS
  have hv_ne4 : (G.neighborSet v ∩ Set.range f).ncard ≠ 4 :=
    fun hv4 ↦ claim14_2k2_claw f hconn h2K2 hClaw hvC hv4 hS hcard hvS
  omega

/-- **Strong Perfect Graph Theorem** (Chudnovsky–Robertson–Seymour–Thomas): a simple graph `G` is
perfect (`G.IsPerfect`) if and only if it is Berge (`PaperLib.SimpleGraph.IsBerge G`), i.e.,
neither `G` nor its complement `Gᶜ` contains an odd hole
(`¬ PaperLib.SimpleGraph.HasOddHole G ∧ ¬ PaperLib.SimpleGraph.HasOddHole Gᶜ`). -/
theorem strongPerfectGraph_characterisation {V : Type*} {G : SimpleGraph V} :
    G.IsPerfect ↔ ¬ PaperLib.SimpleGraph.HasOddHole G ∧ ¬ PaperLib.SimpleGraph.HasOddHole Gᶜ :=
  PaperLib.SimpleGraph.isPerfect_iff_isBerge.trans PaperLib.SimpleGraph.isBerge_iff

/-- Every finite connected ($2K_2$, claw)-free simple graph `G` with $\alpha(G) \ge 3$ is a split
graph. -/
theorem isSplit_of_isEmpty_twoK2_claw_three_le_indepNum {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (hAlpha : 3 ≤ G.indepNum) :
    G.IsSplit := by
  have hnotFig1 : ¬ IsFigureOneGraph G :=
    not_isFigureOneGraph_of_isEmpty_twoK2_claw_three_le_indepNum h2K2 hClaw hAlpha
  rw [isSplit_iff_forall_contractEdge_isSplit hconn hnotFig1]
  intro e he
  exact foldesHammer_characterisation.mpr
    ⟨claim5_2k2_claw h2K2 he,
      claim7_2k2_claw hconn h2K2 hClaw hAlpha he,
      claim15_2k2_claw hconn h2K2 hClaw hAlpha he⟩

/-- Every finite connected $2K_2$-free, `IsClawFree` simple graph `G` with $\alpha(G) \ge 3$ is a
split graph. -/
theorem isSplit_of_isEmpty_twoK2_isClawFree_three_le_indepNum {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : G.IsClawFree) (hAlpha : 3 ≤ G.indepNum) :
    G.IsSplit :=
  isSplit_of_isEmpty_twoK2_claw_three_le_indepNum hconn h2K2
    ((isEmpty_clawGraph_embedding_iff_isClawFree G).mpr hClaw) hAlpha

/-- Every finite connected ($2K_2$, claw)-free simple graph `G` with $\alpha(G) \ge 3$ is
Berge-perfect (`G.IsPerfect`). -/
theorem isPerfect_of_isEmpty_twoK2_claw_three_le_indepNum {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (hAlpha : 3 ≤ G.indepNum) :
    G.IsPerfect :=
  (isSplit_of_isEmpty_twoK2_claw_three_le_indepNum hconn h2K2 hClaw hAlpha).isPerfect

/-- Every finite connected $2K_2$-free, `IsClawFree` simple graph `G` with $\alpha(G) \ge 3$ is
Berge-perfect (`G.IsPerfect`). -/
theorem isPerfect_of_isEmpty_twoK2_isClawFree_three_le_indepNum {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : G.IsClawFree) (hAlpha : 3 ≤ G.indepNum) :
    G.IsPerfect :=
  (isSplit_of_isEmpty_twoK2_isClawFree_three_le_indepNum hconn h2K2 hClaw hAlpha).isPerfect

end CycleFourExclusionAndMainTheorems

end Papers.arxiv_2107_10660
