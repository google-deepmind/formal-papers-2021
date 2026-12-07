module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Arash Beikmohammadi, Sandi
   Klavžar, Nazanin Movarraei, "On the chromatic vertex stability number of graphs",
   arXiv:2108.12994 (arXiv:2108.12994v2), https://arxiv.org/abs/2108.12994, DOI:
   https://doi.org/10.1016/j.ejc.2021.103504. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12994.StabilizingClaims

import Papers.arxiv_2108_12994.CriticalDegree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Extremal Coloring Selection and Odd-Cycle Kempe Switching

Extremal `(Δ(G) - 1)`-coloring existence maximizing the alternating component size among
minimum-cardinality color classes, together with the Kempe color-switching argument on odd-cycle
reinserted components $H_u \cong C_{2r+1}$ at $\Delta(G) = 3$, formalizing Subcase 2.2 in Section 2
of Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, and Nazanin Movarraei, *On the chromatic
vertex stability number of graphs* (`arXiv:2108.12994v2`).

## Main declarations

- **Extremal coloring selection**: `exists_min_colorClass_max_alternatingComponent`.
- **Odd-cycle Kempe switch contradiction**:
  `false_of_isRegularOfDegree_two_of_iso_cycleGraph_odd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 2:
- Extremal choice of `(c', i₀)` minimizing `|C'_1|` and maximizing `|V(P)|` (`main.tex` lines
  207–208 and 295): `exists_min_colorClass_max_alternatingComponent`.
- Subcase 2.2 and `\label{fig:delta}` (`main.tex` lines 236–295):
  `false_of_isRegularOfDegree_two_of_iso_cycleGraph_odd`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

/-! ### 1. Extremal Coloring Selection -/

section ExtremalColoring

/-- When `G - S` is `(G.maxDegree - 1)`-colorable and `2 ≤ G.maxDegree`, there exists a proper
`(G.maxDegree - 1)`-coloring `c'` of `G - S` and a color `i₀` that minimizes the color-class
cardinality `{z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard` across all colorings and colors, and among
all pairs attaining that minimum color-class cardinality maximizes
`(alternatingComponentSet G (S : Set V) c' i₀ u).ncard`. -/
theorem exists_min_colorClass_max_alternatingComponent
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : 2 ≤ G.maxDegree)
    (hcol : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1)) (u : V) :
    ∃ (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      (i₀ : Fin (G.maxDegree - 1)),
      (∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
        (j : Fin (G.maxDegree - 1)),
        {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard ≤ {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard) ∧
      (∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
        (j : Fin (G.maxDegree - 1)),
        {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard = {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard →
        (alternatingComponentSet G (S : Set V) c'' j u).ncard ≤
          (alternatingComponentSet G (S : Set V) c' i₀ u).ncard) := by
  obtain ⟨c₀⟩ := hcol
  let j₀ : Fin (G.maxDegree - 1) := ⟨0, by omega⟩
  let M : Set ℕ := {m : ℕ | ∃ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (j : Fin (G.maxDegree - 1)), {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard = m}
  have hM_ne : M.Nonempty := ⟨{z : ↥((S : Set V)ᶜ) | c₀ z = j₀}.ncard, c₀, j₀, rfl⟩
  set m₀ := sInf M
  obtain ⟨c₁, j₁, hc₁⟩ := Nat.sInf_mem hM_ne
  have hm₀_le : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      (j : Fin (G.maxDegree - 1)), m₀ ≤ {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard :=
    fun c'' j ↦ Nat.sInf_le ⟨c'', j, rfl⟩
  let K : Set ℕ := {k : ℕ | ∃ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (j : Fin (G.maxDegree - 1)), {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard = m₀ ∧
      (alternatingComponentSet G (S : Set V) c'' j u).ncard = k}
  have hK_ne : K.Nonempty := ⟨_, c₁, j₁, hc₁, rfl⟩
  have hK_bdd : BddAbove K := ⟨(Set.univ : Set V).ncard, fun k ⟨_, _, _, hk⟩ ↦
    hk ▸ Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ⟩
  obtain ⟨c', i₀, hc'm, hc'K⟩ := Nat.sSup_mem hK_ne hK_bdd
  exact ⟨c', i₀, fun c'' j ↦ hc'm ▸ hm₀_le c'' j,
    fun c'' j hEq ↦ hc'K ▸ le_csSup hK_bdd ⟨c'', j, hEq.trans hc'm, rfl⟩⟩

end ExtremalColoring

/-! ### 2. Kempe Switching on Odd-Cycle Reinserted Components -/

section KempeCycleSwitch

private lemma exists_other_color_of_eq_two {k : ℕ} (hk : k = 2) (i₀ : Fin k) :
    ∃ i₁ : Fin k, i₁ ≠ i₀ ∧ ∀ c : Fin k, c = i₀ ∨ c = i₁ := by
  have hi₀ : i₀.val < 2 := hk ▸ i₀.isLt
  refine ⟨⟨1 - i₀.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
    fun c ↦ ?_⟩
  have hc : c.val < 2 := hk ▸ c.isLt
  exact if h0 : c.val = i₀.val then Or.inl (Fin.ext h0) else Or.inr (Fin.ext (by dsimp; omega))

private lemma sub_one_ne_add_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    j - 1 ≠ j + 1 := fun hEq ↦ by
  have hv := congrArg Fin.val (add_left_cancel
    (show j + (1 + 1) = j + 0 by rw [← add_assoc, ← hEq, sub_add_cancel, add_zero]))
  rw [Fin.val_add, Fin.val_one' n, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt hn] at hv
  omega

private lemma connected_induce_compl_singleton_cycleGraph {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    ((cycleGraph n).induce ({a}ᶜ : Set (Fin n))).Connected := by
  have instNeZero : NeZero n := ⟨by omega⟩
  have hstep_ne : ∀ (m : ℕ) (hm : m < n - 1), a + 1 + (⟨m, by omega⟩ : Fin n) ≠ a :=
    fun m hm hEq ↦ by
      have h0 : ((1 : Fin n) + ⟨m, by omega⟩) = 0 := by
        have := congrArg (· - a) hEq; simpa [add_assoc, add_sub_cancel_left] using this
      have hval := congrArg Fin.val h0
      rw [Fin.val_add, Fin.val_one' n, Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + m < n)] at hval
      omega
  have h0_ne : a + 1 ≠ a := by
    simpa [show (⟨0, by omega⟩ : Fin n) = 0 from rfl] using hstep_ne 0 (by omega)
  have hreach_nat : ∀ (m : ℕ) (hm : m < n - 1),
      ((cycleGraph n).induce ({a}ᶜ : Set (Fin n))).Reachable
        ⟨a + 1, h0_ne⟩ ⟨a + 1 + ⟨m, by omega⟩, hstep_ne m hm⟩ := by
    intro m; induction m with
    | zero =>
      intro hm; convert Reachable.refl _ using 1
      exact Subtype.ext (by simp [show (⟨0, by omega⟩ : Fin n) = 0 from rfl])
    | succ m ih =>
      intro hm
      have hsucc : (⟨m + 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ + 1 := Fin.ext <| by
        rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : m + 1 < n)]
      have hadj : ((cycleGraph n).induce ({a}ᶜ : Set (Fin n))).Adj
          ⟨a + 1 + ⟨m, by omega⟩, hstep_ne m (by omega)⟩
          ⟨a + 1 + ⟨m + 1, by omega⟩, hstep_ne (m + 1) hm⟩ := by
        change (cycleGraph n).Adj (a + 1 + ⟨m, by omega⟩) (a + 1 + ⟨m + 1, by omega⟩)
        rw [hsucc, ← add_assoc]; exact TauCeti.cycleGraph_adj_add_one hn (a + 1 + ⟨m, by omega⟩)
      exact (ih (by omega)).trans (Adj.reachable hadj)
  have hreach_all : ∀ x : ↥({a}ᶜ : Set (Fin n)),
      ((cycleGraph n).induce ({a}ᶜ : Set (Fin n))).Reachable ⟨a + 1, h0_ne⟩ x := by
    intro ⟨j, hj⟩; set d : Fin n := j - (a + 1)
    have hd_lt : d.val < n - 1 := by
      by_contra hge
      have hd1 : d + 1 = 0 := Fin.ext <| by
        rw [Fin.val_add, show d.val = n - 1 by have := d.isLt; omega, Fin.val_one' n, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      have hj_eq : j = a := by
        rw [show j = a + 1 + d by simp [d], add_assoc a 1 d, add_comm (1 : Fin n) d, hd1, add_zero]
      exact hj hj_eq
    convert hreach_nat d.val hd_lt using 1
    exact Subtype.ext (show j = a + 1 + (⟨d.val, by omega⟩ : Fin n) by simp [d])
  have instNonempty : Nonempty ↥({a}ᶜ : Set (Fin n)) := ⟨⟨a + 1, h0_ne⟩⟩
  exact Connected.mk fun x y ↦ (hreach_all x).symm.trans (hreach_all y)

private lemma connected_induce_sdiff_singleton_of_isRegularOfDegree_two
    {V : Type*} {G : SimpleGraph V} {P : Set V} [Fintype ↥P] [DecidableRel (G.induce P).Adj]
    (hconn : (G.induce P).Connected) (hreg : (G.induce P).IsRegularOfDegree 2)
    {x : V} (hx : x ∈ P) : (G.induce (P \ {x})).Connected := by
  obtain ⟨hn3, ⟨e⟩⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
  let a : Fin (Fintype.card ↥P) := e ⟨x, hx⟩
  let φ : (cycleGraph (Fintype.card ↥P)).induce ({a}ᶜ : Set (Fin (Fintype.card ↥P))) ≃g
      G.induce (P \ {x}) :=
    { toFun := fun k ↦ ⟨(e.symm k.1).1, ⟨(e.symm k.1).2, fun hEq ↦ k.2 <| by
        have hk : e.symm k.1 = ⟨x, hx⟩ := Subtype.ext hEq; simp [a, ← hk]⟩⟩
      invFun := fun z ↦ ⟨e ⟨z.1, z.2.1⟩, fun hEq ↦ z.2.2 (congrArg Subtype.val (e.injective hEq))⟩
      left_inv := fun k ↦ Subtype.ext (e.apply_symm_apply k.1)
      right_inv := fun z ↦ Subtype.ext
        (congrArg (Subtype.val : ↥P → V) (e.symm_apply_apply ⟨z.1, z.2.1⟩))
      map_rel_iff' := fun {k₁ k₂} ↦ e.symm.map_rel_iff' }
  exact (connected_induce_compl_singleton_cycleGraph hn3 a).map φ.toHom φ.surjective

private lemma exists_two_adj_of_degree_induce_eq_two
    {V : Type*} {G : SimpleGraph V} {A : Set V} {z : ↥A}
    {inst : Fintype ((G.induce A).neighborSet z)} (hdeg : (G.induce A).degree z = 2) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj z.1 a ∧ G.Adj z.1 b ∧
      ∀ y ∈ A, G.Adj z.1 y → y = a ∨ y = b := by
  let instDecEq : DecidableEq ↥A := Classical.decEq ↥A
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg
  obtain ⟨p, q, hpq, hfin⟩ := hdeg
  have hp : G.Adj z.1 p.1 := (mem_neighborFinset (G.induce A) z p).mp (hfin ▸ by simp)
  have hq : G.Adj z.1 q.1 := (mem_neighborFinset (G.induce A) z q).mp (hfin ▸ by simp)
  refine ⟨p.1, p.2, q.1, q.2, Subtype.coe_ne_coe.mpr hpq, hp, hq, fun y hy hzy ↦ ?_⟩
  rcases Finset.mem_insert.mp (hfin ▸ (mem_neighborFinset (G.induce A) z ⟨y, hy⟩).mpr hzy) with
    h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))

private lemma neighborSet_eq_triple {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg3 : G.maxDegree = 3) {w a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwc : G.Adj w c) : G.neighborSet w = {a, b, c} := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet w := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hbc]) (Set.toFinite _), Set.ncard_singleton]
  exact (Set.eq_of_subset_of_ncard_le hsub
    ((ncard_neighborSet G w).trans_le ((G.degree_le_maxDegree w).trans (hdeg3 ▸ hcard.symm.le)))
    (Set.toFinite _)).symm

private lemma inter_reinsertComponentSet_eq_pair
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V}
    (heq : G.maxDegree = 3) (hu : u ∈ S)
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1))
    {xStar : ↥((S : Set V)ᶜ)} (hux : G.Adj u xStar.1) (hx_col : c' xStar = i₀)
    (hx_uniq : ∀ z : ↥((S : Set V)ᶜ), G.Adj u z.1 ∧ c' z = i₀ → z = xStar)
    [Fintype ↥(alternatingComponentSet G (S : Set V) c' i₀ u)]
    (hregP : (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).IsRegularOfDegree 2)
    {m : ℕ} (hm : 3 ≤ m)
    (e : G.induce (reinsertComponentSet G (S : Set V) u) ≃g cycleGraph m) :
    alternatingComponentSet G (S : Set V) c' i₀ u ∩ reinsertComponentSet G (S : Set V) u =
      {u, xStar.1} := by
  set Pset := alternatingComponentSet G (S : Set V) c' i₀ u
  set Hu := reinsertComponentSet G (S : Set V) u
  have hxP : xStar.1 ∈ Pset := mem_alternatingComponentSet_of_adj
    (self_mem_alternatingComponentSet hu) (mem_alternatingUnionSet_of_color_eq hx_col) hux
  have hxHu : xStar.1 ∈ Hu := adj_compl_mem_reinsertComponentSet xStar.2 hux
  ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hwP, hwHu⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne; push Not at hne; obtain ⟨hwu, hwx⟩ := hne
    have hwS : w ∈ (S : Set V)ᶜ := (reinsertComponentSet_subset G (S : Set V) u hwHu).resolve_right
      hwu
    have hw_col : c' ⟨w, hwS⟩ = i₀ := color_eq_of_mem_alternatingUnionSet_of_notMem
      (alternatingComponentSet_subset G (S : Set V) c' i₀ u hwP) hwS
    have hnadj_uw : ¬ G.Adj u w := fun huw ↦
      hwx (congrArg Subtype.val (hx_uniq ⟨w, hwS⟩ ⟨huw, hw_col⟩))
    have instNeZero : NeZero m := ⟨by omega⟩
    let j : Fin m := e ⟨w, hwHu⟩
    have hadj_j : ∀ {k : Fin m}, (cycleGraph m).Adj j k → G.Adj w (e.symm k).1 := fun {k} hcyc ↦ by
      have hw_eq : (e.symm j).1 = w :=
        congrArg (Subtype.val : ↥Hu → V) (e.symm_apply_apply ⟨w, hwHu⟩)
      exact hw_eq ▸ (show (G.induce Hu).Adj (e.symm j) (e.symm k) from
        e.symm.map_rel_iff'.mpr hcyc)
    let p₁ : V := (e.symm (j - 1)).1; let p₂ : V := (e.symm (j + 1)).1
    have hwp₁ : G.Adj w p₁ :=
      hadj_j (by simpa using (TauCeti.cycleGraph_adj_add_one hm (j - 1)).symm)
    have hwp₂ : G.Adj w p₂ := hadj_j (TauCeti.cycleGraph_adj_add_one hm j)
    have hp₁₂ : p₁ ≠ p₂ := fun hEq ↦ sub_one_ne_add_one_fin hm j <| by
      simpa using congrArg e (Subtype.ext hEq : e.symm (j - 1) = e.symm (j + 1))
    have hp₁S : p₁ ∈ (S : Set V)ᶜ :=
      (reinsertComponentSet_subset G (S : Set V) u (e.symm (j - 1)).2).resolve_right
        fun hEq ↦ hnadj_uw ((show p₁ = u from Set.mem_singleton_iff.mp hEq) ▸ hwp₁).symm
    have hp₂S : p₂ ∈ (S : Set V)ᶜ :=
      (reinsertComponentSet_subset G (S : Set V) u (e.symm (j + 1)).2).resolve_right
        fun hEq ↦ hnadj_uw ((show p₂ = u from Set.mem_singleton_iff.mp hEq) ▸ hwp₂).symm
    obtain ⟨s₁, hs₁P, s₂, hs₂P, hs₁₂, hws₁, hws₂, -⟩ :=
      exists_two_adj_of_degree_induce_eq_two (hregP ⟨w, hwP⟩)
    have hs_in_S : ∀ {s : V}, s ∈ Pset → G.Adj w s → s ∈ S := fun {s} hsP hws ↦ by
      by_contra hsS
      exact c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj ⟨w, hwS⟩ ⟨s, hsS⟩ from hws)
        (hw_col.trans (color_eq_of_mem_alternatingUnionSet_of_notMem
          (alternatingComponentSet_subset G (S : Set V) c' i₀ u hsP) hsS).symm)
    have hs₁S : s₁ ∈ S := hs_in_S hs₁P hws₁; have hs₂S : s₂ ∈ S := hs_in_S hs₂P hws₂
    have hQ_sub : ({s₁, s₂, p₁, p₂} : Set V) ⊆ G.neighborSet w := by
      rintro z (rfl | rfl | rfl | rfl) <;> assumption
    have hQ_card : ({s₁, s₂, p₁, p₂} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hs₁₂, show s₁ ≠ p₁ from fun h ↦ hp₁S (h ▸ hs₁S),
            show s₁ ≠ p₂ from fun h ↦ hp₂S (h ▸ hs₁S)]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [show s₂ ≠ p₁ from fun h ↦ hp₁S (h ▸ hs₂S),
            show s₂ ≠ p₂ from fun h ↦ hp₂S (h ▸ hs₂S)]) (Set.toFinite _),
        Set.ncard_pair hp₁₂]
    have hle := (Set.ncard_le_ncard hQ_sub (Set.toFinite _)).trans
      ((ncard_neighborSet G w).trans_le (G.degree_le_maxDegree w))
    omega
  · rcases h with rfl | rfl
    · exact ⟨self_mem_alternatingComponentSet hu, self_mem_reinsertComponentSet⟩
    · exact ⟨hxP, hxHu⟩

private noncomputable def kempeSwitchColoring
    {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ i₁ : Fin k) (hi₁₀ : i₁ ≠ i₀)
    (hall_col : ∀ c : Fin k, c = i₀ ∨ c = i₁) (u : V) : (G.induce Sᶜ).Coloring (Fin k) :=
  Coloring.mk
    (fun z ↦ @ite _ (z.1 ∈ reinsertComponentSet G S u) (Classical.propDecidable _)
      (if c' z = i₀ then i₁ else i₀) (c' z))
    fun {a b} hab ↦ by
      have hab' : G.Adj a.1 b.1 := hab
      by_cases ha : a.1 ∈ reinsertComponentSet G S u <;>
        by_cases hb : b.1 ∈ reinsertComponentSet G S u
      · simp only [ha, hb, ↓reduceIte]
        rcases hall_col (c' a) with ha0 | ha1 <;> rcases hall_col (c' b) with hb0 | hb1
        · exact absurd (ha0.trans hb0.symm) (c'.valid hab)
        · simp [ha0, hb1, hi₁₀]
        · simp [ha1, hb0, hi₁₀, hi₁₀.symm]
        · exact absurd (ha1.trans hb1.symm) (c'.valid hab)
      · exact absurd hab'
          (not_adj_compl_of_mem_reinsertComponentSet_of_notMem ha (Or.inl b.2) hb)
      · exact absurd hab'.symm
          (not_adj_compl_of_mem_reinsertComponentSet_of_notMem hb (Or.inl a.2) ha)
      · simp only [ha, hb, ↓reduceIte]; exact c'.valid hab

private lemma kempeSwitchColoring_apply_of_mem
    {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ i₁ : Fin k) (hi₁₀ : i₁ ≠ i₀)
    (hall_col : ∀ c : Fin k, c = i₀ ∨ c = i₁) (u : V) {z : ↥Sᶜ}
    (hz : z.1 ∈ reinsertComponentSet G S u) :
    kempeSwitchColoring c' i₀ i₁ hi₁₀ hall_col u z = if c' z = i₀ then i₁ else i₀ := by
  change @ite _ (z.1 ∈ reinsertComponentSet G S u) (Classical.propDecidable _) _ _ = _; simp [hz]

private lemma kempeSwitchColoring_apply_of_notMem
    {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (c' : (G.induce Sᶜ).Coloring (Fin k)) (i₀ i₁ : Fin k) (hi₁₀ : i₁ ≠ i₀)
    (hall_col : ∀ c : Fin k, c = i₀ ∨ c = i₁) (u : V) {z : ↥Sᶜ}
    (hz : z.1 ∉ reinsertComponentSet G S u) :
    kempeSwitchColoring c' i₀ i₁ hi₁₀ hall_col u z = c' z := by
  change @ite _ (z.1 ∈ reinsertComponentSet G S u) (Classical.propDecidable _) _ _ = _; simp [hz]

private lemma ncard_kempeSwitchColoring_eq
    {V : Type*} [Finite V] {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) {k : ℕ}
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin k)) (i₀ i₁ : Fin k) (hi₁₀ : i₁ ≠ i₀)
    (hall_col : ∀ c : Fin k, c = i₀ ∨ c = i₁) {r : ℕ} (hr : 1 ≤ r)
    (e : G.induce (reinsertComponentSet G (S : Set V) u) ≃g cycleGraph (2 * r + 1)) :
    {z : ↥((S : Set V)ᶜ) | kempeSwitchColoring c' i₀ i₁ hi₁₀ hall_col u z = i₀}.ncard =
      {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard := by
  set Hu := reinsertComponentSet G (S : Set V) u
  set c'' := kempeSwitchColoring c' i₀ i₁ hi₁₀ hall_col u
  let Aout : Set ↥((S : Set V)ᶜ) := {z | z.1 ∉ Hu ∧ c' z = i₀}
  let Ain0 : Set ↥((S : Set V)ᶜ) := {z | z.1 ∈ Hu ∧ c' z = i₀}
  let Ain1 : Set ↥((S : Set V)ᶜ) := {z | z.1 ∈ Hu ∧ c' z = i₁}
  have hc'_eq : {z : ↥((S : Set V)ᶜ) | c' z = i₀} = Aout ∪ Ain0 := by
    ext z; simp only [Aout, Ain0, Set.mem_union, Set.mem_ofPred_eq]; by_cases h : z.1 ∈ Hu <;> tauto
  have hc''_eq : {z : ↥((S : Set V)ᶜ) | c'' z = i₀} = Aout ∪ Ain1 := by
    ext z; simp only [Aout, Ain1, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hz : z.1 ∈ Hu
    · rw [kempeSwitchColoring_apply_of_mem c' i₀ i₁ hi₁₀ hall_col u hz]
      rcases hall_col (c' z) with h0 | h1
      · simp [hz, h0, hi₁₀, hi₁₀.symm]
      · simp [hz, h1]
    · rw [kempeSwitchColoring_apply_of_notMem c' i₀ i₁ hi₁₀ hall_col u hz]; simp [hz]
  have hdisj0 : Disjoint Aout Ain0 := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 h2.1
  have hdisj1 : Disjoint Aout Ain1 := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 h2.1
  rw [hc''_eq, hc'_eq, Set.ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj0 (Set.toFinite _) (Set.toFinite _)]; congr 1
  set n := 2 * r + 1
  have hn3 : 3 ≤ n := by omega
  have instNeZero : NeZero n := ⟨by omega⟩
  let uU : ↥Hu := ⟨u, self_mem_reinsertComponentSet⟩; let k₀ : Fin n := e uU
  let g : Fin (2 * r) → Fin n := fun m ↦ k₀ + ⟨m.val + 1, by have := m.isLt; omega⟩
  have hg_inj : Function.Injective g := fun m₁ m₂ h ↦ Fin.ext <| by
    have hv := congrArg Fin.val (add_left_cancel h); dsimp at hv; omega
  have hg_ne : ∀ m : Fin (2 * r), g m ≠ k₀ := fun m h ↦ by
    have hv : m.val + 1 = 0 := congrArg Fin.val (add_left_cancel (h.trans (add_zero k₀).symm))
    omega
  let f : Fin (2 * r) → ↥((S : Set V)ᶜ) := fun m ↦ ⟨(e.symm (g m)).1,
    (reinsertComponentSet_subset G (S : Set V) u (e.symm (g m)).2).resolve_right fun hEq ↦
      hg_ne m (by
        have hk : e.symm (g m) = uU := Subtype.ext (Set.mem_singleton_iff.mp hEq)
        simp [k₀, ← hk])⟩
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦
    hg_inj (e.symm.injective (Subtype.ext (congrArg (Subtype.val : ↥((S : Set V)ᶜ) → V) h)))
  have hf_img : ∀ col : Fin k, {z : ↥((S : Set V)ᶜ) | z.1 ∈ Hu ∧ c' z = col} =
      f '' {m : Fin (2 * r) | c' (f m) = col} := fun col ↦ by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hzHu, hzcol⟩ ↦ ?_, fun ⟨m, hm, hfm⟩ ↦ hfm ▸ ⟨(e.symm (g m)).2, hm⟩⟩
    set d : Fin n := e ⟨z.1, hzHu⟩ - k₀
    have hd_pos : 0 < d.val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr fun hEq ↦
      z.2 (congrArg Subtype.val (e.injective hEq) ▸ hu))
    let m : Fin (2 * r) := ⟨d.val - 1, by have := d.isLt; omega⟩
    have hgm : g m = e ⟨z.1, hzHu⟩ := by
      dsimp [g, m]
      rw [show (⟨d.val - 1 + 1, by have := d.isLt; omega⟩ : Fin n) = d from
        Fin.ext (by dsimp; omega), add_sub_cancel]
    have hfm : f m = z := Subtype.ext <| by
      simpa only [f, hgm] using
        congrArg (Subtype.val : ↥Hu → V) (e.symm_apply_apply ⟨z.1, hzHu⟩)
    exact ⟨m, hfm.symm ▸ hzcol, hfm⟩
  let flip : Fin (2 * r) → Fin (2 * r) :=
    fun m ↦ ⟨if m.val % 2 = 0 then m.val + 1 else m.val - 1, by have := m.isLt; split_ifs <;> omega⟩
  have hflip_inv : Function.Involutive flip :=
    fun m ↦ Fin.ext (by have := m.isLt; dsimp [flip]; split_ifs <;> omega)
  have hadj_succ : ∀ (a : ℕ) (ha : a + 1 < 2 * r),
      (cycleGraph n).Adj (g ⟨a, by omega⟩) (g ⟨a + 1, ha⟩) := fun a ha ↦ by
    have hsucc : g ⟨a + 1, ha⟩ = g ⟨a, by omega⟩ + 1 := by
      dsimp [g]; rw [add_assoc k₀]; congr 1; apply Fin.ext
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : a + 1 + 1 < n)]
    rw [hsucc]; exact TauCeti.cycleGraph_adj_add_one hn3 _
  have hadj_flip : ∀ m : Fin (2 * r), G.Adj (f m).1 (f (flip m)).1 := fun m ↦ by
    have hcyc : (cycleGraph n).Adj (g m) (g (flip m)) := by
      by_cases hev : m.val % 2 = 0
      · have hfl : flip m = ⟨m.val + 1, by have := m.isLt; omega⟩ := Fin.ext (by simp [flip, hev])
        rw [hfl]; exact hadj_succ m.val (by have := m.isLt; omega)
      · have hfl_lt : (flip m).val + 1 < 2 * r := by have := m.isLt; simp [flip, hev]; omega
        have hm_eq : m = ⟨(flip m).val + 1, hfl_lt⟩ :=
          Fin.ext (by have := m.isLt; simp [flip, hev]; omega)
        conv_lhs => rw [hm_eq]
        exact (hadj_succ (flip m).val hfl_lt).symm
    exact show (G.induce Hu).Adj (e.symm (g m)) (e.symm (g (flip m))) from
      e.symm.map_rel_iff'.mpr hcyc
  have hflip_img : flip '' {m : Fin (2 * r) | c' (f m) = i₁} =
      {m : Fin (2 * r) | c' (f m) = i₀} := by
    ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨p, hp, hpm⟩ ↦ hpm ▸ (hall_col (c' (f (flip p)))).resolve_right (fun hEq ↦
        c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj (f p) (f (flip p)) from hadj_flip p)
          (hp.trans hEq.symm)),
      fun hm ↦ ⟨flip m, (hall_col (c' (f (flip m)))).resolve_left (fun hEq ↦
        c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj (f m) (f (flip m)) from hadj_flip m)
          (hm.trans hEq.symm)), hflip_inv m⟩⟩
  change {z : ↥((S : Set V)ᶜ) | z.1 ∈ Hu ∧ c' z = i₁}.ncard =
    {z : ↥((S : Set V)ᶜ) | z.1 ∈ Hu ∧ c' z = i₀}.ncard
  rw [hf_img i₁, hf_img i₀, Set.ncard_image_of_injective _ hf_inj,
    Set.ncard_image_of_injective _ hf_inj, ← hflip_img,
    Set.ncard_image_of_injective _ hflip_inv.injective]

private lemma false_of_recolor_smaller_stabilizing
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u v wStar : V} {xStar yStar t : ↥((S : Set V)ᶜ)}
    (heq : G.maxDegree = 3) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G)
    (hu : u ∈ S) (hv : v ∈ S) (hwStarS : wStar ∈ S) (huv : G.Adj u v)
    (hwu_ne : wStar ≠ u) (hwv_ne : wStar ≠ v)
    (htx_ne : t.1 ≠ xStar.1) (hyx_ne : yStar.1 ≠ xStar.1) (hyt_ne : yStar.1 ≠ t.1)
    (hux : G.Adj u xStar.1) (hut : G.Adj u t.1)
    (hxwStar : G.Adj xStar.1 wStar) (hwyStar : G.Adj wStar yStar.1) (hwt_adj : G.Adj wStar t.1)
    (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    {i₀ i₁ : Fin (G.maxDegree - 1)} (hi₁₀ : i₁ ≠ i₀)
    (hy_c'' : c'' yStar = i₀) (ht_c'' : c'' t = i₀) : False := by
  classical
  have hNu : G.neighborSet u = {v, xStar.1, t.1} :=
    neighborSet_eq_triple heq (fun h ↦ xStar.2 (h ▸ hv)) (fun h ↦ t.2 (h ▸ hv)) htx_ne.symm
      huv hux hut
  have hNw : G.neighborSet wStar = {xStar.1, yStar.1, t.1} :=
    neighborSet_eq_triple heq hyx_ne.symm htx_ne.symm hyt_ne hxwStar.symm hwyStar hwt_adj
  let S'' : Finset V := insert xStar.1 ((S.erase u).erase wStar)
  have hx_not_erase : xStar.1 ∉ (S.erase u).erase wStar :=
    fun h ↦ xStar.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hSge2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
  have hS''_lt : S''.card < chromaticVertexStability G := by
    have hc1 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwu_ne, hwStarS⟩)
    have hc2 := Finset.card_erase_of_mem hu
    rw [Finset.card_insert_of_notMem hx_not_erase, hc1, hc2, ← hScard]; omega
  have hmem_compl : ∀ z : ↥((S'' : Set V)ᶜ), z.1 ≠ u → z.1 ≠ wStar → z.1 ∈ (S : Set V)ᶜ :=
    fun z hzu hzw hzS ↦ z.2 (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hzS⟩⟩))
  have hv_mem_S'' : v ∈ S'' := Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨hwv_ne.symm, Finset.mem_erase.mpr ⟨huv.ne.symm, hv⟩⟩)
  have hx_mem_S'' : xStar.1 ∈ S'' := Finset.mem_insert_self _ _
  have hnadj_uw : ¬ G.Adj u wStar := fun hadj ↦ by
    rcases (hNu ▸ (hadj : wStar ∈ G.neighborSet u) : wStar ∈ ({v, xStar.1, t.1} : Set V)) with
      h | h | h
    · exact hwv_ne h
    · exact xStar.2 (h ▸ hwStarS)
    · exact t.2 (h ▸ hwStarS)
  have hu_nbr_color : ∀ z : ↥((S'' : Set V)ᶜ), (hz : z.1 ∈ (S : Set V)ᶜ) →
      G.Adj u z.1 → c'' ⟨z.1, hz⟩ = i₀ := fun z hz hadj ↦ by
    rcases (hNu ▸ (hadj : z.1 ∈ G.neighborSet u) : z.1 ∈ ({v, xStar.1, t.1} : Set V)) with
      h | h | h
    · exact absurd (h ▸ hv_mem_S'') z.2
    · exact absurd (h ▸ hx_mem_S'') z.2
    · exact (congrArg c'' (Subtype.ext (Set.mem_singleton_iff.mp h))).trans ht_c''
  have hw_nbr_color : ∀ z : ↥((S'' : Set V)ᶜ), (hz : z.1 ∈ (S : Set V)ᶜ) →
      G.Adj wStar z.1 → c'' ⟨z.1, hz⟩ = i₀ := fun z hz hadj ↦ by
    rcases (hNw ▸ (hadj : z.1 ∈ G.neighborSet wStar) : z.1 ∈ ({xStar.1, yStar.1, t.1} : Set V))
      with h | h | h
    · exact absurd (h ▸ hx_mem_S'') z.2
    · exact (congrArg c'' (Subtype.ext h)).trans hy_c''
    · exact (congrArg c'' (Subtype.ext (Set.mem_singleton_iff.mp h))).trans ht_c''
  have hcol_S'' : (G.induce ((S'' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    ⟨Coloring.mk (fun z ↦ if hzu : z.1 = u then i₁ else if hzw : z.1 = wStar then i₁
        else c'' ⟨z.1, hmem_compl z hzu hzw⟩) fun {a b} hab ↦ by
      have hab' : G.Adj a.1 b.1 := hab
      split_ifs with hau hbu hbw haw hbu hbw hbu hbw
      · exact absurd (hau.trans hbu.symm) hab'.ne
      · exact absurd (hau ▸ hbw ▸ hab') hnadj_uw
      · rw [hu_nbr_color b (hmem_compl b hbu hbw) (hau ▸ hab')]; exact hi₁₀
      · exact absurd (haw ▸ hbu ▸ hab').symm hnadj_uw
      · exact absurd (haw.trans hbw.symm) hab'.ne
      · rw [hw_nbr_color b (hmem_compl b hbu hbw) (haw ▸ hab')]; exact hi₁₀
      · rw [hu_nbr_color a (hmem_compl a hau haw) (hbu ▸ hab'.symm)]; exact hi₁₀.symm
      · rw [hw_nbr_color a (hmem_compl a hau haw) (hbw ▸ hab'.symm)]; exact hi₁₀.symm
      · exact c''.valid hab'⟩
  exact not_colorable_induce_compl_of_card_lt_chromaticVertexStability hchi (by omega)
    hS''_lt hcol_S''

/-- When `G.maxDegree = 3`, `G.chromaticNumber = G.maxDegree`, no minimum stabilizing set of `G` is
independent, `s(u, v)` is the unique edge inside a minimum chromatic-vertex-stabilizing set `S`,
`(c', i₀)` minimizes color-class cardinality and maximizes the size of the alternating component `P`
among minimum-color-class pairs, every minimum-color-class coloring `c''` at color `i₀` induces a
`2`-regular alternating component, and the reinserted component $H_u$ is isomorphic to an odd cycle
`cycleGraph (2 * r + 1)` (`1 ≤ r`), a contradiction follows via Kempe color switching on $H_u - u$.
-/
theorem false_of_isRegularOfDegree_two_of_iso_cycleGraph_odd
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {u v : V} (heq : G.maxDegree = 3) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v))
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1))
    (hmin : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      (j : Fin (G.maxDegree - 1)),
      {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard ≤ {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard)
    (hmaxP : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1))),
      {z : ↥((S : Set V)ᶜ) | c'' z = i₀}.ncard = {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard →
      (alternatingComponentSet G (S : Set V) c'' i₀ u).ncard ≤
        (alternatingComponentSet G (S : Set V) c' i₀ u).ncard)
    (hall_reg : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      [Fintype ↥(alternatingComponentSet G (S : Set V) c'' i₀ u)]
      [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c'' i₀ u)).Adj],
      {z : ↥((S : Set V)ᶜ) | c'' z = i₀}.ncard = {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard →
      (G.induce (alternatingComponentSet G (S : Set V) c'' i₀ u)).IsRegularOfDegree 2)
    {r : ℕ} (hr : 1 ≤ r)
    (hiso : Nonempty (G.induce (reinsertComponentSet G (S : Set V) u) ≃g cycleGraph (2 * r + 1))) :
    False := by
  classical
  obtain ⟨e⟩ := hiso
  obtain ⟨i₁, hi₁₀, hall_col⟩ := exists_other_color_of_eq_two (by omega : G.maxDegree - 1 = 2) i₀
  set Pset := alternatingComponentSet G (S : Set V) c' i₀ u
  set Hu := reinsertComponentSet G (S : Set V) u
  have hregP : (G.induce Pset).IsRegularOfDegree 2 := hall_reg c' rfl
  obtain ⟨xStar, ⟨hux, hx_col⟩, hx_uniq⟩ :=
    existsUnique_adj_color_eq_of_adj_mem hchi hScard c' hu hv huv i₀
  obtain ⟨t, ⟨hut, ht_col⟩, -⟩ :=
    existsUnique_adj_color_eq_of_adj_mem hchi hScard c' hu hv huv i₁
  have hinter : Pset ∩ Hu = {u, xStar.1} :=
    inter_reinsertComponentSet_eq_pair heq hu c' i₀ hux hx_col hx_uniq hregP (by omega) e
  have hxP : xStar.1 ∈ Pset := mem_alternatingComponentSet_of_adj
    (self_mem_alternatingComponentSet hu) (mem_alternatingUnionSet_of_color_eq hx_col) hux
  have htHu : t.1 ∈ Hu := adj_compl_mem_reinsertComponentSet t.2 hut
  have htx_ne : t.1 ≠ xStar.1 := fun hEq ↦
    hi₁₀ (ht_col.symm.trans (congrArg c' (Subtype.ext hEq) |>.trans hx_col))
  have ht_notP : t.1 ∉ Pset := fun htP ↦ by
    rcases (hinter ▸ ⟨htP, htHu⟩ : t.1 ∈ ({u, xStar.1} : Set V)) with htu | htx
    · exact t.2 (htu ▸ hu)
    · exact htx_ne htx
  set c'' := kempeSwitchColoring c' i₀ i₁ hi₁₀ hall_col u
  have hcard_eq := ncard_kempeSwitchColoring_eq hu c' i₀ i₁ hi₁₀ hall_col hr e
  set P'set := alternatingComponentSet G (S : Set V) c'' i₀ u
  have hregP' : (G.induce P'set).IsRegularOfDegree 2 := hall_reg c'' hcard_eq
  have hconn_diff : (G.induce (Pset \ {xStar.1})).Connected :=
    connected_induce_sdiff_singleton_of_isRegularOfDegree_two
      (connected_induce_alternatingComponentSet c' i₀ hu) hregP hxP
  have hdiff_union : Pset \ {xStar.1} ⊆ alternatingUnionSet G (S : Set V) c'' i₀ := by
    intro z ⟨hzP, hzx⟩
    by_cases hzS : z ∈ (S : Set V)
    · exact subset_alternatingUnionSet G (S : Set V) c'' i₀ hzS
    · have hz_col : c' ⟨z, hzS⟩ = i₀ := color_eq_of_mem_alternatingUnionSet_of_notMem
        (alternatingComponentSet_subset G (S : Set V) c' i₀ u hzP) hzS
      have hz_notHu : z ∉ Hu := fun hzHu ↦ by
        rcases (hinter ▸ ⟨hzP, hzHu⟩ : z ∈ ({u, xStar.1} : Set V)) with hzu | hzx'
        · exact hzS (hzu ▸ hu)
        · exact hzx hzx'
      exact mem_alternatingUnionSet_of_color_eq
        ((kempeSwitchColoring_apply_of_notMem c' i₀ i₁ hi₁₀ hall_col u hz_notHu).trans hz_col)
  have hu_diff : u ∈ Pset \ {xStar.1} :=
    ⟨self_mem_alternatingComponentSet hu, fun hEq ↦ xStar.2 (hEq ▸ hu)⟩
  have hdiff_sub_P' : Pset \ {xStar.1} ⊆ P'set := fun z hz ↦ by
    obtain ⟨p⟩ := hconn_diff ⟨u, hu_diff⟩ ⟨z, hz⟩
    have hwalk : ∀ {a b : ↥(Pset \ {xStar.1})},
        (G.induce (Pset \ {xStar.1})).Walk a b → a.1 ∈ P'set → b.1 ∈ P'set := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a₁ a₂ _ hadj _ ih =>
        exact fun ha₁ ↦ ih (mem_alternatingComponentSet_of_adj ha₁ (hdiff_union a₂.2) hadj)
    exact hwalk p (self_mem_alternatingComponentSet hu)
  have ht_c'' : c'' t = i₀ := by
    rw [kempeSwitchColoring_apply_of_mem c' i₀ i₁ hi₁₀ hall_col u htHu, ht_col]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hi₁₀
  have htP' : t.1 ∈ P'set := mem_alternatingComponentSet_of_adj
    (self_mem_alternatingComponentSet hu) (mem_alternatingUnionSet_of_color_eq ht_c'') hut
  have ht_not_diff : t.1 ∉ Pset \ {xStar.1} := fun h ↦ ht_notP h.1
  have hins_card : (insert t.1 (Pset \ {xStar.1})).ncard = Pset.ncard := by
    rw [Set.ncard_insert_of_notMem ht_not_diff (Set.toFinite _),
      Set.ncard_sdiff_singleton_add_one hxP (Set.toFinite _)]
  have hP'_eq : P'set = insert t.1 (Pset \ {xStar.1}) :=
    (Set.eq_of_subset_of_ncard_le (Set.insert_subset htP' hdiff_sub_P')
      ((hmaxP c'' hcard_eq).trans hins_card.symm.le) (Set.toFinite _)).symm
  obtain ⟨a₁, ha₁P, b₁, hb₁P, hab₁, hxa₁, hxb₁, -⟩ :=
    exists_two_adj_of_degree_induce_eq_two (hregP ⟨xStar.1, hxP⟩)
  obtain ⟨wStar, hwStarP, hwu_ne, hxwStar⟩ :
      ∃ wStar ∈ Pset, wStar ≠ u ∧ G.Adj xStar.1 wStar :=
    if hau : a₁ = u then ⟨b₁, hb₁P, hau ▸ hab₁.symm, hxb₁⟩ else ⟨a₁, ha₁P, hau, hxa₁⟩
  have hwStarS : wStar ∈ S := by
    by_contra hwS
    exact c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj xStar ⟨wStar, hwS⟩ from hxwStar)
      (hx_col.trans (color_eq_of_mem_alternatingUnionSet_of_notMem
        (alternatingComponentSet_subset G (S : Set V) c' i₀ u hwStarP) hwS).symm)
  have hx_S_eq : G.neighborSet xStar.1 ∩ (S : Set V) = {u, wStar} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro z (rfl | rfl)
      · exact ⟨hux.symm, hu⟩
      · exact ⟨hxwStar, hwStarS⟩
    · rw [Set.ncard_pair hwu_ne.symm]
      exact ncard_neighborSet_inter_le_two_of_min_colorClass (by omega) c' i₀ hmin hx_col
  have hwv_ne : wStar ≠ v := fun hEq ↦ Set.disjoint_left.mp
    (disjoint_neighborSet_of_adj_mem (by omega) hchi hScard hS hno_indep hu hv huv huniq)
    hux (hEq ▸ hxwStar.symm)
  have ht_no_other : ∀ z ∈ Pset, z ≠ xStar.1 → z ≠ u → z ≠ wStar → ¬ G.Adj t.1 z :=
    fun z hzP hzx hzu hzw htz ↦ by
      have hz_nadj_x : ¬ G.Adj xStar.1 z := fun hxz ↦ by
        by_cases hzS : z ∈ (S : Set V)
        · rcases (hx_S_eq ▸ ⟨hxz, hzS⟩ : z ∈ ({u, wStar} : Set V)) with h | h
          · exact hzu h
          · exact hzw h
        · exact c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj xStar ⟨z, hzS⟩ from hxz)
            (hx_col.trans (color_eq_of_mem_alternatingUnionSet_of_notMem
              (alternatingComponentSet_subset G (S : Set V) c' i₀ u hzP) hzS).symm)
      obtain ⟨p, hpP, q, hqP, hpq, hzp, hzq, -⟩ :=
        exists_two_adj_of_degree_induce_eq_two (hregP ⟨z, hzP⟩)
      have hpP' : p ∈ P'set := hdiff_sub_P' ⟨hpP, fun hEq ↦ hz_nadj_x (hEq ▸ hzp.symm)⟩
      have hqP' : q ∈ P'set := hdiff_sub_P' ⟨hqP, fun hEq ↦ hz_nadj_x (hEq ▸ hzq.symm)⟩
      have hzP' : z ∈ P'set := hdiff_sub_P' ⟨hzP, hzx⟩
      let T : Finset ↥P'set := {⟨p, hpP'⟩, ⟨q, hqP'⟩, ⟨t.1, htP'⟩}
      have hT_sub : T ⊆ (G.induce P'set).neighborFinset ⟨z, hzP'⟩ := fun y hy ↦ by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact (mem_neighborFinset (G.induce P'set) _ _).mpr hzp
        · exact (mem_neighborFinset (G.induce P'set) _ _).mpr hzq
        · exact (mem_neighborFinset (G.induce P'set) _ _).mpr htz.symm
      have hpq' : (⟨p, hpP'⟩ : ↥P'set) ≠ ⟨q, hqP'⟩ := fun h ↦ hpq (congrArg Subtype.val h)
      have hpt' : (⟨p, hpP'⟩ : ↥P'set) ≠ ⟨t.1, htP'⟩ :=
        fun h ↦ ht_notP (congrArg Subtype.val h ▸ hpP)
      have hqt' : (⟨q, hqP'⟩ : ↥P'set) ≠ ⟨t.1, htP'⟩ :=
        fun h ↦ ht_notP (congrArg Subtype.val h ▸ hqP)
      have hT_card : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq', hpt']), Finset.card_pair hqt']
      have hle := (Finset.card_le_card hT_sub).trans_eq
        ((card_neighborFinset_eq_degree (G.induce P'set) ⟨z, hzP'⟩).trans (hregP' ⟨z, hzP'⟩))
      omega
  have hwt_adj : G.Adj wStar t.1 := by
    obtain ⟨a₂, ha₂P', b₂, hb₂P', hab₂, hta₂, htb₂, -⟩ :=
      exists_two_adj_of_degree_induce_eq_two (hregP' ⟨t.1, htP'⟩)
    have hmem_uw : ∀ {y : V}, y ∈ P'set → G.Adj t.1 y → y = u ∨ y = wStar := fun {y} hyP' hty ↦ by
      rcases (hP'_eq ▸ hyP' : y ∈ insert t.1 (Pset \ {xStar.1})) with rfl | ⟨hyP, hyx⟩
      · exact False.elim (hty.ne rfl)
      · by_contra hne; push Not at hne; exact ht_no_other y hyP hyx hne.1 hne.2 hty
    rcases hmem_uw ha₂P' hta₂ with rfl | rfl <;> rcases hmem_uw hb₂P' htb₂ with rfl | rfl
    · exact absurd rfl hab₂
    · exact htb₂.symm
    · exact hta₂.symm
    · exact absurd rfl hab₂
  obtain ⟨p₃, hp₃P, q₃, hq₃P, hpq₃, hwp₃, hwq₃, hwall⟩ :=
    exists_two_adj_of_degree_induce_eq_two (hregP ⟨wStar, hwStarP⟩)
  obtain ⟨yStar, hyStarP, hyx_ne, hwyStar⟩ :
      ∃ yStar ∈ Pset, yStar ≠ xStar.1 ∧ G.Adj wStar yStar :=
    (hwall xStar.1 hxP hxwStar.symm).elim (fun hxp ↦ ⟨q₃, hq₃P, hxp ▸ hpq₃.symm, hwq₃⟩)
      (fun hxq ↦ ⟨p₃, hp₃P, hxq ▸ hpq₃, hwp₃⟩)
  have hyStarS : yStar ∈ (S : Set V)ᶜ := fun hyS ↦
    (Sym2.mem_iff.mp ((huniq wStar hwStarS yStar hyS hwyStar) ▸
      Sym2.mem_iff.mpr (Or.inl rfl))).elim hwu_ne hwv_ne
  have hy_notHu : yStar ∉ Hu := fun hyHu ↦ by
    rcases (hinter ▸ ⟨hyStarP, hyHu⟩ : yStar ∈ ({u, xStar.1} : Set V)) with hyu | hyx'
    · exact hyStarS (hyu ▸ hu)
    · exact hyx_ne hyx'
  have hy_c'' : c'' ⟨yStar, hyStarS⟩ = i₀ :=
    (kempeSwitchColoring_apply_of_notMem c' i₀ i₁ hi₁₀ hall_col u hy_notHu).trans
      (color_eq_of_mem_alternatingUnionSet_of_notMem
        (alternatingComponentSet_subset G (S : Set V) c' i₀ u hyStarP) hyStarS)
  exact false_of_recolor_smaller_stabilizing (yStar := ⟨yStar, hyStarS⟩) heq hchi hScard hu hv
    hwStarS huv hwu_ne hwv_ne htx_ne hyx_ne (fun h ↦ ht_notP (h ▸ hyStarP)) hux hut hxwStar
    hwyStar hwt_adj c'' hi₁₀ hy_c'' ht_c''

end KempeCycleSwitch

end Papers.arxiv_2108_12994
