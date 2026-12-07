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

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import Papers.arxiv_2108_12994.BrooksStability
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Papers.arxiv_2108_12994.AlternatingComponent
import Papers.arxiv_2108_12994.CriticalDegree
import Papers.arxiv_2108_12994.KempeCycleSwitch
import Papers.arxiv_2108_12994.StabilizingClaims

/-!
# Main Chromatic Vertex Stability Theorem ($\chi(G) \in \{\Delta(G), \Delta(G) + 1\}$)

Assembly of the main theorem (`\label{thm:main}`) of Saieed Akbari, Arash Beikmohammadi, Sandi
Klavžar, and Nazanin Movarraei, *On the chromatic vertex stability number of graphs*
(`arXiv:2108.12994v2`), proving that every finite simple graph `G` with
`G.chromaticNumber ∈ {G.maxDegree, G.maxDegree + 1}` satisfies
`chromaticVertexStability G = indepChromaticVertexStability G`:

1. **`χ(G) = Δ(G)` by strong induction on `vs_χ(G)`**:
   - Low-degree graphs (`Δ(G) ≤ 2`) are handled by
     `chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two`.
   - For `Δ(G) ≥ 3`, assume for contradiction that no minimum chromatic-vertex-stabilizing set is
     independent, choose a minimum stabilizing set `S` minimizing internal edges
     (`exists_min_internal_edges_stabilizing`), deduce uniqueness of its internal edge `s(u, v)`
     via the induction hypothesis (`unique_internal_edge_of_min_internal_edges`), select a
     `(Δ(G) - 1)`-coloring `(c', i₀)` of `G - S` minimizing the `i₀`-color class and maximizing the
     `u`-alternating component `P` (`exists_min_colorClass_max_alternatingComponent`), establish
     `2`-regularity of `P` and every minimum-color-class counterpart via Case 1
     (`false_of_not_isRegularOfDegree_two_alternatingComponentSet`), and eliminate both branches of
     the reinserted-component dichotomy (`reinsertComponentSet_iso_completeGraph_or_cycleGraph_odd`)
     via Subcase 2.1 (`false_of_isRegularOfDegree_two_of_iso_completeGraph`) and Subcase 2.2
     (`false_of_isRegularOfDegree_two_of_iso_cycleGraph_odd`).
2. **Combined main theorem (`χ(G) ∈ {Δ(G), Δ(G) + 1}`)**: combines the `χ(G) = Δ(G)` theorem with
   the Brooks-equality branch
   `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one`.
3. **Concrete non-degenerate witnesses**: instantiations on the Petersen graph
   `kneserGraph (Fin 5) 2` (`Δ = 3`, `χ = 3`, `vs_χ = ivs_χ = 3`) and the disjoint sum of two
   `K₅ - e` graphs (`Δ = 4 > 3`, `χ = 4`, `vs_χ = ivs_χ = 2`).

## Main declarations

- **`χ(G) = Δ(G)` branch**:
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree`.
- **Main theorem (`\label{thm:main}`)**:
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_or_eq_add_one`,
  `chromaticVertexStability_eq_indepChromaticVertexStability`.
- **Concrete witnesses in `Δ = 3` and `Δ > 3` regimes**:
  `main_theorem_witness_kneserGraph_fin_five_two`,
  `main_theorem_witness_sum_deleteEdge_top_fin_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`):
- Section 1, Theorem 1.1 (`\label{thm:main}`, `main.tex` lines 103–106) and Section 2
  (`main.tex` lines 145–296):
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree`,
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_or_eq_add_one`,
  `chromaticVertexStability_eq_indepChromaticVertexStability`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

/-! ### 1. Equality at $\chi(G) = \Delta(G)$ and Main Theorem -/

section MainResult

universe u

private lemma colorable_of_chromaticNumber_add_one_eq {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h
    have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma eq_indep_of_eq_maxDegree_aux :
    ∀ (m : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      chromaticVertexStability G = m →
      G.chromaticNumber = G.maxDegree →
      chromaticVertexStability G = indepChromaticVertexStability G := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ G _ hm hchi
    classical
    by_cases hle2 : G.maxDegree ≤ 2
    · exact chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two hchi hle2
    · have hdeg : 3 ≤ G.maxDegree := by omega
      have hneV : Nonempty V := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have h0 : G.chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
        have hnat : G.maxDegree = 0 := by exact_mod_cast hchi.symm.trans h0
        omega
      refine le_antisymm (chromaticVertexStability_le_indepChromaticVertexStability G) ?_
      by_contra hlt_ivs
      push Not at hlt_ivs
      have hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
          ¬ IsIndepChromaticVertexStabilizing G (T : Set V) := fun T hTcard hTindep ↦ by
        have hmem : T.card ∈ {k : ℕ | ∃ U : Finset V, U.card = k ∧
            IsIndepChromaticVertexStabilizing G (U : Set V)} := ⟨T, rfl, hTindep⟩
        rw [indepChromaticVertexStability_eq_sInf_finset] at hlt_ivs
        exact (hlt_ivs.trans_le (Nat.sInf_le hmem)).ne' hTcard
      obtain ⟨S, hScard, hS, hminE⟩ := exists_min_internal_edges_stabilizing G
      have hnot_indep_S : ¬ G.IsIndepSet (S : Set V) := fun hSindep ↦
        hno_indep S hScard (isIndepChromaticVertexStabilizing_iff.mpr
          ⟨hSindep, isChromaticVertexStabilizing_iff.mp hS⟩)
      obtain ⟨u, hu, v, hv, _, huv⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G.Adj u v := by
        by_contra hall; push Not at hall
        exact hnot_indep_S fun u hu v hv huv hadj ↦ hall u hu v hv huv hadj
      have hih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          H.chromaticNumber = H.maxDegree →
          chromaticVertexStability H < chromaticVertexStability G →
          chromaticVertexStability H = indepChromaticVertexStability H := by
        intro W _ H _ hHchi hHlt
        exact ih (chromaticVertexStability H) (hm ▸ hHlt) H rfl hHchi
      have huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v) :=
        unique_internal_edge_of_min_internal_edges hchi hScard hS hminE hih hu hv huv
      have hcolS : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
        colorable_of_chromaticNumber_add_one_eq
          ((isChromaticVertexStabilizing_iff.mp hS).trans hchi)
      obtain ⟨c', i₀, hmin, hmax⟩ :=
        exists_min_colorClass_max_alternatingComponent (by omega) hcolS u
      have hall_reg : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
          [Fintype ↥(alternatingComponentSet G (S : Set V) c'' i₀ u)]
          [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c'' i₀ u)).Adj],
          {z : ↥((S : Set V)ᶜ) | c'' z = i₀}.ncard = {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard →
          (G.induce (alternatingComponentSet G (S : Set V) c'' i₀ u)).IsRegularOfDegree 2 := by
        intro c'' _ _ hcard_eq
        by_contra hnot_reg
        have hmin'' : ∀ (c₃ : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
            (j : Fin (G.maxDegree - 1)),
            {z : ↥((S : Set V)ᶜ) | c'' z = i₀}.ncard ≤
              {z : ↥((S : Set V)ᶜ) | c₃ z = j}.ncard := fun c₃ j ↦ by
          rw [hcard_eq]
          exact hmin c₃ j
        exact false_of_not_isRegularOfDegree_two_alternatingComponentSet hdeg hchi hScard hS
          hno_indep c'' i₀ hmin'' hu hv huv huniq hnot_reg
      have hregP :
          (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).IsRegularOfDegree 2 :=
        hall_reg c' rfl
      rcases reinsertComponentSet_iso_completeGraph_or_cycleGraph_odd hdeg hchi hScard hS
          hno_indep hu hv huv huniq with hisoK | ⟨heq3, r, hr2, hisoC⟩
      · exact False.elim (false_of_isRegularOfDegree_two_of_iso_completeGraph hdeg hchi hScard
          hno_indep c' i₀ hu hv huv huniq hregP hisoK)
      · exact False.elim (false_of_isRegularOfDegree_two_of_iso_cycleGraph_odd heq3 hchi hScard
          hS hno_indep hu hv huv huniq c' i₀ hmin (fun c'' hEq ↦ hmax c'' i₀ hEq) hall_reg
          (by omega : 1 ≤ r) hisoC)

/-- For every finite simple graph `G` with `G.chromaticNumber = G.maxDegree`, the chromatic vertex
stability number and independent chromatic vertex stability number coincide. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) :
    chromaticVertexStability G = indepChromaticVertexStability G :=
  eq_indep_of_eq_maxDegree_aux (chromaticVertexStability G) G rfl hchi

/-- Disjunctive form of the main theorem: if `G` is a finite simple graph with
`G.chromaticNumber = G.maxDegree` or `G.chromaticNumber = G.maxDegree + 1`, then
`chromaticVertexStability G = indepChromaticVertexStability G`. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_or_eq_add_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree ∨ G.chromaticNumber = G.maxDegree + 1) :
    chromaticVertexStability G = indepChromaticVertexStability G :=
  hchi.elim chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree
    chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one

/-- Main theorem (`χ(G) ∈ {Δ(G), Δ(G) + 1}`): for every finite simple graph `G` whose chromatic
number belongs to `{G.maxDegree, G.maxDegree + 1}`,
`chromaticVertexStability G = indepChromaticVertexStability G`. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber ∈ ({(G.maxDegree : ℕ∞), (G.maxDegree : ℕ∞) + 1} : Set ℕ∞)) :
    chromaticVertexStability G = indepChromaticVertexStability G := by
  rcases Set.mem_insert_iff.mp hchi with h1 | h2
  · exact chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree h1
  · exact chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one
      (Set.mem_singleton_iff.mp h2)

end MainResult

/-! ### 2. Concrete Non-Degenerate Witnesses for the Main Theorem -/

section MainTheoremWitnesses

/-- Concrete intended-domain witness in the `χ(G) = Δ(G) = 3` regime with `vs_χ(G) = 3`: the
Petersen graph `kneserGraph (Fin 5) 2` satisfies the hypotheses of
`chromaticVertexStability_eq_indepChromaticVertexStability` and has
`chromaticVertexStability = indepChromaticVertexStability = 3`. -/
theorem main_theorem_witness_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).maxDegree = 3 ∧
      (kneserGraph (Fin 5) 2).chromaticNumber ∈
        ({((kneserGraph (Fin 5) 2).maxDegree : ℕ∞),
          ((kneserGraph (Fin 5) 2).maxDegree : ℕ∞) + 1} : Set ℕ∞) ∧
      chromaticVertexStability (kneserGraph (Fin 5) 2) = 3 ∧
      indepChromaticVertexStability (kneserGraph (Fin 5) 2) = 3 := by
  have hmax := maxDegree_kneserGraph_fin_five_two
  have hchi : (kneserGraph (Fin 5) 2).chromaticNumber = 3 :=
    chromaticNumber_kneserGraph_fin_five_two
  have hmem : (kneserGraph (Fin 5) 2).chromaticNumber ∈
      ({((kneserGraph (Fin 5) 2).maxDegree : ℕ∞),
        ((kneserGraph (Fin 5) 2).maxDegree : ℕ∞) + 1} : Set ℕ∞) := by
    rw [hchi, hmax]; exact Set.mem_insert _ _
  have hvs := chromaticVertexStability_kneserGraph_fin_five_two
  exact ⟨hmax, hmem, hvs,
    (chromaticVertexStability_eq_indepChromaticVertexStability hmem).symm.trans hvs⟩

private lemma deleteEdge_top_fin_five_maxDegree_and_chromaticNumber :
    ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}).maxDegree = 4 ∧
      ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}).chromaticNumber = 4 := by
  set D : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}
  have hdeg2 : D.degree 2 = 4 := by decide
  have hmax : D.maxDegree = 4 := le_antisymm
    (D.maxDegree_le_of_forall_degree_le 4 fun v ↦
      Nat.lt_succ_iff.mp ((D.degree_lt_card_verts v).trans_eq (Fintype.card_fin 5)))
    (hdeg2.symm.le.trans (D.degree_le_maxDegree 2))
  have hcl : D.IsNClique 4 ({0, 2, 3, 4} : Finset (Fin 5)) := by
    refine ⟨fun x hx y hy hxy ↦ ?_, by decide⟩
    fin_cases x <;> fin_cases y <;> simp_all [D, deleteEdges_adj]
  have hcol4 : D.Colorable 4 :=
    ⟨Coloring.mk (fun v : Fin 5 ↦ match v with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3)
      fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [D, deleteEdges_adj]⟩
  have hchi_ge : (4 : ℕ∞) ≤ D.chromaticNumber := by
    simpa [hcl.2] using hcl.1.card_le_chromaticNumber
  exact ⟨hmax, le_antisymm hcol4.chromaticNumber_le hchi_ge⟩

/-- Concrete intended-domain witness in the `χ(G) = Δ(G) > 3` regime with `vs_χ(G) = 2`: the
disjoint sum of two copies of `K₅ - e` has `maxDegree = 4`, `chromaticNumber = 4`, and
`chromaticVertexStability = indepChromaticVertexStability = 2`. -/
theorem main_theorem_witness_sum_deleteEdge_top_fin_five :
    (((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)})).maxDegree = 4 ∧
      (((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)})).chromaticNumber ∈
        ({((((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) ⊕g
            ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)})).maxDegree : ℕ∞),
          ((((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) ⊕g
            ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)})).maxDegree : ℕ∞) + 1} : Set ℕ∞) ∧
      chromaticVertexStability (((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)})) = 2 ∧
      indepChromaticVertexStability (((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)})) = 2 := by
  set D : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}
  set G : SimpleGraph (Fin 5 ⊕ Fin 5) := D ⊕g D
  obtain ⟨_, hDchi⟩ := deleteEdge_top_fin_five_maxDegree_and_chromaticNumber
  have hGmax : G.maxDegree = 4 := by decide
  have hGchi : G.chromaticNumber = (4 : ℕ) := by rw [chromaticNumber_sum, hDchi, max_self]; rfl
  have hmem : G.chromaticNumber ∈ ({(G.maxDegree : ℕ∞), (G.maxDegree : ℕ∞) + 1} : Set ℕ∞) := by
    rw [hGchi, hGmax]; exact Set.mem_insert _ _
  let S₀ : Finset (Fin 5 ⊕ Fin 5) := {.inl 2, .inr 2}
  have hS₀_card : S₀.card = 2 := by decide
  have hcol3 : (G.induce ((S₀ : Set (Fin 5 ⊕ Fin 5))ᶜ)).Colorable (4 - 1) :=
    ⟨Coloring.mk (fun z ↦ match z.1 with
      | .inl 3 | .inr 3 => 1
      | .inl 4 | .inr 4 => 2
      | _ => 0) fun {a b} hab ↦ by
      have habG : G.Adj a.1 b.1 := hab
      have haS : a.1 ∉ S₀ := a.2; have hbS : b.1 ∉ S₀ := b.2
      rcases a with ⟨u | u, _⟩ <;> rcases b with ⟨v | v, _⟩
      · rw [sum_adj_inl] at habG
        fin_cases u <;> fin_cases v <;> simp_all [S₀, D, deleteEdges_adj]
      · exact absurd habG (not_adj_sum_inl_inr u v)
      · exact absurd habG.symm (not_adj_sum_inl_inr v u)
      · rw [sum_adj_inr] at habG
        fin_cases u <;> fin_cases v <;> simp_all [S₀, D, deleteEdges_adj]⟩
  have hvs_le : chromaticVertexStability G ≤ 2 :=
    hS₀_card ▸ chromaticVertexStability_le_card_of_colorable hGchi (by omega) hcol3
  have hvs_ge : 2 ≤ chromaticVertexStability G := by
    rw [le_chromaticVertexStability_iff]
    intro S hS
    have hcol : (G.induce ((S : Set (Fin 5 ⊕ Fin 5))ᶜ)).Colorable 3 :=
      colorable_of_chromaticNumber_add_one_eq
        ((isChromaticVertexStabilizing_iff.mp hS).trans hGchi)
    have hhit_inl : ∃ x : Fin 5, (.inl x : Fin 5 ⊕ Fin 5) ∈ S := by
      by_contra hno; push Not at hno
      have hD3 : D.Colorable 3 := hcol.of_hom
        { toFun := fun x ↦ ⟨.inl x, hno x⟩, map_rel' := (sum_adj_inl (H := D)).mpr }
      have hle : (4 : ℕ∞) ≤ 3 := hDchi ▸ hD3.chromaticNumber_le
      exact absurd hle (by decide)
    have hhit_inr : ∃ y : Fin 5, (.inr y : Fin 5 ⊕ Fin 5) ∈ S := by
      by_contra hno; push Not at hno
      have hD3 : D.Colorable 3 := hcol.of_hom
        { toFun := fun y ↦ ⟨.inr y, hno y⟩, map_rel' := (sum_adj_inr (G := D)).mpr }
      have hle : (4 : ℕ∞) ≤ 3 := hDchi ▸ hD3.chromaticNumber_le
      exact absurd hle (by decide)
    obtain ⟨x, hx⟩ := hhit_inl; obtain ⟨y, hy⟩ := hhit_inr
    exact Finset.one_lt_card.mpr ⟨.inl x, hx, .inr y, hy, by simp⟩
  have hvs : chromaticVertexStability G = 2 := le_antisymm hvs_le hvs_ge
  exact ⟨hGmax, hmem, hvs,
    (chromaticVertexStability_eq_indepChromaticVertexStability hmem).symm.trans hvs⟩

end MainTheoremWitnesses

end Papers.arxiv_2108_12994
