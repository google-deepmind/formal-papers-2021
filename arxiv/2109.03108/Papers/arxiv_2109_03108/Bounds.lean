/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanjoubam Chinglensana, Sainkupar Mn
   Mawiong, "On Sombor coindex of graphs", arXiv:2109.03108, https://arxiv.org/abs/2109.03108,
   DOI: https://doi.org/10.22049/CCO.2022.27751.1343. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Coindex
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Properties and Degree-Based Bounds for the Sombor Coindex

Formalization (under standard Lean axioms) of Section 3 of Phanjoubam Chinglensana and Sainkupar Mn
Mawiong, *On Sombor coindex of graphs* (`arXiv:2109.03108v2`,
`main.tex`, lines 134–227).

## Source correspondence

- **Remark 3.1** (`main.tex:136–142`, Erratum #2): disproofs of the literal edge-deletion and
  edge-addition monotonicity claims on `cycleGraph 5` and `pathGraph 5`
  (`remark_3_1_i_counterexample_cycleGraph_five`, `not_remark_3_1_i`,
  `remark_3_1_ii_counterexample_pathGraph_five`, `not_remark_3_1_ii`), sharp two-sided repaired
  bounds under single-edge deletion (`somborCoindex_deleteEdge_le`,
  `somborCoindex_le_deleteEdge_add_compl_degrees`), and exact formulas with strict monotonicity for
  universal/almost-universal endpoints (`somborCoindex_deleteEdge_of_universal`,
  `somborCoindex_lt_deleteEdge_of_universal`, `somborCoindex_sup_fromEdgeSet_of_almost_universal`,
  `somborCoindex_sup_fromEdgeSet_lt_of_almost_universal`).
- **Theorem 3.2** (`main.tex:145–148`): `[δ, Δ]` lower and upper bounds in terms of vertex count and
  extremal degrees, with equality for regular graphs (`theorem_3_2_lower`, `theorem_3_2_upper`,
  `theorem_3_2_lower_eq_of_isRegular`, `theorem_3_2_upper_eq_of_isRegular`).
- **Corollary 3.3** (`main.tex:157–159`): exact evaluation for `r`-regular graphs (`corollary_3_3`).
- **Remark 3.4** (`main.tex:160–162`): upper bound substituting `Δ ≤ n - 1` (`remark_3_4`).
- **Theorem 3.5** (`main.tex:164–167`): upper bound via the first Zagreb coindex, minimum degree,
  and complement edge count, with regular equality (`theorem_3_5`, `theorem_3_5_eq_of_isRegular`).
- **Corollary 3.6** (`main.tex:179–182`): reformulation in terms of `|E(G)|` and the first Zagreb
  index, with regular equality (`corollary_3_6`, `corollary_3_6_eq_of_isRegular`).
- **Theorem 3.7** (`main.tex:184–189`): upper bounds on `SO(G) + SŌ(G)` and `SO(Gᶜ) + SŌ(G)`,
  with regular equality (`theorem_3_7_i`, `theorem_3_7_i_eq_of_isRegular`, `theorem_3_7_ii`,
  `theorem_3_7_ii_eq_of_isRegular`).
- **Theorem 3.8** (`main.tex:212–227`, Erratum #3): disproof of the literal complement-sum bound on
  `(cycleGraph 6)ᶜ` (`theorem_3_8_counterexample_compl_cycleGraph_six`, `not_theorem_3_8_literal`),
  disproof of the regular-equality claim on `cycleGraph 6`
  (`theorem_3_8_regular_equality_counterexample_cycleGraph_six`), sharp repaired complement-sum
  bounds with regular equality (`theorem_3_8_repaired`, `theorem_3_8_repaired_eq_of_isRegular`,
  `theorem_3_8_repaired_maxDegree`, `theorem_3_8_repaired_maxDegree_eq_of_isRegular`), binomial
  minimum-degree corollary (`theorem_3_8_repaired_min_choose_two`), and conditional recovery
  (`theorem_3_8_of_minDegree_le_compl`).
- **Non-vacuity witness**: non-regular evaluation on `pathGraph 4`
  (`nonregular_witness_pathGraph_four`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2109_03108

/-! ### 0. Private Algebraic and Concrete-Graph Helpers -/

section Helpers

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)

private lemma mul_sqrt_two_div_two (x : ℝ) : x * Real.sqrt 2 / 2 = x / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [sqrt_two_ne_zero]
  rw [hsq]

private lemma two_sub_sqrt_two_pos : 0 < 2 - Real.sqrt 2 := by
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma four_sqrt_five_lt_seven_sqrt_two : 4 * Real.sqrt 5 < 7 * Real.sqrt 2 := by
  have hsq : (4 * Real.sqrt 5) ^ 2 < (7 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]

private lemma sqrt_sq_add_sq_sub_le {a a' b b' : ℝ} (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (ha : a' ≤ a) (hb : b' ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (a' ^ 2 + b' ^ 2) ≤ (a - a') + (b - b') := by
  have hda : 0 ≤ a - a' := sub_nonneg.mpr ha
  have hdb : 0 ≤ b - b' := sub_nonneg.mpr hb
  suffices h : Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a' ^ 2 + b' ^ 2) + ((a - a') + (b - b')) by
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ha'_le : a' ≤ Real.sqrt (a' ^ 2 + b' ^ 2) :=
    calc a' = Real.sqrt (a' ^ 2) := (Real.sqrt_sq ha').symm
      _ ≤ Real.sqrt (a' ^ 2 + b' ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hb'_le : b' ≤ Real.sqrt (a' ^ 2 + b' ^ 2) :=
    calc b' = Real.sqrt (b' ^ 2) := (Real.sqrt_sq hb').symm
      _ ≤ Real.sqrt (a' ^ 2 + b' ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hsq : Real.sqrt (a' ^ 2 + b' ^ 2) ^ 2 = a' ^ 2 + b' ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma sqrt_sq_add_sq_le_add_sub_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b - (2 - Real.sqrt 2) * min a b := by
  have haux : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x →
      Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y - (2 - Real.sqrt 2) * y := by
    intro x y hy hyx
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [Real.sqrt_le_iff]
    refine ⟨by nlinarith, ?_⟩
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff : (x + y - (2 - Real.sqrt 2) * y) ^ 2 - (x ^ 2 + y ^ 2) =
        2 * (Real.sqrt 2 - 1) * y * (x - y) + (Real.sqrt 2 ^ 2 - 2) * y ^ 2 := by ring
    have hnn1 : 0 ≤ Real.sqrt 2 - 1 := by linarith
    have hnn2 : 0 ≤ x - y := by linarith
    have hprod : 0 ≤ 2 * (Real.sqrt 2 - 1) * y * (x - y) := by positivity
    rw [hsq2] at hdiff
    linarith
  rcases le_total b a with hba | hab
  · rw [min_eq_right hba]; exact haux hb hba
  · rw [min_eq_left hab, add_comm (a ^ 2), add_comm a b]; exact haux ha hab

private lemma fromEdgeSet_singleton_eq_edge {V : Type*} (u v : V) :
    SimpleGraph.fromEdgeSet {s(u, v)} = SimpleGraph.edge u v := by
  ext x y
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, SimpleGraph.edge_adj,
    Sym2.eq_iff, ne_eq]

private lemma card_edgeFinset_compl_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #Gᶜᶜ.edgeFinset = #G.edgeFinset := by
  congr 1; ext e; induction e using Sym2.ind with | _ x y => simp

private lemma somborCoindex_compl_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Gᶜᶜ.somborCoindex = G.somborCoindex :=
  SimpleGraph.Iso.somborCoindex_eq (⟨Equiv.refl V, by simp⟩ : Gᶜᶜ ≃g G)

private lemma minDegree_compl_real {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Gᶜ.minDegree : ℝ) = (Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hle : G.maxDegree ≤ Fintype.card V - 1 := by
    rw [hv]; exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [G.minDegree_compl_eq_card_sub_one_sub_maxDegree, Nat.cast_sub hle, Nat.cast_sub hpos,
    Nat.cast_one]

private lemma maxDegree_compl_real {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Gᶜ.maxDegree : ℝ) = (Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hle : G.minDegree ≤ Fintype.card V - 1 := by
    rw [hv]; exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [G.maxDegree_compl_eq_card_sub_one_sub_minDegree, Nat.cast_sub hle, Nat.cast_sub hpos,
    Nat.cast_one]

private lemma two_mul_card_edges_between {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) ∧
      2 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  refine ⟨?_, ?_⟩
  · calc (Fintype.card V : ℝ) * (G.minDegree : ℝ) = ∑ _u : V, (G.minDegree : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ u : V, (G.degree u : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree u)
      _ = 2 * (#G.edgeFinset : ℝ) := hsum
  · calc 2 * (#G.edgeFinset : ℝ) = ∑ u : V, (G.degree u : ℝ) := hsum.symm
      _ ≤ ∑ _u : V, (G.maxDegree : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree u)
      _ = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma card_compl_edges_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    #(SimpleGraph.cycleGraph n)ᶜ.edgeFinset = n.choose 2 - n := by
  have hadd := (SimpleGraph.cycleGraph n).card_edgeFinset_add_card_edgeFinset_compl
  have hm := SimpleGraph.card_edgeFinset_cycleGraph hn
  rw [Fintype.card_fin] at hadd; omega

private lemma isRegularOfDegree_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 :=
  fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 2)

private lemma isRegularOfDegree_cycleGraph_six :
    (SimpleGraph.cycleGraph 6).IsRegularOfDegree 2 :=
  fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 3)

private lemma somborCoindex_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).somborCoindex = 10 * Real.sqrt 2 := by
  have hmc : #(SimpleGraph.cycleGraph 5)ᶜ.edgeFinset = 5 := by
    rw [card_compl_edges_cycleGraph 5 (by decide)]; decide
  rw [isRegularOfDegree_cycleGraph_five.somborCoindex_eq, hmc]; push_cast; ring

private lemma somborCoindex_pathGraph_five :
    (SimpleGraph.pathGraph 5).somborCoindex = 3 * Real.sqrt 2 + 4 * Real.sqrt 5 := by
  have hed : (SimpleGraph.pathGraph 5)ᶜ.edgeFinset =
      {s(0, 2), s(0, 3), s(0, 4), s(1, 3), s(1, 4), s(2, 4)} := by decide
  have hd : (SimpleGraph.pathGraph 5).degree 0 = 1 ∧ (SimpleGraph.pathGraph 5).degree 1 = 2 ∧
      (SimpleGraph.pathGraph 5).degree 2 = 2 ∧ (SimpleGraph.pathGraph 5).degree 3 = 2 ∧
      (SimpleGraph.pathGraph 5).degree 4 = 1 := by decide
  rw [SimpleGraph.somborCoindex_def, SimpleGraph.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, hed]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Sym2.lift_mk, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2, Nat.cast_one,
    Nat.cast_ofNat]
  have h8 : Real.sqrt ((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = (2 : ℝ) ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h5a : Real.sqrt ((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
  have h5b : Real.sqrt ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
  have h2 : Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 2 := by norm_num
  rw [h8, h5a, h5b, h2]; ring

private lemma somborCoindex_pathGraph_four :
    (SimpleGraph.pathGraph 4).somborCoindex = Real.sqrt 2 + 2 * Real.sqrt 5 := by
  have hed : (SimpleGraph.pathGraph 4)ᶜ.edgeFinset = {s(0, 2), s(0, 3), s(1, 3)} := by decide
  have hd : (SimpleGraph.pathGraph 4).degree 0 = 1 ∧ (SimpleGraph.pathGraph 4).degree 1 = 2 ∧
      (SimpleGraph.pathGraph 4).degree 2 = 2 ∧ (SimpleGraph.pathGraph 4).degree 3 = 1 := by decide
  rw [SimpleGraph.somborCoindex_def, SimpleGraph.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, hed]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Sym2.lift_mk, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, Nat.cast_one, Nat.cast_ofNat]
  have h5a : Real.sqrt ((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
  have h5b : Real.sqrt ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
  have h2 : Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 2 := by norm_num
  rw [h5a, h5b, h2]; ring

private def cycleGraphFiveDeleteEdgeIso :
    (SimpleGraph.cycleGraph 5).deleteEdges {s(0, 1)} ≃g SimpleGraph.pathGraph 5 where
  toFun i := i - 1
  invFun i := i + 1
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' {a b} := by revert a b; decide

private lemma pathGraph_five_sup_fromEdgeSet_eq_cycleGraph_five :
    SimpleGraph.pathGraph 5 ⊔ SimpleGraph.fromEdgeSet {s(0, 4)} = SimpleGraph.cycleGraph 5 := by
  ext a b; revert a b; decide

private lemma somborCoindex_cycleGraph_six :
    (SimpleGraph.cycleGraph 6).somborCoindex = 18 * Real.sqrt 2 := by
  have hmc : #(SimpleGraph.cycleGraph 6)ᶜ.edgeFinset = 9 := by
    rw [card_compl_edges_cycleGraph 6 (by decide)]; decide
  rw [isRegularOfDegree_cycleGraph_six.somborCoindex_eq, hmc]; push_cast; ring

private lemma somborCoindex_compl_cycleGraph_six :
    (SimpleGraph.cycleGraph 6)ᶜ.somborCoindex = 18 * Real.sqrt 2 := by
  have hreg : (SimpleGraph.cycleGraph 6)ᶜ.IsRegularOfDegree 3 := by
    simpa using isRegularOfDegree_cycleGraph_six.compl
  have hm : #(SimpleGraph.cycleGraph 6)ᶜᶜ.edgeFinset = 6 := by
    rw [card_edgeFinset_compl_compl, SimpleGraph.card_edgeFinset_cycleGraph (by decide)]
  rw [hreg.somborCoindex_eq, hm]; push_cast; ring

private lemma firstZagrebCoindex_cycleGraph_six :
    (SimpleGraph.cycleGraph 6).firstZagrebCoindex = 36 := by
  have hmc : #(SimpleGraph.cycleGraph 6)ᶜ.edgeFinset = 9 := by
    rw [card_compl_edges_cycleGraph 6 (by decide)]; decide
  rw [isRegularOfDegree_cycleGraph_six.firstZagrebCoindex_eq, hmc]; norm_num

end Helpers

/-! ### 1. Edge Deletion and Addition: Disproofs and Repaired Bounds -/

section EdgeSurgery

/-- Counterexample on $C_5$: deleting the edge $s(0, 1)$ strictly decreases the Sombor coindex,
since $\overline{SO}(C_5 - e) = \overline{SO}(P_5) = 3\sqrt{2} + 4\sqrt{5} < 10\sqrt{2} =
\overline{SO}(C_5)$. -/
theorem remark_3_1_i_counterexample_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).Adj 0 1 ∧
      ((SimpleGraph.cycleGraph 5).deleteEdges {s(0, 1)}).somborCoindex <
        (SimpleGraph.cycleGraph 5).somborCoindex := by
  refine ⟨by decide, ?_⟩
  rw [cycleGraphFiveDeleteEdgeIso.somborCoindex_eq, somborCoindex_pathGraph_five,
    somborCoindex_cycleGraph_five]
  linarith [four_sqrt_five_lt_seven_sqrt_two]

/-- Universal disproof of edge-deletion monotonicity for the Sombor coindex (even in weak form). -/
theorem not_remark_3_1_i :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (u v : V), G.Adj u v → G.somborCoindex ≤ (G.deleteEdges {s(u, v)}).somborCoindex := by
  intro hall
  have ⟨hadj, hlt⟩ := remark_3_1_i_counterexample_cycleGraph_five
  exact not_le_of_gt hlt (hall (Fin 5) (SimpleGraph.cycleGraph 5) 0 1 hadj)

/-- Counterexample on $P_5$: adding the non-edge $s(0, 4)$ strictly increases the Sombor coindex,
since $P_5 + s(0, 4) = C_5$ and $\overline{SO}(P_5) = 3\sqrt{2} + 4\sqrt{5} < 10\sqrt{2} =
\overline{SO}(C_5)$. -/
theorem remark_3_1_ii_counterexample_pathGraph_five :
    ((0 : Fin 5) ≠ 4 ∧ ¬ (SimpleGraph.pathGraph 5).Adj 0 4) ∧
      (SimpleGraph.pathGraph 5).somborCoindex <
        (SimpleGraph.pathGraph 5 ⊔ SimpleGraph.fromEdgeSet {s(0, 4)}).somborCoindex := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  have hiso : SimpleGraph.pathGraph 5 ⊔ SimpleGraph.fromEdgeSet {s(0, 4)} ≃g
      SimpleGraph.cycleGraph 5 :=
    ⟨Equiv.refl _, fun {_ _} ↦ by rw [pathGraph_five_sup_fromEdgeSet_eq_cycleGraph_five]; rfl⟩
  rw [hiso.somborCoindex_eq, somborCoindex_pathGraph_five, somborCoindex_cycleGraph_five]
  linarith [four_sqrt_five_lt_seven_sqrt_two]

/-- Universal disproof of edge-addition anti-monotonicity for the Sombor coindex (even in weak
form). -/
theorem not_remark_3_1_ii :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (u v : V), u ≠ v → ¬ G.Adj u v →
        (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).somborCoindex ≤ G.somborCoindex := by
  intro hall
  have ⟨⟨hne, hnadj⟩, hlt⟩ := remark_3_1_ii_counterexample_pathGraph_five
  exact not_le_of_gt hlt (hall (Fin 5) (SimpleGraph.pathGraph 5) 0 4 hne hnadj)

private lemma somborCoindex_deleteEdge_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).somborCoindex =
      Real.sqrt (((G.degree u - 1 : ℕ) : ℝ) ^ 2 + ((G.degree v - 1 : ℕ) : ℝ) ^ 2) +
        Gᶜ.edgeWeightSum
          (fun x y ↦ Real.sqrt (((G.deleteEdges {s(u, v)}).degree x : ℝ) ^ 2 +
            ((G.deleteEdges {s(u, v)}).degree y : ℝ) ^ 2))
          (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := by
  let H := G.deleteEdges {s(u, v)}
  have hcompl_set : Hᶜ.edgeFinset = insert s(u, v) Gᶜ.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj,
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_insert, H]
      by_cases hxy : s(x, y) = s(u, v)
      · have hne : x ≠ y := by
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact G.ne_of_adj huv
          · exact (G.ne_of_adj huv).symm
        simp [hxy, hne]
      · simp [hxy]
  have hnotmem : s(u, v) ∉ Gᶜ.edgeFinset := by
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.compl_adj, huv]
  rw [SimpleGraph.somborCoindex_def, SimpleGraph.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset,
    hcompl_set, Finset.sum_insert hnotmem, Sym2.lift_mk, SimpleGraph.edgeWeightSum_def]
  have hdu : (G.deleteEdges {s(u, v)}).degree u = G.degree u - 1 := by
    simpa using G.degree_deleteEdge_of_adj huv u
  have hdv : (G.deleteEdges {s(u, v)}).degree v = G.degree v - 1 := by
    simpa using G.degree_deleteEdge_of_adj huv v
  dsimp only
  rw [hdu, hdv]

/-- Sharp upper bound on the Sombor coindex after deleting an edge `s(u, v)` from `G`. -/
theorem somborCoindex_deleteEdge_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).somborCoindex ≤
      G.somborCoindex +
        Real.sqrt (((G.degree u - 1 : ℕ) : ℝ) ^ 2 + ((G.degree v - 1 : ℕ) : ℝ) ^ 2) := by
  rw [somborCoindex_deleteEdge_decomp G huv, add_comm G.somborCoindex]
  refine add_le_add_right ?_ _
  rw [SimpleGraph.somborCoindex_def, SimpleGraph.edgeDegreeCoindexSum_def]
  refine Gᶜ.edgeWeightSum_le_edgeWeightSum _ _ fun x y _ ↦ ?_
  have hle : ∀ z : V, (G.deleteEdges {s(u, v)}).degree z ≤ G.degree z := fun z ↦ by
    rw [G.degree_deleteEdge_of_adj huv z]; split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hle x)) 2)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hle y)) 2))

/-- Sharp lower bound on the Sombor coindex after deleting an edge `s(u, v)` from `G`. -/
theorem somborCoindex_le_deleteEdge_add_compl_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.somborCoindex +
        Real.sqrt (((G.degree u - 1 : ℕ) : ℝ) ^ 2 + ((G.degree v - 1 : ℕ) : ℝ) ^ 2) -
        (Gᶜ.degree u : ℝ) - (Gᶜ.degree v : ℝ) ≤
      (G.deleteEdges {s(u, v)}).somborCoindex := by
  let H := G.deleteEdges {s(u, v)}
  let δ : V → ℝ := fun x ↦ if x = u ∨ x = v then 1 else 0
  have hdeg_diff : ∀ x : V, (G.degree x : ℝ) - (H.degree x : ℝ) = δ x := fun x ↦ by
    have hd : H.degree x = if x = u ∨ x = v then G.degree x - 1 else G.degree x :=
      G.degree_deleteEdge_of_adj huv x
    rw [hd]
    by_cases hx : x = u ∨ x = v
    · have h1 : 1 ≤ G.degree x := by
        rcases hx with rfl | rfl
        · exact huv.degree_pos_left
        · exact huv.symm.degree_pos_left
      simp only [hx, ↓reduceIte, δ, Nat.cast_sub h1, Nat.cast_one]; ring
    · simp [hx, δ]
  have hdeg_le : ∀ x : V, (H.degree x : ℝ) ≤ (G.degree x : ℝ) := fun x ↦ by
    have hd := hdeg_diff x
    have hnn : 0 ≤ δ x := by dsimp [δ]; split_ifs <;> norm_num
    linarith
  have hsum_δ : Gᶜ.edgeWeightSum (fun x y ↦ δ x + δ y) (fun _ _ ↦ add_comm _ _) =
      (Gᶜ.degree u : ℝ) + (Gᶜ.degree v : ℝ) := by
    rw [Gᶜ.edgeWeightSum_add_eq_sum_degree_mul δ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, Finset.mem_univ v⟩)]
    have hz : ∑ x ∈ (Finset.univ.erase u).erase v, (Gᶜ.degree x : ℝ) * δ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx; simp [δ, hx.2.1, hx.1]
    rw [hz, add_zero]; simp [δ]
  have hbound : G.somborCoindex ≤
      Gᶜ.edgeWeightSum
        (fun x y ↦ Real.sqrt ((H.degree x : ℝ) ^ 2 + (H.degree y : ℝ) ^ 2))
        (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) +
      ((Gᶜ.degree u : ℝ) + (Gᶜ.degree v : ℝ)) := by
    rw [← hsum_δ, ← Gᶜ.edgeWeightSum_add, SimpleGraph.somborCoindex_def,
      SimpleGraph.edgeDegreeCoindexSum_def]
    refine Gᶜ.edgeWeightSum_le_edgeWeightSum _ _ fun x y _ ↦ ?_
    have hstep := sqrt_sq_add_sq_sub_le (Nat.cast_nonneg (H.degree x))
      (Nat.cast_nonneg (H.degree y)) (hdeg_le x) (hdeg_le y)
    rw [hdeg_diff x, hdeg_diff y] at hstep; linarith
  rw [somborCoindex_deleteEdge_decomp G huv]; linarith

/-- Exact Sombor coindex formula when deleting an edge between two universal vertices. -/
theorem somborCoindex_deleteEdge_of_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hu : G.degree u = Fintype.card V - 1) (hv : G.degree v = Fintype.card V - 1) :
    (G.deleteEdges {s(u, v)}).somborCoindex =
      G.somborCoindex + ((Fintype.card V - 2 : ℕ) : ℝ) * Real.sqrt 2 := by
  have hcu : Gᶜ.degree u = 0 := by rw [G.degree_compl, hu, Nat.sub_self]
  have hcv : Gᶜ.degree v = 0 := by rw [G.degree_compl, hv, Nat.sub_self]
  have hup := somborCoindex_deleteEdge_le G huv
  have hlo := somborCoindex_le_deleteEdge_add_compl_degrees G huv
  rw [hcu, hcv, Nat.cast_zero, sub_zero, sub_zero] at hlo
  have hterm : Real.sqrt (((G.degree u - 1 : ℕ) : ℝ) ^ 2 + ((G.degree v - 1 : ℕ) : ℝ) ^ 2) =
      ((Fintype.card V - 2 : ℕ) : ℝ) * Real.sqrt 2 := by
    rw [hu, hv, Nat.sub_sub, show 1 + 1 = 2 by rfl, ← two_mul,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]
  rw [hterm] at hup hlo
  exact le_antisymm hup hlo

/-- Strict increase of the Sombor coindex when deleting an edge between two universal vertices in a
graph on at least three vertices. -/
theorem somborCoindex_lt_deleteEdge_of_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hu : G.degree u = Fintype.card V - 1) (hv : G.degree v = Fintype.card V - 1)
    (hcard : 3 ≤ Fintype.card V) :
    G.somborCoindex < (G.deleteEdges {s(u, v)}).somborCoindex := by
  rw [somborCoindex_deleteEdge_of_universal G huv hu hv]
  have hpos : (0 : ℝ) < ((Fintype.card V - 2 : ℕ) : ℝ) * Real.sqrt 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr zero_lt_two)
  linarith

/-- Exact Sombor coindex formula when adding the non-edge between two almost-universal vertices
(vertices of degree $|V| - 2$). -/
theorem somborCoindex_sup_fromEdgeSet_of_almost_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v)
    (hu : G.degree u = Fintype.card V - 2) (hv : G.degree v = Fintype.card V - 2) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).somborCoindex =
      G.somborCoindex - ((Fintype.card V - 2 : ℕ) : ℝ) * Real.sqrt 2 := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hcard2 : 2 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_injective (fun b : Bool ↦ if b then u else v)
      (fun a b hab ↦ by cases a <;> cases b <;> simp_all [hne.symm])
    simpa using hle
  have hadj' : G'.Adj u v := Or.inr ⟨Set.mem_singleton _, hne⟩
  let hiso_edge : G' ≃g G ⊔ SimpleGraph.edge u v :=
    ⟨Equiv.refl V, fun {x y} ↦ by
      change G'.Adj x y ↔ (G ⊔ SimpleGraph.edge u v).Adj x y
      simp only [G', fromEdgeSet_singleton_eq_edge u v]⟩
  have hdu' : G'.degree u = Fintype.card V - 1 := by
    have hdeg := hiso_edge.degree_eq u
    have hd : (G ⊔ SimpleGraph.edge u v).degree u = G.degree u + 1 := by
      simpa using G.degree_sup_edge_of_not_adj hne huv u
    change (G ⊔ SimpleGraph.edge u v).degree u = G'.degree u at hdeg
    omega
  have hdv' : G'.degree v = Fintype.card V - 1 := by
    have hdeg := hiso_edge.degree_eq v
    have hd : (G ⊔ SimpleGraph.edge u v).degree v = G.degree v + 1 := by
      simpa using G.degree_sup_edge_of_not_adj hne huv v
    change (G ⊔ SimpleGraph.edge u v).degree v = G'.degree v at hdeg
    omega
  have hiso_del : G'.deleteEdges {s(u, v)} ≃g G :=
    ⟨Equiv.refl V, fun {x y} ↦ by
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff, Equiv.refl_apply, G']
      by_cases hxy : s(x, y) = s(u, v)
      · have hnG : ¬ G.Adj x y := by
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact fun h ↦ huv h.symm
        simp [hxy, hnG]
      · simp [hxy]⟩
  have hformula := somborCoindex_deleteEdge_of_universal G' hadj' hdu' hdv'
  rw [hiso_del.somborCoindex_eq] at hformula
  linarith

/-- Strict decrease of the Sombor coindex when adding the non-edge between two almost-universal
vertices in a graph on at least three vertices. -/
theorem somborCoindex_sup_fromEdgeSet_lt_of_almost_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v)
    (hu : G.degree u = Fintype.card V - 2) (hv : G.degree v = Fintype.card V - 2)
    (hcard : 3 ≤ Fintype.card V) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).somborCoindex < G.somborCoindex := by
  rw [somborCoindex_sup_fromEdgeSet_of_almost_universal G hne huv hu hv]
  have hpos : (0 : ℝ) < ((Fintype.card V - 2 : ℕ) : ℝ) * Real.sqrt 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr zero_lt_two)
  linarith

end EdgeSurgery

/-! ### 2. Degree Bounds, Regular Evaluation, and Vertex-Count Bound -/

section DegreeBounds
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower bound on the Sombor coindex in terms of vertex count, minimum degree, and maximum
degree: $\frac{\delta n}{\sqrt{2}}(n - 1 - \Delta) \le \overline{SO}(G)$. -/
theorem theorem_3_2_lower :
    (G.minDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
        ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) ≤
      G.somborCoindex := by
  have h2mc : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) ≤
      2 * (#Gᶜ.edgeFinset : ℝ) := by
    linarith [G.two_mul_card_edgeFinset_compl_real, (two_mul_card_edges_between G).2]
  have hfac : 0 ≤ Real.sqrt 2 * (G.minDegree : ℝ) / 2 := by positivity
  calc (G.minDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
          ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ))
      = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) *
          (Real.sqrt 2 * (G.minDegree : ℝ) / 2) := by rw [← mul_sqrt_two_div_two]; ring
    _ ≤ (2 * (#Gᶜ.edgeFinset : ℝ)) * (Real.sqrt 2 * (G.minDegree : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h2mc hfac
    _ = (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) := by ring
    _ ≤ G.somborCoindex := G.card_compl_mul_sqrt_two_mul_minDegree_le_somborCoindex

/-- Upper bound on the Sombor coindex in terms of vertex count, minimum degree, and maximum
degree: $\overline{SO}(G) \le \frac{\Delta n}{\sqrt{2}}(n - 1 - \delta)$. -/
theorem theorem_3_2_upper :
    G.somborCoindex ≤
      (G.maxDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
        ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) := by
  have h2mc : 2 * (#Gᶜ.edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) := by
    linarith [G.two_mul_card_edgeFinset_compl_real, (two_mul_card_edges_between G).1]
  have hfac : 0 ≤ Real.sqrt 2 * (G.maxDegree : ℝ) / 2 := by positivity
  calc G.somborCoindex
      ≤ (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) :=
        G.somborCoindex_le_card_compl_mul_sqrt_two_mul_maxDegree
    _ = (2 * (#Gᶜ.edgeFinset : ℝ)) * (Real.sqrt 2 * (G.maxDegree : ℝ) / 2) := by ring
    _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) *
          (Real.sqrt 2 * (G.maxDegree : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h2mc hfac
    _ = (G.maxDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
          ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) := by rw [← mul_sqrt_two_div_two]; ring

/-- Equality in the `[δ, Δ]` lower bound holds for every regular graph. -/
theorem theorem_3_2_lower_eq_of_isRegular (hreg : G.IsRegular) :
    G.somborCoindex =
      (G.minDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
        ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) := by
  have heq := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
  have hlo := theorem_3_2_lower G; have hup := theorem_3_2_upper G
  rw [heq] at hlo hup ⊢; exact le_antisymm hup hlo

/-- Equality in the `[δ, Δ]` upper bound holds for every regular graph. -/
theorem theorem_3_2_upper_eq_of_isRegular (hreg : G.IsRegular) :
    G.somborCoindex =
      (G.maxDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
        ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) := by
  have heq := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
  have hlo := theorem_3_2_lower G; have hup := theorem_3_2_upper G
  rw [heq] at hlo hup ⊢; exact le_antisymm hup hlo

/-- Exact Sombor coindex of an `r`-regular graph:
$\overline{SO}(G) = \frac{n r (n - 1 - r)}{\sqrt{2}}$. -/
theorem corollary_3_3 {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.somborCoindex =
      (Fintype.card V : ℝ) * (r : ℝ) * ((Fintype.card V : ℝ) - 1 - (r : ℝ)) / Real.sqrt 2 := by
  have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    exact_mod_cast hs.symm
  have h2mc : 2 * (#Gᶜ.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - (r : ℝ)) := by
    linarith [G.two_mul_card_edgeFinset_compl_real]
  rw [hreg.somborCoindex_eq,
    show (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (r : ℝ)) =
      (2 * (#Gᶜ.edgeFinset : ℝ)) * (r : ℝ) * Real.sqrt 2 / 2 by ring,
    h2mc, mul_sqrt_two_div_two]
  ring

/-- Upper bound on the Sombor coindex via $\Delta \le n - 1$:
$\overline{SO}(G) \le \frac{n(n - 1)(n - 1 - \delta)}{\sqrt{2}}$. -/
theorem remark_3_4 :
    G.somborCoindex ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) / Real.sqrt 2 := by
  cases isEmpty_or_nonempty V
  · rw [SimpleGraph.somborCoindex_def, G.edgeDegreeCoindexSum_eq_zero_of_subsingleton]; simp
  · have hδ_real : 0 ≤ (Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ) := by
      rw [← maxDegree_compl_real G]; exact Nat.cast_nonneg _
    have hΔ_real : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (0 : ℝ) ≤ (Gᶜ.minDegree : ℝ) := Nat.cast_nonneg _
      linarith [minDegree_compl_real G]
    have hnn : 0 ≤ (Fintype.card V : ℝ) / Real.sqrt 2 *
        ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) := by positivity
    calc G.somborCoindex
        ≤ (G.maxDegree : ℝ) * (Fintype.card V : ℝ) / Real.sqrt 2 *
            ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) := theorem_3_2_upper G
      _ = (G.maxDegree : ℝ) * ((Fintype.card V : ℝ) / Real.sqrt 2 *
            ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ))) := by ring
      _ ≤ ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) / Real.sqrt 2 *
            ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ))) :=
          mul_le_mul_of_nonneg_right hΔ_real hnn
      _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
            ((Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ)) / Real.sqrt 2 := by ring

end DegreeBounds

/-! ### 3. Bounds via the First Zagreb Coindex and First Zagreb Index -/

section ZagrebCoindexBounds
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Upper bound on the Sombor coindex in terms of the first Zagreb coindex, minimum degree, and
complement edge count:
$\overline{SO}(G) \le \overline{M}_1(G) - (2 - \sqrt{2})\,\delta\,\overline{m}$. -/
theorem theorem_3_5 :
    G.somborCoindex ≤
      G.firstZagrebCoindex - (2 - Real.sqrt 2) * (G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) := by
  have hadd : G.edgeDegreeCoindexSum
      (fun x y ↦ ((x : ℝ) + (y : ℝ)) + (-(2 - Real.sqrt 2) * (G.minDegree : ℝ)))
      (fun x y ↦ by rw [add_comm (x : ℝ)]) =
      G.firstZagrebCoindex - (2 - Real.sqrt 2) * (G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) := by
    rw [G.edgeDegreeCoindexSum_add (w₁ := fun x y ↦ (x : ℝ) + (y : ℝ))
      (w₂ := fun _ _ ↦ -(2 - Real.sqrt 2) * (G.minDegree : ℝ))
      (fun _ _ ↦ add_comm _ _) (fun _ _ ↦ rfl),
      ← SimpleGraph.firstZagrebCoindex_def, G.edgeDegreeCoindexSum_const]
    ring
  rw [← hadd, SimpleGraph.somborCoindex_def]
  refine G.edgeDegreeCoindexSum_le_edgeDegreeCoindexSum _ _ fun u v _ ↦ ?_
  have h1 := sqrt_sq_add_sq_le_add_sub_min (Nat.cast_nonneg (G.degree u))
    (Nat.cast_nonneg (G.degree v))
  have hmin : (G.minDegree : ℝ) ≤ min (G.degree u : ℝ) (G.degree v : ℝ) :=
    le_min (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.minDegree_le_degree v))
  nlinarith [two_sub_sqrt_two_pos]

/-- Equality holds in the Zagreb-coindex upper bound for every regular graph. -/
theorem theorem_3_5_eq_of_isRegular (hreg : G.IsRegular) :
    G.somborCoindex =
      G.firstZagrebCoindex - (2 - Real.sqrt 2) * (G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) := by
  rw [hreg.somborCoindex_eq_minDegree, hreg.firstZagrebCoindex_eq_minDegree]; ring

private lemma corollary_3_6_rhs_eq :
    2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex -
        (1 - 1 / Real.sqrt 2) *
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 2 * (#G.edgeFinset : ℝ)) *
          (G.minDegree : ℝ) =
      G.firstZagrebCoindex - (2 - Real.sqrt 2) * (G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) := by
  rw [G.firstZagrebCoindex_eq_two_mul_edges_mul_sub_firstZagrebIndex,
    ← G.two_mul_card_edgeFinset_compl_real]
  have hcoeff : (1 - 1 / Real.sqrt 2) * 2 = 2 - Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero]; linarith [hsq]
  linear_combination -((#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ)) * hcoeff

/-- Upper bound on the Sombor coindex in terms of edge count, vertex count, first Zagreb index, and
minimum degree. -/
theorem corollary_3_6 :
    G.somborCoindex ≤
      2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex -
        (1 - 1 / Real.sqrt 2) *
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 2 * (#G.edgeFinset : ℝ)) *
          (G.minDegree : ℝ) := by
  rw [corollary_3_6_rhs_eq]; exact theorem_3_5 G

/-- Equality holds in the first-Zagreb-index upper bound for every regular graph. -/
theorem corollary_3_6_eq_of_isRegular (hreg : G.IsRegular) :
    G.somborCoindex =
      2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex -
        (1 - 1 / Real.sqrt 2) *
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 2 * (#G.edgeFinset : ℝ)) *
          (G.minDegree : ℝ) := by
  rw [corollary_3_6_rhs_eq]; exact theorem_3_5_eq_of_isRegular G hreg

end ZagrebCoindexBounds

/-! ### 4. Joint Bounds with the Sombor Index of $G$ and $\overline{G}$ -/

section JointSomborBounds
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Upper bound on the sum of the Sombor index and Sombor coindex:
$SO(G) + \overline{SO}(G) \le \frac{n(n - 1)\Delta}{\sqrt{2}}$. -/
theorem theorem_3_7_i :
    G.somborIndex + G.somborCoindex ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (G.maxDegree : ℝ) / Real.sqrt 2 := by
  have hsum : 2 * ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    linarith [G.two_mul_card_edgeFinset_compl_real]
  calc G.somborIndex + G.somborCoindex
      ≤ (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) +
          (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) :=
        add_le_add G.somborIndex_le_card_mul_sqrt_two_mul_maxDegree
          G.somborCoindex_le_card_compl_mul_sqrt_two_mul_maxDegree
    _ = (2 * ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ))) * (G.maxDegree : ℝ) * Real.sqrt 2 / 2 :=
        by ring
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (G.maxDegree : ℝ) / Real.sqrt 2 := by
        rw [hsum, mul_sqrt_two_div_two]

/-- Equality holds in the upper bound on $SO(G) + \overline{SO}(G)$ for every regular graph. -/
theorem theorem_3_7_i_eq_of_isRegular (hreg : G.IsRegular) :
    G.somborIndex + G.somborCoindex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (G.maxDegree : ℝ) / Real.sqrt 2 := by
  have heq := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
  have hsum : 2 * ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    linarith [G.two_mul_card_edgeFinset_compl_real]
  rw [hreg.somborIndex_eq_minDegree, hreg.somborCoindex_eq_minDegree, heq]
  calc (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) +
          (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ))
      = (2 * ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ))) * (G.maxDegree : ℝ) * Real.sqrt 2 / 2 :=
        by ring
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (G.maxDegree : ℝ) / Real.sqrt 2 := by
        rw [hsum, mul_sqrt_two_div_two]

/-- Upper bound on the sum of the complement Sombor index and the Sombor coindex:
$SO(\overline{G}) + \overline{SO}(G) \le \overline{m}(n - 1 + \Delta - \delta)\sqrt{2}$. -/
theorem theorem_3_7_ii :
    Gᶜ.somborIndex + G.somborCoindex ≤
      (#Gᶜ.edgeFinset : ℝ) *
        ((Fintype.card V : ℝ) - 1 + (G.maxDegree : ℝ) - (G.minDegree : ℝ)) * Real.sqrt 2 := by
  cases isEmpty_or_nonempty V
  · rw [SimpleGraph.somborIndex_def, SimpleGraph.somborCoindex_def,
      Gᶜ.edgeDegreeSum_eq_zero_of_subsingleton, G.edgeDegreeCoindexSum_eq_zero_of_subsingleton]
    have hm : #Gᶜ.edgeFinset = 0 :=
      Nat.le_zero.mp (by simpa using Gᶜ.card_edgeFinset_le_card_choose_two)
    simp [hm]
  · have h1 := Gᶜ.somborIndex_le_card_mul_sqrt_two_mul_maxDegree
    rw [maxDegree_compl_real G] at h1
    linarith [G.somborCoindex_le_card_compl_mul_sqrt_two_mul_maxDegree]

/-- Equality holds in the upper bound on $SO(\overline{G}) + \overline{SO}(G)$ for every regular
graph. -/
theorem theorem_3_7_ii_eq_of_isRegular (hreg : G.IsRegular) :
    Gᶜ.somborIndex + G.somborCoindex =
      (#Gᶜ.edgeFinset : ℝ) *
        ((Fintype.card V : ℝ) - 1 + (G.maxDegree : ℝ) - (G.minDegree : ℝ)) * Real.sqrt 2 := by
  cases isEmpty_or_nonempty V
  · rw [SimpleGraph.somborIndex_def, SimpleGraph.somborCoindex_def,
      Gᶜ.edgeDegreeSum_eq_zero_of_subsingleton, G.edgeDegreeCoindexSum_eq_zero_of_subsingleton]
    have hm : #Gᶜ.edgeFinset = 0 :=
      Nat.le_zero.mp (by simpa using Gᶜ.card_edgeFinset_le_card_choose_two)
    simp [hm]
  · rw [hreg.compl.somborIndex_eq_minDegree, hreg.somborCoindex_eq_minDegree,
      minDegree_compl_real G, G.isRegular_iff_minDegree_eq_maxDegree.mp hreg]
    ring

end JointSomborBounds

/-! ### 5. Complement Sum Bound: Disproofs and Sharp Repairs -/

section ComplementSumBounds

/-- Counterexample on $\overline{C_6}$ disproving the literal complement-sum inequality: for
$G = \overline{C_6}$, $\overline{SO}(G) + \overline{SO}(\overline{G}) = 36\sqrt{2}$ exceeds
$2\overline{M}_1(G) - (2 - \sqrt{2})\,\delta(G)\,\binom{6}{2} = 45\sqrt{2} - 18$. -/
theorem theorem_3_8_counterexample_compl_cycleGraph_six :
    2 * (SimpleGraph.cycleGraph 6)ᶜ.firstZagrebCoindex -
        (2 - Real.sqrt 2) * ((SimpleGraph.cycleGraph 6)ᶜ.minDegree : ℝ) *
          ((Fintype.card (Fin 6)).choose 2 : ℝ) <
      (SimpleGraph.cycleGraph 6)ᶜ.somborCoindex +
        ((SimpleGraph.cycleGraph 6)ᶜ)ᶜ.somborCoindex := by
  have hmin : (SimpleGraph.cycleGraph 6)ᶜ.minDegree = 3 := by
    have hreg : (SimpleGraph.cycleGraph 6)ᶜ.IsRegularOfDegree 3 := by
      simpa using isRegularOfDegree_cycleGraph_six.compl
    obtain ⟨v, hv⟩ := (SimpleGraph.cycleGraph 6)ᶜ.exists_minimal_degree_vertex
    rw [hv, hreg v]
  have hch_nat : (Fintype.card (Fin 6)).choose 2 = 15 := by decide
  have hch : ((Fintype.card (Fin 6)).choose 2 : ℝ) = 15 := by exact_mod_cast hch_nat
  rw [SimpleGraph.firstZagrebCoindex_compl, firstZagrebCoindex_cycleGraph_six, hmin, hch,
    somborCoindex_compl_cycleGraph_six, somborCoindex_compl_compl, somborCoindex_cycleGraph_six]
  push_cast
  linarith [two_sub_sqrt_two_pos]

/-- Universal disproof of the literal complement-sum inequality using the single-graph minimum
degree $\delta(G)$ in place of both $\delta(G)$ and $\delta(\overline{G})$. -/
theorem not_theorem_3_8_literal :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.somborCoindex + Gᶜ.somborCoindex ≤
        2 * G.firstZagrebCoindex -
          (2 - Real.sqrt 2) * (G.minDegree : ℝ) * ((Fintype.card V).choose 2 : ℝ) := by
  intro hall
  exact not_le_of_gt theorem_3_8_counterexample_compl_cycleGraph_six
    (hall (Fin 6) (SimpleGraph.cycleGraph 6)ᶜ)

/-- Counterexample on $C_6$ disproving the regular-equality claim in the literal complement-sum
bound: $C_6$ is regular, yet strict inequality holds. -/
theorem theorem_3_8_regular_equality_counterexample_cycleGraph_six :
    (SimpleGraph.cycleGraph 6).IsRegular ∧
      (SimpleGraph.cycleGraph 6).somborCoindex + (SimpleGraph.cycleGraph 6)ᶜ.somborCoindex <
        2 * (SimpleGraph.cycleGraph 6).firstZagrebCoindex -
          (2 - Real.sqrt 2) * ((SimpleGraph.cycleGraph 6).minDegree : ℝ) *
            ((Fintype.card (Fin 6)).choose 2 : ℝ) := by
  refine ⟨isRegularOfDegree_cycleGraph_six.isRegular, ?_⟩
  have hmin : (SimpleGraph.cycleGraph 6).minDegree = 2 := by
    obtain ⟨v, hv⟩ := (SimpleGraph.cycleGraph 6).exists_minimal_degree_vertex
    rw [hv, isRegularOfDegree_cycleGraph_six v]
  have hch_nat : (Fintype.card (Fin 6)).choose 2 = 15 := by decide
  have hch : ((Fintype.card (Fin 6)).choose 2 : ℝ) = 15 := by exact_mod_cast hch_nat
  rw [somborCoindex_cycleGraph_six, somborCoindex_compl_cycleGraph_six,
    firstZagrebCoindex_cycleGraph_six, hmin, hch]
  push_cast
  linarith [two_sub_sqrt_two_pos]

section RepairedComplementSum
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp repaired complement-sum upper bound retaining both $\delta(G)$ and $\delta(\overline{G})$:
$\overline{SO}(G) + \overline{SO}(\overline{G}) \le 2\overline{M}_1(G) - (2 - \sqrt{2})\bigl(
\delta(G)\,\overline{m} + \delta(\overline{G})\,m\bigr)$. -/
theorem theorem_3_8_repaired :
    G.somborCoindex + Gᶜ.somborCoindex ≤
      2 * G.firstZagrebCoindex -
        (2 - Real.sqrt 2) *
          ((G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) +
            (Gᶜ.minDegree : ℝ) * (#G.edgeFinset : ℝ)) := by
  have h1 := theorem_3_5 G
  have h2 := theorem_3_5 Gᶜ
  rw [SimpleGraph.firstZagrebCoindex_compl, card_edgeFinset_compl_compl] at h2
  linarith

/-- Equality holds in the sharp repaired complement-sum bound for every regular graph. -/
theorem theorem_3_8_repaired_eq_of_isRegular (hreg : G.IsRegular) :
    G.somborCoindex + Gᶜ.somborCoindex =
      2 * G.firstZagrebCoindex -
        (2 - Real.sqrt 2) *
          ((G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) +
            (Gᶜ.minDegree : ℝ) * (#G.edgeFinset : ℝ)) := by
  have h1 := theorem_3_5_eq_of_isRegular G hreg
  have h2 := theorem_3_5_eq_of_isRegular Gᶜ hreg.compl
  rw [SimpleGraph.firstZagrebCoindex_compl, card_edgeFinset_compl_compl] at h2
  linarith

/-- Sharp repaired complement-sum upper bound on nonempty vertex sets, writing
$\delta(\overline{G}) = |V| - 1 - \Delta(G)$. -/
theorem theorem_3_8_repaired_maxDegree [Nonempty V] :
    G.somborCoindex + Gᶜ.somborCoindex ≤
      2 * G.firstZagrebCoindex -
        (2 - Real.sqrt 2) *
          ((G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) +
            ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) * (#G.edgeFinset : ℝ)) := by
  rw [← minDegree_compl_real G]; exact theorem_3_8_repaired G

/-- Equality holds in the maximum-degree form of the sharp repaired complement-sum bound for every
regular graph on a nonempty vertex set. -/
theorem theorem_3_8_repaired_maxDegree_eq_of_isRegular [Nonempty V] (hreg : G.IsRegular) :
    G.somborCoindex + Gᶜ.somborCoindex =
      2 * G.firstZagrebCoindex -
        (2 - Real.sqrt 2) *
          ((G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) +
            ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) * (#G.edgeFinset : ℝ)) := by
  rw [← minDegree_compl_real G]; exact theorem_3_8_repaired_eq_of_isRegular G hreg

/-- Binomial corollary of the repaired complement-sum bound using
$\min(\delta(G), \delta(\overline{G}))$. -/
theorem theorem_3_8_repaired_min_choose_two :
    G.somborCoindex + Gᶜ.somborCoindex ≤
      2 * G.firstZagrebCoindex -
        (2 - Real.sqrt 2) * ((min G.minDegree Gᶜ.minDegree : ℕ) : ℝ) *
          ((Fintype.card V).choose 2 : ℝ) := by
  have hch : ((Fintype.card V).choose 2 : ℝ) = (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) := by
    exact_mod_cast G.card_edgeFinset_add_card_edgeFinset_compl.symm
  have hterm1 : ((min G.minDegree Gᶜ.minDegree : ℕ) : ℝ) * (#Gᶜ.edgeFinset : ℝ) ≤
      (G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)
  have hterm2 : ((min G.minDegree Gᶜ.minDegree : ℕ) : ℝ) * (#G.edgeFinset : ℝ) ≤
      (Gᶜ.minDegree : ℝ) * (#G.edgeFinset : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (show
      ((min G.minDegree Gᶜ.minDegree : ℕ) : ℝ) * ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) ≤
        (G.minDegree : ℝ) * (#Gᶜ.edgeFinset : ℝ) + (Gᶜ.minDegree : ℝ) * (#G.edgeFinset : ℝ) by
      linarith) (le_of_lt two_sub_sqrt_two_pos)
  rw [hch]; linarith [theorem_3_8_repaired G]

/-- Conditional recovery of the single-minimum-degree complement-sum bound whenever
$\delta(G) \le \delta(\overline{G})$. -/
theorem theorem_3_8_of_minDegree_le_compl (h : G.minDegree ≤ Gᶜ.minDegree) :
    G.somborCoindex + Gᶜ.somborCoindex ≤
      2 * G.firstZagrebCoindex -
        (2 - Real.sqrt 2) * (G.minDegree : ℝ) * ((Fintype.card V).choose 2 : ℝ) := by
  have hcor := theorem_3_8_repaired_min_choose_two G
  rwa [min_eq_left h] at hcor

end RepairedComplementSum
end ComplementSumBounds

/-! ### 6. Non-Vacuity Witness on a Non-Regular Graph -/

section NonVacuity

/-- Non-vacuity witness on the non-regular path graph $P_4$: $P_4$ is not regular and satisfies
$\overline{SO}(P_4) = \sqrt{2} + 2\sqrt{5}$. -/
theorem nonregular_witness_pathGraph_four :
    ¬ (SimpleGraph.pathGraph 4).IsRegular ∧
      (SimpleGraph.pathGraph 4).somborCoindex = Real.sqrt 2 + 2 * Real.sqrt 5 := by
  refine ⟨?_, somborCoindex_pathGraph_four⟩
  rintro ⟨d, hd⟩
  have h0 : (SimpleGraph.pathGraph 4).degree 0 = 1 := by decide
  have h1 : (SimpleGraph.pathGraph 4).degree 1 = 2 := by decide
  have := hd 0; have := hd 1; omega

end NonVacuity

end Papers.arxiv_2109_03108
