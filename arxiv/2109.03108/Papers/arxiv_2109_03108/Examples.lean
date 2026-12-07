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
public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Section 2: Sombor Index Examples, Sombor Coindex, and Coindex Examples

Formalization (under standard Lean axioms) of Section 2 of *On Sombor coindex of graphs*
(`arXiv:2109.03108v2`):

1. **Sombor index examples (Example 2.1(i)–(iii))**: exact formulas for the complete graph
   $K_n$ (`somborIndex_top`), edgeless graph $\overline{K_n}$ (`somborIndex_bot`), cycle graph
   $C_n$ for $n \ge 3$ (`cycleGraph_isRegularOfDegree_two`, `somborIndex_cycleGraph`), and path
   graph $P_n$ (`somborIndex_pathGraph_two_eq_top`, `somborIndex_pathGraph_two`,
   `somborIndex_pathGraph`).
2. **Definition and reformulation of Sombor coindex (Definition 2.1 & Remark 2.1)**:
   summation over non-adjacent distinct pairs (`somborCoindex_eq_sum_nonadj`) and over
   $E(\overline{G})$ (`somborCoindex_eq_sum_compl_edgeFinset`), together with the $C_4$ separation
   witness showing $\overline{SO}(C_4) \neq SO(\overline{C_4})$
   (`somborCoindex_ne_somborIndex_compl_witness`).
3. **Sombor coindex examples (Example 2.2(i)–(iii))**: vanishing on $K_n$ and $\overline{K_n}$
   (`somborCoindex_top`, `somborCoindex_bot`), complement edge count and coindex of $C_n$ for
   $n \ge 3$ (`card_edgeFinset_compl_cycleGraph`, `somborCoindex_cycleGraph`), `(x, y)`-edge
   classification `degPairEdges` and exact counts in $\overline{P_n}$ (`1` edge of type `(1, 1)`,
   `2(n - 3)` edges of type `(1, 2)`, and `(n - 3).choose 2` edges of type `(2, 2)`), explicit
   disproof of the source paper's prose `(n - 4).choose 2` claim on $P_5$
   (`pathGraph_five_degTwo_compl_count_ne`,
   `not_forall_degPairEdges_pathGraph_two_two_eq_sub_four`), and the resulting Sombor coindex
   formula for $P_n$ (`somborCoindex_pathGraph`).

## Formalization Notes

In Example 2.2(iii), the paper states that $\overline{P_n}$ ($n \ge 3$) has $\binom{n - 4}{2}$
edges of type $(2, 2)$. The actual count is $\binom{n - 3}{2}$ (witnessed by $P_5$, where
$\overline{P_5}$ has $1 \neq \binom{5 - 4}{2}$ edge of type $(2, 2)$), which matches the paper's
subsequent formula $\overline{SO}(P_n) = [(n - 4)(n - 3) + 1]\sqrt{2} + 2(n - 3)\sqrt{5}$.
-/

public section

namespace Papers.arxiv_2109_03108

open scoped Finset

/-! ### 1. Structural Helpers for `pathGraph` and Binomial Coefficients -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]

private lemma nat_choose_two_cast (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  rcases n with _ | k
  · simp
  · have hr : (2 : ℝ) * ((Nat.succ k).choose 2 : ℝ) =
        ((k + 1 : ℕ) : ℝ) * ((k : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hr ⊢
    linarith

private lemma sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i.val = 0) :
    (SimpleGraph.pathGraph n).degree i = 1 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i.val = n - 1) :
    (SimpleGraph.pathGraph n).degree i = 1 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

private lemma degree_pathGraph_interior {n : ℕ} {i : Fin n} (h0 : 0 < i.val)
    (hn : i.val + 1 < n) : (SimpleGraph.pathGraph n).degree i = 2 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_pair]
  intro heq
  have hval := congrArg Fin.val heq
  dsimp at hval
  omega

private lemma degree_pathGraph_one_or_two {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v = 1 ∨ (SimpleGraph.pathGraph n).degree v = 2 := by
  by_cases h0 : v.val = 0
  · exact Or.inl (degree_pathGraph_zero hn h0)
  · by_cases hl : v.val = n - 1
    · exact Or.inl (degree_pathGraph_last hn hl)
    · exact Or.inr (degree_pathGraph_interior (by omega) (by omega))

private lemma degree_pathGraph_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v = 1 ↔ v.val = 0 ∨ v.val = n - 1 := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have h2 : (SimpleGraph.pathGraph n).degree v = 2 :=
      degree_pathGraph_interior (by omega) (by omega)
    omega
  · rintro (h0 | hl)
    · exact degree_pathGraph_zero hn h0
    · exact degree_pathGraph_last hn hl

private lemma degree_pathGraph_eq_two_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v = 2 ↔ 0 < v.val ∧ v.val + 1 < n := by
  refine ⟨fun hd ↦ ?_, fun ⟨h0, hn1⟩ ↦ degree_pathGraph_interior h0 hn1⟩
  by_contra hnot
  have hor : v.val = 0 ∨ v.val = n - 1 := by omega
  have h1 : (SimpleGraph.pathGraph n).degree v = 1 :=
    (degree_pathGraph_eq_one_iff hn v).mpr hor
  omega

private def pathEdge {n : ℕ} (k : Fin (n - 1)) : Sym2 (Fin n) :=
  s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)

private lemma pathEdge_mem {n : ℕ} (k : Fin (n - 1)) :
    pathEdge k ∈ (SimpleGraph.pathGraph n).edgeFinset := by
  dsimp [pathEdge]
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
  exact Or.inl rfl

private lemma pathEdge_inj {n : ℕ} : Function.Injective (pathEdge (n := n)) := by
  intro a b hab
  simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext h1
  · omega

private lemma pathEdge_surj {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.pathGraph n).edgeFinset) : ∃ k : Fin (n - 1), pathEdge k = e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    rcases he with h | h
    · refine ⟨⟨u.val, by omega⟩, ?_⟩
      simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff]
      exact Or.inl ⟨trivial, h⟩
    · refine ⟨⟨v.val, by omega⟩, ?_⟩
      simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff]
      exact Or.inr ⟨trivial, h⟩

private lemma card_edgeFinset_pathGraph (n : ℕ) :
    #(SimpleGraph.pathGraph n).edgeFinset = n - 1 := by
  rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun k _ ↦ pathEdge k) (fun k _ ↦ pathEdge_mem k)
    (fun _ _ _ _ h ↦ pathEdge_inj h) (fun e he ↦ ?_)
  obtain ⟨k, rfl⟩ := pathEdge_surj he
  exact ⟨k, Finset.mem_univ k, rfl⟩

/-! ### 2. Example 2.1: Sombor Index of $K_n$, $\overline{K_n}$, $C_n$, and $P_n$ -/

/-- Example 2.1(i): $SO(K_n) = n(n - 1)^2 / \sqrt{2}$. -/
theorem somborIndex_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).somborIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / Real.sqrt 2 := by
  rw [SimpleGraph.somborIndex_top, nat_choose_two_cast]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · rw [Nat.cast_sub hpos, Nat.cast_one]
    have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hsq]

/-- Example 2.1(i): $SO(\overline{K_n}) = 0$. -/
theorem somborIndex_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).somborIndex = 0 :=
  SimpleGraph.somborIndex_bot

/-- Example 2.1(ii): for $n \ge 3$, the cycle graph $C_n$ is $2$-regular. -/
theorem cycleGraph_isRegularOfDegree_two {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ SimpleGraph.cycleGraph_degree_three_le

/-- Example 2.1(ii): for $n \ge 3$, $SO(C_n) = 2\sqrt{2}\,n$. -/
theorem somborIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).somborIndex = 2 * Real.sqrt 2 * (n : ℝ) := by
  rw [(cycleGraph_isRegularOfDegree_two hn).somborIndex_eq,
    SimpleGraph.card_edgeFinset_cycleGraph hn]
  push_cast
  ring

/-- Example 2.1(iii): $SO(P_2) = SO(K_2)$. -/
theorem somborIndex_pathGraph_two_eq_top :
    (SimpleGraph.pathGraph 2).somborIndex = (⊤ : SimpleGraph (Fin 2)).somborIndex := by
  let e : SimpleGraph.pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rw [SimpleGraph.pathGraph_two_eq_top]; exact Iff.rfl }
  exact e.somborIndex_eq

/-- Example 2.1(iii): $SO(P_2) = \sqrt{2}$. -/
theorem somborIndex_pathGraph_two :
    (SimpleGraph.pathGraph 2).somborIndex = Real.sqrt 2 := by
  rw [somborIndex_pathGraph_two_eq_top, somborIndex_top, Fintype.card_fin]
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  calc (2 : ℝ) * ((2 : ℝ) - 1) ^ 2 / Real.sqrt 2
      = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 := by rw [sqrt_two_sq]; ring
    _ = Real.sqrt 2 := mul_div_cancel_right₀ _ hsqrt

/-- Example 2.1(iii): for $n \ge 3$, $SO(P_n) = 2(n - 3)\sqrt{2} + 2\sqrt{5}$. -/
theorem somborIndex_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).somborIndex =
      2 * ((n : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.somborIndex_def, SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
  have hbij : (∑ e ∈ (SimpleGraph.pathGraph (m + 3)).edgeFinset,
      Sym2.lift ⟨fun u v ↦ Real.sqrt
        (((SimpleGraph.pathGraph (m + 3)).degree u : ℝ) ^ 2 +
          ((SimpleGraph.pathGraph (m + 3)).degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e) =
      ∑ k : Fin (m + 2), Real.sqrt
        (((SimpleGraph.pathGraph (m + 3)).degree ⟨k.val, by omega⟩ : ℝ) ^ 2 +
          ((SimpleGraph.pathGraph (m + 3)).degree ⟨k.val + 1, by omega⟩ : ℝ) ^ 2) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ pathEdge k) (fun k _ ↦ pathEdge_mem (n := m + 3) k)
      (fun _ _ _ _ h ↦ pathEdge_inj h) (fun e he ↦ ?_) (fun k _ ↦ rfl)
    obtain ⟨k, rfl⟩ := pathEdge_surj he
    exact ⟨k, Finset.mem_univ k, rfl⟩
  rw [hbij, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hfirst : Real.sqrt
      (((SimpleGraph.pathGraph (m + 3)).degree ⟨(0 : Fin (m + 2)).val, by omega⟩ : ℝ) ^ 2 +
        ((SimpleGraph.pathGraph (m + 3)).degree
          ⟨(0 : Fin (m + 2)).val + 1, by omega⟩ : ℝ) ^ 2) =
      Real.sqrt 5 := by
    rw [degree_pathGraph_zero (n := m + 3) (by omega) rfl,
      degree_pathGraph_interior (n := m + 3)
        (i := ⟨(0 : Fin (m + 2)).val + 1, by omega⟩) (by simp) (by simp)]
    norm_num
  have hlast : Real.sqrt
      (((SimpleGraph.pathGraph (m + 3)).degree
          ⟨(Fin.last m).succ.val, by omega⟩ : ℝ) ^ 2 +
        ((SimpleGraph.pathGraph (m + 3)).degree
          ⟨(Fin.last m).succ.val + 1, by omega⟩ : ℝ) ^ 2) =
      Real.sqrt 5 := by
    rw [degree_pathGraph_interior (n := m + 3) (i := ⟨(Fin.last m).succ.val, by omega⟩)
        (by simp) (by simp),
      degree_pathGraph_last (n := m + 3) (by omega) (by simp)]
    norm_num
  have hinner : ∀ j : Fin m, Real.sqrt
      (((SimpleGraph.pathGraph (m + 3)).degree ⟨j.castSucc.succ.val, by omega⟩ : ℝ) ^ 2 +
        ((SimpleGraph.pathGraph (m + 3)).degree
          ⟨j.castSucc.succ.val + 1, by omega⟩ : ℝ) ^ 2) =
      2 * Real.sqrt 2 := fun j ↦ by
    rw [degree_pathGraph_interior (n := m + 3) (i := ⟨j.castSucc.succ.val, by omega⟩)
        (by simp) (by simp),
      degree_pathGraph_interior (n := m + 3) (i := ⟨j.castSucc.succ.val + 1, by omega⟩)
        (by simp) (by simp)]
    norm_num
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hfirst, hlast, Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### 3. Definition 2.1 and Remark 2.1: Sombor Coindex Reformulations and Separation -/

/-- Remark 2.1: the Sombor coindex expressed as a sum over $E(\overline{G})$ using $G$-degrees. -/
theorem somborCoindex_eq_sum_compl_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.somborCoindex =
      ∑ e ∈ Gᶜ.edgeFinset,
        Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e := by
  rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]

/-- Definition 2.1: the Sombor coindex expressed as a sum over non-adjacent distinct vertex pairs
`s(u, v)` (`¬ e.IsDiag ∧ e ∉ G.edgeFinset`). -/
theorem somborCoindex_eq_sum_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.somborCoindex =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag ∧ e ∉ G.edgeFinset),
        Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e := by
  rw [somborCoindex_eq_sum_compl_edgeFinset]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.compl_adj, Sym2.mk_isDiag_iff]

/-- Remark 2.1: $\overline{SO}(C_4) \neq SO(\overline{C_4})$. -/
theorem somborCoindex_ne_somborIndex_compl_witness :
    (SimpleGraph.cycleGraph 4).somborCoindex ≠ (SimpleGraph.cycleGraph 4)ᶜ.somborIndex :=
  SimpleGraph.somborCoindex_cycleGraph_four_ne_somborIndex_compl

/-! ### 4. Example 2.2: Sombor Coindex of $K_n$, $\overline{K_n}$, $C_n$, and $P_n$ (Erratum #1) -/

/-- Example 2.2(i): $\overline{SO}(K_n) = 0$. -/
theorem somborCoindex_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).somborCoindex = 0 :=
  SimpleGraph.somborCoindex_top

/-- Example 2.2(i): $\overline{SO}(\overline{K_n}) = 0$. -/
theorem somborCoindex_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).somborCoindex = 0 :=
  SimpleGraph.somborCoindex_bot

/-- Example 2.2(ii): for $n \ge 3$, $|\overline{E(C_n)}| = n(n - 3)/2$. -/
theorem card_edgeFinset_compl_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    #(SimpleGraph.cycleGraph n)ᶜ.edgeFinset = n * (n - 3) / 2 := by
  have hsum := (SimpleGraph.cycleGraph n).card_edgeFinset_add_card_edgeFinset_compl
  rw [SimpleGraph.card_edgeFinset_cycleGraph hn, Fintype.card_fin] at hsum
  have h2 := two_mul_choose_two n
  have hprod : 2 * #(SimpleGraph.cycleGraph n)ᶜ.edgeFinset = n * (n - 3) := by
    have hdiff : n * (n - 1) = 2 * n + n * (n - 3) := by
      zify [show 1 ≤ n by omega, show 3 ≤ n by omega]
      ring
    omega
  rw [← hprod, Nat.mul_div_right _ zero_lt_two]

/-- Example 2.2(ii): for $n \ge 3$, $\overline{SO}(C_n) = n(n - 3)\sqrt{2}$. -/
theorem somborCoindex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).somborCoindex = (n : ℝ) * ((n : ℝ) - 3) * Real.sqrt 2 := by
  rw [(cycleGraph_isRegularOfDegree_two hn).somborCoindex_eq,
    card_edgeFinset_compl_cycleGraph hn]
  have heven : Even (n * (n - 3)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 3), by ring⟩
    · have hsub : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
      rw [hsub]
      exact ⟨(2 * k + 1) * (k - 1), by ring⟩
  have hmul : 2 * (n * (n - 3) / 2) = n * (n - 3) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hr : (2 : ℝ) * ((n * (n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
    have hcast : ((2 * (n * (n - 3) / 2) : ℕ) : ℝ) = ((n * (n - 3) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at hcast
    push_cast at hcast ⊢
    exact hcast
  calc (((n * (n - 3) / 2 : ℕ) : ℝ)) * (Real.sqrt 2 * (2 : ℝ))
      = (2 * ((n * (n - 3) / 2 : ℕ) : ℝ)) * Real.sqrt 2 := by ring
    _ = (n : ℝ) * ((n : ℝ) - 3) * Real.sqrt 2 := by rw [hr]

/-- The finset of `(x, y)`-edges of `Gᶜ`: edges `e = uv ∈ E(Gᶜ)` whose endpoints have `G`-degrees
`x` and `y` (unordered). -/
def degPairEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : ℕ) : Finset (Sym2 V) :=
  Gᶜ.edgeFinset.filter (fun e ↦ Sym2.lift
    ⟨fun u v ↦ (G.degree u == x && G.degree v == y) || (G.degree u == y && G.degree v == x),
      fun u v ↦ by
        dsimp only
        rw [Bool.or_comm (G.degree v == x && G.degree u == y),
          Bool.and_comm (G.degree u == x), Bool.and_comm (G.degree u == y)]⟩ e = true)

/-- Definitional unfolding of `degPairEdges`. -/
theorem degPairEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : ℕ) :
    degPairEdges G x y =
      Gᶜ.edgeFinset.filter (fun e ↦ Sym2.lift
        ⟨fun u v ↦
          (G.degree u == x && G.degree v == y) || (G.degree u == y && G.degree v == x),
          fun u v ↦ by
            dsimp only
            rw [Bool.or_comm (G.degree v == x && G.degree u == y),
              Bool.and_comm (G.degree u == x),
              Bool.and_comm (G.degree u == y)]⟩ e = true) := by rfl

/-- Membership characterization for `degPairEdges` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
theorem mk_mem_degPairEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : ℕ) (u v : V) :
    s(u, v) ∈ degPairEdges G x y ↔
      Gᶜ.Adj u v ∧
        ((G.degree u = x ∧ G.degree v = y) ∨ (G.degree u = y ∧ G.degree v = x)) := by
  simp only [degPairEdges_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Sym2.lift_mk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private lemma degPairEdges_pathGraph_one_one_eq {n : ℕ} (hn : 3 ≤ n) :
    degPairEdges (SimpleGraph.pathGraph n) 1 1 = {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_degPairEdges_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hcompl, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have hne : u ≠ v := (SimpleGraph.pathGraph n)ᶜ.ne_of_adj hcompl
        rcases (degree_pathGraph_eq_one_iff (by omega) u).mp hu with hu0 | hul <;>
          rcases (degree_pathGraph_eq_one_iff (by omega) v).mp hv with hv0 | hvl
        · exact False.elim (hne (Fin.ext (hu0.trans hv0.symm)))
        · rw [Sym2.eq_iff]; left; exact ⟨Fin.ext hu0, Fin.ext hvl⟩
        · rw [Sym2.eq_iff]; right; exact ⟨Fin.ext hul, Fin.ext hv0⟩
        · exact False.elim (hne (Fin.ext (hul.trans hvl.symm)))
      · have hne : u ≠ v := (SimpleGraph.pathGraph n)ᶜ.ne_of_adj hcompl
        rcases (degree_pathGraph_eq_one_iff (by omega) u).mp hu with hu0 | hul <;>
          rcases (degree_pathGraph_eq_one_iff (by omega) v).mp hv with hv0 | hvl
        · exact False.elim (hne (Fin.ext (hu0.trans hv0.symm)))
        · rw [Sym2.eq_iff]; left; exact ⟨Fin.ext hu0, Fin.ext hvl⟩
        · rw [Sym2.eq_iff]; right; exact ⟨Fin.ext hul, Fin.ext hv0⟩
        · exact False.elim (hne (Fin.ext (hul.trans hvl.symm)))
    · intro heq
      have h0 : (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 :=
        degree_pathGraph_zero (by omega) rfl
      have hl : (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 :=
        degree_pathGraph_last (by omega) rfl
      have hadj : (SimpleGraph.pathGraph n)ᶜ.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
        refine (SimpleGraph.compl_adj _ _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
        rw [SimpleGraph.pathGraph_adj]
        dsimp
        omega
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨h0, hl⟩⟩
      · exact ⟨hadj.symm, Or.inl ⟨hl, h0⟩⟩

/-- Example 2.2(iii): for $n \ge 3$, $\overline{P_n}$ has exactly `1` edge of type `(1, 1)`. -/
theorem card_degPairEdges_pathGraph_one_one {n : ℕ} (hn : 3 ≤ n) :
    #(degPairEdges (SimpleGraph.pathGraph n) 1 1) = 1 := by
  rw [degPairEdges_pathGraph_one_one_eq hn, Finset.card_singleton]

private def pathComplOneTwo {n : ℕ} (hn : 3 ≤ n) :
    Fin (n - 3) ⊕ Fin (n - 3) → Sym2 (Fin n)
  | Sum.inl k => s(⟨0, by omega⟩, ⟨k.val + 2, by omega⟩)
  | Sum.inr k => s(⟨k.val + 1, by omega⟩, ⟨n - 1, by omega⟩)

private lemma pathComplOneTwo_mem {n : ℕ} (hn : 3 ≤ n) (x : Fin (n - 3) ⊕ Fin (n - 3)) :
    pathComplOneTwo hn x ∈ degPairEdges (SimpleGraph.pathGraph n) 1 2 := by
  rcases x with k | k
  · simp only [pathComplOneTwo, mk_mem_degPairEdges_iff]
    refine ⟨(SimpleGraph.compl_adj _ _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩,
      Or.inl ⟨degree_pathGraph_zero (by omega) rfl, ?_⟩⟩
    · rw [SimpleGraph.pathGraph_adj]; dsimp; omega
    · exact degree_pathGraph_interior (by dsimp; omega) (by dsimp; omega)
  · simp only [pathComplOneTwo, mk_mem_degPairEdges_iff]
    refine ⟨(SimpleGraph.compl_adj _ _ _).mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩,
      Or.inr ⟨?_, degree_pathGraph_last (by omega) rfl⟩⟩
    · rw [SimpleGraph.pathGraph_adj]; dsimp; omega
    · exact degree_pathGraph_interior (by dsimp; omega) (by dsimp; omega)

private lemma pathComplOneTwo_inj {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (pathComplOneTwo hn) := by
  intro x y hxy
  rcases x with a | a <;> rcases y with b | b
  · simp only [pathComplOneTwo, Sym2.eq_iff, Fin.ext_iff] at hxy
    rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
  · simp only [pathComplOneTwo, Sym2.eq_iff, Fin.ext_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · simp only [pathComplOneTwo, Sym2.eq_iff, Fin.ext_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  · simp only [pathComplOneTwo, Sym2.eq_iff, Fin.ext_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact congrArg Sum.inr (Fin.ext (by omega))
    · omega

private lemma pathComplOneTwo_surj {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ degPairEdges (SimpleGraph.pathGraph n) 1 2) :
    ∃ x : Fin (n - 3) ⊕ Fin (n - 3), pathComplOneTwo hn x = e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_degPairEdges_iff, SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj] at he
    obtain ⟨⟨hne, hnadj⟩, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩ := he
    · rcases (degree_pathGraph_eq_one_iff (by omega) u).mp hu1 with hu0 | hul <;>
        have hvint := (degree_pathGraph_eq_two_iff (by omega) v).mp hv2
      · refine ⟨Sum.inl ⟨v.val - 2, by omega⟩, ?_⟩
        simp only [pathComplOneTwo, Sym2.eq_iff]
        left
        exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · refine ⟨Sum.inr ⟨v.val - 1, by omega⟩, ?_⟩
        simp only [pathComplOneTwo]
        rw [Sym2.eq_swap, Sym2.eq_iff]
        left
        exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    · rcases (degree_pathGraph_eq_one_iff (by omega) v).mp hv1 with hv0 | hvl <;>
        have huint := (degree_pathGraph_eq_two_iff (by omega) u).mp hu2
      · refine ⟨Sum.inl ⟨u.val - 2, by omega⟩, ?_⟩
        simp only [pathComplOneTwo]
        rw [Sym2.eq_swap, Sym2.eq_iff]
        left
        exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · refine ⟨Sum.inr ⟨u.val - 1, by omega⟩, ?_⟩
        simp only [pathComplOneTwo, Sym2.eq_iff]
        left
        exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

/-- Example 2.2(iii): for $n \ge 3$, $\overline{P_n}$ has `2 * (n - 3)` edges of type `(1, 2)`. -/
theorem card_degPairEdges_pathGraph_one_two {n : ℕ} (hn : 3 ≤ n) :
    #(degPairEdges (SimpleGraph.pathGraph n) 1 2) = 2 * (n - 3) := by
  have hcard : #(Finset.univ : Finset (Fin (n - 3) ⊕ Fin (n - 3))) = 2 * (n - 3) := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun x _ ↦ pathComplOneTwo hn x) (fun x _ ↦ pathComplOneTwo_mem hn x)
    (fun _ _ _ _ h ↦ pathComplOneTwo_inj hn h) (fun e he ↦ ?_)
  obtain ⟨x, rfl⟩ := pathComplOneTwo_surj hn he
  exact ⟨x, Finset.mem_univ x, rfl⟩

private lemma pathGraph_compl_partition {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n)ᶜ.edgeFinset =
      degPairEdges (SimpleGraph.pathGraph n) 1 1 ∪
        degPairEdges (SimpleGraph.pathGraph n) 1 2 ∪
        degPairEdges (SimpleGraph.pathGraph n) 2 2 := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_union, mk_mem_degPairEdges_iff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    constructor
    · intro hadj
      rcases degree_pathGraph_one_or_two (by omega) u with hu | hu <;>
        rcases degree_pathGraph_one_or_two (by omega) v with hv | hv
      · left; left; exact ⟨hadj, Or.inl ⟨hu, hv⟩⟩
      · left; right; exact ⟨hadj, Or.inl ⟨hu, hv⟩⟩
      · left; right; exact ⟨hadj, Or.inr ⟨hu, hv⟩⟩
      · right; exact ⟨hadj, Or.inl ⟨hu, hv⟩⟩
    · rintro ((⟨hadj, _⟩ | ⟨hadj, _⟩) | ⟨hadj, _⟩) <;> exact hadj

private lemma disjoint_degPairEdges_11_12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (degPairEdges G 1 1) (degPairEdges G 1 2) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_degPairEdges_iff] at h1 h2
    rcases h1.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma disjoint_degPairEdges_11_12_22 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (degPairEdges G 1 1 ∪ degPairEdges G 1 2) (degPairEdges G 2 2) := by
  rw [Finset.disjoint_left]
  intro e h12 h22
  induction e using Sym2.ind with
  | _ u v =>
    rw [Finset.mem_union, mk_mem_degPairEdges_iff, mk_mem_degPairEdges_iff] at h12
    rw [mk_mem_degPairEdges_iff] at h22
    rcases h12 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
      rcases h22.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Example 2.2(iii) (Erratum #1 correction): for $n \ge 3$, $\overline{P_n}$ has
`(n - 3).choose 2` edges of type `(2, 2)` (rather than `(n - 4).choose 2` as printed in the
paper). -/
theorem card_degPairEdges_pathGraph_two_two {n : ℕ} (hn : 3 ≤ n) :
    #(degPairEdges (SimpleGraph.pathGraph n) 2 2) = (n - 3).choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum_card : #(SimpleGraph.pathGraph (m + 3))ᶜ.edgeFinset =
      #(degPairEdges (SimpleGraph.pathGraph (m + 3)) 1 1) +
        #(degPairEdges (SimpleGraph.pathGraph (m + 3)) 1 2) +
        #(degPairEdges (SimpleGraph.pathGraph (m + 3)) 2 2) := by
    rw [pathGraph_compl_partition hn,
      Finset.card_union_of_disjoint (disjoint_degPairEdges_11_12_22 _),
      Finset.card_union_of_disjoint (disjoint_degPairEdges_11_12 _)]
  rw [card_degPairEdges_pathGraph_one_one hn, card_degPairEdges_pathGraph_one_two hn] at hsum_card
  have htot := (SimpleGraph.pathGraph (m + 3)).card_edgeFinset_add_card_edgeFinset_compl
  rw [card_edgeFinset_pathGraph (m + 3), Fintype.card_fin] at htot
  have hch_n : 2 * (m + 3).choose 2 = (m + 3) * (m + 2) := two_mul_choose_two (m + 3)
  have hch_m : 2 * m.choose 2 + m = m * m := by
    rw [two_mul_choose_two m]
    rcases m with _ | k
    · simp
    · simp
      ring
  have hcomb : 2 * #(degPairEdges (SimpleGraph.pathGraph (m + 3)) 2 2) + m = m * m := by
    have hsub : m + 3 - 3 = m := by omega
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    rw [hsub] at hsum_card
    rw [hsub1] at htot
    have hexp : (m + 3) * (m + 2) = m * m + 5 * m + 6 := by ring
    omega
  rw [show m + 3 - 3 = m by omega]
  omega

/-- Erratum #1 disproof on $P_5$: $\overline{P_5}$ has `1` edge of type `(2, 2)`, refuting the
paper's prose claim of `(5 - 4).choose 2 = 0` edges of type `(2, 2)`. -/
theorem pathGraph_five_degTwo_compl_count_ne :
    #(degPairEdges (SimpleGraph.pathGraph 5) 2 2) = 1 ∧
      #(degPairEdges (SimpleGraph.pathGraph 5) 2 2) ≠ (5 - 4).choose 2 := by
  have h1 : #(degPairEdges (SimpleGraph.pathGraph 5) 2 2) = 1 := by
    rw [card_degPairEdges_pathGraph_two_two (by decide)]
    decide
  refine ⟨h1, ?_⟩
  rw [h1]
  decide

/-- Universal refutation of Erratum #1: it is false that $\overline{P_n}$ has `(n - 4).choose 2`
edges of type `(2, 2)` for all $n \ge 3$. -/
theorem not_forall_degPairEdges_pathGraph_two_two_eq_sub_four :
    ¬ ∀ n : ℕ, 3 ≤ n → #(degPairEdges (SimpleGraph.pathGraph n) 2 2) = (n - 4).choose 2 := by
  intro h
  exact pathGraph_five_degTwo_compl_count_ne.2 (h 5 (by decide))

/-- Example 2.2(iii): for $n \ge 3$,
$\overline{SO}(P_n) = [(n - 4)(n - 3) + 1]\sqrt{2} + 2(n - 3)\sqrt{5}$. -/
theorem somborCoindex_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).somborCoindex =
      (((n : ℝ) - 4) * ((n : ℝ) - 3) + 1) * Real.sqrt 2 +
        2 * ((n : ℝ) - 3) * Real.sqrt 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [somborCoindex_eq_sum_compl_edgeFinset, pathGraph_compl_partition hn,
    Finset.sum_union (disjoint_degPairEdges_11_12_22 _),
    Finset.sum_union (disjoint_degPairEdges_11_12 _)]
  have h11 : ∑ e ∈ degPairEdges (SimpleGraph.pathGraph (m + 3)) 1 1,
      Sym2.lift ⟨fun u v ↦ Real.sqrt (((SimpleGraph.pathGraph (m + 3)).degree u : ℝ) ^ 2 +
        ((SimpleGraph.pathGraph (m + 3)).degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e = Real.sqrt 2 := by
    rw [degPairEdges_pathGraph_one_one_eq hn, Finset.sum_singleton, Sym2.lift_mk]
    dsimp only
    rw [degree_pathGraph_zero (n := m + 3) (by omega) rfl,
      degree_pathGraph_last (n := m + 3) (by omega) rfl]
    norm_num
  have h12 : ∑ e ∈ degPairEdges (SimpleGraph.pathGraph (m + 3)) 1 2,
      Sym2.lift ⟨fun u v ↦ Real.sqrt (((SimpleGraph.pathGraph (m + 3)).degree u : ℝ) ^ 2 +
        ((SimpleGraph.pathGraph (m + 3)).degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e = 2 * (m : ℝ) * Real.sqrt 5 := by
    have hterm : ∀ e ∈ degPairEdges (SimpleGraph.pathGraph (m + 3)) 1 2,
        Sym2.lift ⟨fun u v ↦ Real.sqrt (((SimpleGraph.pathGraph (m + 3)).degree u : ℝ) ^ 2 +
          ((SimpleGraph.pathGraph (m + 3)).degree v : ℝ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e = Real.sqrt 5 := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        rw [mk_mem_degPairEdges_iff] at he
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv] <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_degPairEdges_pathGraph_one_two hn]
    have hsub : m + 3 - 3 = m := by omega
    rw [hsub]
    push_cast
    ring
  have h22 : ∑ e ∈ degPairEdges (SimpleGraph.pathGraph (m + 3)) 2 2,
      Sym2.lift ⟨fun u v ↦ Real.sqrt (((SimpleGraph.pathGraph (m + 3)).degree u : ℝ) ^ 2 +
        ((SimpleGraph.pathGraph (m + 3)).degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      ((m : ℝ) - 1) * (m : ℝ) * Real.sqrt 2 := by
    have hterm : ∀ e ∈ degPairEdges (SimpleGraph.pathGraph (m + 3)) 2 2,
        Sym2.lift ⟨fun u v ↦ Real.sqrt (((SimpleGraph.pathGraph (m + 3)).degree u : ℝ) ^ 2 +
          ((SimpleGraph.pathGraph (m + 3)).degree v : ℝ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
        2 * Real.sqrt 2 := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        rw [mk_mem_degPairEdges_iff] at he
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp only [Sym2.lift_mk, hu, hv] <;>
          [norm_num; norm_num] <;>
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_degPairEdges_pathGraph_two_two hn]
    have hsub : m + 3 - 3 = m := by omega
    rw [hsub, nat_choose_two_cast m]
    ring
  rw [h11, h12, h22]
  push_cast
  ring

end Papers.arxiv_2109_03108

end
