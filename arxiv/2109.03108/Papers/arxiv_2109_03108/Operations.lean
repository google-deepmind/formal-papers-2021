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
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Bounds on the Sombor Coindex of Graph Operations

Formalization (under standard Lean axioms) of Section 5 of Phanjoubam Chinglensana and
Sainkupar Mn Mawiong, *"On Sombor coindex of graphs"* (`arXiv:2109.03108v2`,
`main.tex` lines 271–358), on canonical `SimpleGraph` carriers
with `SimpleGraph.somborCoindex` from `PaperLib.Combinatorics.TopologicalIndex.Coindex`.

## Main declarations

- Disjoint union (`⊕g`): `somborCoindex_sum_eq`, `somborCoindex_sum_le`,
  `le_somborCoindex_sum`, and `somborCoindex_sum_of_isRegular`.
- Join (`join`), complete bipartite graphs, and stars: `somborCoindex_join_eq`,
  `somborCoindex_join_le`, `le_somborCoindex_join`, `somborCoindex_join_of_isRegular`,
  `completeBipartiteGraph_iso_join_bot`, `somborCoindex_join_bot`,
  `somborCoindex_completeBipartiteGraph`, `starGraph_iso_completeBipartiteGraph`, and
  `somborCoindex_starGraph`.
- Cartesian product (`□`) and $C_4$ nanotorus: `card_edgeFinset_boxProd`,
  `card_edgeFinset_boxProd_compl`, `somborCoindex_boxProd_le`, `le_somborCoindex_boxProd`,
  `somborCoindex_boxProd_of_isRegular`, and `somborCoindex_cycleGraph_boxProd`.
- Lexicographic product (`lexProd`) and closed fences: `card_edgeFinset_lexProd_compl`,
  `somborCoindex_lexProd_le`, `le_somborCoindex_lexProd`, `somborCoindex_lexProd_of_isRegular`,
  `somborCoindex_closedFence`, `somborCoindex_closedFence_disproof`, and
  `not_forall_somborCoindex_closedFence_paper`.
- Intended-domain non-regular strictness witnesses: `nonregular_sum_witness` and
  `nonregular_boxProd_witness`.

## Source correspondence

Corresponds to `main.tex` lines 271–358:
- Section 5.1 (Theorem 5.1): `somborCoindex_sum_le`, `le_somborCoindex_sum`,
  `somborCoindex_sum_of_isRegular`.
- Section 5.2 (Theorem 5.2, Corollary 5.3 ``, Remark 5.4):
  `somborCoindex_join_le`, `le_somborCoindex_join`, `somborCoindex_join_of_isRegular`,
  `somborCoindex_completeBipartiteGraph`, `somborCoindex_starGraph`.
- Section 5.3 (Theorem 5.5 ``, Corollary 5.6): `card_edgeFinset_boxProd`,
  `card_edgeFinset_boxProd_compl`, `somborCoindex_boxProd_le`, `le_somborCoindex_boxProd`,
  `somborCoindex_boxProd_of_isRegular`, `somborCoindex_cycleGraph_boxProd`.
- Section 5.4 (Theorem 5.7, Corollary 5.8): `somborCoindex_lexProd_le`,
  `le_somborCoindex_lexProd`, `somborCoindex_lexProd_of_isRegular`, `somborCoindex_closedFence`,
  `somborCoindex_closedFence_disproof`.

## Formalization Notes

- Corollary 5.8 (`main.tex:356-358`): claims $\overline{SO}(C_n[K_2]) = 5[2n(n-3)+4]\sqrt{2}$,
  which adds a spurious $20\sqrt{2}$ term. For $n = 3$, $C_3[K_2] \cong K_6$, so
  $\overline{SO}(C_3[K_2]) = 0 \neq 20\sqrt{2}$ (`somborCoindex_closedFence_disproof`); for all
  $n \ge 3$, the exact value is $10n(n-3)\sqrt{2}$ (`somborCoindex_closedFence`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2109_03108

open SimpleGraph

/-! ### 0. Shared Private Helpers -/

section Helpers

private lemma sqrt_two_mul_nat (d : ℕ) :
    Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * (d : ℝ) := by
  rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg d)]

private lemma sqrt_sq_add_sq_le_of_le {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Real.sqrt ((a₁ : ℝ) ^ 2 + (b₁ : ℝ) ^ 2) ≤ Real.sqrt ((a₂ : ℝ) ^ 2 + (b₂ : ℝ) ^ 2) := by
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ha) 2
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) 2

private lemma sqrt_sq_add_sq_lt_of_lt_le {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ < a₂) (hb : b₁ ≤ b₂) :
    Real.sqrt ((a₁ : ℝ) ^ 2 + (b₁ : ℝ) ^ 2) < Real.sqrt ((a₂ : ℝ) ^ 2 + (b₂ : ℝ) ^ 2) := by
  refine Real.sqrt_lt_sqrt (by positivity) (add_lt_add_of_lt_of_le ?_ ?_)
  · have ha' : (a₁ : ℝ) < a₂ := Nat.cast_lt.mpr ha
    nlinarith [Nat.cast_nonneg (α := ℝ) a₁]
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) 2

private lemma sym2_map_inl_inj {V₁ V₂ : Type*} :
    Function.Injective (Sym2.map (Sum.inl : V₁ → V₁ ⊕ V₂)) :=
  Sym2.map.injective Sum.inl_injective

private lemma sym2_map_inr_inj {V₁ V₂ : Type*} :
    Function.Injective (Sym2.map (Sum.inr : V₂ → V₁ ⊕ V₂)) :=
  Sym2.map.injective Sum.inr_injective

private lemma sym2_cross_inj {V₁ V₂ : Type*} :
    Function.Injective (fun p : V₁ × V₂ ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj hu) (Sum.inr.inj hv)
  · cases h1

private lemma edgeFinset_sum_compl_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁ ⊕g G₂)ᶜ.edgeFinset =
      (G₁ᶜ.edgeFinset.map ⟨Sym2.map Sum.inl, sym2_map_inl_inj⟩ |>.disjUnion
        (G₂ᶜ.edgeFinset.map ⟨Sym2.map Sum.inr, sym2_map_inr_inj⟩) (by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_map.mp he1 with ⟨e₁, _, rfl⟩
          rcases Finset.mem_map.mp he2 with ⟨e₂, _, heq⟩
          induction e₁ using Sym2.ind with | _ a b =>
          induction e₂ using Sym2.ind with | _ c d =>
          simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)).disjUnion
        ((Finset.univ : Finset (V₁ × V₂)).map
          ⟨fun p ↦ s(Sum.inl p.1, Sum.inr p.2), sym2_cross_inj⟩) (by
          rw [Finset.disjoint_left]
          intro e he12 he3
          rcases Finset.mem_map.mp he3 with ⟨⟨u, v⟩, _, rfl⟩
          rcases Finset.mem_disjUnion.mp he12 with he1 | he2
          · rcases Finset.mem_map.mp he1 with ⟨e₁, _, heq⟩
            induction e₁ using Sym2.ind with | _ a b =>
            simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
          · rcases Finset.mem_map.mp he2 with ⟨e₂, _, heq⟩
            induction e₂ using Sym2.ind with | _ c d =>
            simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, compl_adj, Finset.mem_disjUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.mem_univ, true_and]
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [ne_eq, Sum.inl.injEq, sum_adj_inl]
        constructor
        · intro huv
          left; left
          exact ⟨s(u, v), G₁ᶜ.mem_edgeSet.mpr ((G₁.compl_adj u v).mpr huv), rfl⟩
        · rintro ((⟨e₁, he₁, heq⟩ | ⟨e₂, _, heq⟩) | ⟨⟨a, b⟩, heq⟩)
          · induction e₁ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact (G₁.compl_adj u v).mp (G₁ᶜ.mem_edgeSet.mp he₁)
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact (G₁.compl_adj u v).mp (G₁ᶜ.mem_edgeSet.mp he₁).symm
          · induction e₂ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      | inr w =>
        simp only [ne_eq, Sum.inl_ne_inr, not_false_eq_true, sum_adj, and_self, true_iff]
        right
        exact ⟨(u, w), rfl⟩
    | inr w =>
      cases y with
      | inl u =>
        simp only [ne_eq, Sum.inr_ne_inl, not_false_eq_true, sum_adj, and_self, true_iff]
        right
        exact ⟨(u, w), Sym2.eq_swap⟩
      | inr z =>
        simp only [ne_eq, Sum.inr.injEq, sum_adj_inr]
        constructor
        · intro hwz
          left; right
          exact ⟨s(w, z), G₂ᶜ.mem_edgeSet.mpr ((G₂.compl_adj w z).mpr hwz), rfl⟩
        · rintro ((⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩) | ⟨⟨a, b⟩, heq⟩)
          · induction e₁ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · induction e₂ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inr.inj ha; cases Sum.inr.inj hb
              exact (G₂.compl_adj w z).mp (G₂ᶜ.mem_edgeSet.mp he₂)
            · cases Sum.inr.inj ha; cases Sum.inr.inj hb
              exact (G₂.compl_adj w z).mp (G₂ᶜ.mem_edgeSet.mp he₂).symm
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private lemma edgeFinset_join_compl_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁.join G₂)ᶜ.edgeFinset =
      (G₁ᶜ.edgeFinset.map ⟨Sym2.map Sum.inl, sym2_map_inl_inj⟩).disjUnion
        (G₂ᶜ.edgeFinset.map ⟨Sym2.map Sum.inr, sym2_map_inr_inj⟩) (by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_map.mp he1 with ⟨e₁, _, rfl⟩
          rcases Finset.mem_map.mp he2 with ⟨e₂, _, heq⟩
          induction e₁ using Sym2.ind with | _ a b =>
          induction e₂ using Sym2.ind with | _ c d =>
          simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, compl_adj, Finset.mem_disjUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [ne_eq, Sum.inl.injEq, join_adj_inl]
        constructor
        · intro huv
          left
          exact ⟨s(u, v), G₁ᶜ.mem_edgeSet.mpr ((G₁.compl_adj u v).mpr huv), rfl⟩
        · rintro (⟨e₁, he₁, heq⟩ | ⟨e₂, _, heq⟩)
          · induction e₁ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact (G₁.compl_adj u v).mp (G₁ᶜ.mem_edgeSet.mp he₁)
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact (G₁.compl_adj u v).mp (G₁ᶜ.mem_edgeSet.mp he₁).symm
          · induction e₂ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      | inr w =>
        simp only [ne_eq, Sum.inl_ne_inr, not_false_eq_true, join_adj_inl_inr, not_true_eq_false,
          and_false, false_iff, not_or]
        constructor
        · rintro ⟨e₁, _, heq⟩
          induction e₁ using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        · rintro ⟨e₂, _, heq⟩
          induction e₂ using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    | inr w =>
      cases y with
      | inl u =>
        simp only [ne_eq, Sum.inr_ne_inl, not_false_eq_true, join_adj_inr_inl, not_true_eq_false,
          and_false, false_iff, not_or]
        constructor
        · rintro ⟨e₁, _, heq⟩
          induction e₁ using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        · rintro ⟨e₂, _, heq⟩
          induction e₂ using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
      | inr z =>
        simp only [ne_eq, Sum.inr.injEq, join_adj_inr]
        constructor
        · intro hwz
          right
          exact ⟨s(w, z), G₂ᶜ.mem_edgeSet.mpr ((G₂.compl_adj w z).mpr hwz), rfl⟩
        · rintro (⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩)
          · induction e₁ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · induction e₂ using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inr.inj ha; cases Sum.inr.inj hb
              exact (G₂.compl_adj w z).mp (G₂ᶜ.mem_edgeSet.mp he₂)
            · cases Sum.inr.inj ha; cases Sum.inr.inj hb
              exact (G₂.compl_adj w z).mp (G₂ᶜ.mem_edgeSet.mp he₂).symm

private lemma cycleGraph_three_le_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

private lemma degree_boxProd_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (x : V₁ × V₂) {inst : Fintype ((G₁ □ G₂).neighborSet x)} :
    @SimpleGraph.degree _ (G₁ □ G₂) x inst = G₁.degree x.1 + G₂.degree x.2 := by
  classical
  convert SimpleGraph.degree_boxProd x

end Helpers

/-! ### 1. Disjoint Union (`⊕g`) -/

section DisjointUnion

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact decomposition of the Sombor coindex of a disjoint union `G₁ ⊕g G₂` into the internal
contributions of `G₁` and `G₂` plus all cross pairs `V₁ × V₂`. -/
theorem somborCoindex_sum_eq :
    (G₁ ⊕g G₂).somborCoindex =
      G₁.somborCoindex + G₂.somborCoindex +
        ∑ u : V₁, ∑ v : V₂, Real.sqrt ((G₁.degree u : ℝ) ^ 2 + (G₂.degree v : ℝ) ^ 2) := by
  rw [somborCoindex_def, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, edgeFinset_sum_compl_eq,
    Finset.sum_disjUnion, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [somborCoindex_def, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    simp [degree_sum_inl]
  · rw [somborCoindex_def, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    simp [degree_sum_inr]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [degree_sum_inl, degree_sum_inr]

/-- Upper bound on the Sombor coindex of a disjoint union `G₁ ⊕g G₂` in terms of maximum
degrees. -/
theorem somborCoindex_sum_le :
    (G₁ ⊕g G₂).somborCoindex ≤
      G₁.somborCoindex + G₂.somborCoindex +
        (Fintype.card V₁ : ℝ) * Fintype.card V₂ *
          Real.sqrt ((G₁.maxDegree : ℝ) ^ 2 + (G₂.maxDegree : ℝ) ^ 2) := by
  rw [somborCoindex_sum_eq]
  refine add_le_add_right ?_ _
  calc ∑ u : V₁, ∑ v : V₂, Real.sqrt ((G₁.degree u : ℝ) ^ 2 + (G₂.degree v : ℝ) ^ 2)
      ≤ ∑ _u : V₁, ∑ _v : V₂,
          Real.sqrt ((G₁.maxDegree : ℝ) ^ 2 + (G₂.maxDegree : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        exact sqrt_sq_add_sq_le_of_le (G₁.degree_le_maxDegree u) (G₂.degree_le_maxDegree v)
    _ = (Fintype.card V₁ : ℝ) * Fintype.card V₂ *
          Real.sqrt ((G₁.maxDegree : ℝ) ^ 2 + (G₂.maxDegree : ℝ) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Lower bound on the Sombor coindex of a disjoint union `G₁ ⊕g G₂` in terms of minimum
degrees. -/
theorem le_somborCoindex_sum :
    G₁.somborCoindex + G₂.somborCoindex +
      (Fintype.card V₁ : ℝ) * Fintype.card V₂ *
        Real.sqrt ((G₁.minDegree : ℝ) ^ 2 + (G₂.minDegree : ℝ) ^ 2) ≤
    (G₁ ⊕g G₂).somborCoindex := by
  rw [somborCoindex_sum_eq]
  refine add_le_add_right ?_ _
  calc (Fintype.card V₁ : ℝ) * Fintype.card V₂ *
          Real.sqrt ((G₁.minDegree : ℝ) ^ 2 + (G₂.minDegree : ℝ) ^ 2)
      = ∑ _u : V₁, ∑ _v : V₂,
          Real.sqrt ((G₁.minDegree : ℝ) ^ 2 + (G₂.minDegree : ℝ) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ u : V₁, ∑ v : V₂, Real.sqrt ((G₁.degree u : ℝ) ^ 2 + (G₂.degree v : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        exact sqrt_sq_add_sq_le_of_le (G₁.minDegree_le_degree u) (G₂.minDegree_le_degree v)

/-- Equality holds in the disjoint-union Sombor coindex bounds whenever both `G₁` and `G₂` are
regular. -/
theorem somborCoindex_sum_of_isRegular (h₁ : G₁.IsRegular) (h₂ : G₂.IsRegular) :
    (G₁ ⊕g G₂).somborCoindex =
      G₁.somborCoindex + G₂.somborCoindex +
        (Fintype.card V₁ : ℝ) * Fintype.card V₂ *
          Real.sqrt ((G₁.maxDegree : ℝ) ^ 2 + (G₂.maxDegree : ℝ) ^ 2) := by
  have hm₁ : G₁.minDegree = G₁.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₁).mp h₁
  have hm₂ : G₂.minDegree = G₂.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₂).mp h₂
  refine le_antisymm (somborCoindex_sum_le G₁ G₂) ?_
  simpa only [hm₁, hm₂] using le_somborCoindex_sum G₁ G₂

end DisjointUnion

/-! ### 2. Complete Join (`join`), Complete Bipartite Graphs, and Stars -/

section JoinAndBipartite

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact decomposition of `(G₁.join G₂).somborCoindex` over the complement edges of `G₁` and `G₂`
with degrees shifted by `|V₂|` and `|V₁|`. -/
theorem somborCoindex_join_eq :
    (G₁.join G₂).somborCoindex =
      G₁.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₂) ^ 2 +
          ((y : ℝ) + Fintype.card V₂) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) +
      G₂.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₁) ^ 2 +
          ((y : ℝ) + Fintype.card V₁) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) := by
  rw [somborCoindex_def, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, edgeFinset_join_compl_eq,
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  have h1 :
      (∑ x ∈ G₁ᶜ.edgeFinset,
        Sym2.lift ⟨fun u v ↦ Real.sqrt (((G₁.join G₂).degree u : ℝ) ^ 2 +
            ((G₁.join G₂).degree v : ℝ) ^ 2),
          fun _ _ ↦ congrArg Real.sqrt (add_comm _ _)⟩ (Sym2.map Sum.inl x)) =
      G₁.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₂) ^ 2 +
          ((y : ℝ) + Fintype.card V₂) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) := by
    rw [edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    simp [degree_join_inl]
  have h2 :
      (∑ x ∈ G₂ᶜ.edgeFinset,
        Sym2.lift ⟨fun u v ↦ Real.sqrt (((G₁.join G₂).degree u : ℝ) ^ 2 +
            ((G₁.join G₂).degree v : ℝ) ^ 2),
          fun _ _ ↦ congrArg Real.sqrt (add_comm _ _)⟩ (Sym2.map Sum.inr x)) =
      G₂.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₁) ^ 2 +
          ((y : ℝ) + Fintype.card V₁) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) := by
    rw [edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    simp [degree_join_inr]
  dsimp only [Function.Embedding.coeFn_mk]
  rw [h1, h2]

/-- Upper bound on the Sombor coindex of a complete join `G₁.join G₂` in terms of maximum
degrees. -/
theorem somborCoindex_join_le :
    (G₁.join G₂).somborCoindex ≤
      Real.sqrt 2 *
        ((#G₁ᶜ.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
         (#G₂ᶜ.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card V₁)) := by
  rw [somborCoindex_join_eq]
  have h1 :
      G₁.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₂) ^ 2 +
          ((y : ℝ) + Fintype.card V₂) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) ≤
      (#G₁ᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * ((G₁.maxDegree : ℝ) + Fintype.card V₂)) := by
    refine G₁.edgeDegreeCoindexSum_le_card_compl_mul _ fun u v _ ↦ ?_
    calc Real.sqrt (((G₁.degree u : ℝ) + Fintype.card V₂) ^ 2 +
            ((G₁.degree v : ℝ) + Fintype.card V₂) ^ 2)
        = Real.sqrt (((G₁.degree u + Fintype.card V₂ : ℕ) : ℝ) ^ 2 +
            ((G₁.degree v + Fintype.card V₂ : ℕ) : ℝ) ^ 2) := by push_cast; rfl
      _ ≤ Real.sqrt (((G₁.maxDegree + Fintype.card V₂ : ℕ) : ℝ) ^ 2 +
            ((G₁.maxDegree + Fintype.card V₂ : ℕ) : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le (Nat.add_le_add_right (G₁.degree_le_maxDegree u) _)
            (Nat.add_le_add_right (G₁.degree_le_maxDegree v) _)
      _ = Real.sqrt 2 * ((G₁.maxDegree : ℝ) + Fintype.card V₂) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
  have h2 :
      G₂.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₁) ^ 2 +
          ((y : ℝ) + Fintype.card V₁) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) ≤
      (#G₂ᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * ((G₂.maxDegree : ℝ) + Fintype.card V₁)) := by
    refine G₂.edgeDegreeCoindexSum_le_card_compl_mul _ fun u v _ ↦ ?_
    calc Real.sqrt (((G₂.degree u : ℝ) + Fintype.card V₁) ^ 2 +
            ((G₂.degree v : ℝ) + Fintype.card V₁) ^ 2)
        = Real.sqrt (((G₂.degree u + Fintype.card V₁ : ℕ) : ℝ) ^ 2 +
            ((G₂.degree v + Fintype.card V₁ : ℕ) : ℝ) ^ 2) := by push_cast; rfl
      _ ≤ Real.sqrt (((G₂.maxDegree + Fintype.card V₁ : ℕ) : ℝ) ^ 2 +
            ((G₂.maxDegree + Fintype.card V₁ : ℕ) : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le (Nat.add_le_add_right (G₂.degree_le_maxDegree u) _)
            (Nat.add_le_add_right (G₂.degree_le_maxDegree v) _)
      _ = Real.sqrt 2 * ((G₂.maxDegree : ℝ) + Fintype.card V₁) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
  linarith

/-- Lower bound on the Sombor coindex of a complete join `G₁.join G₂` in terms of minimum
degrees. -/
theorem le_somborCoindex_join :
    Real.sqrt 2 *
      ((#G₁ᶜ.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) +
       (#G₂ᶜ.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card V₁)) ≤
    (G₁.join G₂).somborCoindex := by
  rw [somborCoindex_join_eq]
  have h1 :
      (#G₁ᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * ((G₁.minDegree : ℝ) + Fintype.card V₂)) ≤
      G₁.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₂) ^ 2 +
          ((y : ℝ) + Fintype.card V₂) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) := by
    refine G₁.card_compl_mul_le_edgeDegreeCoindexSum _ fun u v _ ↦ ?_
    calc Real.sqrt 2 * ((G₁.minDegree : ℝ) + Fintype.card V₂)
        = Real.sqrt (((G₁.minDegree + Fintype.card V₂ : ℕ) : ℝ) ^ 2 +
            ((G₁.minDegree + Fintype.card V₂ : ℕ) : ℝ) ^ 2) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
      _ ≤ Real.sqrt (((G₁.degree u + Fintype.card V₂ : ℕ) : ℝ) ^ 2 +
            ((G₁.degree v + Fintype.card V₂ : ℕ) : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le (Nat.add_le_add_right (G₁.minDegree_le_degree u) _)
            (Nat.add_le_add_right (G₁.minDegree_le_degree v) _)
      _ = Real.sqrt (((G₁.degree u : ℝ) + Fintype.card V₂) ^ 2 +
            ((G₁.degree v : ℝ) + Fintype.card V₂) ^ 2) := by push_cast; rfl
  have h2 :
      (#G₂ᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * ((G₂.minDegree : ℝ) + Fintype.card V₁)) ≤
      G₂.edgeDegreeCoindexSum
        (fun x y ↦ Real.sqrt (((x : ℝ) + Fintype.card V₁) ^ 2 +
          ((y : ℝ) + Fintype.card V₁) ^ 2))
        (fun _ _ ↦ by rw [add_comm (((_ : ℝ) + _) ^ 2)]) := by
    refine G₂.card_compl_mul_le_edgeDegreeCoindexSum _ fun u v _ ↦ ?_
    calc Real.sqrt 2 * ((G₂.minDegree : ℝ) + Fintype.card V₁)
        = Real.sqrt (((G₂.minDegree + Fintype.card V₁ : ℕ) : ℝ) ^ 2 +
            ((G₂.minDegree + Fintype.card V₁ : ℕ) : ℝ) ^ 2) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
      _ ≤ Real.sqrt (((G₂.degree u + Fintype.card V₁ : ℕ) : ℝ) ^ 2 +
            ((G₂.degree v + Fintype.card V₁ : ℕ) : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le (Nat.add_le_add_right (G₂.minDegree_le_degree u) _)
            (Nat.add_le_add_right (G₂.minDegree_le_degree v) _)
      _ = Real.sqrt (((G₂.degree u : ℝ) + Fintype.card V₁) ^ 2 +
            ((G₂.degree v : ℝ) + Fintype.card V₁) ^ 2) := by push_cast; rfl
  linarith

/-- Equality holds in the join Sombor coindex bounds whenever both `G₁` and `G₂` are regular. -/
theorem somborCoindex_join_of_isRegular (h₁ : G₁.IsRegular) (h₂ : G₂.IsRegular) :
    (G₁.join G₂).somborCoindex =
      Real.sqrt 2 *
        ((#G₁ᶜ.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
         (#G₂ᶜ.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card V₁)) := by
  have hm₁ : G₁.minDegree = G₁.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₁).mp h₁
  have hm₂ : G₂.minDegree = G₂.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₂).mp h₂
  refine le_antisymm (somborCoindex_join_le G₁ G₂) ?_
  simpa only [hm₁, hm₂] using le_somborCoindex_join G₁ G₂

/-- Canonical graph isomorphism identifying `completeBipartiteGraph V W` with the complete join of
two edgeless graphs. -/
@[expose] def completeBipartiteGraph_iso_join_bot (V W : Type*) :
    completeBipartiteGraph V W ≃g (⊥ : SimpleGraph V).join (⊥ : SimpleGraph W) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp

@[simp]
theorem completeBipartiteGraph_iso_join_bot_apply (V W : Type*) (x : V ⊕ W) :
    completeBipartiteGraph_iso_join_bot V W x = x := rfl

@[simp]
theorem completeBipartiteGraph_iso_join_bot_symm_apply (V W : Type*) (x : V ⊕ W) :
    (completeBipartiteGraph_iso_join_bot V W).symm x = x := rfl

/-- Sombor coindex of the complete join of two edgeless graphs `Fin p` and `Fin q`. -/
theorem somborCoindex_join_bot (p q : ℕ) :
    ((⊥ : SimpleGraph (Fin p)).join (⊥ : SimpleGraph (Fin q))).somborCoindex =
      (p : ℝ) * q * (p + q - 2) / Real.sqrt 2 := by
  rw [somborCoindex_join_of_isRegular _ _ isRegular_bot isRegular_bot]
  have hbot : ∀ (m : ℕ) {i : Fintype (⊥ : SimpleGraph (Fin m)).edgeSet},
      #(@edgeFinset _ (⊥ : SimpleGraph (Fin m)) i) = 0 := by
    intro m i
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e
    simp
  have hp : (2 : ℝ) * (#(⊥ : SimpleGraph (Fin p))ᶜ.edgeFinset : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    have h := (⊥ : SimpleGraph (Fin p)).two_mul_card_edgeFinset_compl_real
    rw [hbot p, Fintype.card_fin] at h
    simpa using h
  have hq : (2 : ℝ) * (#(⊥ : SimpleGraph (Fin q))ᶜ.edgeFinset : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    have h := (⊥ : SimpleGraph (Fin q)).two_mul_card_edgeFinset_compl_real
    rw [hbot q, Fintype.card_fin] at h
    simpa using h
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [maxDegree_bot_eq_zero, CharP.cast_eq_zero, zero_add, Fintype.card_fin]
  have hcp : (#(⊥ : SimpleGraph (Fin p))ᶜ.edgeFinset : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    linarith
  have hcq : (#(⊥ : SimpleGraph (Fin q))ᶜ.edgeFinset : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    linarith
  rw [hcp, hcq, eq_div_iff hpos]
  calc Real.sqrt 2 * ((p : ℝ) * ((p : ℝ) - 1) / 2 * q + (q : ℝ) * ((q : ℝ) - 1) / 2 * p) *
        Real.sqrt 2
      = (Real.sqrt 2 * Real.sqrt 2) *
          ((p : ℝ) * ((p : ℝ) - 1) / 2 * q + (q : ℝ) * ((q : ℝ) - 1) / 2 * p) := by ring
    _ = 2 * ((p : ℝ) * ((p : ℝ) - 1) / 2 * q + (q : ℝ) * ((q : ℝ) - 1) / 2 * p) := by rw [hsq]
    _ = (p : ℝ) * q * (p + q - 2) := by ring

/-- Exact Sombor coindex of the complete bipartite graph `K_{p,q}` on `Fin p ⊕ Fin q`. -/
theorem somborCoindex_completeBipartiteGraph (p q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] :
    (completeBipartiteGraph (Fin p) (Fin q)).somborCoindex =
      (p : ℝ) * q * (p + q - 2) / Real.sqrt 2 := by
  rw [(completeBipartiteGraph_iso_join_bot (Fin p) (Fin q)).somborCoindex_eq,
    somborCoindex_join_bot]

/-- Graph isomorphism identifying the star graph `starGraph r` on `Fin n` (for `1 ≤ n`) with
`completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
def starGraph_iso_completeBipartiteGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    SimpleGraph.starGraph r ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) := by
  have hdim : n - 1 + 1 = n := Nat.sub_add_cancel hn
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr hdim.symm
  let r' : Fin (n - 1 + 1) := e r
  let optToSum : Option (Fin (n - 1)) ≃ Fin 1 ⊕ Fin (n - 1) :=
    { toFun := fun o ↦ match o with | none => Sum.inl 0 | some j => Sum.inr j
      invFun := Sum.elim (fun _ ↦ none) some
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := by
        rintro (i | j)
        · exact congrArg Sum.inl (Subsingleton.elim 0 i)
        · rfl }
  let φ : Fin n ≃ Fin 1 ⊕ Fin (n - 1) := (e.trans (finSuccEquiv' r')).trans optToSum
  refine ⟨φ, ?_⟩
  have hisLeft : ∀ x : Fin n, (φ x).isLeft = true ↔ x = r := by
    intro x
    change (optToSum (finSuccEquiv' r' (e x))).isLeft = true ↔ x = r
    cases hfx : finSuccEquiv' r' (e x) with
    | none =>
      have hx : e x = r' := by
        have := congrArg (finSuccEquiv' r').symm hfx
        simpa [finSuccEquiv'_symm_none] using this
      simp [optToSum, e.injective hx]
    | some j =>
      have hne : x ≠ r := by
        intro hxr
        subst hxr
        rw [finSuccEquiv'_at] at hfx
        simp at hfx
      simp [optToSum, hne]
  have hisRight : ∀ x : Fin n, (φ x).isRight = true ↔ x ≠ r := by
    intro x
    cases h : φ x <;> simp [← hisLeft, h]
  intro a b
  rw [completeBipartiteGraph_adj, hisLeft, hisRight, hisLeft, hisRight, starGraph_adj]
  constructor
  · rintro (⟨rfl, hb⟩ | ⟨ha, rfl⟩)
    · exact ⟨hb.symm, Or.inl rfl⟩
    · exact ⟨ha, Or.inr rfl⟩
  · rintro ⟨hab, rfl | rfl⟩
    · exact Or.inl ⟨rfl, hab.symm⟩
    · exact Or.inr ⟨hab, rfl⟩

/-- Exact Sombor coindex of the star graph `starGraph r` on `n ≥ 2` vertices. -/
theorem somborCoindex_starGraph {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    (SimpleGraph.starGraph r).somborCoindex =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / Real.sqrt 2 := by
  have : DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj :=
    fun u v ↦ decidable_of_iff _ (iff_of_eq (completeBipartiteGraph_adj _ _ u v).symm)
  rw [(starGraph_iso_completeBipartiteGraph (by omega : 1 ≤ n) r).somborCoindex_eq,
    somborCoindex_completeBipartiteGraph]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast]
  ring

end JoinAndBipartite

/-! ### 3. Cartesian Product (`□`) and $C_4$ Nanotorus -/

section BoxProduct

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact edge count of the Cartesian product `G₁ □ G₂`, proved by handshaking via
`SimpleGraph.degree_boxProd`. -/
theorem card_edgeFinset_boxProd :
    #(G₁ □ G₂).edgeFinset =
      Fintype.card V₁ * #G₂.edgeFinset + #G₁.edgeFinset * Fintype.card V₂ := by
  have h2 : 2 * #(G₁ □ G₂).edgeFinset =
      2 * (Fintype.card V₁ * #G₂.edgeFinset + #G₁.edgeFinset * Fintype.card V₂) := by
    rw [← (G₁ □ G₂).sum_degrees_eq_twice_card_edges, Fintype.sum_prod_type]
    trans ∑ x : V₁, ∑ y : V₂, (G₁.degree x + G₂.degree y)
    · exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        degree_boxProd_eq G₁ G₂ (x, y)
    · simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        G₂.sum_degrees_eq_twice_card_edges, ← Finset.mul_sum,
        G₁.sum_degrees_eq_twice_card_edges]
      ring
  omega

/-- Complement edge count of the Cartesian product `G₁ □ G₂`. -/
theorem card_edgeFinset_boxProd_compl :
    (#(G₁ □ G₂)ᶜ.edgeFinset : ℝ) =
      (((Fintype.card V₁ * Fintype.card V₂).choose 2 : ℕ) : ℝ) -
        ((Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₂ : ℝ)) := by
  rw [(G₁ □ G₂).card_edgeFinset_compl, Fintype.card_prod, card_edgeFinset_boxProd]
  push_cast
  ring

/-- Upper bound on the Sombor coindex of the Cartesian product `G₁ □ G₂` in terms of maximum
degrees. -/
theorem somborCoindex_boxProd_le :
    (G₁ □ G₂).somborCoindex ≤
      (#(G₁ □ G₂)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 * ((G₁.maxDegree : ℝ) + G₂.maxDegree) := by
  rw [somborCoindex_def]
  have hbound :
      (G₁ □ G₂).edgeDegreeCoindexSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
          (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) ≤
        (#(G₁ □ G₂)ᶜ.edgeFinset : ℝ) *
          (Real.sqrt 2 * ((G₁.maxDegree : ℝ) + G₂.maxDegree)) := by
    refine (G₁ □ G₂).edgeDegreeCoindexSum_le_card_compl_mul _ fun x y _ ↦ ?_
    rw [degree_boxProd_eq, degree_boxProd_eq]
    have hx : G₁.degree x.1 + G₂.degree x.2 ≤ G₁.maxDegree + G₂.maxDegree :=
      Nat.add_le_add (G₁.degree_le_maxDegree x.1) (G₂.degree_le_maxDegree x.2)
    have hy : G₁.degree y.1 + G₂.degree y.2 ≤ G₁.maxDegree + G₂.maxDegree :=
      Nat.add_le_add (G₁.degree_le_maxDegree y.1) (G₂.degree_le_maxDegree y.2)
    calc Real.sqrt (((G₁.degree x.1 + G₂.degree x.2 : ℕ) : ℝ) ^ 2 +
            ((G₁.degree y.1 + G₂.degree y.2 : ℕ) : ℝ) ^ 2)
        ≤ Real.sqrt (((G₁.maxDegree + G₂.maxDegree : ℕ) : ℝ) ^ 2 +
            ((G₁.maxDegree + G₂.maxDegree : ℕ) : ℝ) ^ 2) := sqrt_sq_add_sq_le_of_le hx hy
      _ = Real.sqrt 2 * ((G₁.maxDegree : ℝ) + G₂.maxDegree) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
  linarith

/-- Lower bound on the Sombor coindex of the Cartesian product `G₁ □ G₂` in terms of minimum
degrees. -/
theorem le_somborCoindex_boxProd :
    (#(G₁ □ G₂)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 * ((G₁.minDegree : ℝ) + G₂.minDegree) ≤
      (G₁ □ G₂).somborCoindex := by
  rw [somborCoindex_def]
  have hbound :
      (#(G₁ □ G₂)ᶜ.edgeFinset : ℝ) *
          (Real.sqrt 2 * ((G₁.minDegree : ℝ) + G₂.minDegree)) ≤
        (G₁ □ G₂).edgeDegreeCoindexSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
          (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := by
    refine (G₁ □ G₂).card_compl_mul_le_edgeDegreeCoindexSum _ fun x y _ ↦ ?_
    rw [degree_boxProd_eq, degree_boxProd_eq]
    have hx : G₁.minDegree + G₂.minDegree ≤ G₁.degree x.1 + G₂.degree x.2 :=
      Nat.add_le_add (G₁.minDegree_le_degree x.1) (G₂.minDegree_le_degree x.2)
    have hy : G₁.minDegree + G₂.minDegree ≤ G₁.degree y.1 + G₂.degree y.2 :=
      Nat.add_le_add (G₁.minDegree_le_degree y.1) (G₂.minDegree_le_degree y.2)
    calc Real.sqrt 2 * ((G₁.minDegree : ℝ) + G₂.minDegree)
        = Real.sqrt (((G₁.minDegree + G₂.minDegree : ℕ) : ℝ) ^ 2 +
            ((G₁.minDegree + G₂.minDegree : ℕ) : ℝ) ^ 2) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
      _ ≤ Real.sqrt (((G₁.degree x.1 + G₂.degree x.2 : ℕ) : ℝ) ^ 2 +
            ((G₁.degree y.1 + G₂.degree y.2 : ℕ) : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le hx hy
  linarith

/-- Equality holds in the Cartesian-product Sombor coindex bounds whenever both `G₁` and `G₂` are
regular. -/
theorem somborCoindex_boxProd_of_isRegular (h₁ : G₁.IsRegular) (h₂ : G₂.IsRegular) :
    (G₁ □ G₂).somborCoindex =
      (#(G₁ □ G₂)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 * ((G₁.maxDegree : ℝ) + G₂.maxDegree) := by
  have hm₁ : G₁.minDegree = G₁.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₁).mp h₁
  have hm₂ : G₂.minDegree = G₂.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₂).mp h₂
  refine le_antisymm (somborCoindex_boxProd_le G₁ G₂) ?_
  simpa only [hm₁, hm₂] using le_somborCoindex_boxProd G₁ G₂

/-- Exact Sombor coindex of the $C_4$ nanotorus `cycleGraph p □ cycleGraph q` for `3 ≤ p` and
`3 ≤ q`. -/
theorem somborCoindex_cycleGraph_boxProd {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (SimpleGraph.cycleGraph p □ SimpleGraph.cycleGraph q).somborCoindex =
      2 * (p : ℝ) * q * ((p : ℝ) * q - 5) * Real.sqrt 2 := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hpr : (cycleGraph p).IsRegularOfDegree 2 := cycleGraph_three_le_isRegularOfDegree hp
  have hqr : (cycleGraph q).IsRegularOfDegree 2 := cycleGraph_three_le_isRegularOfDegree hq
  have hpmax : (cycleGraph p).maxDegree = 2 := hpr.maxDegree_eq
  have hqmax : (cycleGraph q).maxDegree = 2 := hqr.maxDegree_eq
  have hpe : #(cycleGraph p).edgeFinset = p := card_edgeFinset_cycleGraph hp
  have hqe : #(cycleGraph q).edgeFinset = q := card_edgeFinset_cycleGraph hq
  have hcompl :
      2 * (#(cycleGraph p □ cycleGraph q)ᶜ.edgeFinset : ℝ) =
        (p : ℝ) * q * ((p : ℝ) * q - 5) := by
    have h := (cycleGraph p □ cycleGraph q).two_mul_card_edgeFinset_compl_real
    rw [Fintype.card_prod, card_edgeFinset_boxProd, Fintype.card_fin, Fintype.card_fin, hpe, hqe]
      at h
    push_cast at h
    linarith
  have hcard : (#(cycleGraph p □ cycleGraph q)ᶜ.edgeFinset : ℝ) =
      (p : ℝ) * q * ((p : ℝ) * q - 5) / 2 := by linarith
  rw [somborCoindex_boxProd_of_isRegular _ _ hpr.isRegular hqr.isRegular, hpmax, hqmax, hcard]
  push_cast
  ring

end BoxProduct

/-! ### 4. Composition / Lexicographic Product (`lexProd`) and Closed Fences -/

section LexicographicProduct

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Complement edge count of the lexicographic product `G₁.lexProd G₂`. -/
theorem card_edgeFinset_lexProd_compl :
    (#(G₁.lexProd G₂)ᶜ.edgeFinset : ℝ) =
      (((Fintype.card V₁ * Fintype.card V₂).choose 2 : ℕ) : ℝ) -
        ((Fintype.card V₂ : ℝ) ^ 2 * (#G₁.edgeFinset : ℝ) +
          (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ)) := by
  rw [(G₁.lexProd G₂).card_edgeFinset_compl, Fintype.card_prod, card_edgeFinset_lexProd]
  push_cast
  ring

/-- Upper bound on the Sombor coindex of `G₁.lexProd G₂` in terms of maximum degrees. -/
theorem somborCoindex_lexProd_le :
    (G₁.lexProd G₂).somborCoindex ≤
      (#(G₁.lexProd G₂)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
        ((Fintype.card V₂ : ℝ) * G₁.maxDegree + G₂.maxDegree) := by
  rw [somborCoindex_def]
  have hbound :
      (G₁.lexProd G₂).edgeDegreeCoindexSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
          (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) ≤
        (#(G₁.lexProd G₂)ᶜ.edgeFinset : ℝ) *
          (Real.sqrt 2 * ((Fintype.card V₂ : ℝ) * G₁.maxDegree + G₂.maxDegree)) := by
    refine (G₁.lexProd G₂).edgeDegreeCoindexSum_le_card_compl_mul _ fun x y _ ↦ ?_
    have hx : (G₁.lexProd G₂).degree x ≤ Fintype.card V₂ * G₁.maxDegree + G₂.maxDegree := by
      rw [degree_lexProd]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (G₁.degree_le_maxDegree x.1))
        (G₂.degree_le_maxDegree x.2)
    have hy : (G₁.lexProd G₂).degree y ≤ Fintype.card V₂ * G₁.maxDegree + G₂.maxDegree := by
      rw [degree_lexProd]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (G₁.degree_le_maxDegree y.1))
        (G₂.degree_le_maxDegree y.2)
    calc Real.sqrt (((G₁.lexProd G₂).degree x : ℝ) ^ 2 + ((G₁.lexProd G₂).degree y : ℝ) ^ 2)
        ≤ Real.sqrt (((Fintype.card V₂ * G₁.maxDegree + G₂.maxDegree : ℕ) : ℝ) ^ 2 +
            ((Fintype.card V₂ * G₁.maxDegree + G₂.maxDegree : ℕ) : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le hx hy
      _ = Real.sqrt 2 * ((Fintype.card V₂ : ℝ) * G₁.maxDegree + G₂.maxDegree) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
  linarith

/-- Lower bound on the Sombor coindex of `G₁.lexProd G₂` in terms of minimum degrees. -/
theorem le_somborCoindex_lexProd :
    (#(G₁.lexProd G₂)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
        ((Fintype.card V₂ : ℝ) * G₁.minDegree + G₂.minDegree) ≤
      (G₁.lexProd G₂).somborCoindex := by
  rw [somborCoindex_def]
  have hbound :
      (#(G₁.lexProd G₂)ᶜ.edgeFinset : ℝ) *
          (Real.sqrt 2 * ((Fintype.card V₂ : ℝ) * G₁.minDegree + G₂.minDegree)) ≤
        (G₁.lexProd G₂).edgeDegreeCoindexSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
          (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := by
    refine (G₁.lexProd G₂).card_compl_mul_le_edgeDegreeCoindexSum _ fun x y _ ↦ ?_
    have hx : Fintype.card V₂ * G₁.minDegree + G₂.minDegree ≤ (G₁.lexProd G₂).degree x := by
      rw [degree_lexProd]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (G₁.minDegree_le_degree x.1))
        (G₂.minDegree_le_degree x.2)
    have hy : Fintype.card V₂ * G₁.minDegree + G₂.minDegree ≤ (G₁.lexProd G₂).degree y := by
      rw [degree_lexProd]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (G₁.minDegree_le_degree y.1))
        (G₂.minDegree_le_degree y.2)
    calc Real.sqrt 2 * ((Fintype.card V₂ : ℝ) * G₁.minDegree + G₂.minDegree)
        = Real.sqrt (((Fintype.card V₂ * G₁.minDegree + G₂.minDegree : ℕ) : ℝ) ^ 2 +
            ((Fintype.card V₂ * G₁.minDegree + G₂.minDegree : ℕ) : ℝ) ^ 2) := by
          rw [sqrt_two_mul_nat]; push_cast; rfl
      _ ≤ Real.sqrt (((G₁.lexProd G₂).degree x : ℝ) ^ 2 + ((G₁.lexProd G₂).degree y : ℝ) ^ 2) :=
          sqrt_sq_add_sq_le_of_le hx hy
  linarith

/-- Equality holds in the lexicographic-product Sombor coindex bounds whenever both `G₁` and `G₂`
are regular. -/
theorem somborCoindex_lexProd_of_isRegular (h₁ : G₁.IsRegular) (h₂ : G₂.IsRegular) :
    (G₁.lexProd G₂).somborCoindex =
      (#(G₁.lexProd G₂)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
        ((Fintype.card V₂ : ℝ) * G₁.maxDegree + G₂.maxDegree) := by
  have hm₁ : G₁.minDegree = G₁.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₁).mp h₁
  have hm₂ : G₂.minDegree = G₂.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G₂).mp h₂
  refine le_antisymm (somborCoindex_lexProd_le G₁ G₂) ?_
  simpa only [hm₁, hm₂] using le_somborCoindex_lexProd G₁ G₂

/-- Repaired exact Sombor coindex of the closed fence `(cycleGraph n).lexProd ⊤` on `Fin 2` for
`3 ≤ n`: $\overline{SO}(C_n[K_2]) = 10n(n-3)\sqrt{2}$. -/
theorem somborCoindex_closedFence {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).lexProd (⊤ : SimpleGraph (Fin 2))).somborCoindex =
      10 * (n : ℝ) * ((n : ℝ) - 3) * Real.sqrt 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnr : (cycleGraph n).IsRegularOfDegree 2 := cycleGraph_three_le_isRegularOfDegree hn
  have htr : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    convert IsRegularOfDegree.top (V := Fin 2)
    simp
  have hnmax : (cycleGraph n).maxDegree = 2 := hnr.maxDegree_eq
  have htmax : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by simp
  have hne : #(cycleGraph n).edgeFinset = n := card_edgeFinset_cycleGraph hn
  have hte : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  have hcompl :
      2 * (#((cycleGraph n).lexProd (⊤ : SimpleGraph (Fin 2)))ᶜ.edgeFinset : ℝ) =
        4 * (n : ℝ) * ((n : ℝ) - 3) := by
    have h := ((cycleGraph n).lexProd (⊤ : SimpleGraph (Fin 2))).two_mul_card_edgeFinset_compl_real
    rw [Fintype.card_prod, card_edgeFinset_lexProd, Fintype.card_fin, Fintype.card_fin, hne, hte]
      at h
    push_cast at h
    linarith
  have hcard : (#((cycleGraph n).lexProd (⊤ : SimpleGraph (Fin 2)))ᶜ.edgeFinset : ℝ) =
      2 * (n : ℝ) * ((n : ℝ) - 3) := by linarith
  rw [somborCoindex_lexProd_of_isRegular _ _ hnr.isRegular htr.isRegular, Fintype.card_fin,
    hnmax, htmax, hcard]
  push_cast
  ring

/-- Disproof of the erroneous closed-fence formula on `C_3[K_2] ≃g K_6`: the actual Sombor
coindex is `0`, whereas `5(2·3·(3 - 3) + 4)√2 = 20√2 ≠ 0`. -/
theorem somborCoindex_closedFence_disproof :
    ((SimpleGraph.cycleGraph 3).lexProd (⊤ : SimpleGraph (Fin 2))).somborCoindex = 0 ∧
      ((SimpleGraph.cycleGraph 3).lexProd (⊤ : SimpleGraph (Fin 2))).somborCoindex ≠
        5 * (2 * 3 * (3 - 3) + 4) * Real.sqrt 2 := by
  have hzero : ((SimpleGraph.cycleGraph 3).lexProd (⊤ : SimpleGraph (Fin 2))).somborCoindex = 0 :=
    by rw [somborCoindex_closedFence (le_refl 3)]; norm_num
  refine ⟨hzero, ?_⟩
  rw [hzero]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  linarith

/-- Universal negation of the erroneous closed-fence formula for `n ≥ 3`. -/
theorem not_forall_somborCoindex_closedFence_paper :
    ¬ ∀ n : ℕ, 3 ≤ n →
      ((SimpleGraph.cycleGraph n).lexProd (⊤ : SimpleGraph (Fin 2))).somborCoindex =
        5 * (2 * (n : ℝ) * ((n : ℝ) - 3) + 4) * Real.sqrt 2 := fun h ↦
  somborCoindex_closedFence_disproof.2 (h 3 (le_refl 3))

end LexicographicProduct

/-! ### 5. Intended-Domain Non-Regular Strictness Witnesses -/

section NonRegularWitnesses

private lemma pathGraph_four_degree_zero : (pathGraph 4).degree 0 = 1 := by
  rw [← card_neighborFinset_eq_degree]
  decide

private lemma pathGraph_four_degree_one : (pathGraph 4).degree 1 = 2 := by
  rw [← card_neighborFinset_eq_degree]
  decide

private lemma pathGraph_four_minDegree : (pathGraph 4).minDegree = 1 := by
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_)
  · exact (pathGraph 4).minDegree_le_degree 0 |>.trans_eq pathGraph_four_degree_zero
  · fin_cases v <;> rw [← card_neighborFinset_eq_degree] <;> decide

private lemma pathGraph_four_maxDegree : (pathGraph 4).maxDegree = 2 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · fin_cases v <;> rw [← card_neighborFinset_eq_degree] <;> decide
  · exact pathGraph_four_degree_one.symm.trans_le ((pathGraph 4).degree_le_maxDegree 1)

private lemma pathGraph_three_degree_zero : (pathGraph 3).degree 0 = 1 := by
  rw [← card_neighborFinset_eq_degree]
  decide

private lemma pathGraph_three_degree_one : (pathGraph 3).degree 1 = 2 := by
  rw [← card_neighborFinset_eq_degree]
  decide

private lemma pathGraph_three_minDegree : (pathGraph 3).minDegree = 1 := by
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_)
  · exact (pathGraph 3).minDegree_le_degree 0 |>.trans_eq pathGraph_three_degree_zero
  · fin_cases v <;> rw [← card_neighborFinset_eq_degree] <;> decide

private lemma pathGraph_three_maxDegree : (pathGraph 3).maxDegree = 2 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · fin_cases v <;> rw [← card_neighborFinset_eq_degree] <;> decide
  · exact pathGraph_three_degree_one.symm.trans_le ((pathGraph 3).degree_le_maxDegree 1)

/-- Intended-domain non-regular witness on `pathGraph 4 ⊕g pathGraph 4`: `pathGraph 4` is not
regular and both disjoint-union Sombor coindex bounds hold strictly. -/
theorem nonregular_sum_witness :
    ¬ (pathGraph 4).IsRegular ∧
      (pathGraph 4).somborCoindex + (pathGraph 4).somborCoindex +
          (Fintype.card (Fin 4) : ℝ) * Fintype.card (Fin 4) *
            Real.sqrt (((pathGraph 4).minDegree : ℝ) ^ 2 + ((pathGraph 4).minDegree : ℝ) ^ 2) <
        (pathGraph 4 ⊕g pathGraph 4).somborCoindex ∧
      (pathGraph 4 ⊕g pathGraph 4).somborCoindex <
        (pathGraph 4).somborCoindex + (pathGraph 4).somborCoindex +
          (Fintype.card (Fin 4) : ℝ) * Fintype.card (Fin 4) *
            Real.sqrt (((pathGraph 4).maxDegree : ℝ) ^ 2 + ((pathGraph 4).maxDegree : ℝ) ^ 2) := by
  let P := pathGraph 4
  have hnreg : ¬ P.IsRegular := by
    intro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    rw [pathGraph_four_degree_zero] at h0
    rw [pathGraph_four_degree_one] at h1
    omega
  refine ⟨hnreg, ?_, ?_⟩
  · rw [somborCoindex_sum_eq]
    refine add_lt_add_right ?_ _
    have hconst :
        (Fintype.card (Fin 4) : ℝ) * Fintype.card (Fin 4) *
            Real.sqrt ((P.minDegree : ℝ) ^ 2 + (P.minDegree : ℝ) ^ 2) =
          ∑ _p : Fin 4 × Fin 4, Real.sqrt ((P.minDegree : ℝ) ^ 2 + (P.minDegree : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    have hrhs :
        (∑ u : Fin 4, ∑ v : Fin 4, Real.sqrt ((P.degree u : ℝ) ^ 2 + (P.degree v : ℝ) ^ 2)) =
          ∑ p : Fin 4 × Fin 4, Real.sqrt ((P.degree p.1 : ℝ) ^ 2 + (P.degree p.2 : ℝ) ^ 2) :=
      (Fintype.sum_prod_type
        (fun p : Fin 4 × Fin 4 ↦ Real.sqrt ((P.degree p.1 : ℝ) ^ 2 + (P.degree p.2 : ℝ) ^ 2))).symm
    rw [hconst, hrhs]
    refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(1, 1), Finset.mem_univ _, ?_⟩
    · exact sqrt_sq_add_sq_le_of_le (P.minDegree_le_degree p.1) (P.minDegree_le_degree p.2)
    · refine sqrt_sq_add_sq_lt_of_lt_le ?_ ?_
      · rw [pathGraph_four_minDegree, pathGraph_four_degree_one]; omega
      · rw [pathGraph_four_minDegree, pathGraph_four_degree_one]; omega
  · rw [somborCoindex_sum_eq]
    refine add_lt_add_right ?_ _
    have hconst :
        (Fintype.card (Fin 4) : ℝ) * Fintype.card (Fin 4) *
            Real.sqrt ((P.maxDegree : ℝ) ^ 2 + (P.maxDegree : ℝ) ^ 2) =
          ∑ _p : Fin 4 × Fin 4, Real.sqrt ((P.maxDegree : ℝ) ^ 2 + (P.maxDegree : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    have hlhs :
        (∑ u : Fin 4, ∑ v : Fin 4, Real.sqrt ((P.degree u : ℝ) ^ 2 + (P.degree v : ℝ) ^ 2)) =
          ∑ p : Fin 4 × Fin 4, Real.sqrt ((P.degree p.1 : ℝ) ^ 2 + (P.degree p.2 : ℝ) ^ 2) :=
      (Fintype.sum_prod_type
        (fun p : Fin 4 × Fin 4 ↦ Real.sqrt ((P.degree p.1 : ℝ) ^ 2 + (P.degree p.2 : ℝ) ^ 2))).symm
    rw [hconst, hlhs]
    refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(0, 0), Finset.mem_univ _, ?_⟩
    · exact sqrt_sq_add_sq_le_of_le (P.degree_le_maxDegree p.1) (P.degree_le_maxDegree p.2)
    · refine sqrt_sq_add_sq_lt_of_lt_le ?_ ?_
      · rw [pathGraph_four_maxDegree, pathGraph_four_degree_zero]; omega
      · rw [pathGraph_four_maxDegree, pathGraph_four_degree_zero]; omega

/-- Intended-domain non-regular witness on `pathGraph 4 □ pathGraph 3`: neither factor is regular
and both Cartesian-product Sombor coindex bounds hold strictly. -/
theorem nonregular_boxProd_witness :
    ¬ (pathGraph 4).IsRegular ∧ ¬ (pathGraph 3).IsRegular ∧
      (#(pathGraph 4 □ pathGraph 3)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
          (((pathGraph 4).minDegree : ℝ) + (pathGraph 3).minDegree) <
        (pathGraph 4 □ pathGraph 3).somborCoindex ∧
      (pathGraph 4 □ pathGraph 3).somborCoindex <
        (#(pathGraph 4 □ pathGraph 3)ᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
          (((pathGraph 4).maxDegree : ℝ) + (pathGraph 3).maxDegree) := by
  let G := pathGraph 4 □ pathGraph 3
  have hP4 : ¬ (pathGraph 4).IsRegular := by
    intro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    rw [pathGraph_four_degree_zero] at h0
    rw [pathGraph_four_degree_one] at h1
    omega
  have hP3 : ¬ (pathGraph 3).IsRegular := by
    intro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    rw [pathGraph_three_degree_zero] at h0
    rw [pathGraph_three_degree_one] at h1
    omega
  have he : s(((1 : Fin 4), (1 : Fin 3)), ((0 : Fin 4), (0 : Fin 3))) ∈ Gᶜ.edgeFinset := by
    rw [Gᶜ.mem_edgeFinset, mem_edgeSet, G.compl_adj]
    refine ⟨by simp, ?_⟩
    simp [G, boxProd_adj]
  refine ⟨hP4, hP3, ?_, ?_⟩
  · have hconst :
        (#Gᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
            (((pathGraph 4).minDegree : ℝ) + (pathGraph 3).minDegree) =
          ∑ _e ∈ Gᶜ.edgeFinset,
            Real.sqrt 2 * (((pathGraph 4).minDegree : ℝ) + (pathGraph 3).minDegree) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst, somborCoindex_def, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_)
      ⟨s(((1 : Fin 4), (1 : Fin 3)), ((0 : Fin 4), (0 : Fin 3))), he, ?_⟩
    · induction e using Sym2.ind with | _ x y =>
      dsimp only [Sym2.lift_mk]
      rw [degree_boxProd_eq, degree_boxProd_eq]
      have hx : (pathGraph 4).minDegree + (pathGraph 3).minDegree ≤
          (pathGraph 4).degree x.1 + (pathGraph 3).degree x.2 :=
        Nat.add_le_add ((pathGraph 4).minDegree_le_degree x.1)
          ((pathGraph 3).minDegree_le_degree x.2)
      have hy : (pathGraph 4).minDegree + (pathGraph 3).minDegree ≤
          (pathGraph 4).degree y.1 + (pathGraph 3).degree y.2 :=
        Nat.add_le_add ((pathGraph 4).minDegree_le_degree y.1)
          ((pathGraph 3).minDegree_le_degree y.2)
      calc Real.sqrt 2 * (((pathGraph 4).minDegree : ℝ) + (pathGraph 3).minDegree)
          = Real.sqrt ((((pathGraph 4).minDegree + (pathGraph 3).minDegree : ℕ) : ℝ) ^ 2 +
              (((pathGraph 4).minDegree + (pathGraph 3).minDegree : ℕ) : ℝ) ^ 2) := by
            rw [sqrt_two_mul_nat]; push_cast; rfl
        _ ≤ Real.sqrt ((((pathGraph 4).degree x.1 + (pathGraph 3).degree x.2 : ℕ) : ℝ) ^ 2 +
              (((pathGraph 4).degree y.1 + (pathGraph 3).degree y.2 : ℕ) : ℝ) ^ 2) :=
            sqrt_sq_add_sq_le_of_le hx hy
    · dsimp only [Sym2.lift_mk]
      rw [degree_boxProd_eq, degree_boxProd_eq]
      have hlhs :
          Real.sqrt 2 * (((pathGraph 4).minDegree : ℝ) + (pathGraph 3).minDegree) =
            Real.sqrt ((2 : ℕ) ^ 2 + (2 : ℕ) ^ 2) := by
        rw [pathGraph_four_minDegree, pathGraph_three_minDegree]
        have h2 := (sqrt_two_mul_nat 2).symm
        push_cast at h2 ⊢
        linarith
      rw [hlhs, pathGraph_four_degree_one, pathGraph_three_degree_one,
        pathGraph_four_degree_zero, pathGraph_three_degree_zero]
      exact sqrt_sq_add_sq_lt_of_lt_le (by omega) (by omega)
  · have hconst :
        (#Gᶜ.edgeFinset : ℝ) * Real.sqrt 2 *
            (((pathGraph 4).maxDegree : ℝ) + (pathGraph 3).maxDegree) =
          ∑ _e ∈ Gᶜ.edgeFinset,
            Real.sqrt 2 * (((pathGraph 4).maxDegree : ℝ) + (pathGraph 3).maxDegree) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst, somborCoindex_def, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_)
      ⟨s(((1 : Fin 4), (1 : Fin 3)), ((0 : Fin 4), (0 : Fin 3))), he, ?_⟩
    · induction e using Sym2.ind with | _ x y =>
      dsimp only [Sym2.lift_mk]
      rw [degree_boxProd_eq, degree_boxProd_eq]
      have hx : (pathGraph 4).degree x.1 + (pathGraph 3).degree x.2 ≤
          (pathGraph 4).maxDegree + (pathGraph 3).maxDegree :=
        Nat.add_le_add ((pathGraph 4).degree_le_maxDegree x.1)
          ((pathGraph 3).degree_le_maxDegree x.2)
      have hy : (pathGraph 4).degree y.1 + (pathGraph 3).degree y.2 ≤
          (pathGraph 4).maxDegree + (pathGraph 3).maxDegree :=
        Nat.add_le_add ((pathGraph 4).degree_le_maxDegree y.1)
          ((pathGraph 3).degree_le_maxDegree y.2)
      calc Real.sqrt ((((pathGraph 4).degree x.1 + (pathGraph 3).degree x.2 : ℕ) : ℝ) ^ 2 +
              (((pathGraph 4).degree y.1 + (pathGraph 3).degree y.2 : ℕ) : ℝ) ^ 2)
          ≤ Real.sqrt ((((pathGraph 4).maxDegree + (pathGraph 3).maxDegree : ℕ) : ℝ) ^ 2 +
              (((pathGraph 4).maxDegree + (pathGraph 3).maxDegree : ℕ) : ℝ) ^ 2) :=
            sqrt_sq_add_sq_le_of_le hx hy
        _ = Real.sqrt 2 * (((pathGraph 4).maxDegree : ℝ) + (pathGraph 3).maxDegree) := by
            rw [sqrt_two_mul_nat]; push_cast; rfl
    · dsimp only [Sym2.lift_mk]
      rw [degree_boxProd_eq, degree_boxProd_eq]
      have hrhs :
          Real.sqrt 2 * (((pathGraph 4).maxDegree : ℝ) + (pathGraph 3).maxDegree) =
            Real.sqrt ((4 : ℕ) ^ 2 + (4 : ℕ) ^ 2) := by
        rw [pathGraph_four_maxDegree, pathGraph_three_maxDegree]
        have h4 := (sqrt_two_mul_nat 4).symm
        push_cast at h4 ⊢
        linarith
      rw [hrhs, pathGraph_four_degree_one, pathGraph_three_degree_one,
        pathGraph_four_degree_zero, pathGraph_three_degree_zero]
      rw [add_comm (((2 + 2 : ℕ) : ℝ) ^ 2)]
      exact sqrt_sq_add_sq_lt_of_lt_le (by omega) (by omega)

end NonRegularWitnesses

end Papers.arxiv_2109_03108
