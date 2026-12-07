module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira and Mykhaylo Tyomkyn,
"Quasirandom Graphs and the Pantograph Equation", arXiv:2101.08173 (v2),
https://arxiv.org/abs/2101.08173. Original paper copyright (c) 2021 Asaf Shapira and
Mykhaylo Tyomkyn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2101_08173.Quasirandom

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Concentration
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.CutDistance

/-!
# Quasirandomness Examples: Stars, Cycles, and `G(n, p)`

This module formalizes Examples 1–3 (``, ``, ``)
and the high-probability satisfaction of Chung–Graham–Wilson properties `(P1)` and `(P3)` by the
binomial random graph `G(n, p)` from Section 2 of Shapira and Tyomkyn (*Quasirandom Graphs and the
Pantograph Equation*, `arXiv:2101.08173v2`, lines 88–132).

## Main declarations

- **Example 1 (`` — stars in balanced complete bipartite graphs)**:
  `Papers.arxiv_2101_08173.starGraphZeroIsoCompleteBipartite`,
  `Papers.arxiv_2101_08173.natCard_edgeSet_starGraph_zero`,
  `Papers.arxiv_2101_08173.natCard_edgeSet_completeBipartiteGraph_one`,
  `Papers.arxiv_2101_08173.labelledCopyCount_completeBipartiteGraph_star_parts`,
  `Papers.arxiv_2101_08173.labelledCopyCount_completeBipartiteGraph_star`,
  `Papers.arxiv_2101_08173.labelledCopyCount_completeBipartiteGraph_starGraph`,
  `Papers.arxiv_2101_08173.labelledCopyCount_completeBipartiteGraph_even_star`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_completeBipartiteGraph_star`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_completeBipartiteGraph_starGraph`.
- **Example 2 (`` — cycles in cliques and cliques plus isolated vertices)**:
  `Papers.arxiv_2101_08173.natCard_edgeSet_cycleGraph`,
  `Papers.arxiv_2101_08173.labelledCopyCount_top_host`,
  `Papers.arxiv_2101_08173.labelledCopyCount_top_cycleGraph`,
  `Papers.arxiv_2101_08173.tendsto_labelledCopyCount_top_cycleGraph_div_pow`,
  `Papers.arxiv_2101_08173.cliqueOnPrefix`,
  `Papers.arxiv_2101_08173.cliqueOnPrefix_def`,
  `Papers.arxiv_2101_08173.cliqueOnPrefix_adj_iff`,
  `Papers.arxiv_2101_08173.labelledCopyCount_cliqueOnPrefix_of_forall_exists_adj`,
  `Papers.arxiv_2101_08173.labelledCopyCount_cliqueOnPrefix_cycleGraph`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_cliqueOnPrefix_cycleGraph`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_cliqueOnPrefix_floor_cycleGraph`.
- **Example 3 & `G(n, p)` properties `(P1)` and `(P3)` (``)**:
  `Papers.arxiv_2101_08173.binomialRandom_labelledCopyCount_whp`,
  `Papers.arxiv_2101_08173.binomialRandom_labelledCopyCount_top_fin_two_whp`,
  `Papers.arxiv_2101_08173.binomialRandom_labelledCopyCount_cycleGraph_four_whp`,
  `Papers.arxiv_2101_08173.binomialRandom_quasirandomP1_whp`,
  `Papers.arxiv_2101_08173.binomialRandom_quasirandomP3_whp`.

## Source correspondence

- Section 2 (`Quasirandom graphs and forcing families`) of `main.tex`
  (`arXiv:2101.08173v2`, lines 88–132):
  - `` (Example 1, lines 88–93): `starGraphZeroIsoCompleteBipartite`,
    `natCard_edgeSet_starGraph_zero`, `natCard_edgeSet_completeBipartiteGraph_one`,
    `labelledCopyCount_completeBipartiteGraph_star_parts`,
    `labelledCopyCount_completeBipartiteGraph_star`,
    `labelledCopyCount_completeBipartiteGraph_starGraph`,
    `labelledCopyCount_completeBipartiteGraph_even_star`,
    `hasAsymptoticLabelledCopyCount_completeBipartiteGraph_star`,
    `hasAsymptoticLabelledCopyCount_completeBipartiteGraph_starGraph`.
  - `` (Example 2, lines 102–107): `natCard_edgeSet_cycleGraph`,
    `labelledCopyCount_top_host`, `labelledCopyCount_top_cycleGraph`,
    `tendsto_labelledCopyCount_top_cycleGraph_div_pow`, `cliqueOnPrefix`, `cliqueOnPrefix_def`,
    `cliqueOnPrefix_adj_iff`, `labelledCopyCount_cliqueOnPrefix_of_forall_exists_adj`,
    `labelledCopyCount_cliqueOnPrefix_cycleGraph`,
    `hasAsymptoticLabelledCopyCount_cliqueOnPrefix_cycleGraph`,
    `hasAsymptoticLabelledCopyCount_cliqueOnPrefix_floor_cycleGraph`.
  - `` and `G(n, p)` properties `(P1)` and `(P3)` (Example 3, lines 109–114 &
    131–132): `binomialRandom_labelledCopyCount_whp`,
    `binomialRandom_labelledCopyCount_top_fin_two_whp`,
    `binomialRandom_labelledCopyCount_cycleGraph_four_whp`, `binomialRandom_quasirandomP1_whp`,
    `binomialRandom_quasirandomP3_whp`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped Finset Topology unitInterval

namespace Papers.arxiv_2101_08173

/-! ### 1. Example 1 (``): Stars in Complete Bipartite Graphs -/

section ExampleStars

/-- Graph isomorphism between the `k`-edge star `SimpleGraph.starGraph (0 : Fin (k + 1))` centered
at `0` and the complete bipartite graph `completeBipartiteGraph (Fin 1) (Fin k)`. -/
def starGraphZeroIsoCompleteBipartite (k : ℕ) :
    SimpleGraph.starGraph (0 : Fin (k + 1)) ≃g completeBipartiteGraph (Fin 1) (Fin k) where
  toEquiv :=
    { toFun := Fin.cases (Sum.inl 0) Sum.inr
      invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun s ↦ by
        rcases s with u | i
        · rw [Subsingleton.elim u 0]; simp
        · simp }
  map_rel_iff' := fun {x y} ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> refine Fin.cases ?_ (fun j ↦ ?_) y
    · simp
    · simp [(Fin.succ_ne_zero j).symm]
    · simp [Fin.succ_ne_zero i]
    · simp [Fin.succ_ne_zero i, Fin.succ_ne_zero j]

/-- The `k`-edge star `SimpleGraph.starGraph (0 : Fin (k + 1))` has `k` edges. -/
theorem natCard_edgeSet_starGraph_zero (k : ℕ) :
    Nat.card (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeSet = k := by
  have htree := (SimpleGraph.isTree_starGraph (0 : Fin (k + 1))).ncard_edgeSet_add_one
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Fin (k + 1)), Fintype.card_fin] at htree
  omega

/-- The complete bipartite star `completeBipartiteGraph (Fin 1) (Fin k)` has `k` edges. -/
theorem natCard_edgeSet_completeBipartiteGraph_one (k : ℕ) :
    Nat.card (completeBipartiteGraph (Fin 1) (Fin k)).edgeSet = k := by
  rw [← Nat.card_congr (starGraphZeroIsoCompleteBipartite k).mapEdgeSet]
  exact natCard_edgeSet_starGraph_zero k

private def copyStarCompleteBipartiteMap (a b k : ℕ) :
    (Fin a × (Fin k ↪ Fin b)) ⊕ (Fin b × (Fin k ↪ Fin a)) →
      SimpleGraph.Copy (completeBipartiteGraph (Fin 1) (Fin k))
        (completeBipartiteGraph (Fin a) (Fin b))
  | Sum.inl (x, g) =>
    { toHom :=
        { toFun := Sum.elim (fun _ ↦ Sum.inl x) (fun i ↦ Sum.inr (g i))
          map_rel' := fun {u v} huv ↦ by
            rcases u with u | i <;> rcases v with v | j <;> simp at huv ⊢ }
      injective' := fun u v huv ↦ by
        rcases u with u | i <;> rcases v with v | j
        · exact congrArg Sum.inl (Subsingleton.elim u v)
        · simp at huv
        · simp at huv
        · simp only [RelHom.coeFn_mk, Sum.elim_inr, Sum.inr.injEq] at huv
          exact congrArg Sum.inr (g.injective huv) }
  | Sum.inr (y, g) =>
    { toHom :=
        { toFun := Sum.elim (fun _ ↦ Sum.inr y) (fun i ↦ Sum.inl (g i))
          map_rel' := fun {u v} huv ↦ by
            rcases u with u | i <;> rcases v with v | j <;> simp at huv ⊢ }
      injective' := fun u v huv ↦ by
        rcases u with u | i <;> rcases v with v | j
        · exact congrArg Sum.inl (Subsingleton.elim u v)
        · simp at huv
        · simp at huv
        · simp only [RelHom.coeFn_mk, Sum.elim_inr, Sum.inl.injEq] at huv
          exact congrArg Sum.inr (g.injective huv) }

private def copyStarCompleteBipartiteEquiv (a b k : ℕ) :
    SimpleGraph.Copy (completeBipartiteGraph (Fin 1) (Fin k))
      (completeBipartiteGraph (Fin a) (Fin b)) ≃
      (Fin a × (Fin k ↪ Fin b)) ⊕ (Fin b × (Fin k ↪ Fin a)) :=
  (Equiv.ofBijective (copyStarCompleteBipartiteMap a b k) ⟨fun s₁ s₂ hs ↦ by
    rcases s₁ with ⟨x₁, g₁⟩ | ⟨y₁, g₁⟩ <;> rcases s₂ with ⟨x₂, g₂⟩ | ⟨y₂, g₂⟩
    · have h0 : (Sum.inl x₁ : Fin a ⊕ Fin b) = Sum.inl x₂ := congrArg (fun c ↦ c (Sum.inl 0)) hs
      refine congrArg Sum.inl (Prod.ext (Sum.inl_injective h0) (Function.Embedding.ext fun i ↦ ?_))
      have hi : (Sum.inr (g₁ i) : Fin a ⊕ Fin b) = Sum.inr (g₂ i) :=
        congrArg (fun c ↦ c (Sum.inr i)) hs
      exact Sum.inr_injective hi
    · have h0 : (Sum.inl x₁ : Fin a ⊕ Fin b) = Sum.inr y₂ := congrArg (fun c ↦ c (Sum.inl 0)) hs
      cases h0
    · have h0 : (Sum.inr y₁ : Fin a ⊕ Fin b) = Sum.inl x₂ := congrArg (fun c ↦ c (Sum.inl 0)) hs
      cases h0
    · have h0 : (Sum.inr y₁ : Fin a ⊕ Fin b) = Sum.inr y₂ := congrArg (fun c ↦ c (Sum.inl 0)) hs
      refine congrArg Sum.inr (Prod.ext (Sum.inr_injective h0) (Function.Embedding.ext fun i ↦ ?_))
      have hi : (Sum.inl (g₁ i) : Fin a ⊕ Fin b) = Sum.inl (g₂ i) :=
        congrArg (fun c ↦ c (Sum.inr i)) hs
      exact Sum.inl_injective hi,
    fun c ↦ by
      rcases hc : c (Sum.inl 0) with x | y
      · have hright : ∀ i : Fin k, (c (Sum.inr i)).isRight := fun i ↦ by
          have hadj := c.toHom.map_rel (a := Sum.inl 0) (b := Sum.inr i) (by simp)
          simp only [SimpleGraph.Copy.toHom_apply, hc] at hadj; simpa using hadj
        refine ⟨Sum.inl (x, ⟨fun i ↦ (c (Sum.inr i)).getRight (hright i), fun i j hij ↦ ?_⟩), ?_⟩
        · dsimp only at hij
          have heq : c (Sum.inr i) = c (Sum.inr j) := by
            rw [← Sum.inr_getRight (c (Sum.inr i)) (hright i),
              ← Sum.inr_getRight (c (Sum.inr j)) (hright j), hij]
          exact Sum.inr_injective (c.injective heq)
        · ext w; rcases w with u | i
          · rw [Subsingleton.elim u 0]; exact hc.symm
          · exact Sum.inr_getRight (c (Sum.inr i)) (hright i)
      · have hleft : ∀ i : Fin k, (c (Sum.inr i)).isLeft := fun i ↦ by
          have hadj := c.toHom.map_rel (a := Sum.inl 0) (b := Sum.inr i) (by simp)
          simp only [SimpleGraph.Copy.toHom_apply, hc] at hadj; simpa using hadj
        refine ⟨Sum.inr (y, ⟨fun i ↦ (c (Sum.inr i)).getLeft (hleft i), fun i j hij ↦ ?_⟩), ?_⟩
        · dsimp only at hij
          have heq : c (Sum.inr i) = c (Sum.inr j) := by
            rw [← Sum.inl_getLeft (c (Sum.inr i)) (hleft i),
              ← Sum.inl_getLeft (c (Sum.inr j)) (hleft j), hij]
          exact Sum.inr_injective (c.injective heq)
        · ext w; rcases w with u | i
          · rw [Subsingleton.elim u 0]; exact hc.symm
          · exact Sum.inl_getLeft (c (Sum.inr i)) (hleft i)⟩).symm

/-- Exact labeled copy count of the `k`-edge star `completeBipartiteGraph (Fin 1) (Fin k)` in the
general complete bipartite graph `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem labelledCopyCount_completeBipartiteGraph_star_parts (a b k : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).labelledCopyCount
        (completeBipartiteGraph (Fin 1) (Fin k)) =
      a * b.descFactorial k + b * a.descFactorial k := by
  classical
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount]
  have heq : Nat.card {φ : completeBipartiteGraph (Fin 1) (Fin k) →g
      completeBipartiteGraph (Fin a) (Fin b) // Function.Injective ⇑φ} =
      Nat.card (SimpleGraph.Copy (completeBipartiteGraph (Fin 1) (Fin k))
        (completeBipartiteGraph (Fin a) (Fin b))) :=
    Nat.card_congr ⟨fun φ ↦ ⟨φ.1, φ.2⟩, fun c ↦ ⟨c.toHom, c.injective⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Nat.card_congr (copyStarCompleteBipartiteEquiv a b k), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_embedding_eq]
  simp only [Fintype.card_fin]

/-- **Example 1 (``, exact finite formula):** `completeBipartiteGraph (Fin m)
(Fin m)` contains `2 * m * m.descFactorial k` labeled copies of
`completeBipartiteGraph (Fin 1) (Fin k)`. -/
theorem labelledCopyCount_completeBipartiteGraph_star (m k : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin m)).labelledCopyCount
        (completeBipartiteGraph (Fin 1) (Fin k)) =
      2 * m * m.descFactorial k := by
  rw [labelledCopyCount_completeBipartiteGraph_star_parts]; ring

/-- **Example 1 (``, `starGraph` model):** `completeBipartiteGraph (Fin m) (Fin m)`
contains `2 * m * m.descFactorial k` labeled copies of `SimpleGraph.starGraph (0 : Fin (k + 1))`. -/
theorem labelledCopyCount_completeBipartiteGraph_starGraph (m k : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin m)).labelledCopyCount
        (SimpleGraph.starGraph (0 : Fin (k + 1))) =
      2 * m * m.descFactorial k := by
  rw [labelledCopyCount_congr_iso .refl (starGraphZeroIsoCompleteBipartite k),
    labelledCopyCount_completeBipartiteGraph_star]

/-- **Example 1 (``, even-`n` form):** for every even `n`, the balanced complete
bipartite graph with both parts of size `n / 2` contains `n * (n / 2).descFactorial k` labeled
copies of `completeBipartiteGraph (Fin 1) (Fin k)`. -/
theorem labelledCopyCount_completeBipartiteGraph_even_star {n : ℕ} (hn : Even n) (k : ℕ) :
    (completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))).labelledCopyCount
        (completeBipartiteGraph (Fin 1) (Fin k)) =
      n * (n / 2).descFactorial k := by
  rw [labelledCopyCount_completeBipartiteGraph_star]
  obtain ⟨m, rfl⟩ := hn
  rw [show (m + m) / 2 = m by omega]; ring

private lemma tendsto_descFactorial_div_pow_nat {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (k : ℕ) :
    Tendsto (fun r ↦ ((m r).descFactorial k : ℝ) / (m r : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm : Tendsto (fun r ↦ ((m r : ℝ) - (k : ℝ)) / (m r : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun r ↦ (1 : ℝ) - (k : ℝ) / (m r : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [hm.eventually_gt_atTop k] with r hr
      have hmr : (m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmr]
    have hprod := ih.mul hterm; rw [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [hm.eventually_gt_atTop k] with r hr
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hr.le, pow_succ]; ring

/-- **Example 1 (``, asymptotic `(1 + o(1)) 2^{-k} n^{k + 1}` form):** along any
sequence `m r → ∞`, `completeBipartiteGraph (Fin (m r)) (Fin (m r))` has
`(1 + o(1)) (1 / 2) ^ k (2 * m r) ^ (k + 1)` labeled copies of
`completeBipartiteGraph (Fin 1) (Fin k)`. -/
theorem hasAsymptoticLabelledCopyCount_completeBipartiteGraph_star {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (k : ℕ) :
    HasAsymptoticLabelledCopyCount (1 / 2)
      (fun r ↦ completeBipartiteGraph (Fin (m r)) (Fin (m r)))
      (completeBipartiteGraph (Fin 1) (Fin k)) := by
  rw [hasAsymptoticLabelledCopyCount_iff, natCard_edgeSet_completeBipartiteGraph_one]
  have hlim : Tendsto (fun r ↦ (1 / 2 : ℝ) ^ k *
      (((m r).descFactorial k : ℝ) / (m r : ℝ) ^ k)) atTop (𝓝 ((1 / 2 : ℝ) ^ k * 1)) :=
    (tendsto_descFactorial_div_pow_nat hm k).const_mul ((1 / 2 : ℝ) ^ k)
  rw [mul_one] at hlim; refine hlim.congr' ?_
  have h2pow : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  filter_upwards [hm.eventually_gt_atTop 0] with r hr
  have hcardV : Fintype.card (Fin (m r) ⊕ Fin (m r)) = 2 * m r := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hcardW : Fintype.card (Fin 1 ⊕ Fin k) = k + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]
  rw [labelledCopyCount_completeBipartiteGraph_star, hcardV, hcardW]
  have hmr : (m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast
  rw [pow_succ, mul_pow]
  field_simp [hmr]
  linarith [congrArg (· * ((m r).descFactorial k : ℝ)) h2pow]

/-- **Example 1 (``, asymptotic `starGraph` form):** along any sequence `m r → ∞`,
`completeBipartiteGraph (Fin (m r)) (Fin (m r))` has `(1 + o(1)) (1 / 2) ^ k (2 * m r) ^ (k + 1)`
labeled copies of `SimpleGraph.starGraph (0 : Fin (k + 1))`. -/
theorem hasAsymptoticLabelledCopyCount_completeBipartiteGraph_starGraph {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (k : ℕ) :
    HasAsymptoticLabelledCopyCount (1 / 2)
      (fun r ↦ completeBipartiteGraph (Fin (m r)) (Fin (m r)))
      (SimpleGraph.starGraph (0 : Fin (k + 1))) :=
  (hasAsymptoticLabelledCopyCount_completeBipartiteGraph_star hm k).congr_iso
    (fun _ ↦ .refl) (starGraphZeroIsoCompleteBipartite k).symm

end ExampleStars

/-! ### 2. Example 2 (``): Cycles in Cliques and Cliques Plus Isolated Vertices -/

section ExampleCycles

/-- For every `k ≥ 3`, the cycle graph `SimpleGraph.cycleGraph k` has `k` edges. -/
theorem natCard_edgeSet_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (SimpleGraph.cycleGraph k).edgeSet = k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hsum := (SimpleGraph.cycleGraph (d + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Every finite pattern graph `H : SimpleGraph W` has `m.descFactorial (Fintype.card W)` labeled
copies inside the `m`-vertex clique `⊤ : SimpleGraph (Fin m)`. -/
theorem labelledCopyCount_top_host {W : Type*} [Fintype W] (m : ℕ) (H : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin m)).labelledCopyCount H = m.descFactorial (Fintype.card W) := by
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, SimpleGraph.card_injective_hom_top,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Example 2 (``, exact clique formula):** a clique `⊤ : SimpleGraph (Fin m)`
on `m` vertices contains `m.descFactorial k` labeled copies of `SimpleGraph.cycleGraph k`. -/
theorem labelledCopyCount_top_cycleGraph (m k : ℕ) :
    (⊤ : SimpleGraph (Fin m)).labelledCopyCount (SimpleGraph.cycleGraph k) =
      m.descFactorial k := by
  rw [labelledCopyCount_top_host, Fintype.card_fin]

private lemma tendsto_descFactorial_div_scale_pow {m n : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hn : Tendsto n atTop atTop)
    (hmn : Tendsto (fun r ↦ (m r : ℝ) / (n r : ℝ)) atTop (𝓝 p)) (k : ℕ) :
    Tendsto (fun r ↦ ((m r).descFactorial k : ℝ) / (n r : ℝ) ^ k) atTop (𝓝 (p ^ k)) := by
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [hmn.eventually (Ioi_mem_nhds (half_lt_self hp)),
      hn.eventually_ge_atTop (⌈(2 * (B : ℝ)) / p⌉₊ + 1)] with r hrat hnr
    have hnr_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnr_ge : (2 * (B : ℝ)) / p < (n r : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈(2 * (B : ℝ)) / p⌉₊ < n r))
    have hmr_gt : (B : ℝ) < (m r : ℝ) := by
      have h1 := (lt_div_iff₀ hnr_pos).mp hrat
      have h2 := (div_lt_iff₀ hp).mp hnr_ge
      linarith
    exact le_of_lt (Nat.cast_lt.mp hmr_gt)
  have hprod := (tendsto_descFactorial_div_pow_nat hm_top k).mul (hmn.pow k)
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [hm_top.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with r hmr hnr
  have hmr0 : (m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmr.ne'
  have hnr0 : (n r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnr.ne'
  rw [div_pow]; field_simp [hmr0, hnr0]

/-- **Example 2 (``, asymptotic clique formula):** if `n r → ∞` and
`(m r : ℝ) / (n r : ℝ) → p` with `0 < p`, then `⊤ : SimpleGraph (Fin (m r))` contains
`(1 + o(1)) p ^ k (n r) ^ k` labeled copies of `SimpleGraph.cycleGraph k`. -/
theorem tendsto_labelledCopyCount_top_cycleGraph_div_pow {m n : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hn : Tendsto n atTop atTop)
    (hmn : Tendsto (fun r ↦ (m r : ℝ) / (n r : ℝ)) atTop (𝓝 p)) (k : ℕ) :
    Tendsto
      (fun r ↦ ((⊤ : SimpleGraph (Fin (m r))).labelledCopyCount
        (SimpleGraph.cycleGraph k) : ℝ) / (n r : ℝ) ^ k)
      atTop (𝓝 (p ^ k)) := by
  simp_rw [labelledCopyCount_top_cycleGraph]
  exact tendsto_descFactorial_div_scale_pow hp hn hmn k

/-- The `n`-vertex simple graph comprising a clique on `{i : Fin n | i.val < s}` and isolated
vertices on `{i : Fin n | s ≤ i.val}`. -/
def cliqueOnPrefix (n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val < s ∧ j.val < s
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for the adjacency relation of `cliqueOnPrefix`. -/
theorem cliqueOnPrefix_def (n s : ℕ) :
    (cliqueOnPrefix n s).Adj = fun i j : Fin n ↦ i ≠ j ∧ i.val < s ∧ j.val < s := by rfl

@[simp, grind =] theorem cliqueOnPrefix_adj_iff {n s : ℕ} {i j : Fin n} :
    (cliqueOnPrefix n s).Adj i j ↔ i ≠ j ∧ i.val < s ∧ j.val < s := by rfl

/-- For any finite pattern graph `H : SimpleGraph W` without isolated vertices, `cliqueOnPrefix n s`
contains `(min s n).descFactorial (Fintype.card W)` labeled copies of `H`. -/
theorem labelledCopyCount_cliqueOnPrefix_of_forall_exists_adj {W : Type*} [Fintype W]
    (n s : ℕ) {H : SimpleGraph W} (hH : ∀ w : W, ∃ w' : W, H.Adj w w') :
    (cliqueOnPrefix n s).labelledCopyCount H = (min s n).descFactorial (Fintype.card W) := by
  classical
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount]
  have hlt : ∀ (φ : H →g cliqueOnPrefix n s) (w : W), (φ w).val < min s n := fun φ w ↦ by
    obtain ⟨w', hw'⟩ := hH w
    exact lt_min ((cliqueOnPrefix_adj_iff.mp (φ.map_rel hw')).2.1) (φ w).isLt
  let e : {φ : H →g cliqueOnPrefix n s // Function.Injective ⇑φ} ≃ (W ↪ Fin (min s n)) :=
    { toFun := fun φ ↦
        { toFun := fun w ↦ ⟨(φ.1 w).val, hlt φ.1 w⟩
          inj' := fun w₁ w₂ heq ↦ φ.2 (Fin.ext (Fin.mk.inj heq)) }
      invFun := fun f ↦
        ⟨{ toFun := fun w ↦ ⟨(f w).val, lt_of_lt_of_le (f w).isLt (min_le_right s n)⟩
           map_rel' := fun {w₁ w₂} hw ↦
             cliqueOnPrefix_adj_iff.mpr ⟨fun hEq ↦ hw.ne (f.injective (Fin.ext (Fin.mk.inj hEq))),
               lt_of_lt_of_le (f w₁).isLt (min_le_left s n),
               lt_of_lt_of_le (f w₂).isLt (min_le_left s n)⟩ },
         fun w₁ w₂ heq ↦ f.injective (Fin.ext (Fin.mk.inj heq))⟩
      left_inv := fun _ ↦ by ext w; rfl
      right_inv := fun _ ↦ by ext w; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]

/-- Exact labeled copy count of `SimpleGraph.cycleGraph k` (`k ≥ 3`) in `cliqueOnPrefix n s`. -/
theorem labelledCopyCount_cliqueOnPrefix_cycleGraph (n s : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (cliqueOnPrefix n s).labelledCopyCount (SimpleGraph.cycleGraph k) =
      (min s n).descFactorial k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [labelledCopyCount_cliqueOnPrefix_of_forall_exists_adj, Fintype.card_fin]
  exact fun w ↦ ⟨w + 1, SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left w 1))⟩

/-- **Example 2 (``, `n`-vertex clique-plus-isolated host):** if `n r → ∞` and
`(s r : ℝ) / (n r : ℝ) → p` with `0 < p ≤ 1`, then `cliqueOnPrefix (n r) (s r)` has
`(1 + o(1)) p ^ k (n r) ^ k` labeled copies of `SimpleGraph.cycleGraph k` for every `k ≥ 3`. -/
theorem hasAsymptoticLabelledCopyCount_cliqueOnPrefix_cycleGraph {n s : ℕ → ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun r ↦ (s r : ℝ) / (n r : ℝ)) atTop (𝓝 p)) {k : ℕ} (hk : 3 ≤ k) :
    HasAsymptoticLabelledCopyCount p (fun r ↦ cliqueOnPrefix (n r) (s r))
      (SimpleGraph.cycleGraph k) := by
  rw [hasAsymptoticLabelledCopyCount_iff, natCard_edgeSet_cycleGraph hk, Fintype.card_fin]
  simp_rw [Fintype.card_fin, labelledCopyCount_cliqueOnPrefix_cycleGraph _ _ hk]
  have hmin_ratio : Tendsto (fun r ↦ ((min (s r) (n r) : ℕ) : ℝ) / (n r : ℝ)) atTop (𝓝 p) := by
    have hcont : Tendsto (fun r ↦ min ((s r : ℝ) / (n r : ℝ)) 1) atTop (𝓝 (min p 1)) :=
      hs.min tendsto_const_nhds
    rw [min_eq_left hp1] at hcont; refine hcont.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with r hnr
    have hnr_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.mpr hnr
    rw [Nat.cast_min, ← min_div_div_right hnr_pos.le, div_self hnr_pos.ne']
  exact tendsto_descFactorial_div_scale_pow hp0 hn hmin_ratio k

private lemma tendsto_natFloor_mul_div {n : ℕ → ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun r ↦ (⌊p * (n r : ℝ)⌋₊ : ℝ) / (n r : ℝ)) atTop (𝓝 p) := by
  have hlow : Tendsto (fun r ↦ p - 1 / (n r : ℝ)) atTop (𝓝 (p - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_gt_atTop 0] with r hnr
    have hnr_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.mpr hnr
    refine (le_div_iff₀ hnr_pos).mpr ?_
    have h1 : (p - 1 / (n r : ℝ)) * (n r : ℝ) = p * (n r : ℝ) - 1 := by
      field_simp [hnr_pos.ne']
    exact h1.le.trans (Nat.sub_one_lt_floor _).le
  · filter_upwards [hn.eventually_gt_atTop 0] with r hnr
    have hnr_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.mpr hnr
    exact (div_le_iff₀ hnr_pos).mpr (Nat.floor_le (mul_nonneg hp0 hnr_pos.le))

/-- Canonical integer-rounded specialization of Example 2: for `0 < p ≤ 1` and `n r → ∞`,
`cliqueOnPrefix (n r) ⌊p * n r⌋₊` has `(1 + o(1)) p ^ k (n r) ^ k` labeled copies of
`SimpleGraph.cycleGraph k` for every `k ≥ 3`. -/
theorem hasAsymptoticLabelledCopyCount_cliqueOnPrefix_floor_cycleGraph {n : ℕ → ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : Tendsto n atTop atTop) {k : ℕ} (hk : 3 ≤ k) :
    HasAsymptoticLabelledCopyCount p (fun r ↦ cliqueOnPrefix (n r) ⌊p * (n r : ℝ)⌋₊)
      (SimpleGraph.cycleGraph k) :=
  hasAsymptoticLabelledCopyCount_cliqueOnPrefix_cycleGraph hp0 hp1 hn
    (tendsto_natFloor_mul_div hp0.le hn) hk

end ExampleCycles

/-! ### 3. Example 3 (``) and `G(n, p)` Satisfying `(P1)` and `(P3)` w.h.p. -/

section ExampleRandom

private lemma tendsto_binomialRandom_toReal_one_of_compl_subset {p : I}
    {E B : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hB : Tendsto
      (fun n ↦ (sampleGraph (Graphon.const (volume : Measure I) p) n).real (B n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, (E n)ᶜ ⊆ B n) :
    Tendsto (fun n ↦ ((SimpleGraph.binomialRandom (Fin n) p) (E n)).toReal) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) p).real (E n)ᶜ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hsub.mono fun n hn ↦ by
        rw [← sampleGraph_const (μ := (volume : Measure I)) p n]
        exact measureReal_mono hn)
  have h1 : Tendsto (fun n ↦ 1 - (SimpleGraph.binomialRandom (Fin n) p).real (E n)ᶜ)
      atTop (𝓝 (1 - 0)) := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl
  rw [sub_zero] at h1; refine h1.congr fun n ↦ ?_
  have hadd := measureReal_add_measureReal_compl (μ := SimpleGraph.binomialRandom (Fin n) p)
    (s := E n) MeasurableSet.of_discrete
  simp only [probReal_univ] at hadd; rw [← measureReal_def]; linarith

/-- **Example 3 (``):** for every `0 < p < 1`, every finite pattern graph
`H : SimpleGraph W`, and every `ε > 0`, the binomial random graph `G(n, p)` contains within
relative error `ε` of `p ^ |E(H)| * n ^ |V(H)|` labeled copies of `H` with probability tending to
`1` as `n → ∞`. -/
theorem binomialRandom_labelledCopyCount_whp {W : Type*} [Fintype W] (H : SimpleGraph W)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ ((SimpleGraph.binomialRandom (Fin n) ⟨p, hp0.le, hp1.le⟩)
        {G : SimpleGraph (Fin n) |
          |(G.labelledCopyCount H : ℝ) - p ^ Nat.card H.edgeSet * (n : ℝ) ^ Fintype.card W| ≤
            ε * (p ^ Nat.card H.edgeSet * (n : ℝ) ^ Fintype.card W)}).toReal)
      atTop (𝓝 1) := by
  classical
  set pI : I := ⟨p, hp0.le, hp1.le⟩
  set e := Nat.card H.edgeSet
  set m := Fintype.card W
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hEmpty : IsEmpty W := Fintype.card_eq_zero_iff.mp hm0
    have he0 : e = 0 := by
      have hE : IsEmpty H.edgeSet := ⟨fun x ↦ Sym2.ind (fun a _ _ ↦ hEmpty.false a) x.1 x.2⟩
      dsimp only [e]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    have hcnt_one : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.labelledCopyCount H = 1 := fun n G ↦ by
      rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount]
      have : Unique {φ : H →g G // Function.Injective ⇑φ} :=
        { default := ⟨⟨hEmpty.elim, fun {a} ↦ hEmpty.elim a⟩, fun a ↦ hEmpty.elim a⟩
          uniq := fun φ ↦ by ext a; exact hEmpty.elim a }
      exact Nat.card_unique
    have hev_univ : ∀ n : ℕ,
        {G : SimpleGraph (Fin n) |
          |(G.labelledCopyCount H : ℝ) - p ^ e * (n : ℝ) ^ m| ≤ ε * (p ^ e * (n : ℝ) ^ m)} =
          Set.univ := fun n ↦ by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hcnt_one n G, he0, hm0, pow_zero,
        mul_one, Nat.cast_one, sub_self, abs_zero]
      exact hε.le
    simp_rw [hev_univ]
    exact tendsto_const_nhds.congr fun n ↦ by simp
  · set Wp := Graphon.const (volume : Measure I) pI
    have hedge_eq : H.edgeFinset.card = e := by
      dsimp only [e]; rw [Nat.card_eq_fintype_card, H.card_edgeSet]
    have hpe_pos : 0 < p ^ e := pow_pos hp0 e
    let δ : ℝ := ε * p ^ e / 3
    have hδ_pos : 0 < δ := by positivity
    let B : ∀ n : ℕ, Set (SimpleGraph (Fin n)) :=
      fun n ↦ {G | δ ≤ |homDensityFin H G - homDensity H Wp|}
    have hB_tendsto : Tendsto (fun n ↦ (sampleGraph Wp n).real (B n)) atTop (𝓝 0) := by
      let a : ℝ := δ ^ 2 / (2 * (m : ℝ) ^ 2)
      have ha_pos : 0 < a := by positivity
      have hexp : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(δ ^ 2 * (n : ℝ)) / (2 * (m : ℝ) ^ 2)))
          atTop (𝓝 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ -(δ ^ 2 * (n : ℝ)) / (2 * (m : ℝ) ^ 2)) atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop ha_pos)).congr fun n ↦ ?_
          dsimp only [Function.comp_apply, a]; ring
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [eventually_ge_atTop ⌈(2 * (m : ℝ) ^ 2) / δ⌉₊] with n hn
      have hceil : (2 * (m : ℝ) ^ 2) / δ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hside : 2 * (m : ℝ) ^ 2 ≤ δ * (n : ℝ) := by
        linarith [(div_le_iff₀ hδ_pos).mp hceil]
      rw [measureReal_def]
      exact sampleGraph_homDensityFin_concentration H Wp hside
    refine tendsto_binomialRandom_toReal_one_of_compl_subset hB_tendsto ?_
    have hgap1 : ∀ᶠ n : ℕ in atTop, ((m.choose 2 : ℕ) : ℝ) / (n : ℝ) ≤ δ :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hδ_pos)
    have hgap2 : ∀ᶠ n : ℕ in atTop, |((n.descFactorial m : ℝ) / (n : ℝ) ^ m) - 1| ≤ δ := by
      have ht := (tendsto_descFactorial_div_pow_nat tendsto_id m).sub_const 1
      rw [sub_self] at ht
      exact (Metric.tendsto_nhds.mp ht δ hδ_pos).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero] at hn; exact hn.le
    filter_upwards [eventually_gt_atTop m, hgap1, hgap2] with n hnm hg1 hg2 G hG
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
    rw [Set.mem_ofPred_eq]; by_contra! hlt
    have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hnm.le
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hnRm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hnR_pos m
    have hdf_ne : (n.descFactorial m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hnm.le).ne'
    have hrel : (G.labelledCopyCount H : ℝ) / (n : ℝ) ^ m =
        injHomDensity H G * ((n.descFactorial m : ℝ) / (n : ℝ) ^ m) := by
      rw [injHomDensity_eq_labelledCopyCount_div, Fintype.card_fin]
      change (G.labelledCopyCount H : ℝ) / (n : ℝ) ^ m =
        (G.labelledCopyCount H : ℝ) / (n.descFactorial m : ℝ) *
          ((n.descFactorial m : ℝ) / (n : ℝ) ^ m)
      field_simp [hdf_ne]
    have hconst : homDensity H Wp = p ^ e := by rw [homDensity_const, hedge_eq]
    rw [hconst] at hlt
    have hclose : |homDensityFin H G - injHomDensity H G| ≤ ((m.choose 2 : ℕ) : ℝ) / (n : ℝ) := by
      simpa only [Fintype.card_fin] using homDensityFin_sub_injHomDensity_le H G
    have hmul_le : |injHomDensity H G * (((n.descFactorial m : ℝ) / (n : ℝ) ^ m) - 1)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (injHomDensity_nonneg H G)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (injHomDensity_le_one H G)).trans hg2
    have htri : |(G.labelledCopyCount H : ℝ) / (n : ℝ) ^ m - p ^ e| ≤ ε * p ^ e := by
      rw [hrel, show injHomDensity H G * ((n.descFactorial m : ℝ) / (n : ℝ) ^ m) - p ^ e =
          injHomDensity H G * (((n.descFactorial m : ℝ) / (n : ℝ) ^ m) - 1) +
            ((injHomDensity H G - homDensityFin H G) + (homDensityFin H G - p ^ e)) by ring]
      have hclose' : |injHomDensity H G - homDensityFin H G| ≤ δ := by
        rw [abs_sub_comm]; exact hclose.trans hg1
      have h12 := (abs_add_le _ _).trans (add_le_add hmul_le
        ((abs_add_le _ _).trans (add_le_add hclose' hlt.le)))
      linarith [show 3 * δ = ε * p ^ e by dsimp only [δ]; ring]
    have hfin : |(G.labelledCopyCount H : ℝ) - p ^ e * (n : ℝ) ^ m| ≤
        ε * (p ^ e * (n : ℝ) ^ m) := by
      have hdiv_eq : |(G.labelledCopyCount H : ℝ) - p ^ e * (n : ℝ) ^ m| / (n : ℝ) ^ m =
          |(G.labelledCopyCount H : ℝ) / (n : ℝ) ^ m - p ^ e| := by
        calc |(G.labelledCopyCount H : ℝ) - p ^ e * (n : ℝ) ^ m| / (n : ℝ) ^ m
            = |(G.labelledCopyCount H : ℝ) - p ^ e * (n : ℝ) ^ m| / |(n : ℝ) ^ m| := by
              rw [abs_of_pos hnRm_pos]
          _ = |((G.labelledCopyCount H : ℝ) - p ^ e * (n : ℝ) ^ m) / (n : ℝ) ^ m| :=
              (abs_div _ _).symm
          _ = |(G.labelledCopyCount H : ℝ) / (n : ℝ) ^ m - p ^ e| := by
              rw [sub_div, mul_div_cancel_right₀ _ hnRm_pos.ne']
      exact ((div_le_iff₀ hnRm_pos).mp (hdiv_eq.trans_le htri)).trans_eq (by ring)
    exact (not_le.mpr hG) hfin

/-- **Example 3 (``, edge specialization):** for `0 < p < 1` and `ε > 0`, `G(n, p)`
contains within relative error `ε` of `p * n ^ 2` labeled edges w.h.p. -/
theorem binomialRandom_labelledCopyCount_top_fin_two_whp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ ((SimpleGraph.binomialRandom (Fin n) ⟨p, hp0.le, hp1.le⟩)
        {G : SimpleGraph (Fin n) |
          |(G.labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) - p * (n : ℝ) ^ 2| ≤
            ε * (p * (n : ℝ) ^ 2)}).toReal)
      atTop (𝓝 1) := by
  simpa only [natCard_edgeSet_top_fin_two, pow_one, Fintype.card_fin] using
    binomialRandom_labelledCopyCount_whp (⊤ : SimpleGraph (Fin 2)) hp0 hp1 hε

/-- **Example 3 (``, `C₄` specialization):** for `0 < p < 1` and `ε > 0`, `G(n, p)`
contains within relative error `ε` of `p ^ 4 * n ^ 4` labeled copies of `C₄` w.h.p. -/
theorem binomialRandom_labelledCopyCount_cycleGraph_four_whp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ ((SimpleGraph.binomialRandom (Fin n) ⟨p, hp0.le, hp1.le⟩)
        {G : SimpleGraph (Fin n) |
          |(G.labelledCopyCount (SimpleGraph.cycleGraph 4) : ℝ) - p ^ 4 * (n : ℝ) ^ 4| ≤
            ε * (p ^ 4 * (n : ℝ) ^ 4)}).toReal)
      atTop (𝓝 1) := by
  simpa only [natCard_edgeSet_cycleGraph_four, Fintype.card_fin] using
    binomialRandom_labelledCopyCount_whp (SimpleGraph.cycleGraph 4) hp0 hp1 hε

/-- Joint `(P1)` concentration for `G(n, p)` (Section 2, line 131): for `0 < p < 1` and `ε > 0`,
with probability tending to `1` as `n → ∞`, `G(n, p)` simultaneously has within relative error `ε`
of `p * n ^ 2` labeled edges and `p ^ 4 * n ^ 4` labeled copies of `C₄`. -/
theorem binomialRandom_quasirandomP1_whp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ ((SimpleGraph.binomialRandom (Fin n) ⟨p, hp0.le, hp1.le⟩)
        {G : SimpleGraph (Fin n) |
          |(G.labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) - p * (n : ℝ) ^ 2| ≤
            ε * (p * (n : ℝ) ^ 2) ∧
          |(G.labelledCopyCount (SimpleGraph.cycleGraph 4) : ℝ) - p ^ 4 * (n : ℝ) ^ 4| ≤
            ε * (p ^ 4 * (n : ℝ) ^ 4)}).toReal)
      atTop (𝓝 1) := by
  set pI : I := ⟨p, hp0.le, hp1.le⟩
  let E₁ : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | |(G.labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) - p * (n : ℝ) ^ 2| ≤
      ε * (p * (n : ℝ) ^ 2)}
  let E₂ : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | |(G.labelledCopyCount (SimpleGraph.cycleGraph 4) : ℝ) - p ^ 4 * (n : ℝ) ^ 4| ≤
      ε * (p ^ 4 * (n : ℝ) ^ 4)}
  have hcompl_zero : ∀ {E : ∀ n : ℕ, Set (SimpleGraph (Fin n))},
      Tendsto (fun n ↦ ((SimpleGraph.binomialRandom (Fin n) pI) (E n)).toReal) atTop (𝓝 1) →
      Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) pI).real (E n)ᶜ) atTop (𝓝 0) :=
    fun {E} hE ↦ by
      have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub hE
      rw [sub_self] at hs; refine hs.congr fun n ↦ ?_
      have hadd := measureReal_add_measureReal_compl (μ := SimpleGraph.binomialRandom (Fin n) pI)
        (s := E n) MeasurableSet.of_discrete
      simp only [probReal_univ] at hadd; rw [← measureReal_def]; linarith
  have hc1 := hcompl_zero (binomialRandom_labelledCopyCount_top_fin_two_whp hp0 hp1 hε)
  have hc2 := hcompl_zero (binomialRandom_labelledCopyCount_cycleGraph_four_whp hp0 hp1 hε)
  have hc12 : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) pI).real (E₁ n ∩ E₂ n)ᶜ)
      atTop (𝓝 0) := by
    have hsum := hc1.add hc2; rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ by rw [Set.compl_inter]; exact measureReal_union_le _ _)
  have hfin := (tendsto_const_nhds (x := (1 : ℝ))).sub hc12
  rw [sub_zero] at hfin; refine hfin.congr fun n ↦ ?_
  have hadd := measureReal_add_measureReal_compl (μ := SimpleGraph.binomialRandom (Fin n) pI)
    (s := E₁ n ∩ E₂ n) MeasurableSet.of_discrete
  simp only [probReal_univ] at hadd
  change 1 - (SimpleGraph.binomialRandom (Fin n) pI).real (E₁ n ∩ E₂ n)ᶜ =
    ((SimpleGraph.binomialRandom (Fin n) pI) (E₁ n ∩ E₂ n)).toReal
  rw [← measureReal_def]; linarith

/-- **`G(n, p)` satisfies `(P3)` with high probability** (Section 2, line 132): for `0 < p < 1`,
`c > 0`, and `ε > 0`, with probability tending to `1` as `n → ∞` under
`SimpleGraph.binomialRandom (Fin n) ⟨p, hp0.le, hp1.le⟩`, every vertex subset `S ⊆ Fin n` of size
`|S| ≥ c * n` spans within relative error `ε` of `p * |S| ^ 2` labeled edges. -/
theorem binomialRandom_quasirandomP3_whp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ ((SimpleGraph.binomialRandom (Fin n) ⟨p, hp0.le, hp1.le⟩)
        {G : SimpleGraph (Fin n) | ∀ S : Finset (Fin n), c * (n : ℝ) ≤ (S.card : ℝ) →
          |((G.induce (S : Set (Fin n))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
            p * (S.card : ℝ) ^ 2| ≤ ε * (p * (S.card : ℝ) ^ 2)}).toReal)
      atTop (𝓝 1) := by
  set pI : I := ⟨p, hp0.le, hp1.le⟩
  set Wp := Graphon.const (volume : Measure I) pI
  let δ : ℝ := ε * p * c ^ 2
  have hδ : 0 < δ := mul_pos (mul_pos hε hp0) (sq_pos_of_pos hc)
  refine tendsto_binomialRandom_toReal_one_of_compl_subset
    (sampleGraph_cutDist_tendsto_inProbability Wp hδ) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn G hG
  have : NeZero n := ⟨hn.ne'⟩
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG
  push Not at hG
  obtain ⟨S, hSc, hS_err⟩ := hG
  rw [Set.mem_ofPred_eq]; by_contra! hlt
  have hcut_eq : cutDist (finiteGraphGraphon G) Wp =
      cutNorm (uniformOn Set.univ) ((finiteGraphGraphonOnFin G).toSymmKernel -
        (Graphon.const (uniformOn Set.univ) pI).toSymmKernel) := by
    rw [cutDist_const_right, finiteGraphGraphon_eq_comap]
    have hsub : ((finiteGraphGraphonOnFin G).comap (TauCeti.unitInterval.cellFin n)
        TauCeti.unitInterval.measurable_cellFin volume).toSymmKernel -
          (Graphon.const (volume : Measure I) pI).toSymmKernel =
        ((finiteGraphGraphonOnFin G).toSymmKernel -
          (Graphon.const (uniformOn Set.univ) pI).toSymmKernel).comap
          (TauCeti.unitInterval.cellFin n) TauCeti.unitInterval.measurable_cellFin volume := by
      ext x y; simp
    rw [hsub, cutNorm_comap TauCeti.unitInterval.measurePreserving_cellFin]
  rw [hcut_eq] at hlt
  let K := (finiteGraphGraphonOnFin G).toSymmKernel -
    (Graphon.const (uniformOn Set.univ) pI).toSymmKernel
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnR2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR_pos
  have hdiag : K.rectIntegral (uniformOn Set.univ) (S : Set (Fin n)) (S : Set (Fin n)) =
      (((G.induce (S : Set (Fin n))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
        (pI : ℝ) * (S.card : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    classical
    dsimp only [K]
    rw [SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin,
      labelledCopyCount_induce_top_fin_two_eq_sum]
    congr 1
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      finiteGraphGraphonOnFin_apply, Graphon.const_apply, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hrect_le := abs_rectIntegral_le_cutNorm (uniformOn Set.univ) K
    (S : Set (Fin n)) (S : Set (Fin n))
  rw [hdiag, abs_div, abs_of_pos hnR2_pos, div_le_iff₀ hnR2_pos] at hrect_le
  have hSc2 : c ^ 2 * (n : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc.le hnR_pos.le) hSc 2
  have hbound : |((G.induce (S : Set (Fin n))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
      p * (S.card : ℝ) ^ 2| ≤ ε * (p * (S.card : ℝ) ^ 2) :=
    calc |((G.induce (S : Set (Fin n))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
            p * (S.card : ℝ) ^ 2|
        ≤ cutNorm (uniformOn Set.univ) K * (n : ℝ) ^ 2 := hrect_le
      _ ≤ δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlt.le hnR2_pos.le
      _ = ε * p * (c ^ 2 * (n : ℝ) ^ 2) := by dsimp only [δ]; ring
      _ ≤ ε * p * (S.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hSc2 (mul_nonneg hε.le hp0.le)
      _ = ε * (p * (S.card : ℝ) ^ 2) := by ring
  exact (not_le.mpr hS_err) hbound

end ExampleRandom

end Papers.arxiv_2101_08173
