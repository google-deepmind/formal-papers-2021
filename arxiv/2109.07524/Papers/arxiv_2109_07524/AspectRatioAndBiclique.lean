module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.ReductionAndTwoApprox
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Aspect Ratio Reduction and Planar Dyadic-Grid Bi-Clique Cover (`arXiv:2109.07524`)

Formalizes:
* **Lemma (`lem:bounded-aspect-ratio`, `main.tex:673-679`)**: using the 2-approximate cost
  `C ∈ [OPT, 2·OPT]` of Theorem 2, constructs the bounded-aspect-ratio instance `I₁` whose edge
  weights lie in `[ε C / (2n), C]`, preserving `OPT` up to a `(1 + ε)` factor while never
  underestimating true costs of `I`.
* **Weighted Bi-Clique Cover Carrier (`BicliqueInstance`)** (`main.tex:725`): represents an
  integer-weighted instance on `LeftV nS nT × RightV nS nT` via a list of uniform-weight
  bi-cliques `(P_k, Q_k, w_k)` covering edges in `E₀`, uniform weight `wE1` on `E₁`, and
  linear arrays `wE2`, `wE3` on `E₂ ∪ E₃`, with cover size `∑ (|P_k| + |Q_k|)`.
* **Constructive Planar Dyadic-Grid Bi-Clique Cover (`gridBicliqueInstance`)**: for any planar
  instance `(s, t)` with `C > 0` and integer accuracy parameter `q ≥ 1`, explicitly constructs
  a weighted bi-clique cover over `⌊log₂(4 q n)⌋ + 2` dyadic scales with:
  - exact size `≤ (24 q + 1)² · n · (⌊log₂(4 q n)⌋ + 2)`,
  - maximum integer weight `≤ 52 q n + 2`,
  - soundness (never underestimating true distances in `I`), and
  - `(1 + 2/q)`-approximation of `OPT(I)`.

## Main results

* `boundedAspectRatio_spec`: all three clauses of `lem:bounded-aspect-ratio` (`main.tex:673-675`).
* `BicliqueInstance.cost_le_of_mem`, `BicliqueInstance.exists_biclique_eq_cost`: exact
  minimum-over-bicliques characterization used by `MATCH` and `HungarianSearchDS`.
* `gridBicliqueInstance_coverSize_le`: `O(q² · n · log(q n))` bi-clique cover size bound.
* `gridBicliqueInstance_approx_opt`, `gridBicliqueInstance_sound`: `(1 + 2/q)`-approximation
  and lower-bound soundness on the planar reduction graph `I`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow

section BoundedAspectRatio

variable {nS nT : ℕ}

/-- The 2-approximate cost `C` computed via Theorem 2 (`main.tex:671`). -/
noncomputable def twoApproxCost (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : ℝ :=
  m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t)

theorem twoApproxCost_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    twoApproxCost hnS hnT s t = m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t) := by
  rfl

/-- `OPT ≤ C ≤ 2 * OPT` on the reduction instance `I` (`main.tex:671`). -/
theorem twoApproxCost_bounds (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    reductionOptCost hnS hnT s t ≤ twoApproxCost hnS hnT s t ∧
      twoApproxCost hnS hnT s t ≤ 2 * reductionOptCost hnS hnT s t := by
  rw [← m2mIdxOptCost_eq_reductionOptCost hnS hnT s t]
  exact twoApproxMatchingIdx_opt_bounds hnS hnT s t

theorem twoApproxCost_nonneg (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    0 ≤ twoApproxCost hnS hnT s t :=
  m2mIdxCost_nonneg s t _

/-- Edge indicator of the bounded-aspect-ratio instance `I₁` (`main.tex:671-675`): keeps every
edge of `I` whose cost is at most `C`. -/
noncomputable def boundedGraph (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    LeftV nS nT × RightV nS nT → Bool := by
  classical
  exact fun e =>
    reductionGraph nS nT e &&
      decide (reductionCost hnS hnT s t e ≤ twoApproxCost hnS hnT s t)

/-- Edge cost function of `I₁` (`main.tex:671-675`): clamps every edge weight from below at
`ε C / (2 n)` where `n = nS + nT`. -/
noncomputable def boundedCost (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) :
    LeftV nS nT × RightV nS nT → ℝ :=
  fun e => max (reductionCost hnS hnT s t e)
    (ε * twoApproxCost hnS hnT s t / (2 * ((nS + nT : ℕ) : ℝ)))

theorem boundedGraph_eq_true_iff (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (e : LeftV nS nT × RightV nS nT) :
    boundedGraph hnS hnT s t e = true ↔
      reductionGraph nS nT e = true ∧
      reductionCost hnS hnT s t e ≤ twoApproxCost hnS hnT s t := by
  classical
  simp [boundedGraph]

theorem boundedCost_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) (e : LeftV nS nT × RightV nS nT) :
    boundedCost hnS hnT s t ε e =
      max (reductionCost hnS hnT s t e)
        (ε * twoApproxCost hnS hnT s t / (2 * ((nS + nT : ℕ) : ℝ))) := by
  rfl

/-- **Lemma (`lem:bounded-aspect-ratio`, `main.tex:673-679`)**:
given `I` and `0 < ε ≤ 2 n` (in particular any `0 < ε ≤ 1`), the instance `I₁ = (boundedGraph,
boundedCost)` computed using the 2-approximation cost `C = twoApproxCost` satisfies:
1. `OPT ≤ C ≤ 2 OPT` and every edge of `I₁` has cost in `[ε C / (2 n), C]`;
2. `I₁` has a perfect matching of cost at most `(1 + ε) OPT`;
3. every perfect matching of `I₁` of cost `C'` is a perfect matching of `I` of cost at most `C'`. -/
theorem boundedAspectRatio_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 2 * ((nS + nT : ℕ) : ℝ)) :
    let C := twoApproxCost hnS hnT s t
    let OPT := reductionOptCost hnS hnT s t
    let G₁ := boundedGraph hnS hnT s t
    let c₁ := boundedCost hnS hnT s t ε
    (OPT ≤ C ∧ C ≤ 2 * OPT ∧
      ∀ e, G₁ e = true →
        ε * C / (2 * ((nS + nT : ℕ) : ℝ)) ≤ c₁ e ∧ c₁ e ≤ C) ∧
    (∃ M, IsPerfectMatching G₁ M ∧ matchingCost c₁ M ≤ (1 + ε) * OPT) ∧
    (∀ M, IsPerfectMatching G₁ M →
      IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M ≤ matchingCost c₁ M) := by
  intro C OPT G₁ c₁
  have hbounds := twoApproxCost_bounds hnS hnT s t
  have hC_nn : 0 ≤ C := twoApproxCost_nonneg hnS hnT s t
  have hn_pos : (0 : ℝ) < ((nS + nT : ℕ) : ℝ) := by exact_mod_cast (show 0 < nS + nT by omega)
  have hlow_le_C : ε * C / (2 * ((nS + nT : ℕ) : ℝ)) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨⟨hbounds.1, hbounds.2, fun e he => ?_⟩, ?_, ?_⟩
  · have hmem := (boundedGraph_eq_true_iff hnS hnT s t e).mp he
    dsimp only [c₁]
    rw [boundedCost_eq]
    exact ⟨le_max_right _ _, max_le hmem.2 hlow_le_C⟩
  · -- Any optimal perfect matching M* of I uses no edge heavier than C ≥ OPT.
    obtain ⟨Mstar, hMstar_perf, hMstar_cost⟩ :=
      exists_perfectMatching_eq_reductionOptCost hnS hnT s t
    have hMstar_G1 : IsPerfectMatching G₁ Mstar := by
      refine ⟨⟨fun e he => ?_, hMstar_perf.1.2.1, hMstar_perf.1.2.2⟩,
        hMstar_perf.2.1, hMstar_perf.2.2⟩
      rw [boundedGraph_eq_true_iff]
      refine ⟨hMstar_perf.1.1 e he, ?_⟩
      have he_le :
          reductionCost hnS hnT s t e ≤ matchingCost (reductionCost hnS hnT s t) Mstar := by
        rw [matchingCost]
        exact Finset.single_le_sum (fun x _ => reductionCost_nonneg hnS hnT s t x) he
      linarith
    refine ⟨Mstar, hMstar_G1, ?_⟩
    have hcard : Mstar.card = nS + nT := by
      have h1 := card_matchedLeft hMstar_perf.1
      rw [hMstar_perf.2.1, Finset.card_univ, card_leftV] at h1
      exact h1.symm
    have hlow_nn : 0 ≤ ε * C / (2 * ((nS + nT : ℕ) : ℝ)) := by positivity
    calc matchingCost c₁ Mstar
        = ∑ e ∈ Mstar, max (reductionCost hnS hnT s t e)
            (ε * C / (2 * ((nS + nT : ℕ) : ℝ))) := rfl
      _ ≤ ∑ e ∈ Mstar, (reductionCost hnS hnT s t e +
            ε * C / (2 * ((nS + nT : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hnn := reductionCost_nonneg hnS hnT s t e
          exact max_le (by linarith) (by linarith)
      _ = matchingCost (reductionCost hnS hnT s t) Mstar +
            (Mstar.card : ℝ) * (ε * C / (2 * ((nS + nT : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, matchingCost]
      _ = OPT + ε * C / 2 := by
          rw [hMstar_cost, hcard]
          dsimp only [OPT]
          field_simp [hn_pos.ne']
      _ ≤ (1 + ε) * OPT := by
          nlinarith [hbounds.2, hε_pos]
  · intro M hM
    refine ⟨⟨⟨fun e he => ((boundedGraph_eq_true_iff hnS hnT s t e).mp (hM.1.1 e he)).1,
      hM.1.2.1, hM.1.2.2⟩, hM.2.1, hM.2.2⟩, ?_⟩
    rw [matchingCost, matchingCost]
    exact Finset.sum_le_sum fun e _ => le_max_left _ _

end BoundedAspectRatio

section BicliqueCarrier

/-- A single uniform-weight bi-clique `(P, Q, weight)` inside `E₀ = Fin nS × Fin nT`
(`main.tex:725`). -/
structure Biclique (nS nT : ℕ) where
  /-- Left subset `P ⊆ R₀`. -/
  P : Finset (Fin nS)
  /-- Right subset `Q ⊆ B₀`. -/
  Q : Finset (Fin nT)
  /-- Positive integer weight `w` shared by all edges in `P × Q`. -/
  weight : ℕ
  /-- Every bi-clique weight is strictly positive (`≥ 1`). -/
  weight_pos : 0 < weight

/-- An integer-weighted bipartite instance on `LeftV nS nT × RightV nS nT` represented implicitly
by a list of uniform-weight bi-cliques on `E₀`, a uniform weight `wE1` on `E₁`, and linear
weight arrays `wE2`, `wE3` on `E₂ ∪ E₃` (`main.tex:724-727, 749`). -/
structure BicliqueInstance (nS nT : ℕ) where
  /-- Bi-clique cover `𝒞` of active `E₀` edges. -/
  cliques : List (Biclique nS nT)
  /-- Uniform positive integer weight `w_ℓ` of every edge in `E₁`. -/
  wE1 : ℕ
  /-- Positivity of `wE1`. -/
  wE1_pos : 0 < wE1
  /-- Array `A₂` of positive integer weights for `E₂ = {(u, û)}`. -/
  wE2 : Fin nS → ℕ
  /-- Positivity of `wE2`. -/
  wE2_pos : ∀ u, 0 < wE2 u
  /-- Array `A₃` of positive integer weights for `E₃ = {(v̂, v)}`. -/
  wE3 : Fin nT → ℕ
  /-- Positivity of `wE3`. -/
  wE3_pos : ∀ v, 0 < wE3 v
  /-- Upper bound `W_max` on all integer edge weights. -/
  wMax : ℕ
  /-- All bi-clique weights are at most `wMax`. -/
  cliques_le : ∀ b ∈ cliques, b.weight ≤ wMax
  /-- `wE1 ≤ wMax`. -/
  wE1_le : wE1 ≤ wMax
  /-- `wE2 u ≤ wMax`. -/
  wE2_le : ∀ u, wE2 u ≤ wMax
  /-- `wE3 v ≤ wMax`. -/
  wE3_le : ∀ v, wE3 v ≤ wMax

variable {nS nT : ℕ}

/-- Total bi-clique cover size `∑_{(P, Q) ∈ 𝒞} (|P| + |Q|)` (`main.tex:725`). -/
def BicliqueInstance.coverSize (inst : BicliqueInstance nS nT) : ℕ :=
  (inst.cliques.map fun b => b.P.card + b.Q.card).sum

theorem BicliqueInstance.coverSize_eq (inst : BicliqueInstance nS nT) :
    inst.coverSize = (inst.cliques.map fun b => b.P.card + b.Q.card).sum := by rfl

/-- Edge indicator `G_𝒞 : LeftV nS nT × RightV nS nT → Bool` induced by a `BicliqueInstance`. -/
def BicliqueInstance.graph (inst : BicliqueInstance nS nT) :
    LeftV nS nT × RightV nS nT → Bool
  | (Sum.inl u, Sum.inl v) => inst.cliques.any fun b => decide (u ∈ b.P ∧ v ∈ b.Q)
  | (Sum.inr _, Sum.inr _) => true
  | (Sum.inl u, Sum.inr u') => decide (u = u')
  | (Sum.inr v', Sum.inl v) => decide (v' = v)

@[simp]
theorem BicliqueInstance.graph_inl_inl (inst : BicliqueInstance nS nT) (u : Fin nS) (v : Fin nT) :
    inst.graph (Sum.inl u, Sum.inl v) = true ↔ ∃ b ∈ inst.cliques, u ∈ b.P ∧ v ∈ b.Q := by
  change (inst.cliques.any fun b => decide (u ∈ b.P ∧ v ∈ b.Q)) = true ↔ _
  simp

@[simp]
theorem BicliqueInstance.graph_inr_inr (inst : BicliqueInstance nS nT) (v : Fin nT) (u : Fin nS) :
    inst.graph (Sum.inr v, Sum.inr u) = true := by rfl

@[simp]
theorem BicliqueInstance.graph_inl_inr (inst : BicliqueInstance nS nT) (u u' : Fin nS) :
    inst.graph (Sum.inl u, Sum.inr u') = true ↔ u = u' := by
  cases inst
  simp [BicliqueInstance.graph]

@[simp]
theorem BicliqueInstance.graph_inr_inl (inst : BicliqueInstance nS nT) (v' v : Fin nT) :
    inst.graph (Sum.inr v', Sum.inl v) = true ↔ v' = v := by
  cases inst
  simp [BicliqueInstance.graph]

/-- Every edge of `inst.graph` is an edge of `reductionGraph nS nT`. -/
theorem BicliqueInstance.graph_imp_reductionGraph (inst : BicliqueInstance nS nT)
    {e : LeftV nS nT × RightV nS nT} (he : inst.graph e = true) :
    reductionGraph nS nT e = true := by
  rcases e with ⟨u | v, v' | u'⟩
  · simp
  · exact (reductionGraph_inl_inr nS nT u u').mpr ((inst.graph_inl_inr u u').mp he)
  · exact (reductionGraph_inr_inl nS nT v v').mpr ((inst.graph_inr_inl v v').mp he)
  · simp

/-- `copyPerfectMatching nS nT` is always a perfect matching of `inst.graph`. -/
theorem BicliqueInstance.isPerfectMatching_copy (inst : BicliqueInstance nS nT) :
    IsPerfectMatching inst.graph (copyPerfectMatching nS nT) := by
  have h := isPerfectMatching_copyPerfectMatching nS nT
  refine ⟨⟨fun e he => ?_, h.1.2.1, h.1.2.2⟩, h.2.1, h.2.2⟩
  rcases mem_copyPerfectMatching.mp he with ⟨u, rfl⟩ | ⟨v, rfl⟩ <;> simp

/-- Minimum weight among all bi-cliques in `l` containing `(u, v)`, capped by `fallback`. -/
def minBicliqueWeight (u : Fin nS) (v : Fin nT) (fallback : ℕ) :
    List (Biclique nS nT) → ℕ
  | [] => fallback
  | b :: bs =>
    let rest := minBicliqueWeight u v fallback bs
    if u ∈ b.P ∧ v ∈ b.Q then min b.weight rest else rest

private theorem minBicliqueWeight_le_of_mem (u : Fin nS) (v : Fin nT) (fallback : ℕ) :
    ∀ (l : List (Biclique nS nT)) (b : Biclique nS nT),
      b ∈ l → u ∈ b.P → v ∈ b.Q → minBicliqueWeight u v fallback l ≤ b.weight
  | [], _, hb, _, _ => absurd hb List.not_mem_nil
  | c :: cs, b, hb, hu, hv => by
    simp only [minBicliqueWeight]
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp only [hu, hv, and_self, ↓reduceIte]
      exact min_le_left _ _
    · have ih := minBicliqueWeight_le_of_mem u v fallback cs b hb' hu hv
      split_ifs
      · exact (min_le_right _ _).trans ih
      · exact ih

private theorem exists_biclique_eq_minBicliqueWeight (u : Fin nS) (v : Fin nT) (fallback : ℕ) :
    ∀ (l : List (Biclique nS nT)),
      (∀ b ∈ l, b.weight ≤ fallback) →
      (∃ b ∈ l, u ∈ b.P ∧ v ∈ b.Q) →
      ∃ b ∈ l, u ∈ b.P ∧ v ∈ b.Q ∧ minBicliqueWeight u v fallback l = b.weight
  | [], _, ⟨_, hb, _⟩ => absurd hb List.not_mem_nil
  | c :: cs, hle, ⟨b, hb, hu, hv⟩ => by
    have hle_cs : ∀ x ∈ cs, x.weight ≤ fallback :=
      fun x hx => hle x (List.mem_cons_of_mem c hx)
    simp only [minBicliqueWeight]
    by_cases hc : u ∈ c.P ∧ v ∈ c.Q
    · simp only [hc]
      by_cases hex : ∃ b' ∈ cs, u ∈ b'.P ∧ v ∈ b'.Q
      · obtain ⟨b', hb'mem, hb'u, hb'v, hb'eq⟩ :=
          exists_biclique_eq_minBicliqueWeight u v fallback cs hle_cs hex
        rw [hb'eq]
        rcases le_total c.weight b'.weight with hcb | hbc
        · exact ⟨c, List.mem_cons_self, hc.1, hc.2, min_eq_left hcb⟩
        · exact ⟨b', List.mem_cons_of_mem c hb'mem, hb'u, hb'v, min_eq_right hbc⟩
      · have hrest : minBicliqueWeight u v fallback cs = fallback := by
          clear hle hb hu hv b hc
          induction cs with
          | nil => rfl
          | cons d ds ih =>
            have hd : ¬ (u ∈ d.P ∧ v ∈ d.Q) := fun h => hex ⟨d, List.mem_cons_self, h⟩
            have hds : ¬ ∃ b' ∈ ds, u ∈ b'.P ∧ v ∈ b'.Q :=
              fun ⟨b', hb', h⟩ => hex ⟨b', List.mem_cons_of_mem d hb', h⟩
            simp only [minBicliqueWeight, hd, ↓reduceIte]
            exact ih (fun x hx => hle_cs x (List.mem_cons_of_mem d hx)) hds
        rw [hrest, min_eq_left (hle c List.mem_cons_self)]
        exact ⟨c, List.mem_cons_self, hc.1, hc.2, rfl⟩
    · simp only [hc, ↓reduceIte]
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd ⟨hu, hv⟩ hc
      · obtain ⟨b', hb'mem, hb'u, hb'v, hb'eq⟩ :=
          exists_biclique_eq_minBicliqueWeight u v fallback cs hle_cs ⟨b, hb', hu, hv⟩
        exact ⟨b', List.mem_cons_of_mem c hb'mem, hb'u, hb'v, hb'eq⟩

/-- Natural-number edge weight of a `BicliqueInstance`. -/
def BicliqueInstance.natCost (inst : BicliqueInstance nS nT) :
    LeftV nS nT × RightV nS nT → ℕ
  | (Sum.inl u, Sum.inl v) => minBicliqueWeight u v inst.wMax inst.cliques
  | (Sum.inr _, Sum.inr _) => inst.wE1
  | (Sum.inl u, Sum.inr _) => inst.wE2 u
  | (Sum.inr _, Sum.inl v) => inst.wE3 v

@[simp]
theorem minBicliqueWeight_nil (u : Fin nS) (v : Fin nT) (fallback : ℕ) :
    minBicliqueWeight u v fallback [] = fallback := by rfl

theorem minBicliqueWeight_cons (u : Fin nS) (v : Fin nT) (fallback : ℕ)
    (b : Biclique nS nT) (bs : List (Biclique nS nT)) :
    minBicliqueWeight u v fallback (b :: bs) =
      let rest := minBicliqueWeight u v fallback bs
      if u ∈ b.P ∧ v ∈ b.Q then min b.weight rest else rest := by rfl

theorem BicliqueInstance.natCost_inl_inl (inst : BicliqueInstance nS nT) (u : Fin nS)
    (v : Fin nT) :
    inst.natCost (Sum.inl u, Sum.inl v) = minBicliqueWeight u v inst.wMax inst.cliques := by rfl

/-- Integer edge weight `c : LeftV nS nT × RightV nS nT → ℤ` of a `BicliqueInstance`. -/
def BicliqueInstance.cost (inst : BicliqueInstance nS nT) (e : LeftV nS nT × RightV nS nT) : ℤ :=
  (inst.natCost e : ℤ)

theorem BicliqueInstance.cost_eq_natCost (inst : BicliqueInstance nS nT)
    (e : LeftV nS nT × RightV nS nT) :
    inst.cost e = (inst.natCost e : ℤ) := by rfl

@[simp]
theorem BicliqueInstance.cost_inr_inr (inst : BicliqueInstance nS nT) (v : Fin nT) (u : Fin nS) :
    inst.cost (Sum.inr v, Sum.inr u) = (inst.wE1 : ℤ) := by rfl

@[simp]
theorem BicliqueInstance.cost_inl_inr (inst : BicliqueInstance nS nT) (u u' : Fin nS) :
    inst.cost (Sum.inl u, Sum.inr u') = (inst.wE2 u : ℤ) := by rfl

@[simp]
theorem BicliqueInstance.cost_inr_inl (inst : BicliqueInstance nS nT) (v' v : Fin nT) :
    inst.cost (Sum.inr v', Sum.inl v) = (inst.wE3 v : ℤ) := by rfl

theorem BicliqueInstance.natCost_inl_inl_le (inst : BicliqueInstance nS nT)
    {b : Biclique nS nT} (hb : b ∈ inst.cliques) {u : Fin nS} {v : Fin nT}
    (hu : u ∈ b.P) (hv : v ∈ b.Q) :
    inst.natCost (Sum.inl u, Sum.inl v) ≤ b.weight :=
  minBicliqueWeight_le_of_mem u v inst.wMax inst.cliques b hb hu hv

theorem BicliqueInstance.exists_biclique_eq_natCost (inst : BicliqueInstance nS nT)
    {u : Fin nS} {v : Fin nT} (h : inst.graph (Sum.inl u, Sum.inl v) = true) :
    ∃ b ∈ inst.cliques, u ∈ b.P ∧ v ∈ b.Q ∧ inst.natCost (Sum.inl u, Sum.inl v) = b.weight :=
  exists_biclique_eq_minBicliqueWeight u v inst.wMax inst.cliques inst.cliques_le
    ((inst.graph_inl_inl u v).mp h)

theorem BicliqueInstance.natCost_le_wMax (inst : BicliqueInstance nS nT)
    (e : LeftV nS nT × RightV nS nT) :
    inst.natCost e ≤ inst.wMax := by
  rcases e with ⟨u | v, v' | u'⟩
  · change minBicliqueWeight u v' inst.wMax inst.cliques ≤ inst.wMax
    induction inst.cliques with
    | nil => exact le_rfl
    | cons b bs ih =>
      simp only [minBicliqueWeight]
      split_ifs
      · exact (min_le_right _ _).trans ih
      · exact ih
  · exact inst.wE2_le u
  · exact inst.wE3_le v'
  · exact inst.wE1_le

theorem BicliqueInstance.natCost_pos (inst : BicliqueInstance nS nT)
    {e : LeftV nS nT × RightV nS nT} (he : inst.graph e = true) :
    0 < inst.natCost e := by
  rcases e with ⟨u | v, v' | u'⟩
  · obtain ⟨b, _, _, _, hEq⟩ := inst.exists_biclique_eq_natCost he
    rw [hEq]
    exact b.weight_pos
  · exact inst.wE2_pos u
  · exact inst.wE3_pos v'
  · exact inst.wE1_pos

/-- Scaling a `BicliqueInstance` uniformly by `factor > 0` (used for the `(n + 1)` Gabow–Tarjan
scaling and for bit-scale prefixes `b ↦ ⌊b.weight / 2^shift⌋`). -/
def BicliqueInstance.scaleShift (inst : BicliqueInstance nS nT) (factor shift : ℕ) :
    BicliqueInstance nS nT where
  cliques := inst.cliques.map fun b =>
    ⟨b.P, b.Q, (factor * b.weight) / 2 ^ shift + 1, Nat.succ_pos _⟩
  wE1 := (factor * inst.wE1) / 2 ^ shift + 1
  wE1_pos := Nat.succ_pos _
  wE2 u := (factor * inst.wE2 u) / 2 ^ shift + 1
  wE2_pos _ := Nat.succ_pos _
  wE3 v := (factor * inst.wE3 v) / 2 ^ shift + 1
  wE3_pos _ := Nat.succ_pos _
  wMax := (factor * inst.wMax) / 2 ^ shift + 1
  cliques_le := by
    intro b hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    exact Nat.add_le_add_right
      (Nat.div_le_div_right (Nat.mul_le_mul_left factor (inst.cliques_le b₀ hb₀))) 1
  wE1_le := Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left factor inst.wE1_le)) 1
  wE2_le u := Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left factor (inst.wE2_le u))) 1
  wE3_le v := Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left factor (inst.wE3_le v))) 1

/-- `scaleShift` preserves the bi-clique cover size exactly. -/
theorem BicliqueInstance.coverSize_scaleShift (inst : BicliqueInstance nS nT) (factor shift : ℕ) :
    (inst.scaleShift factor shift).coverSize = inst.coverSize := by
  change ((inst.cliques.map _).map _).sum = (inst.cliques.map fun b => b.P.card + b.Q.card).sum
  simp [List.map_map, Function.comp_def]

/-- `scaleShift` preserves the underlying graph exactly. -/
theorem BicliqueInstance.graph_scaleShift (inst : BicliqueInstance nS nT) (factor shift : ℕ)
    (e : LeftV nS nT × RightV nS nT) :
    (inst.scaleShift factor shift).graph e = inst.graph e := by
  rcases e with ⟨u | v, v' | u'⟩ <;>
    simp [BicliqueInstance.graph, BicliqueInstance.scaleShift, Function.comp_def]

/-- On every active edge, `(inst.scaleShift factor shift).natCost e` equals
`(factor * inst.natCost e) / 2^shift + 1`. -/
theorem BicliqueInstance.natCost_scaleShift (inst : BicliqueInstance nS nT) (factor shift : ℕ)
    {e : LeftV nS nT × RightV nS nT} (he : inst.graph e = true) :
    (inst.scaleShift factor shift).natCost e = (factor * inst.natCost e) / 2 ^ shift + 1 := by
  rcases e with ⟨u | v, v' | u'⟩
  · have he' : (inst.scaleShift factor shift).graph (Sum.inl u, Sum.inl v') = true := by
      rwa [inst.graph_scaleShift]
    apply le_antisymm
    · obtain ⟨b, hb, hu, hv, hEq⟩ := inst.exists_biclique_eq_natCost he
      rw [hEq]
      exact (inst.scaleShift factor shift).natCost_inl_inl_le
        (List.mem_map.mpr ⟨b, hb, rfl⟩) hu hv
    · obtain ⟨b', hb', hu, hv, hEq⟩ := (inst.scaleShift factor shift).exists_biclique_eq_natCost he'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      rw [hEq]
      exact Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul_left factor (inst.natCost_inl_inl_le hb hu hv))) 1
  · rfl
  · rfl
  · rfl

end BicliqueCarrier

section DyadicGridCover

variable {nS nT : ℕ}

/-- Grid spacing `δ_k = 2^k / (4 q α)` at dyadic scale `k`. -/
noncomputable def gridDelta (α : ℝ) (q k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / (4 * (q : ℝ) * α)

/-- Integer grid cell `(⌊p 0 / δ⌋, ⌊p 1 / δ⌋) ∈ ℤ × ℤ` containing `p ∈ ℝ²`. -/
noncomputable def gridCell (δ : ℝ) (p : Point2D) : ℤ × ℤ :=
  (⌊p 0 / δ⌋, ⌊p 1 / δ⌋)

/-- Center point `((a + 1/2) δ, (b + 1/2) δ) ∈ ℝ²` of grid cell `(a, b)`. -/
noncomputable def gridCenter (δ : ℝ) (c : ℤ × ℤ) : Point2D :=
  WithLp.toLp 2 ![((c.1 : ℝ) + (1 : ℝ) / 2) * δ, ((c.2 : ℝ) + (1 : ℝ) / 2) * δ]

private theorem dist_gridCenter_le {δ : ℝ} (hδ : 0 < δ) (p : Point2D) :
    dist p (gridCenter δ (gridCell δ p)) ≤ δ := by
  have h0 : |p 0 - ((⌊p 0 / δ⌋ : ℝ) + 1 / 2) * δ| ≤ δ / 2 := by
    have hfl : (⌊p 0 / δ⌋ : ℝ) ≤ p 0 / δ := Int.floor_le _
    have hlt : p 0 / δ < (⌊p 0 / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (⌊p 0 / δ⌋ : ℝ) * δ ≤ p 0 := (le_div_iff₀ hδ).mp hfl
    have h2 : p 0 < ((⌊p 0 / δ⌋ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hlt
    rw [abs_le]
    constructor <;> linarith
  have h1 : |p 1 - ((⌊p 1 / δ⌋ : ℝ) + 1 / 2) * δ| ≤ δ / 2 := by
    have hfl : (⌊p 1 / δ⌋ : ℝ) ≤ p 1 / δ := Int.floor_le _
    have hlt : p 1 / δ < (⌊p 1 / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' : (⌊p 1 / δ⌋ : ℝ) * δ ≤ p 1 := (le_div_iff₀ hδ).mp hfl
    have h2' : p 1 < ((⌊p 1 / δ⌋ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hlt
    rw [abs_le]
    constructor <;> linarith
  have hsq : (p 0 - ((⌊p 0 / δ⌋ : ℝ) + 1 / 2) * δ) ^ 2 +
      (p 1 - ((⌊p 1 / δ⌋ : ℝ) + 1 / 2) * δ) ^ 2 ≤ δ ^ 2 := by
    have ha : (p 0 - ((⌊p 0 / δ⌋ : ℝ) + 1 / 2) * δ) ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (p 0 - ((⌊p 0 / δ⌋ : ℝ) + 1 / 2) * δ)]) h0
    have hb : (p 1 - ((⌊p 1 / δ⌋ : ℝ) + 1 / 2) * δ) ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (p 1 - ((⌊p 1 / δ⌋ : ℝ) + 1 / 2) * δ)]) h1
    nlinarith
  rw [EuclideanSpace.dist_eq]
  simp only [gridCenter, gridCell, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  calc Real.sqrt ((p 0 - ((⌊p 0 / δ⌋ : ℝ) + 1 / 2) * δ) ^ 2 +
        (p 1 - ((⌊p 1 / δ⌋ : ℝ) + 1 / 2) * δ) ^ 2)
      ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = δ := Real.sqrt_sq hδ.le

private theorem dist_centers_box_le {δ : ℝ} (hδ : 0 < δ) {c₁ c₂ : ℤ × ℤ} {R : ℤ}
    (hx : |c₁.1 - c₂.1| ≤ R) (hy : |c₁.2 - c₂.2| ≤ R) :
    dist (gridCenter δ c₁) (gridCenter δ c₂) ≤ 2 * (R : ℝ) * δ := by
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by
    have : (0 : ℤ) ≤ R := le_trans (abs_nonneg _) hx
    exact_mod_cast this
  have hdx : |((c₁.1 : ℝ) + 1 / 2) * δ - ((c₂.1 : ℝ) + 1 / 2) * δ| ≤ (R : ℝ) * δ := by
    have hfactor : ((c₁.1 : ℝ) + 1 / 2) * δ - ((c₂.1 : ℝ) + 1 / 2) * δ =
        ((c₁.1 - c₂.1 : ℤ) : ℝ) * δ := by push_cast; ring
    rw [hfactor, abs_mul, abs_of_pos hδ]
    have hx' : |((c₁.1 - c₂.1 : ℤ) : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hx
    exact mul_le_mul_of_nonneg_right hx' hδ.le
  have hdy : |((c₁.2 : ℝ) + 1 / 2) * δ - ((c₂.2 : ℝ) + 1 / 2) * δ| ≤ (R : ℝ) * δ := by
    have hfactor : ((c₁.2 : ℝ) + 1 / 2) * δ - ((c₂.2 : ℝ) + 1 / 2) * δ =
        ((c₁.2 - c₂.2 : ℤ) : ℝ) * δ := by push_cast; ring
    rw [hfactor, abs_mul, abs_of_pos hδ]
    have hy' : |((c₁.2 - c₂.2 : ℤ) : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hy
    exact mul_le_mul_of_nonneg_right hy' hδ.le
  have hsq : (((c₁.1 : ℝ) + 1 / 2) * δ - ((c₂.1 : ℝ) + 1 / 2) * δ) ^ 2 +
      (((c₁.2 : ℝ) + 1 / 2) * δ - ((c₂.2 : ℝ) + 1 / 2) * δ) ^ 2 ≤ (2 * (R : ℝ) * δ) ^ 2 := by
    have ha : (((c₁.1 : ℝ) + 1 / 2) * δ - ((c₂.1 : ℝ) + 1 / 2) * δ) ^ 2 ≤ ((R : ℝ) * δ) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq'
        (by linarith [abs_nonneg (((c₁.1 : ℝ) + 1 / 2) * δ - ((c₂.1 : ℝ) + 1 / 2) * δ)]) hdx
    have hb : (((c₁.2 : ℝ) + 1 / 2) * δ - ((c₂.2 : ℝ) + 1 / 2) * δ) ^ 2 ≤ ((R : ℝ) * δ) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq'
        (by linarith [abs_nonneg (((c₁.2 : ℝ) + 1 / 2) * δ - ((c₂.2 : ℝ) + 1 / 2) * δ)]) hdy
    nlinarith
  rw [EuclideanSpace.dist_eq]
  simp only [gridCenter, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  calc Real.sqrt ((((c₁.1 : ℝ) + 1 / 2) * δ - ((c₂.1 : ℝ) + 1 / 2) * δ) ^ 2 +
        (((c₁.2 : ℝ) + 1 / 2) * δ - ((c₂.2 : ℝ) + 1 / 2) * δ) ^ 2)
      ≤ Real.sqrt ((2 * (R : ℝ) * δ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * (R : ℝ) * δ := Real.sqrt_sq (by positivity)

private theorem abs_sub_gridCell_le {δ : ℝ} (hδ : 0 < δ) {p q : Point2D} {M : ℕ}
    (hdist : dist p q ≤ (M : ℝ) * δ) :
    |(gridCell δ p).1 - (gridCell δ q).1| ≤ (M : ℤ) + 1 ∧
      |(gridCell δ p).2 - (gridCell δ q).2| ≤ (M : ℤ) + 1 := by
  have hcoord : ∀ i : Fin 2, |p i - q i| ≤ (M : ℝ) * δ := by
    intro i
    have hi : |p i - q i| ≤ dist p q := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have hsq : |p i - q i| ^ 2 ≤ (dist (p 0) (q 0)) ^ 2 + (dist (p 1) (q 1)) ^ 2 := by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.dist_eq, sq_abs]
        · linarith [sq_nonneg (p 1 - q 1)]
        · linarith [sq_nonneg (p 0 - q 0)]
      exact (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)
    exact hi.trans hdist
  have hfloor : ∀ (x y : ℝ), |x - y| ≤ (M : ℝ) * δ →
      |⌊x / δ⌋ - ⌊y / δ⌋| ≤ (M : ℤ) + 1 := by
    intro x y hxy
    have hx1 : (⌊x / δ⌋ : ℝ) ≤ x / δ := Int.floor_le _
    have hx2 : x / δ < (⌊x / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hy1 : (⌊y / δ⌋ : ℝ) ≤ y / δ := Int.floor_le _
    have hy2 : y / δ < (⌊y / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv : |x / δ - y / δ| ≤ (M : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
      exact hxy
    rw [abs_le] at hdiv
    have hlt1 : ((⌊x / δ⌋ - ⌊y / δ⌋ : ℤ) : ℝ) < (M : ℝ) + 1 := by push_cast; linarith
    have hlt2 : -((M : ℝ) + 1) < ((⌊x / δ⌋ - ⌊y / δ⌋ : ℤ) : ℝ) := by push_cast; linarith
    have hi1 : ⌊x / δ⌋ - ⌊y / δ⌋ ≤ (M : ℤ) + 1 := by
      have : ((⌊x / δ⌋ - ⌊y / δ⌋ : ℤ) : ℝ) ≤ (((M : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hi2 : -((M : ℤ) + 1) ≤ ⌊x / δ⌋ - ⌊y / δ⌋ := by
      have : ((-((M : ℤ) + 1) : ℤ) : ℝ) ≤ ((⌊x / δ⌋ - ⌊y / δ⌋ : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact abs_le.mpr ⟨hi2, hi1⟩
  exact ⟨hfloor (p 0) (q 0) (hcoord 0), hfloor (p 1) (q 1) (hcoord 1)⟩

/-- Box of integer cell offsets `(dx, dy) ∈ [-12 q, 12 q]²` used at each dyadic scale. -/
def offsetBox (q : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(12 * (q : ℤ))) (12 * (q : ℤ)) ×ˢ Finset.Icc (-(12 * (q : ℤ))) (12 * (q : ℤ))

theorem card_offsetBox (q : ℕ) : (offsetBox q).card = (24 * q + 1) ^ 2 := by
  simp only [offsetBox, Finset.card_product, Int.card_Icc, sq]
  have h : (12 * (q : ℤ) + 1 - -(12 * (q : ℤ))).toNat = 24 * q + 1 := by omega
  rw [h]

theorem mem_offsetBox_iff (q : ℕ) (d : ℤ × ℤ) :
    d ∈ offsetBox q ↔ |d.1| ≤ 12 * (q : ℤ) ∧ |d.2| ≤ 12 * (q : ℤ) := by
  simp [offsetBox, abs_le]

/-- Single-scale list of grid bi-cliques at scale `k` for planar point families `(s, t)` with
scaling factor `α > 0` and accuracy parameter `q ≥ 1`. -/
noncomputable def scaleBicliques (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ) : List (Biclique nS nT) := by
  classical
  let δ := gridDelta α q k
  let cellsS : Finset (ℤ × ℤ) := Finset.univ.image fun u => gridCell δ (s u)
  let cellsT : Finset (ℤ × ℤ) := Finset.univ.image fun v => gridCell δ (t v)
  let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (cellsS ×ˢ cellsT).filter fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2) ∈ offsetBox q
  exact pairs.toList.map fun p =>
    let P := Finset.univ.filter fun u => gridCell δ (s u) = p.1
    let Q := Finset.univ.filter fun v => gridCell δ (t v) = p.2
    let w := max 1 (Nat.ceil (α * dist (gridCenter δ p.1) (gridCenter δ p.2) +
      (2 : ℝ) ^ k / (2 * (q : ℝ))))
    ⟨P, Q, w, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

/-- Total size `∑ (|P| + |Q|)` of `scaleBicliques` at any single scale `k` is at most
`(24 q + 1)² * (nS + nT)`. -/
theorem scaleBicliques_size_le (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ) :
    ((scaleBicliques s t α q k).map fun b => b.P.card + b.Q.card).sum ≤
      (24 * q + 1) ^ 2 * (nS + nT) := by
  classical
  let δ := gridDelta α q k
  let cellsS : Finset (ℤ × ℤ) := Finset.univ.image fun u => gridCell δ (s u)
  let cellsT : Finset (ℤ × ℤ) := Finset.univ.image fun v => gridCell δ (t v)
  let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (cellsS ×ˢ cellsT).filter fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2) ∈ offsetBox q
  have hsum : ((scaleBicliques s t α q k).map fun b => b.P.card + b.Q.card).sum =
      ∑ p ∈ pairs,
        ((Finset.univ.filter fun u : Fin nS => gridCell δ (s u) = p.1).card +
         (Finset.univ.filter fun v : Fin nT => gridCell δ (t v) = p.2).card) := by
    simp only [scaleBicliques, List.map_map, Function.comp_def]
    let g : (ℤ × ℤ) × (ℤ × ℤ) → ℕ := fun p =>
      (Finset.univ.filter fun u : Fin nS => gridCell δ (s u) = p.1).card +
      (Finset.univ.filter fun v : Fin nT => gridCell δ (t v) = p.2).card
    change (pairs.toList.map g).sum = ∑ p ∈ pairs, g p
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, Finset.sum_add_distrib]
  -- Bound the P-sum by (24 q + 1)^2 * nS via double counting.
  have hP : ∑ p ∈ pairs, (Finset.univ.filter fun u : Fin nS => gridCell δ (s u) = p.1).card ≤
      (24 * q + 1) ^ 2 * nS := by
    calc ∑ p ∈ pairs, (Finset.univ.filter fun u : Fin nS => gridCell δ (s u) = p.1).card
        = ∑ p ∈ pairs, ∑ u : Fin nS, if gridCell δ (s u) = p.1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = ∑ u : Fin nS, ∑ p ∈ pairs, if gridCell δ (s u) = p.1 then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _u : Fin nS, (offsetBox q).card := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_card_of_injOn (fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ?_ ?_
          · intro p hp
            have hfilt := Finset.mem_filter.mp hp
            exact (Finset.mem_filter.mp hfilt.1).2
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 : gridCell δ (s u) = p₁.1 := (Finset.mem_filter.mp hp₁).2
            have h2 : gridCell δ (s u) = p₂.1 := (Finset.mem_filter.mp hp₂).2
            have hp1 : p₁.1 = p₂.1 := h1.symm.trans h2
            have hd1 : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := (Prod.mk.inj heq).1
            have hd2 : p₁.1.2 - p₁.2.2 = p₂.1.2 - p₂.2.2 := (Prod.mk.inj heq).2
            have hp2 : p₁.2 = p₂.2 := Prod.ext (by rw [hp1] at hd1; omega)
              (by rw [hp1] at hd2; omega)
            exact Prod.ext hp1 hp2
      _ = (24 * q + 1) ^ 2 * nS := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, card_offsetBox,
            mul_comm]
  -- Symmetrically bound the Q-sum by (24 q + 1)^2 * nT.
  have hQ : ∑ p ∈ pairs, (Finset.univ.filter fun v : Fin nT => gridCell δ (t v) = p.2).card ≤
      (24 * q + 1) ^ 2 * nT := by
    calc ∑ p ∈ pairs, (Finset.univ.filter fun v : Fin nT => gridCell δ (t v) = p.2).card
        = ∑ p ∈ pairs, ∑ v : Fin nT, if gridCell δ (t v) = p.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = ∑ v : Fin nT, ∑ p ∈ pairs, if gridCell δ (t v) = p.2 then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _v : Fin nT, (offsetBox q).card := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_card_of_injOn (fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ?_ ?_
          · intro p hp
            have hfilt := Finset.mem_filter.mp hp
            exact (Finset.mem_filter.mp hfilt.1).2
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 : gridCell δ (t v) = p₁.2 := (Finset.mem_filter.mp hp₁).2
            have h2 : gridCell δ (t v) = p₂.2 := (Finset.mem_filter.mp hp₂).2
            have hp2 : p₁.2 = p₂.2 := h1.symm.trans h2
            have hd1 : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := (Prod.mk.inj heq).1
            have hd2 : p₁.1.2 - p₁.2.2 = p₂.1.2 - p₂.2.2 := (Prod.mk.inj heq).2
            have hp1 : p₁.1 = p₂.1 := Prod.ext (by rw [hp2] at hd1; omega)
              (by rw [hp2] at hd2; omega)
            exact Prod.ext hp1 hp2
      _ = (24 * q + 1) ^ 2 * nT := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, card_offsetBox,
            mul_comm]
  linarith

/-- Number of dyadic scales `L = ⌊log₂(4 q (nS + nT))⌋ + 1`. -/
def gridNumScales (nS nT q : ℕ) : ℕ :=
  Nat.log 2 (4 * q * (nS + nT)) + 1

/-- Weight upper bound `W_max = 52 * q * (nS + nT) + 2` for `gridBicliqueInstance`. -/
def gridWMax (nS nT q : ℕ) : ℕ :=
  52 * q * (nS + nT) + 2

/-- Scaling factor `α = 4 q n / C` mapping `[C / (4 q n), C]` to `[1, 4 q n]`. -/
noncomputable def gridAlpha (nS nT q : ℕ) (C : ℝ) : ℝ :=
  4 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) / C

private theorem scaleBicliques_weight_le {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {C : ℝ} (hC : 0 < C) {q : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ nS + nT)
    {k : ℕ} (hk : k ≤ gridNumScales nS nT q)
    {b : Biclique nS nT} (hb : b ∈ scaleBicliques s t (gridAlpha nS nT q C) q k) :
    b.weight ≤ gridWMax nS nT q := by
  classical
  let α := gridAlpha nS nT q C
  have hα : 0 < α := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hnp : (0 : ℝ) < (nS + nT : ℕ) := by exact_mod_cast (by omega : 0 < nS + nT)
    exact div_pos (by positivity) hC
  let δ := gridDelta α q k
  have hδ : 0 < δ := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact div_pos (by positivity) (by positivity)
  simp only [scaleBicliques, List.mem_map] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  have hp_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
  have hbox := (mem_offsetBox_iff q _).mp hp_filt.2
  have hdist := dist_centers_box_le hδ hbox.1 hbox.2
  have h2k_le : (2 : ℕ) ^ k ≤ 8 * q * (nS + nT) := by
    have hlog : 2 ^ Nat.log 2 (4 * q * (nS + nT)) ≤ 4 * q * (nS + nT) :=
      Nat.pow_log_le_self 2 (by positivity)
    have hstep : 2 ^ k ≤ 2 ^ (Nat.log 2 (4 * q * (nS + nT)) + 1) :=
      Nat.pow_le_pow_right (by norm_num) hk
    rw [pow_succ] at hstep
    have hmul : 2 ^ Nat.log 2 (4 * q * (nS + nT)) * 2 ≤ 4 * q * (nS + nT) * 2 :=
      Nat.mul_le_mul_right 2 hlog
    linarith
  have h2k_real : (2 : ℝ) ^ k ≤ 8 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) := by
    exact_mod_cast h2k_le
  have hαδ : α * δ = (2 : ℝ) ^ k / (4 * (q : ℝ)) := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    simp only [δ, gridDelta]
    field_simp [hα.ne', hq0]
  have hterm1 : α * dist (gridCenter δ p.1) (gridCenter δ p.2) ≤ 6 * (2 : ℝ) ^ k := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    calc α * dist (gridCenter δ p.1) (gridCenter δ p.2)
        ≤ α * (2 * ((12 * (q : ℤ) : ℤ) : ℝ) * δ) := mul_le_mul_of_nonneg_left hdist hα.le
      _ = 24 * (q : ℝ) * (α * δ) := by push_cast; ring
      _ = 24 * (q : ℝ) * ((2 : ℝ) ^ k / (4 * (q : ℝ))) := by rw [hαδ]
      _ = 6 * (2 : ℝ) ^ k := by field_simp [hq0]; ring
  have hterm2 : (2 : ℝ) ^ k / (2 * (q : ℝ)) ≤ 4 * ((nS + nT : ℕ) : ℝ) := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have htot : α * dist (gridCenter δ p.1) (gridCenter δ p.2) + (2 : ℝ) ^ k / (2 * (q : ℝ)) ≤
      (gridWMax nS nT q : ℝ) := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hn_nn : (0 : ℝ) ≤ (nS + nT : ℕ) := by positivity
    simp only [gridWMax]
    push_cast at h2k_real hterm2 hn_nn ⊢
    nlinarith
  dsimp only
  refine max_le (by simp [gridWMax]) ?_
  exact Nat.ceil_le.mpr htot

/-- **Constructive Planar Dyadic-Grid Bi-Clique Instance** (`main.tex:682, 725`)
parameterized by 2-approximation cost `C > 0` and precomputed nearest-neighbor weights
`e2w, e3w`. -/
noncomputable def gridBicliqueInstanceOf (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    BicliqueInstance nS nT :=
  let α := gridAlpha nS nT q C
  let L := gridNumScales nS nT q
  let cliques : List (Biclique nS nT) :=
    (List.range (L + 1)).flatMap fun k => scaleBicliques s t α q k
  { cliques := cliques
    wE1 := 1
    wE1_pos := Nat.zero_lt_one
    wE2 := fun u => min (gridWMax nS nT q) (max 1 (Nat.ceil (α * e2w u)))
    wE2_pos := fun _ =>
      lt_min (by simp [gridWMax]) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    wE3 := fun v => min (gridWMax nS nT q) (max 1 (Nat.ceil (α * e3w v)))
    wE3_pos := fun _ =>
      lt_min (by simp [gridWMax]) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    wMax := gridWMax nS nT q
    cliques_le := fun b hb => by
      obtain ⟨k, hk, hbk⟩ := List.mem_flatMap.mp hb
      exact scaleBicliques_weight_le hC hq (by omega)
        (Nat.lt_succ_iff.mp (List.mem_range.mp hk)) hbk
    wE1_le := by simp [gridWMax]
    wE2_le := fun _ => min_le_left _ _
    wE3_le := fun _ => min_le_left _ _ }

/-- **Constructive Planar Dyadic-Grid Bi-Clique Instance** (`main.tex:682, 725`):
builds a `BicliqueInstance nS nT` directly from the planar points `(s, t)`, the 2-approximation
cost `C > 0`, and accuracy parameter `q ≥ 1`. -/
noncomputable def gridBicliqueInstance (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) : BicliqueInstance nS nT :=
  gridBicliqueInstanceOf hnS hnT s t q hq (twoApproxCost hnS hnT s t) hC
    (fun u => nnIdxDist hnT t (s u)) (fun v => nnIdxDist hnS s (t v))

theorem gridBicliqueInstance_eq_of (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    gridBicliqueInstance hnS hnT s t q hq hC =
      gridBicliqueInstanceOf hnS hnT s t q hq (twoApproxCost hnS hnT s t) hC
        (fun u => nnIdxDist hnT t (s u)) (fun v => nnIdxDist hnS s (t v)) := by
  rfl

/-- Maximum integer weight parameter of `gridBicliqueInstanceOf`. -/
theorem gridBicliqueInstanceOf_wMax (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).wMax = 52 * q * (nS + nT) + 2 := by
  rfl

/-- Maximum integer weight parameter of `gridBicliqueInstance`. -/
theorem gridBicliqueInstance_wMax (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstance hnS hnT s t q hq hC).wMax = 52 * q * (nS + nT) + 2 := by
  rfl

theorem gridNumScales_eq (nS nT q : ℕ) :
    gridNumScales nS nT q = Nat.log 2 (4 * q * (nS + nT)) + 1 := by rfl

theorem gridWMax_eq (nS nT q : ℕ) :
    gridWMax nS nT q = 52 * q * (nS + nT) + 2 := by rfl

theorem scaleBicliques_eq (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ) :
    scaleBicliques s t α q k =
      let δ := gridDelta α q k
      let cellsS : Finset (ℤ × ℤ) := Finset.univ.image fun u => gridCell δ (s u)
      let cellsT : Finset (ℤ × ℤ) := Finset.univ.image fun v => gridCell δ (t v)
      let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
        (cellsS ×ˢ cellsT).filter fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2) ∈ offsetBox q
      pairs.toList.map fun p =>
        let P := Finset.univ.filter fun u => gridCell δ (s u) = p.1
        let Q := Finset.univ.filter fun v => gridCell δ (t v) = p.2
        let w := max 1 (Nat.ceil (α * dist (gridCenter δ p.1) (gridCenter δ p.2) +
          (2 : ℝ) ^ k / (2 * (q : ℝ))))
        ⟨P, Q, w, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩ := by
  rfl

theorem gridBicliqueInstanceOf_cliques (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).cliques =
      (List.range (gridNumScales nS nT q + 1)).flatMap
        (fun k => scaleBicliques s t (gridAlpha nS nT q C) q k) := by
  rfl

theorem gridBicliqueInstance_cliques (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstance hnS hnT s t q hq hC).cliques =
      (List.range (gridNumScales nS nT q + 1)).flatMap
        (fun k => scaleBicliques s t (gridAlpha nS nT q (twoApproxCost hnS hnT s t)) q k) := by
  rfl

theorem gridBicliqueInstanceOf_wE1 (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).wE1 = 1 := by rfl

theorem gridBicliqueInstanceOf_wE2 (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) (u : Fin nS) :
    (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).wE2 u =
      min (gridWMax nS nT q) (max 1 (Nat.ceil (gridAlpha nS nT q C * e2w u))) := by rfl

theorem gridBicliqueInstanceOf_wE3 (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) (v : Fin nT) :
    (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).wE3 v =
      min (gridWMax nS nT q) (max 1 (Nat.ceil (gridAlpha nS nT q C * e3w v))) := by rfl

theorem gridBicliqueInstance_wE1 (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstance hnS hnT s t q hq hC).wE1 = 1 := by rfl

theorem gridBicliqueInstance_wE2 (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) (u : Fin nS) :
    (gridBicliqueInstance hnS hnT s t q hq hC).wE2 u =
      min (gridWMax nS nT q)
        (max 1 (Nat.ceil (gridAlpha nS nT q (twoApproxCost hnS hnT s t) *
          nnIdxDist hnT t (s u)))) := by rfl

theorem gridBicliqueInstance_wE3 (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) (v : Fin nT) :
    (gridBicliqueInstance hnS hnT s t q hq hC).wE3 v =
      min (gridWMax nS nT q)
        (max 1 (Nat.ceil (gridAlpha nS nT q (twoApproxCost hnS hnT s t) *
          nnIdxDist hnS s (t v)))) := by rfl

private theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **Exact bi-clique cover size bound**:
`coverSize ≤ (24 q + 1)² · (nS + nT) · (⌊log₂(4 q (nS + nT))⌋ + 2) = O((1/ε²) n log(n/ε))`. -/
theorem gridBicliqueInstanceOf_coverSize_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).coverSize ≤
      (24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2) := by
  rw [BicliqueInstance.coverSize_eq]
  dsimp only [gridBicliqueInstanceOf]
  rw [sum_map_flatMap]
  have hle : ∀ x ∈ (List.range (gridNumScales nS nT q + 1)).map
      (fun k => ((scaleBicliques s t (gridAlpha nS nT q C) q k).map
        fun b => b.P.card + b.Q.card).sum),
      x ≤ (24 * q + 1) ^ 2 * (nS + nT) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact scaleBicliques_size_le s t _ q k
  have hsum := List.sum_le_length_nsmul _ ((24 * q + 1) ^ 2 * (nS + nT)) hle
  simp only [List.length_map, List.length_range, smul_eq_mul, gridNumScales] at hsum
  calc ((List.range (gridNumScales nS nT q + 1)).map
          (fun k => ((scaleBicliques s t (gridAlpha nS nT q C) q k).map
            fun b => b.P.card + b.Q.card).sum)).sum
      ≤ (Nat.log 2 (4 * q * (nS + nT)) + 1 + 1) * ((24 * q + 1) ^ 2 * (nS + nT)) := hsum
    _ = (24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2) := by ring

theorem gridBicliqueInstance_coverSize_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstance hnS hnT s t q hq hC).coverSize ≤
      (24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2) :=
  gridBicliqueInstanceOf_coverSize_le hnS hnT s t q hq _ hC _ _

private theorem nnIdxDist_left_le_reductionOptCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (u : Fin nS) :
    nnIdxDist hnT t (s u) ≤ reductionOptCost hnS hnT s t := by
  obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2mIdx_eq_optCost hnS hnT s t
  rw [← m2mIdxOptCost_eq_reductionOptCost, ← hcost]
  obtain ⟨v, hv⟩ := (isManyToManyIdx_iff.mp hMstar).1 u
  have hsingle : dist (s u) (t v) ≤ m2mIdxCost s t Mstar := by
    rw [m2mIdxCost_eq_sum]
    simpa using Finset.single_le_sum (f := fun e : Fin nS × Fin nT => dist (s e.1) (t e.2))
      (fun _ _ => dist_nonneg) hv
  exact (nnIdxDist_le_dist hnT t (s u) v).trans hsingle

private theorem nnIdxDist_right_le_reductionOptCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (v : Fin nT) :
    nnIdxDist hnS s (t v) ≤ reductionOptCost hnS hnT s t := by
  obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2mIdx_eq_optCost hnS hnT s t
  rw [← m2mIdxOptCost_eq_reductionOptCost, ← hcost]
  obtain ⟨u, hu⟩ := (isManyToManyIdx_iff.mp hMstar).2 v
  have hsingle : dist (s u) (t v) ≤ m2mIdxCost s t Mstar := by
    rw [m2mIdxCost_eq_sum]
    simpa using Finset.single_le_sum (f := fun e : Fin nS × Fin nT => dist (s e.1) (t e.2))
      (fun _ _ => dist_nonneg) hu
  rw [dist_comm] at hsingle
  exact (nnIdxDist_le_dist hnS s (t v) u).trans hsingle

/-- **Lower-bound soundness** for `gridBicliqueInstanceOf`: every edge's unscaled weight is at
least its true reduction cost. -/
theorem gridBicliqueInstanceOf_sound (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ)
    (hOPT : reductionOptCost hnS hnT s t ≤ C)
    (he2 : ∀ u, e2w u = nnIdxDist hnT t (s u))
    (he3 : ∀ v, e3w v = nnIdxDist hnS s (t v))
    {e : LeftV nS nT × RightV nS nT}
    (he : (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).graph e = true) :
    let α := gridAlpha nS nT q C
    reductionCost hnS hnT s t e ≤
      ((gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).cost e : ℝ) / α := by
  classical
  intro α
  have hα : 0 < α := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hnp : (0 : ℝ) < (nS + nT : ℕ) := by exact_mod_cast (by omega : 0 < nS + nT)
    exact div_pos (by positivity) hC
  rw [le_div_iff₀ hα, BicliqueInstance.cost_eq_natCost, Int.cast_natCast]
  rcases e with ⟨u | v, v' | u'⟩
  · obtain ⟨b, hb, hu, hv, hEq⟩ :=
      (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).exists_biclique_eq_natCost he
    rw [hEq]
    obtain ⟨k, _, hbk⟩ := List.mem_flatMap.mp hb
    simp only [scaleBicliques, List.mem_map] at hbk
    obtain ⟨p, _, rfl⟩ := hbk
    dsimp only at hu hv ⊢
    have hu_cell : gridCell (gridDelta α q k) (s u) = p.1 := (Finset.mem_filter.mp hu).2
    have hv_cell : gridCell (gridDelta α q k) (t v') = p.2 := (Finset.mem_filter.mp hv).2
    have hδ : 0 < gridDelta α q k := by
      have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      exact div_pos (by positivity) (by positivity)
    have h1 := dist_gridCenter_le hδ (s u)
    have h2 := dist_gridCenter_le hδ (t v')
    rw [hu_cell] at h1
    rw [hv_cell] at h2
    have htri : dist (s u) (t v') ≤
        dist (gridCenter (gridDelta α q k) p.1) (gridCenter (gridDelta α q k) p.2) +
        2 * gridDelta α q k := by
      have ht1 := dist_triangle (s u) (gridCenter (gridDelta α q k) p.1) (t v')
      have ht2 := dist_triangle (gridCenter (gridDelta α q k) p.1)
        (gridCenter (gridDelta α q k) p.2) (t v')
      rw [dist_comm (gridCenter (gridDelta α q k) p.2) (t v')] at ht2
      linarith
    have hαδ : α * (2 * gridDelta α q k) = (2 : ℝ) ^ k / (2 * (q : ℝ)) := by
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      simp only [gridDelta]
      field_simp [hα.ne', hq0]
      ring
    have hbound : dist (s u) (t v') * α ≤
        α * dist (gridCenter (gridDelta α q k) p.1) (gridCenter (gridDelta α q k) p.2) +
        (2 : ℝ) ^ k / (2 * (q : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left htri hα.le
      linarith
    have hceil : α * dist (gridCenter (gridDelta α q k) p.1) (gridCenter (gridDelta α q k) p.2) +
        (2 : ℝ) ^ k / (2 * (q : ℝ)) ≤
        (max 1 (Nat.ceil (α * dist (gridCenter (gridDelta α q k) p.1)
          (gridCenter (gridDelta α q k) p.2) + (2 : ℝ) ^ k / (2 * (q : ℝ)))) : ℝ) := by
      have hle1 : (Nat.ceil (α * dist (gridCenter (gridDelta α q k) p.1)
          (gridCenter (gridDelta α q k) p.2) + (2 : ℝ) ^ k / (2 * (q : ℝ))) : ℝ) ≤
          (max 1 (Nat.ceil (α * dist (gridCenter (gridDelta α q k) p.1)
            (gridCenter (gridDelta α q k) p.2) + (2 : ℝ) ^ k / (2 * (q : ℝ)))) : ℝ) := by
        exact_mod_cast le_max_right 1 _
      exact (Nat.le_ceil _).trans hle1
    simpa [reductionCost_inl_inl] using hbound.trans hceil
  · have hnn_le_C : nnIdxDist hnT t (s u) ≤ C :=
      (nnIdxDist_left_le_reductionOptCost hnS hnT s t u).trans hOPT
    have hαnn_le : α * nnIdxDist hnT t (s u) ≤ (gridWMax nS nT q : ℝ) := by
      have h1 : α * nnIdxDist hnT t (s u) ≤ α * C := mul_le_mul_of_nonneg_left hnn_le_C hα.le
      have h2 : α * C = 4 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) := by
        dsimp only [α, gridAlpha]; field_simp [hC.ne']
      simp only [gridWMax]
      push_cast at h2 ⊢
      have hqn : (0 : ℝ) ≤ (q : ℝ) * ((nS : ℝ) + (nT : ℝ)) := by positivity
      linarith
    have hmin_eq : min (gridWMax nS nT q) (max 1 (Nat.ceil (α * nnIdxDist hnT t (s u)))) =
        max 1 (Nat.ceil (α * nnIdxDist hnT t (s u))) :=
      min_eq_right (max_le (by simp [gridWMax]) (Nat.ceil_le.mpr hαnn_le))
    change reductionCost hnS hnT s t (Sum.inl u, Sum.inr u') * α ≤
      ((min (gridWMax nS nT q) (max 1 (Nat.ceil (α * e2w u))) : ℕ) : ℝ)
    rw [he2 u, reductionCost_inl_inr, hmin_eq]
    have hceil := Nat.le_ceil (α * nnIdxDist hnT t (s u))
    have hmax : (Nat.ceil (α * nnIdxDist hnT t (s u)) : ℝ) ≤
        ((max 1 (Nat.ceil (α * nnIdxDist hnT t (s u))) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith
  · have hnn_le_C : nnIdxDist hnS s (t v') ≤ C :=
      (nnIdxDist_right_le_reductionOptCost hnS hnT s t v').trans hOPT
    have hαnn_le : α * nnIdxDist hnS s (t v') ≤ (gridWMax nS nT q : ℝ) := by
      have h1 : α * nnIdxDist hnS s (t v') ≤ α * C := mul_le_mul_of_nonneg_left hnn_le_C hα.le
      have h2 : α * C = 4 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) := by
        dsimp only [α, gridAlpha]; field_simp [hC.ne']
      simp only [gridWMax]
      push_cast at h2 ⊢
      have hqn : (0 : ℝ) ≤ (q : ℝ) * ((nS : ℝ) + (nT : ℝ)) := by positivity
      linarith
    have hmin_eq : min (gridWMax nS nT q) (max 1 (Nat.ceil (α * nnIdxDist hnS s (t v')))) =
        max 1 (Nat.ceil (α * nnIdxDist hnS s (t v'))) :=
      min_eq_right (max_le (by simp [gridWMax]) (Nat.ceil_le.mpr hαnn_le))
    have hvv' : v = v' := (reductionGraph_inr_inl nS nT v v').mp
      ((gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).graph_imp_reductionGraph he)
    subst hvv'
    change reductionCost hnS hnT s t (Sum.inr v, Sum.inl v) * α ≤
      ((min (gridWMax nS nT q) (max 1 (Nat.ceil (α * e3w v))) : ℕ) : ℝ)
    rw [he3 v, reductionCost_inr_inl, hmin_eq]
    have hceil := Nat.le_ceil (α * nnIdxDist hnS s (t v))
    have hmax : (Nat.ceil (α * nnIdxDist hnS s (t v)) : ℝ) ≤
        ((max 1 (Nat.ceil (α * nnIdxDist hnS s (t v))) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith
  · simp [BicliqueInstance.natCost, gridBicliqueInstanceOf]

/-- **Lower-bound soundness**: for every edge `e` of `gridBicliqueInstance`, its unscaled weight
`(inst.cost e : ℝ) / α` is at least the true reduction cost `reductionCost e` (never
underestimates true distances in `I`). -/
theorem gridBicliqueInstance_sound (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t)
    {e : LeftV nS nT × RightV nS nT}
    (he : (gridBicliqueInstance hnS hnT s t q hq hC).graph e = true) :
    let α := gridAlpha nS nT q (twoApproxCost hnS hnT s t)
    reductionCost hnS hnT s t e ≤
      ((gridBicliqueInstance hnS hnT s t q hq hC).cost e : ℝ) / α :=
  gridBicliqueInstanceOf_sound hnS hnT s t q hq (twoApproxCost hnS hnT s t) hC _ _
    (twoApproxCost_bounds hnS hnT s t).1 (fun _ => rfl) (fun _ => rfl) he

/-- **Approximation guarantee on `gridBicliqueInstanceOf`**: for any `C > 0` with
`OPT ≤ C ≤ 2 * OPT` and exact nearest-neighbor weights `e2w, e3w`, every minimum-cost perfect
matching of `gridBicliqueInstanceOf` is a `(1 + 2 / q)`-approximate perfect matching of `I`. -/
theorem gridBicliqueInstanceOf_approx_opt (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ)
    (hOPT_le : reductionOptCost hnS hnT s t ≤ C)
    (hC_le : C ≤ 2 * reductionOptCost hnS hnT s t)
    (he2 : ∀ u, e2w u = nnIdxDist hnT t (s u))
    (he3 : ∀ v, e3w v = nnIdxDist hnS s (t v)) :
    let inst := gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w
    let α := gridAlpha nS nT q C
    (∃ Mstar, IsPerfectMatching inst.graph Mstar ∧
      ((matchingCost inst.cost Mstar : ℤ) : ℝ) / α ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) ∧
    (∀ M, IsMinCostPerfectMatching inst.graph inst.cost M →
      IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) := by
  classical
  intro inst α
  set OPT := reductionOptCost hnS hnT s t
  have hα : 0 < α := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hnp : (0 : ℝ) < (nS + nT : ℕ) := by exact_mod_cast (by omega : 0 < nS + nT)
    exact div_pos (by positivity) hC
  have hαC : α * C = 4 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) := by
    dsimp only [α, gridAlpha]; field_simp [hC.ne']
  have hedge_approx : ∀ e : LeftV nS nT × RightV nS nT,
      reductionGraph nS nT e = true →
      reductionCost hnS hnT s t e ≤ C →
      inst.graph e = true ∧
        (inst.natCost e : ℝ) ≤ (1 + 1 / (q : ℝ)) * (α * reductionCost hnS hnT s t e) + 2 := by
    intro e hG heC
    rcases e with ⟨u | v, v' | u'⟩
    · rw [reductionCost_inl_inl] at heC ⊢
      set d := dist (s u) (t v')
      have hd_nn : 0 ≤ d := dist_nonneg
      have hαd_le : α * d ≤ 4 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) := by
        calc α * d ≤ α * C := mul_le_mul_of_nonneg_left heC hα.le
          _ = 4 * (q : ℝ) * ((nS + nT : ℕ) : ℝ) := hαC
      let k : ℕ := if α * d < 1 then 0 else Nat.log 2 ⌊α * d⌋₊
      have hk_le : k ≤ gridNumScales nS nT q := by
        simp only [k]
        split_ifs with hlt
        · exact Nat.zero_le _
        · have hfl_le : ⌊α * d⌋₊ ≤ 4 * q * (nS + nT) := by
            exact Nat.floor_le_of_le (by exact_mod_cast hαd_le)
          exact (Nat.log_mono_right hfl_le).trans (Nat.le_succ _)
      have h2k_upper : α * d ≤ 2 * (2 : ℝ) ^ k := by
        simp only [k]
        split_ifs with hlt
        · simp; linarith
        · push Not at hlt
          have hfl_pos : 0 < ⌊α * d⌋₊ := Nat.floor_pos.mpr hlt
          have hlt2 : ⌊α * d⌋₊ < 2 ^ (Nat.log 2 ⌊α * d⌋₊ + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          have hlt2' : (⌊α * d⌋₊ : ℝ) + 1 ≤ (2 ^ (Nat.log 2 ⌊α * d⌋₊ + 1) : ℕ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt2
          have hfl_lt := Nat.lt_floor_add_one (α * d)
          rw [pow_succ'] at hlt2'
          push_cast at hlt2'
          linarith
      have h2k_lower : (2 : ℝ) ^ k ≤ max 1 (α * d) := by
        simp only [k]
        split_ifs with hlt
        · simp
        · push Not at hlt
          have hfl_ne : ⌊α * d⌋₊ ≠ 0 := (Nat.floor_pos.mpr hlt).ne'
          have hpow := Nat.pow_log_le_self 2 hfl_ne
          have hpow' : ((2 : ℝ) ^ Nat.log 2 ⌊α * d⌋₊) ≤ (⌊α * d⌋₊ : ℝ) := by exact_mod_cast hpow
          exact (hpow'.trans (Nat.floor_le (by positivity))).trans (le_max_right _ _)
      let δ := gridDelta α q k
      have hδ : 0 < δ := by
        have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        exact div_pos (by positivity) (by positivity)
      have hd_le_8qδ : d ≤ ((8 * q : ℕ) : ℝ) * δ := by
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hmul : α * d ≤ α * (((8 * q : ℕ) : ℝ) * δ) := by
          calc α * d ≤ 2 * (2 : ℝ) ^ k := h2k_upper
            _ = α * (((8 * q : ℕ) : ℝ) * δ) := by
              simp only [δ, gridDelta]; push_cast; field_simp [hα.ne', hq0]; ring
        exact le_of_mul_le_mul_left hmul hα
      have hbox_raw := abs_sub_gridCell_le hδ hd_le_8qδ
      have hbox : ((gridCell δ (s u)).1 - (gridCell δ (t v')).1,
          (gridCell δ (s u)).2 - (gridCell δ (t v')).2) ∈ offsetBox q := by
        rw [mem_offsetBox_iff]
        exact ⟨hbox_raw.1.trans (by push_cast; omega), hbox_raw.2.trans (by push_cast; omega)⟩
      have hmem_pair : (gridCell δ (s u), gridCell δ (t v')) ∈
          ((Finset.univ.image fun a : Fin nS => gridCell δ (s a)) ×ˢ
            (Finset.univ.image fun b : Fin nT => gridCell δ (t b))).filter
            fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2) ∈ offsetBox q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hbox⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ v')
      let b0 : Biclique nS nT :=
        ⟨Finset.univ.filter fun a => gridCell δ (s a) = gridCell δ (s u),
         Finset.univ.filter fun b => gridCell δ (t b) = gridCell δ (t v'),
         max 1 (Nat.ceil (α * dist (gridCenter δ (gridCell δ (s u)))
           (gridCenter δ (gridCell δ (t v'))) + (2 : ℝ) ^ k / (2 * (q : ℝ)))),
         lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
      have hb0_mem : b0 ∈ inst.cliques := by
        refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
        simp only [scaleBicliques, List.mem_map]
        exact ⟨(gridCell δ (s u), gridCell δ (t v')), Finset.mem_toList.mpr hmem_pair, rfl⟩
      have hu_b0 : u ∈ b0.P := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
      have hv_b0 : v' ∈ b0.Q := Finset.mem_filter.mpr ⟨Finset.mem_univ v', rfl⟩
      refine ⟨(inst.graph_inl_inl u v').mpr ⟨b0, hb0_mem, hu_b0, hv_b0⟩, ?_⟩
      have hcost_le : (inst.natCost (Sum.inl u, Sum.inl v') : ℝ) ≤ (b0.weight : ℝ) := by
        exact_mod_cast inst.natCost_inl_inl_le hb0_mem hu_b0 hv_b0
      have htri_c : dist (gridCenter δ (gridCell δ (s u))) (gridCenter δ (gridCell δ (t v'))) ≤
          d + 2 * δ := by
        have ht1 := dist_triangle (gridCenter δ (gridCell δ (s u))) (s u) (t v')
        have ht2 := dist_triangle (gridCenter δ (gridCell δ (s u))) (t v')
          (gridCenter δ (gridCell δ (t v')))
        have h1 := dist_gridCenter_le hδ (s u)
        have h2 := dist_gridCenter_le hδ (t v')
        rw [dist_comm] at h1
        linarith
      have hαδ : α * (2 * δ) = (2 : ℝ) ^ k / (2 * (q : ℝ)) := by
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        simp only [δ, gridDelta]; field_simp [hα.ne', hq0]; ring
      have harg_le : α * dist (gridCenter δ (gridCell δ (s u)))
          (gridCenter δ (gridCell δ (t v'))) + (2 : ℝ) ^ k / (2 * (q : ℝ)) ≤
          α * d + (2 : ℝ) ^ k / (q : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left htri_c hα.le
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hsum : (2 : ℝ) ^ k / (2 * (q : ℝ)) + (2 : ℝ) ^ k / (2 * (q : ℝ)) =
            (2 : ℝ) ^ k / (q : ℝ) := by field_simp [hq0]; ring
        linarith
      have h2kq_le : (2 : ℝ) ^ k / (q : ℝ) ≤ (1 / (q : ℝ)) * (α * d) + 1 := by
        have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have h1q : 1 / (q : ℝ) ≤ 1 := by
          rw [div_le_one hqp]; exact_mod_cast hq
        rcases le_total 1 (α * d) with hge | hle
        · have hlow : (2 : ℝ) ^ k ≤ α * d := by rwa [max_eq_right hge] at h2k_lower
          have hd' : (2 : ℝ) ^ k / (q : ℝ) ≤ (α * d) / (q : ℝ) :=
            div_le_div_of_nonneg_right hlow hqp.le
          have heq : (α * d) / (q : ℝ) = (1 / (q : ℝ)) * (α * d) := by ring
          linarith
        · have hlow : (2 : ℝ) ^ k ≤ 1 := by rwa [max_eq_left hle] at h2k_lower
          have hd' : (2 : ℝ) ^ k / (q : ℝ) ≤ 1 / (q : ℝ) :=
            div_le_div_of_nonneg_right hlow hqp.le
          have hnn : 0 ≤ (1 / (q : ℝ)) * (α * d) := by positivity
          linarith
      have hceil_lt : (Nat.ceil (α * dist (gridCenter δ (gridCell δ (s u)))
          (gridCenter δ (gridCell δ (t v'))) + (2 : ℝ) ^ k / (2 * (q : ℝ))) : ℝ) ≤
          α * dist (gridCenter δ (gridCell δ (s u))) (gridCenter δ (gridCell δ (t v'))) +
            (2 : ℝ) ^ k / (2 * (q : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hb0_le : (b0.weight : ℝ) ≤ (1 + 1 / (q : ℝ)) * (α * d) + 2 := by
        dsimp only [b0]
        rw [Nat.cast_max, Nat.cast_one]
        refine max_le ?_ (by linarith)
        have hnn : 0 ≤ (1 + 1 / (q : ℝ)) * (α * d) := by positivity
        linarith
      exact hcost_le.trans hb0_le
    · have hu : u = u' := (reductionGraph_inl_inr nS nT u u').mp hG
      refine ⟨(inst.graph_inl_inr u u').mpr hu, ?_⟩
      have h1 : (inst.natCost (Sum.inl u, Sum.inr u') : ℝ) ≤
          ((max 1 (Nat.ceil (α * e2w u)) : ℕ) : ℝ) := by
        exact_mod_cast min_le_right _ _
      rw [he2 u, Nat.cast_max, Nat.cast_one] at h1
      have hceil := (Nat.ceil_lt_add_one (mul_nonneg hα.le (nnIdxDist_nonneg hnT t (s u)))).le
      have hnn : 0 ≤ (1 / (q : ℝ)) * (α * nnIdxDist hnT t (s u)) := by
        have := nnIdxDist_nonneg hnT t (s u); positivity
      have h2 : max 1 (Nat.ceil (α * nnIdxDist hnT t (s u)) : ℝ) ≤
          (1 + 1 / (q : ℝ)) * (α * nnIdxDist hnT t (s u)) + 2 :=
        max_le (by linarith [mul_nonneg hα.le (nnIdxDist_nonneg hnT t (s u))]) (by linarith)
      simpa [reductionCost_inl_inr] using h1.trans h2
    · have hv : v = v' := (reductionGraph_inr_inl nS nT v v').mp hG
      subst hv
      refine ⟨(inst.graph_inr_inl v v).mpr rfl, ?_⟩
      have h1 : (inst.natCost (Sum.inr v, Sum.inl v) : ℝ) ≤
          ((max 1 (Nat.ceil (α * e3w v)) : ℕ) : ℝ) := by
        exact_mod_cast min_le_right _ _
      rw [he3 v, Nat.cast_max, Nat.cast_one] at h1
      have hceil := (Nat.ceil_lt_add_one (mul_nonneg hα.le (nnIdxDist_nonneg hnS s (t v)))).le
      have hnn : 0 ≤ (1 / (q : ℝ)) * (α * nnIdxDist hnS s (t v)) := by
        have := nnIdxDist_nonneg hnS s (t v); positivity
      have h2 : max 1 (Nat.ceil (α * nnIdxDist hnS s (t v)) : ℝ) ≤
          (1 + 1 / (q : ℝ)) * (α * nnIdxDist hnS s (t v)) + 2 :=
        max_le (by linarith [mul_nonneg hα.le (nnIdxDist_nonneg hnS s (t v))]) (by linarith)
      simpa [reductionCost_inr_inl] using h1.trans h2
    · refine ⟨inst.graph_inr_inr v u', ?_⟩
      simp [inst, gridBicliqueInstanceOf, BicliqueInstance.natCost]
  obtain ⟨Mstar, hMstar_perf, hMstar_cost⟩ :=
    exists_perfectMatching_eq_reductionOptCost hnS hnT s t
  have hMstar_edge : ∀ e ∈ Mstar,
      inst.graph e = true ∧
        (inst.natCost e : ℝ) ≤ (1 + 1 / (q : ℝ)) * (α * reductionCost hnS hnT s t e) + 2 := by
    intro e he
    have he_le : reductionCost hnS hnT s t e ≤ C := by
      have hle : reductionCost hnS hnT s t e ≤ matchingCost (reductionCost hnS hnT s t) Mstar := by
        rw [matchingCost]
        exact Finset.single_le_sum (fun x _ => reductionCost_nonneg hnS hnT s t x) he
      linarith [hOPT_le]
    exact hedge_approx e (hMstar_perf.1.1 e he) he_le
  have hMstar_inst : IsPerfectMatching inst.graph Mstar :=
    ⟨⟨fun e he => (hMstar_edge e he).1, hMstar_perf.1.2.1, hMstar_perf.1.2.2⟩,
      hMstar_perf.2.1, hMstar_perf.2.2⟩
  have hcard : Mstar.card = nS + nT := by
    have h1 := card_matchedLeft hMstar_perf.1
    rw [hMstar_perf.2.1, Finset.card_univ, card_leftV] at h1
    exact h1.symm
  have hMstar_bound : ((matchingCost inst.cost Mstar : ℤ) : ℝ) / α ≤
      (1 + 2 / (q : ℝ)) * OPT := by
    rw [div_le_iff₀ hα]
    have hcast : ((matchingCost inst.cost Mstar : ℤ) : ℝ) =
        ∑ e ∈ Mstar, (inst.natCost e : ℝ) := by
      simp [matchingCost, BicliqueInstance.cost_eq_natCost]
    rw [hcast]
    calc ∑ e ∈ Mstar, (inst.natCost e : ℝ)
        ≤ ∑ e ∈ Mstar, ((1 + 1 / (q : ℝ)) * (α * reductionCost hnS hnT s t e) + 2) :=
          Finset.sum_le_sum fun e he => (hMstar_edge e he).2
      _ = (1 + 1 / (q : ℝ)) * (α * matchingCost (reductionCost hnS hnT s t) Mstar) +
            2 * (Mstar.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, matchingCost,
            Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (1 + 1 / (q : ℝ)) * (α * OPT) + 2 * ((nS + nT : ℕ) : ℝ) := by
          rw [hMstar_cost, hcard]
      _ ≤ (1 + 2 / (q : ℝ)) * OPT * α := by
          have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
          have h2n : 2 * ((nS + nT : ℕ) : ℝ) = (1 / (2 * (q : ℝ))) * (α * C) := by
            rw [hαC]; field_simp [hq0]; ring
          have hC_le' : (1 / (2 * (q : ℝ))) * (α * C) ≤ (1 / (q : ℝ)) * (α * OPT) := by
            have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
            have h1 : α * C ≤ α * (2 * OPT) := mul_le_mul_of_nonneg_left hC_le hα.le
            have h2 : (1 / (2 * (q : ℝ))) * (α * (2 * OPT)) = (1 / (q : ℝ)) * (α * OPT) := by
              field_simp [hq0]
            calc (1 / (2 * (q : ℝ))) * (α * C)
                ≤ (1 / (2 * (q : ℝ))) * (α * (2 * OPT)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (1 / (q : ℝ)) * (α * OPT) := h2
          have halg : (1 + 1 / (q : ℝ)) * (α * OPT) + (1 / (q : ℝ)) * (α * OPT) =
              (1 + 2 / (q : ℝ)) * OPT * α := by ring
          linarith
  refine ⟨⟨Mstar, hMstar_inst, hMstar_bound⟩, fun M hM => ?_⟩
  have hM_red : IsPerfectMatching (reductionGraph nS nT) M :=
    ⟨⟨fun e he => inst.graph_imp_reductionGraph (hM.1.1.1 e he), hM.1.1.2.1, hM.1.1.2.2⟩,
      hM.1.2.1, hM.1.2.2⟩
  refine ⟨hM_red, ?_⟩
  have hsound : matchingCost (reductionCost hnS hnT s t) M ≤
      ((matchingCost inst.cost M : ℤ) : ℝ) / α := by
    rw [matchingCost, matchingCost]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun e he =>
      gridBicliqueInstanceOf_sound hnS hnT s t q hq C hC e2w e3w hOPT_le he2 he3 (hM.1.1.1 e he)
  have hopt_le : ((matchingCost inst.cost M : ℤ) : ℝ) / α ≤
      ((matchingCost inst.cost Mstar : ℤ) : ℝ) / α := by
    apply div_le_div_of_nonneg_right _ hα.le
    exact_mod_cast hM.2 Mstar hMstar_inst
  exact hsound.trans (hopt_le.trans hMstar_bound)

/-- **Approximation guarantee on `gridBicliqueInstance`**: any optimal perfect matching `M*` of
`I` is a valid perfect matching of `gridBicliqueInstance` with unscaled cost at most
`(1 + 2 / q) * OPT`, and consequently **every** minimum-cost perfect matching `M` of
`gridBicliqueInstance` is a `(1 + 2 / q)`-approximate perfect matching of `I`! -/
theorem gridBicliqueInstance_approx_opt (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    let inst := gridBicliqueInstance hnS hnT s t q hq hC
    let α := gridAlpha nS nT q (twoApproxCost hnS hnT s t)
    (∃ Mstar, IsPerfectMatching inst.graph Mstar ∧
      ((matchingCost inst.cost Mstar : ℤ) : ℝ) / α ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) ∧
    (∀ M, IsMinCostPerfectMatching inst.graph inst.cost M →
      IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) :=
  gridBicliqueInstanceOf_approx_opt hnS hnT s t q hq (twoApproxCost hnS hnT s t) hC _ _
    (twoApproxCost_bounds hnS hnT s t).1 (twoApproxCost_bounds hnS hnT s t).2
    (fun _ => rfl) (fun _ => rfl)

end DyadicGridCover

end Papers.arxiv_2109_07524
