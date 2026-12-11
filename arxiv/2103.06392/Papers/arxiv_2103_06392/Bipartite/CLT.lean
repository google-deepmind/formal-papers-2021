/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Bipartite.Consistency
public import Papers.arxiv_2103_06392.Bipartite.FallbackAggregate
public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.GaussianCDF
public import Papers.arxiv_2103_06392.Bipartite.Ross
public import Papers.arxiv_2103_06392.Core.Design.SaturationDesign
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Papers.arxiv_2103_06392.Causalean.Stat.FiniteDesign.ProductMeasure

/-
Thm 4.3 (asymptotic normality of ERL), by the paper's route through Lemma A.4.

Setting: a sequence of bipartite experiments indexed by `n : ℕ`, each run under an independent
cluster design with treatment probability `pₙ`, with linear responses. Hypotheses (the paper's):
- Assumption 1: `|yᵢ(z)| ≤ M` for a constant `M`;
- Assumption 2: `pₙ(1 − pₙ) ≥ q > 0` and cluster sizes `≤ κ` (constants);
- Assumption 3: `n · Var τ̂ ≥ c > 0` eventually;
- growth: `d_div⁴ d_out¹⁰ / n → 0`, where `d_div`, `d_out` bound the diversion and outcome
  degrees of experiment `n` (they may grow with `n`).

Proof (App. A.3). The errors `eᵢ = τ̂ᵢ − βᵢ` read only the clusters incident to `i`, so under the
independent cluster design they have dependency neighbourhoods `Nᵢ = {k : i and k share a
cluster}` (`BGraph.dep`) in PaperLib's pair sense (`isPairDependencyNeighborhood_dep`, from the
block dependency graph `Saturation.isStrongDependencyGraph_blockGraph`), of size at most
`κ d_div d_out` (Lemma A.1, `card_dep_le`). With `|eᵢ| ≤ K = M(2 + d_out/(p(1−p)))` (Lemma A.3,
`abs_tauI_sub_le`), Lemma A.4 (`ross_wasserstein_le`) gives the paper's display
(`erl_wasserstein`):
`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) ≤ D²K³/(σ³ n²) + √(28/π) D^{3/2} K²/(σ² n^{3/2})`
with `D = κ d_div d_out` and `σ = √Var τ̂` (`rossErr`). Under Assumption 3 the two terms are at
most `√(D⁴K⁶/(c³ n))` and `√((28/π) D³K⁴/(c² n))`, both `O(√(d_div⁴ d_out¹⁰/n))`
(`erl_wasserstein_tendsto`); PaperLib's smoothing bound `|F(s) − Φ(s)| ≤ 2√d_W` then gives
convergence in distribution (`erl_clt`). The paper's display is for `(τ − τ̂)/√Var τ̂`; the
standard normal is symmetric, so the two Wasserstein distances agree, and we state it for
`(τ̂ − τ)/√Var τ̂`.

`erl_wasserstein_var_floor` is the remark after Thm 4.3: with `Var xᵢ ≥ v > 0`, `K` is constant
and `d_div⁴ d_out⁴ = o(n)` suffices.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace Bipartite

section Single

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

/-- The [clusters incident to outcome unit `i`](goal): those with `sᵢC ≠ 0`. -/
@[expose] noncomputable def BGraph.supp (G : BGraph O D) (clus : D → C) (i : O) : Finset C :=
  univ.filter fun c => G.s clus i c ≠ 0

omit [DecidableEq O] [DecidableEq D] in
lemma BGraph.mem_dep_iff (G : BGraph O D) (clus : D → C) (i k : O) :
    k ∈ G.dep clus i ↔ ∃ c, G.s clus i c ≠ 0 ∧ G.s clus k c ≠ 0 := by
  classical
  unfold BGraph.dep
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨c, left_ne_zero_of_mul hc, right_ne_zero_of_mul hc⟩
  · rintro ⟨c, hi, hk⟩ h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      mul_nonneg (G.s_nonneg clus i c) (G.s_nonneg clus k c)).1 h0 c (Finset.mem_univ c)
    exact mul_ne_zero hi hk this

omit [DecidableEq O] [DecidableEq D] in
lemma BGraph.dep_symm (G : BGraph O D) (clus : D → C) (i k : O) :
    k ∈ G.dep clus i ↔ i ∈ G.dep clus k := by
  classical
  simp only [BGraph.mem_dep_iff]
  constructor <;> rintro ⟨c, h1, h2⟩ <;> exact ⟨c, h2, h1⟩

omit [DecidableEq O] [DecidableEq D] [Fintype C] in
lemma BGraph.exists_s_ne_zero [Finite C] (G : BGraph O D) (clus : D → C) (i : O) :
    ∃ c, G.s clus i c ≠ 0 := by
  have := Fintype.ofFinite C
  classical
  by_contra h
  push Not at h
  have := G.sum_s clus i
  simp [h] at this

omit [DecidableEq O] [DecidableEq D] in
lemma BGraph.self_mem_dep (G : BGraph O D) (clus : D → C) (i : O) : i ∈ G.dep clus i := by
  classical
  obtain ⟨c, hc⟩ := G.exists_s_ne_zero clus i
  exact (G.mem_dep_iff clus i i).2 ⟨c, hc, hc⟩

omit [DecidableEq O] [DecidableEq D] in
lemma BGraph.disjoint_supp (G : BGraph O D) (clus : D → C) {i k : O} (h : k ∉ G.dep clus i) :
    Disjoint (G.supp clus i) (G.supp clus k) := by
  classical
  rw [Finset.disjoint_left]
  intro c hi hk
  exact h ((G.mem_dep_iff clus i k).2 ⟨c, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hk).2⟩)

omit [DecidableEq O] [DecidableEq D] in
/-- Every outcome unit has out-degree at least one (its weights sum to one). -/
lemma BGraph.one_le_outdeg (G : BGraph O D) (i : O) : 1 ≤ G.outdeg i := by
  classical
  have hne : (univ.filter fun j => G.w i j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have := G.row_sum i
    rw [Finset.sum_eq_zero fun j _ => not_not.1 (h (Finset.mem_univ j))] at this
    norm_num at this
  exact hne.card_pos

omit [DecidableEq O] [DecidableEq D] in
/-- If there is an outcome unit, some diversion unit has diversion degree at least one. -/
lemma BGraph.one_le_divdeg (G : BGraph O D) (i : O) : ∃ j, 1 ≤ G.divdeg j := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (G.one_le_outdeg i)
  refine ⟨j, Finset.card_pos.2 ⟨i, ?_⟩⟩
  simpa using (Finset.mem_filter.1 hj).2

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [DecidableEq O] [DecidableEq D] in
/-- **Pair statistics on cluster-disjoint pairs are uncorrelated.** If each `F i j` is a function
of `(xᵢ, xⱼ)`, then `Cov(F i j, F k l) = 0` unless one of `k, l` shares a cluster with one of
`i, j`. -/
theorem Cov_pair_zero (G : BGraph O D) (clus : D → C) (F : O → O → (C → Bool) → ℝ)
    (hF : ∀ i j zc zc', G.xc clus i zc = G.xc clus i zc' → G.xc clus j zc = G.xc clus j zc' →
      F i j zc = F i j zc')
    (i j k l : O)
    (h : ¬ (k ∈ G.dep clus i ∨ l ∈ G.dep clus i ∨ k ∈ G.dep clus j ∨ l ∈ G.dep clus j)) :
    (cdesign p hp0 hp1).Cov (F i j) (F k l) = 0 := by
  classical
  push Not at h
  obtain ⟨hik, hil, hjk, hjl⟩ := h
  refine FiniteDesign.Cov_prod_disjoint_zero _ (G.supp clus i ∪ G.supp clus j)
    (G.supp clus k ∪ G.supp clus l) ?_ _ _ ?_ ?_
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨G.disjoint_supp clus hik, G.disjoint_supp clus hil⟩,
      G.disjoint_supp clus hjk, G.disjoint_supp clus hjl⟩
  · intro w w' hw
    exact hF i j w w' (xc_dep G clus i w w' fun c hc => hw c (Finset.mem_union_left _ hc))
      (xc_dep G clus j w w' fun c hc => hw c (Finset.mem_union_right _ hc))
  · intro w w' hw
    exact hF k l w w' (xc_dep G clus k w w' fun c hc => hw c (Finset.mem_union_left _ hc))
      (xc_dep G clus l w w' fun c hc => hw c (Finset.mem_union_right _ hc))

omit [DecidableEq O] [DecidableEq D] in
/-- **Variance of a sum of local pair statistics (cluster design).** If `F i j` is a function of
`(xᵢ, xⱼ)`, vanishes unless `i` and `j` share a cluster, and is bounded by `L` there, then
`Var(∑ᵢ∑ⱼ F i j) ≤ 8 L² m³ n` with `m = κ d_div d_out` (the dependency degree). -/
theorem Var_pair_sum_le (G : BGraph O D) (clus : D → C) (F : O → O → (C → Bool) → ℝ)
    (hF : ∀ i j zc zc', G.xc clus i zc = G.xc clus i zc' → G.xc clus j zc = G.xc clus j zc' →
      F i j zc = F i j zc')
    (L : ℝ) (hL : 0 ≤ L) (hbound : ∀ i j, j ∈ G.dep clus i → ∀ z, |F i j z| ≤ L)
    (hvanish : ∀ i j, j ∉ G.dep clus i → F i j = fun _ => 0)
    (κ dD dO : ℕ) (hκ : ∀ c, (univ.filter fun j => clus j = c).card ≤ κ)
    (hD : ∀ j, G.divdeg j ≤ dD) (hO : ∀ i, G.outdeg i ≤ dO) :
    (cdesign p hp0 hp1).Var (fun z => ∑ i, ∑ j, F i j z) ≤
      8 * L ^ 2 * (((κ * dD * dO : ℕ) : ℝ) ^ 3 * (Fintype.card O : ℝ)) := by
  classical
  classical
  refine FiniteDesign.var_edge_sum_le (cdesign p hp0 hp1) F (fun i j => j ∈ G.dep clus i) hL
    hbound (fun i j h => (G.dep_symm clus i j).1 h) (m := κ * dD * dO) (fun i => ?_) hvanish
    (fun i j k l h => Cov_pair_zero p hp0 hp1 G clus F hF i j k l h)
  have : (univ.filter fun j => j ∈ G.dep clus i) = G.dep clus i := by
    ext j; simp
  rw [this]
  exact card_dep_le G clus κ dD dO hκ hD hO i

omit [DecidableEq O] [DecidableEq D] [DecidableEq C] in
/-- `|xᵢ − E xᵢ| ≤ 1`. -/
lemma abs_x_sub_E_le {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω) (x : Ω → ℝ)
    (h0 : ∀ z, 0 ≤ x z) (h1 : ∀ z, x z ≤ 1) (z : Ω) : |x z - P.E x| ≤ 1 := by
  have hE0 : 0 ≤ P.E x := P.E_nonneg h0
  have hE1 : P.E x ≤ 1 := P.E_le_one h1
  rw [abs_le]
  constructor <;> linarith [h0 z, h1 z]

omit [DecidableEq O] [DecidableEq D] [DecidableEq C] [Fintype C] in
/-- Under linear responses with `|y| ≤ M`, the slope satisfies `|βᵢ| ≤ 2M`
(`βᵢ = yᵢ(all treated) − yᵢ(none treated)`). -/
lemma abs_beta_le [Finite C] (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (M : ℝ)
    (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M) (i : O) : |β i| ≤ 2 * M := by
  have := Fintype.ofFinite C
  classical
  have h1 := hM i (fun _ => true)
  have h0 := hM i (fun _ => false)
  have hx1 : G.xc clus i (fun _ => true) = 1 := G.x_allTrue i
  have hx0 : G.xc clus i (fun _ => false) = 0 := G.x_allFalse i
  simp only [linY, hx1, hx0, mul_one, mul_zero, add_zero] at h1 h0
  calc |β i| = |(α i + β i) - α i| := by ring_nf
    _ ≤ |α i + β i| + |α i| := abs_sub _ _
    _ ≤ 2 * M := by linarith

omit [DecidableEq O] [DecidableEq D] in
/-- **Summand bound (App. A).** Under the cluster design with `0 < p < 1`, `|y| ≤ M` and
outcome degrees `≤ d_out`: `|τ̂ᵢ − βᵢ| ≤ M (2 + d_out/(p(1−p)))`. -/
theorem abs_tauI_sub_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (i : O) (z : C → Bool) :
    |tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i z - β i| ≤
      M * (2 + dO / (p * (1 - p))) := by
  classical
  set P := cdesign (C := C) p hp0 hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hV := Var_xc_pos p hp0 hp1 hp0' hp1' G clus i
  have hVge := Var_xc_ge p hp0 hp1 G clus i
  have hdeg : (0 : ℝ) < G.outdeg i := by exact_mod_cast G.one_le_outdeg i
  have hdO : (G.outdeg i : ℝ) ≤ dO := by exact_mod_cast hO i
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM i z)
  have hx := abs_x_sub_E_le P (G.xc clus i) (fun z => (G.x_mem_Icc i _).1)
    (fun z => (G.x_mem_Icc i _).2) z
  -- `|τ̂ᵢ| ≤ M / Var xᵢ ≤ M d_out/(p(1−p))`.
  have hinv : 1 / P.Var (G.xc clus i) ≤ dO / (p * (1 - p)) := by
    rw [div_le_div_iff₀ hV hpq, one_mul]
    rw [div_le_iff₀ hdeg] at hVge
    nlinarith
  have htau : |tauI P (G.xc clus) (linY (G.xc clus) α β) i z| ≤ M * (dO / (p * (1 - p))) := by
    unfold tauI
    rw [abs_div, abs_mul, abs_of_pos hV]
    calc |linY (G.xc clus) α β i z| * |G.xc clus i z - P.E (G.xc clus i)| / P.Var (G.xc clus i)
        ≤ M * 1 / P.Var (G.xc clus i) := by
          gcongr
          · exact hM i z
      _ = M * (1 / P.Var (G.xc clus i)) := by ring
      _ ≤ M * (dO / (p * (1 - p))) := mul_le_mul_of_nonneg_left hinv hM0
  have hβ := abs_beta_le G clus α β M hM i
  calc _ ≤ |tauI P (G.xc clus) (linY (G.xc clus) α β) i z| + |β i| := abs_sub _ _
    _ ≤ M * (dO / (p * (1 - p))) + 2 * M := add_le_add htau hβ
    _ = M * (2 + dO / (p * (1 - p))) := by ring

omit [DecidableEq O] [Fintype O] in
/-- `τ̂ᵢ` depends on the assignment only through `xᵢ`. -/
lemma tauI_congr {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β : O → ℝ)
    (i : O) (z z' : Ω) (h : X i z = X i z') :
    tauI P X (linY X α β) i z = tauI P X (linY X α β) i z' := by
  classical
  simp only [tauI, linY, h]


omit [DecidableEq O] [DecidableEq D] in
/-- **Dependency neighbourhoods of the errors.** If [each `eᵢ` reads only the clusters incident
to `i`](hyp:he), then under the independent cluster design [the sets `Nᵢ = BGraph.dep` are
dependency neighbourhoods of `(eᵢ)` in PaperLib's pair sense](goal): each `eᵢ`, and each pair
`(eᵢ, eⱼ)`, is independent of the variables outside the neighbourhoods. -/
theorem isPairDependencyNeighborhood_dep (G : BGraph O D) (clus : D → C)
    (e : O → (C → Bool) → ℝ)
    (he : ∀ i, NetworkInterference.Saturation.ReadsOnly (G.supp clus i) (e i)) :
    ProbabilityTheory.IsPairDependencyNeighborhood (G.dep clus) e
      (cdesign p hp0 hp1).toMeasure := by
  classical
  have hG := NetworkInterference.Saturation.isStrongDependencyGraph_blockGraph
    (fun _ : C => coinDesign p hp0 hp1) (G.supp clus) e he
  refine hG.isPairDependencyNeighborhood_of_adj (G.self_mem_dep clus) (G.dep_symm clus)
    (fun i j hij => ?_) (φ := fun _ => id) (fun _ => measurable_id)
  by_contra hj
  exact ((NetworkInterference.Saturation.blockGraph_adj _).1 hij).2 (G.disjoint_supp clus hj)

omit [DecidableEq O] [DecidableEq D] in
/-- `|τ̂ᵢ − βᵢ| ≤ M(2 + 1/v)` when [`Var xᵢ ≥ v > 0`](hyp:hv0,hv) and [`|y| ≤ M`](hyp:hM). -/
lemma abs_tauI_sub_le_of_var (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (M : ℝ)
    (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M) (v : ℝ) (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (cdesign p hp0 hp1).Var (G.xc clus i)) (i : O) (z : C → Bool) :
    |tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i z - β i| ≤
      M * (2 + 1 / v) := by
  classical
  set P := cdesign (C := C) p hp0 hp1
  have hV : 0 < P.Var (G.xc clus i) := lt_of_lt_of_le hv0 (hv i)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM i z)
  have hx := abs_x_sub_E_le P (G.xc clus i) (fun z => (G.x_mem_Icc i _).1)
    (fun z => (G.x_mem_Icc i _).2) z
  have hinv : 1 / P.Var (G.xc clus i) ≤ 1 / v := one_div_le_one_div_of_le hv0 (hv i)
  have htau : |tauI P (G.xc clus) (linY (G.xc clus) α β) i z| ≤ M * (1 / v) := by
    unfold tauI
    rw [abs_div, abs_mul, abs_of_pos hV]
    calc |linY (G.xc clus) α β i z| * |G.xc clus i z - P.E (G.xc clus i)| / P.Var (G.xc clus i)
        ≤ M * 1 / P.Var (G.xc clus i) := by
          gcongr
          · exact hM i z
      _ = M * (1 / P.Var (G.xc clus i)) := by ring
      _ ≤ M * (1 / v) := mul_le_mul_of_nonneg_left hinv hM0
  have hβ := abs_beta_le G clus α β M hM i
  calc _ ≤ |tauI P (G.xc clus) (linY (G.xc clus) α β) i z| + |β i| := abs_sub _ _
    _ ≤ M * (1 / v) + 2 * M := add_le_add htau hβ
    _ = M * (2 + 1 / v) := by ring

omit [DecidableEq O] [DecidableEq D] in
/-- **The errors satisfy the hypotheses of Lemma A.4.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1') and linear responses, if [`|τ̂ᵢ − βᵢ| ≤ K`](hyp:hK) and
[`Var τ̂ > 0`](hyp:hV), then [the errors `eᵢ = τ̂ᵢ − βᵢ` have dependency neighbourhoods
`BGraph.dep` in PaperLib's pair sense, finite fourth moments and mean zero, and
`Var((1/n) ∑ᵢ eᵢ) = (√Var τ̂)²`, where `(1/n) ∑ᵢ eᵢ = τ̂ − τ`](goal). -/
theorem erl_errors_lemma_A_4 (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (K : ℝ)
    (hK : ∀ i z,
      |tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i z - β i| ≤ K)
    (hV : 0 < (cdesign p hp0 hp1).Var
      (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) :
    let P := cdesign (C := C) p hp0 hp1
    let e : O → (C → Bool) → ℝ := fun i z => tauI P (G.xc clus) (linY (G.xc clus) α β) i z - β i
    ProbabilityTheory.IsPairDependencyNeighborhood (G.dep clus) e P.toMeasure ∧
      (∀ i, MemLp (e i) 4 P.toMeasure) ∧ (∀ i, ∫ z, e i z ∂P.toMeasure = 0) ∧
      (∀ z, (Fintype.card O : ℝ)⁻¹ * ∑ i, e i z =
        erl P (G.xc clus) (linY (G.xc clus) α β) z - atte (G.y α β)) ∧
      variance (fun z => (Fintype.card O : ℝ)⁻¹ * ∑ i, e i z) P.toMeasure =
        Real.sqrt (P.Var (erl P (G.xc clus) (linY (G.xc clus) α β))) ^ 2 := by
  classical
  intro P e
  set X := G.xc clus with hXdef
  set Y := linY X α β with hYdef
  set T := erl P X Y with hTdef
  have hVx : ∀ i, P.Var (X i) ≠ 0 := fun i => (Var_xc_pos p hp0 hp1 hp0' hp1' G clus i).ne'
  have he : ∀ i, NetworkInterference.Saturation.ReadsOnly (G.supp clus i) (e i) :=
    fun i w w' h => by
      simp only [e]
      rw [tauI_congr P X α β i w w' (xc_dep G clus i w w' h)]
  have hsum : ∀ z, (Fintype.card O : ℝ)⁻¹ * ∑ i, e i z = T z - atte (G.y α β) := by
    intro z
    simp only [e]
    rw [Finset.sum_sub_distrib, atte_linear]
    simp only [hTdef, erl]
    ring
  have hET : P.E T = atte (G.y α β) := by
    rw [atte_linear]
    exact E_erl_linear P X α β hVx
  refine ⟨isPairDependencyNeighborhood_dep p hp0 hp1 G clus e he, fun i => ?_, fun i => ?_,
    hsum, ?_⟩
  · exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable K
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK i z)
  · rw [FiniteDesign.integral_toMeasure]
    have h := P.E_sub (tauI P X Y i) (fun _ => β i)
    rw [P.E_const] at h
    simp only [e]
    rw [h, show P.E (tauI P X Y i) = β i from E_tauI_linear P X α β i (hVx i), sub_self]
  · rw [FiniteDesign.variance_toMeasure, P.Var_congr hsum, Real.sq_sqrt hV.le]
    unfold FiniteDesign.Var
    rw [P.E_sub, P.E_const, hET]
    congr 1
    funext z
    ring

/-- [Ross's error](goal) `D²K³/(σ³ n²) + √(28/π) D^{3/2} K²/(σ² n^{3/2})` for [a dependency
degree](hyp:D), [a number of summands](hyp:n), [a bound on the errors](hyp:K) and [a standard
deviation](hyp:σ): the right side of the paper's display after Lemma A.4 is applied. -/
noncomputable def rossErr (D n K σ : ℝ) : ℝ :=
  D ^ 2 / (σ ^ 3 * n ^ 2) * K ^ 3 +
    Real.sqrt (28 / Real.pi) * D ^ ((3 : ℝ) / 2) / (σ ^ 2 * n ^ ((3 : ℝ) / 2)) * K ^ 2

/-- `x^{3/2} = x √x` for `x ≥ 0`. -/
lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

omit [DecidableEq O] [DecidableEq D] in
/-- **The Wasserstein bound for ERL.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1') and linear responses, if [`|τ̂ᵢ − βᵢ| ≤ K`](hyp:hK), [every
dependency neighbourhood has at most `m` units](hyp:hm) and [`Var τ̂ > 0`](hyp:hV), then
[`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) ≤ rossErr(m, n, K, √Var τ̂)`](goal). -/
theorem erl_wasserstein_of_bound (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (K : ℝ)
    (hK : ∀ i z,
      |tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i z - β i| ≤ K)
    (m : ℕ) (hm : ∀ i, (G.dep clus i).card ≤ m)
    (hV : 0 < (cdesign p hp0 hp1).Var
      (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) :
    TauCeti.wassersteinEDist 1 ((cdesign p hp0 hp1).toMeasure.map fun z =>
        (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) z - atte (G.y α β)) /
          Real.sqrt ((cdesign p hp0 hp1).Var
            (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (rossErr m (Fintype.card O) K (Real.sqrt ((cdesign p hp0 hp1).Var
        (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))))) := by
  classical
  obtain ⟨hpd, h4, hmean, hsum, hvar⟩ :=
    erl_errors_lemma_A_4 p hp0 hp1 hp0' hp1' G clus α β K hK hV
  set P := cdesign (C := C) p hp0 hp1 with hPdef
  set T := erl P (G.xc clus) (linY (G.xc clus) α β) with hTdef
  set σ := Real.sqrt (P.Var T) with hσdef
  set e : O → (C → Bool) → ℝ :=
    fun i z => tauI P (G.xc clus) (linY (G.xc clus) α β) i z - β i with hedef
  have hσ : 0 < σ := Real.sqrt_pos.2 hV
  have hn : 0 < Fintype.card O := by
    rcases Nat.eq_zero_or_pos (Fintype.card O) with h0 | h
    · exfalso
      have hT : T = fun _ => 0 := funext fun z => by simp [hTdef, erl, h0]
      have : P.Var T = 0 := by
        rw [hT]
        unfold FiniteDesign.Var
        simp
      linarith
    · exact h
  set n : ℝ := (Fintype.card O : ℝ) with hndef
  have hn' : 0 < n := by simp only [hndef]; exact_mod_cast hn
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hn
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK i₀ fun _ => true)
  have h := ross_wasserstein_le hpd h4 hmean hm hσ hvar
  have hfun : (fun z => (n⁻¹ * ∑ i, e i z) / σ) = fun z => (T z - atte (G.y α β)) / σ :=
    funext fun z => by rw [hsum]
  rw [hfun] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  -- Moment bounds: `∑ᵢ E|eᵢ|³ ≤ n K³` and `∑ᵢ E eᵢ⁴ ≤ n K⁴`.
  have hmom : ∀ (k : ℕ) (f : ℝ → ℝ), (∀ i z, f (e i z) ≤ K ^ k) →
      ∑ i, ∫ z, f (e i z) ∂P.toMeasure ≤ n * K ^ k := by
    intro k f hf
    calc ∑ i, ∫ z, f (e i z) ∂P.toMeasure ≤ ∑ _i : O, K ^ k := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [FiniteDesign.integral_toMeasure]
          have h1 := P.E_nonneg (X := fun z => K ^ k - f (e i z)) fun z => sub_nonneg.2 (hf i z)
          rw [P.E_sub, P.E_const] at h1
          linarith
      _ = n * K ^ k := by simp [Finset.sum_const, Finset.card_univ, hndef]
  have h3 := hmom 3 (fun x => |x| ^ 3) fun i z =>
    pow_le_pow_left₀ (abs_nonneg _) (hK i z) 3
  have h4' := hmom 4 (fun x => x ^ 4) fun i z => by
    rw [← Even.pow_abs ⟨2, rfl⟩]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK i z) 4
  have hS4 : Real.sqrt (∑ i, ∫ z, (e i z) ^ 4 ∂P.toMeasure) ≤ Real.sqrt n * K ^ 2 := by
    calc _ ≤ Real.sqrt (n * K ^ 4) := Real.sqrt_le_sqrt h4'
      _ = Real.sqrt n * K ^ 2 := by
          rw [Real.sqrt_mul hn'.le, show K ^ 4 = (K ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg K)]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  unfold rossErr
  refine add_le_add ?_ ?_
  · calc (m : ℝ) ^ 2 / (σ ^ 3 * n ^ 3) * ∑ i, ∫ z, |e i z| ^ 3 ∂P.toMeasure
        ≤ (m : ℝ) ^ 2 / (σ ^ 3 * n ^ 3) * (n * K ^ 3) := by gcongr
      _ = (m : ℝ) ^ 2 / (σ ^ 3 * n ^ 2) * K ^ 3 := by field_simp
  · calc Real.sqrt (28 / Real.pi) * (m : ℝ) ^ ((3 : ℝ) / 2) / (n ^ 2 * σ ^ 2) *
          Real.sqrt (∑ i, ∫ z, (e i z) ^ 4 ∂P.toMeasure)
        ≤ Real.sqrt (28 / Real.pi) * (m : ℝ) ^ ((3 : ℝ) / 2) / (n ^ 2 * σ ^ 2) *
          (Real.sqrt n * K ^ 2) := by gcongr
      _ = _ := by
          rw [rpow_three_halves hn'.le]
          field_simp
          simp only [hsq]

omit [DecidableEq O] [DecidableEq D] in
/-- **The paper's display in the proof of Thm 4.3.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1'), [`|y| ≤ M`](hyp:hM), [clusters of size at most `κ`](hyp:hκ),
[degrees at most `d_div`, `d_out`](hyp:hD,hO) and [`Var τ̂ > 0`](hyp:hV), [with
`D = κ d_div d_out`, `K = M(2 + d_out/(p(1−p)))` and `σ = √Var τ̂`,
`d_W((τ̂ − τ)/σ, N(0, 1)) ≤ D² K³/(σ³ n²) + √(28/π) D^{3/2} K²/(σ² n^{3/2})`](goal). -/
theorem erl_wasserstein (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (κ dD dO : ℕ) (hκ : ∀ c, (univ.filter fun j => clus j = c).card ≤ κ)
    (hD : ∀ j, G.divdeg j ≤ dD) (hO : ∀ i, G.outdeg i ≤ dO)
    (hV : 0 < (cdesign p hp0 hp1).Var
      (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) :
    TauCeti.wassersteinEDist 1 ((cdesign p hp0 hp1).toMeasure.map fun z =>
        (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) z - atte (G.y α β)) /
          Real.sqrt ((cdesign p hp0 hp1).Var
            (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (rossErr (κ * dD * dO : ℕ) (Fintype.card O) (M * (2 + dO / (p * (1 - p))))
        (Real.sqrt ((cdesign p hp0 hp1).Var
          (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))))) :=
  erl_wasserstein_of_bound p hp0 hp1 hp0' hp1' G clus α β _
    (abs_tauI_sub_le p hp0 hp1 hp0' hp1' G clus α β M hM dO hO) (κ * dD * dO)
    (card_dep_le G clus κ dD dO hκ hD hO) hV

/-- **Ross's error under Assumption 3.** If [`D, K ≥ 0`](hyp:hD,hK), [`n, σ > 0`](hyp:hn,hσ)
and [`n σ² ≥ c > 0`](hyp:hc,hfl), then [`rossErr(D, n, K, σ) ≤
√(D⁴K⁶/(c³ n)) + √((28/π) D³K⁴/(c² n))`](goal). -/
lemma rossErr_le {D n K σ c : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) (hn : 0 < n) (hσ : 0 < σ)
    (hc : 0 < c) (hfl : c ≤ n * σ ^ 2) :
    rossErr D n K σ ≤ Real.sqrt (D ^ 4 * K ^ 6 / (c ^ 3 * n)) +
      Real.sqrt (28 / Real.pi * (D ^ 3 * K ^ 4) / (c ^ 2 * n)) := by
  unfold rossErr
  have hpi : 0 < 28 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hc3 : c ^ 3 ≤ (n * σ ^ 2) ^ 3 := pow_le_pow_left₀ hc.le hfl 3
  have hc2 : c ^ 2 ≤ (n * σ ^ 2) ^ 2 := pow_le_pow_left₀ hc.le hfl 2
  refine add_le_add ?_ ?_
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    calc (D ^ 2 / (σ ^ 3 * n ^ 2) * K ^ 3) ^ 2 = D ^ 4 * K ^ 6 / (n * (n * σ ^ 2) ^ 3) := by
          field_simp
      _ ≤ D ^ 4 * K ^ 6 / (c ^ 3 * n) := by
          rw [mul_comm (c ^ 3)]
          gcongr
  · rw [rpow_three_halves hD, rpow_three_halves hn.le,
      Real.le_sqrt (by positivity) (by positivity)]
    have h1 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
    have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
    have h3 : Real.sqrt (28 / Real.pi) ^ 2 = 28 / Real.pi := Real.sq_sqrt hpi.le
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
    calc (Real.sqrt (28 / Real.pi) * (D * Real.sqrt D) / (σ ^ 2 * (n * Real.sqrt n)) * K ^ 2) ^ 2
        = 28 / Real.pi * (D ^ 3 * K ^ 4) / (n * (n * σ ^ 2) ^ 2) := by
          field_simp
          rw [h1, h2, h3]
          field_simp
      _ ≤ 28 / Real.pi * (D ^ 3 * K ^ 4) / (c ^ 2 * n) := by
          rw [mul_comm (c ^ 2)]
          gcongr

end Single

/-! ### The asymptotic sequence -/

/-- A [sequence of bipartite experiments](goal) under independent cluster designs with linear
responses: in experiment `n`, a bipartite graph `G n` between outcome units `O n` and diversion
units `D n`, a clustering `clus n` of the diversion units into `C n`, a treatment probability
`p n`, and the intercepts `α n` and slopes `β n` of the linear responses. -/
structure BipSeq (O D C : ℕ → Type*) [∀ n, Fintype (O n)] [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)] where
  /-- The bipartite graph of experiment `n`. -/
  G : ∀ n, BGraph (O n) (D n)
  /-- The clustering of the diversion units of experiment `n`. -/
  clus : ∀ n, D n → C n
  /-- The treatment probability of experiment `n`. -/
  p : ℕ → ℝ
  hp0 : ∀ n, 0 ≤ p n
  hp1 : ∀ n, p n ≤ 1
  /-- The intercepts of the linear responses in experiment `n`. -/
  α : ∀ n, O n → ℝ
  /-- The slopes of the linear responses in experiment `n`. -/
  β : ∀ n, O n → ℝ

namespace BipSeq

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
  (S : BipSeq O D C)

/-- The [independent cluster design](goal) of experiment `n`. -/
noncomputable abbrev P (n : ℕ) : FiniteDesign (C n → Bool) :=
  cdesign (S.p n) (S.hp0 n) (S.hp1 n)

/-- The [exposures](goal) of experiment `n`, as functions of the cluster assignment. -/
abbrev X (n : ℕ) : O n → (C n → Bool) → ℝ := (S.G n).xc (S.clus n)

/-- The [observed outcomes](goal) `yᵢ = αᵢ + βᵢ xᵢ` of experiment `n`. -/
abbrev Y (n : ℕ) : O n → (C n → Bool) → ℝ := linY (S.X n) (S.α n) (S.β n)

/-- The [ERL estimate](goal) of experiment `n`. -/
noncomputable abbrev est (n : ℕ) : (C n → Bool) → ℝ := erl (S.P n) (S.X n) (S.Y n)

/-- The [ATTE](goal) of experiment `n`. -/
noncomputable abbrev tau (n : ℕ) : ℝ := atte ((S.G n).y (S.α n) (S.β n))

/-- The [variance of ERL](goal) in experiment `n`. -/
noncomputable abbrev V (n : ℕ) : ℝ := (S.P n).Var (S.est n)

/-- The [tail of the sequence](goal) from experiment `N` on. -/
@[expose] def shift (N : ℕ) :
    BipSeq (fun n => O (n + N)) (fun n => D (n + N)) (fun n => C (n + N)) where
  G n := S.G (n + N)
  clus n := S.clus (n + N)
  p n := S.p (n + N)
  hp0 n := S.hp0 (n + N)
  hp1 n := S.hp1 (n + N)
  α n := S.α (n + N)
  β n := S.β (n + N)

end BipSeq

section Asymptotic

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]

omit [(n : ℕ) → DecidableEq (O n)] in
/-- `p(1 − p) ≥ q > 0` gives `0 < p < 1`. -/
lemma p_pos_of_q (S : BipSeq O D C) (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (n : ℕ) : 0 < S.p n ∧ S.p n < 1 := by
  constructor
  · rcases (S.hp0 n).lt_or_eq with h | h
    · exact h
    · have := hpq n; rw [← h] at this; linarith
  · rcases (S.hp1 n).lt_or_eq with h | h
    · exact h
    · have := hpq n; rw [h] at this; linarith

omit [(n : ℕ) → DecidableEq (O n)] in
/-- Degrees are at least one when there are outcome units. -/
lemma one_le_degs (S : BipSeq O D C) (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n) (n : ℕ) (hn : 0 < Fintype.card (O n)) :
    (1 : ℝ) ≤ dD n ∧ (1 : ℝ) ≤ dO n := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 hn
  obtain ⟨j, hj⟩ := (S.G n).one_le_divdeg i
  exact ⟨by exact_mod_cast hj.trans (hD n j),
    by exact_mod_cast (S.G n).one_le_outdeg i |>.trans (hO n i)⟩

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **Wasserstein convergence from growth conditions.** Along a sequence of experiments with
[`p(1 − p) ≥ q > 0`](hyp:hq,hpq) and [`n Var τ̂ ≥ c > 0` eventually](hyp:hc,hfloor), suppose
[`|τ̂ᵢ − βᵢ| ≤ Kₙ`](hyp:hK0,hK) and [dependency neighbourhoods have at most `mₙ`
units](hyp:hm). If [`mₙ⁴ Kₙ⁶/n → 0`](hyp:hA) and [`mₙ³ Kₙ⁴/n → 0`](hyp:hB), then
[`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) → 0`](goal). -/
theorem erl_wasserstein_tendsto_of_bound (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ᶠ n in atTop, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (K : ℕ → ℝ) (hK0 : ∀ n, 0 ≤ K n)
    (hK : ∀ n i z, |tauI (S.P n) (S.X n) (S.Y n) i z - S.β n i| ≤ K n)
    (m : ℕ → ℕ) (hm : ∀ n i, ((S.G n).dep (S.clus n) i).card ≤ m n)
    (hA : Tendsto (fun n => (m n : ℝ) ^ 4 * K n ^ 6 / Fintype.card (O n)) atTop (𝓝 0))
    (hB : Tendsto (fun n => (m n : ℝ) ^ 3 * K n ^ 4 / Fintype.card (O n)) atTop (𝓝 0)) :
    Tendsto (fun n => TauCeti.wassersteinEDist 1 ((S.P n).toMeasure.map fun z =>
      (S.est n z - S.tau n) / Real.sqrt (S.V n)) (gaussianReal 0 1)) atTop (𝓝 0) := by
  classical
  set u : ℕ → ℝ := fun n =>
    Real.sqrt ((m n : ℝ) ^ 4 * K n ^ 6 / (c ^ 3 * Fintype.card (O n))) +
      Real.sqrt (28 / Real.pi * ((m n : ℝ) ^ 3 * K n ^ 4) / (c ^ 2 * Fintype.card (O n)))
    with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (m n : ℝ) ^ 4 * K n ^ 6 / (c ^ 3 * Fintype.card (O n))) atTop
        (𝓝 0) := by
      have h := hA.const_mul (1 / c ^ 3)
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      ring
    have h2 : Tendsto (fun n => 28 / Real.pi * ((m n : ℝ) ^ 3 * K n ^ 4) /
        (c ^ 2 * Fintype.card (O n))) atTop (𝓝 0) := by
      have h := hB.const_mul (28 / Real.pi / c ^ 2)
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      ring
    have := ((Real.continuous_sqrt.tendsto 0).comp h1).add
      ((Real.continuous_sqrt.tendsto 0).comp h2)
    simpa [Function.comp_def, hu] using this
  have hup : Tendsto (fun n => ENNReal.ofReal (u n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hu0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hfloor] with n hn
  obtain ⟨hp0', hp1'⟩ := p_pos_of_q S q hq hpq n
  have hV0 : 0 ≤ S.V n := (S.P n).E_nonneg fun _ => sq_nonneg _
  have hN : (0 : ℝ) < Fintype.card (O n) := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (O n))).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hn; linarith
  have hVpos : 0 < S.V n := by
    rcases hV0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hn; linarith
  refine (erl_wasserstein_of_bound (S.p n) (S.hp0 n) (S.hp1 n) hp0' hp1' (S.G n) (S.clus n)
    (S.α n) (S.β n) (K n) (hK n) (m n) (hm n) hVpos).trans (ENNReal.ofReal_le_ofReal ?_)
  exact rossErr_le (Nat.cast_nonneg _) (hK0 n) hN (Real.sqrt_pos.2 hVpos) hc
    (by rw [Real.sq_sqrt hV0]; exact hn)

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **Thm 4.3, in the Wasserstein form of its proof.** Along a sequence of bipartite
experiments under independent cluster designs with linear responses, suppose
- [`p(1 − p) ≥ q > 0`](hyp:hq,hpq) (Assumption 2),
- [`|yᵢ(z)| ≤ M`](hyp:hM0,hM) (Assumption 1),
- [cluster sizes are at most a constant `κ`](hyp:hκ) (Assumption 2),
- [diversion and outcome degrees are at most `d_div n`, `d_out n`](hyp:hD,hO),
- [`n · Var τ̂ ≥ c > 0` eventually](hyp:hc,hfloor) (Assumption 3), and
- [`d_div⁴ d_out¹⁰ / n → 0`](hyp:hgrowth).
Then [`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) → 0`](goal). -/
theorem erl_wasserstein_tendsto (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ᶠ n in atTop, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hgrowth : Tendsto (fun n => ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10) / (Fintype.card (O n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => TauCeti.wassersteinEDist 1 ((S.P n).toMeasure.map fun z =>
      (S.est n z - S.tau n) / Real.sqrt (S.V n)) (gaussianReal 0 1)) atTop (𝓝 0) := by
  classical
  set K : ℕ → ℝ := fun n => M * (2 + dO n / q) with hKdef
  have hK0 : ∀ n, 0 ≤ K n := fun n => by simp only [hKdef]; positivity
  have hK : ∀ n i z, |tauI (S.P n) (S.X n) (S.Y n) i z - S.β n i| ≤ K n := by
    intro n i z
    obtain ⟨hp0', hp1'⟩ := p_pos_of_q S q hq hpq n
    refine (abs_tauI_sub_le (S.p n) (S.hp0 n) (S.hp1 n) hp0' hp1' (S.G n) (S.clus n)
      (S.α n) (S.β n) M (hM n) (dO n) (hO n) i z).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    gcongr
    exact hpq n
  -- `Kₙ ≤ M(2 + 1/q) d_out`, so both growth sequences are `O(d_div⁴ d_out¹⁰/n)`.
  set A : ℝ := M * (2 + 1 / q) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hKle : ∀ n, 0 < Fintype.card (O n) → K n ≤ A * dO n := by
    intro n hn
    have h1 := (one_le_degs S dD dO hD hO n hn).2
    simp only [hKdef, hAdef]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    gcongr
    linarith
  have hbound : ∀ (a b : ℕ) (C₀ : ℝ), (∀ n, 0 < Fintype.card (O n) →
      ((κ * dD n * dO n : ℕ) : ℝ) ^ a * K n ^ b ≤ C₀ * ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10)) →
      Tendsto (fun n => ((κ * dD n * dO n : ℕ) : ℝ) ^ a * K n ^ b / Fintype.card (O n))
        atTop (𝓝 0) := by
    intro a b C₀ h
    refine squeeze_zero (fun n => by have := hK0 n; positivity) (fun n => ?_)
      (by simpa using hgrowth.const_mul C₀)
    rcases Nat.eq_zero_or_pos (Fintype.card (O n)) with h0 | hn
    · simp [h0]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg _)
  refine erl_wasserstein_tendsto_of_bound S q hq hpq c hc hfloor K hK0 hK
    (fun n => κ * dD n * dO n)
    (fun n i => card_dep_le (S.G n) (S.clus n) κ (dD n) (dO n) (hκ n) (hD n) (hO n) i)
    (hbound 4 6 ((κ : ℝ) ^ 4 * A ^ 6) fun n hn => ?_)
    (hbound 3 4 ((κ : ℝ) ^ 3 * A ^ 4) fun n hn => ?_)
  · obtain ⟨h1, h2⟩ := one_le_degs S dD dO hD hO n hn
    have hK' := hKle n hn
    push_cast
    calc ((κ : ℝ) * dD n * dO n) ^ 4 * K n ^ 6 ≤ ((κ : ℝ) * dD n * dO n) ^ 4 * (A * dO n) ^ 6 := by
          gcongr
      _ = (κ : ℝ) ^ 4 * A ^ 6 * ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10) := by ring
  · obtain ⟨h1, h2⟩ := one_le_degs S dD dO hD hO n hn
    have hK' := hKle n hn
    push_cast
    calc ((κ : ℝ) * dD n * dO n) ^ 3 * K n ^ 4 ≤ ((κ : ℝ) * dD n * dO n) ^ 3 * (A * dO n) ^ 4 := by
          gcongr
      _ = (κ : ℝ) ^ 3 * A ^ 4 * ((dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 7) := by ring
      _ ≤ (κ : ℝ) ^ 3 * A ^ 4 * ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ h1 (by norm_num))
            (pow_le_pow_right₀ h2 (by norm_num)) (by positivity) (by positivity))
            (by positivity)

omit [(n : ℕ) → DecidableEq (O n)] in
/-- If [`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) → 0`](hyp:hW), then [`Pr[(τ̂ − τ)/√Var τ̂ ≤ s] → Φ(s)`
for every `s`](goal). -/
theorem erl_cdf_of_wasserstein (S : BipSeq O D C)
    (hW : Tendsto (fun n => TauCeti.wassersteinEDist 1 ((S.P n).toMeasure.map fun z =>
      (S.est n z - S.tau n) / Real.sqrt (S.V n)) (gaussianReal 0 1)) atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun n => (S.P n).Pr (fun z => (S.est n z - S.tau n) / Real.sqrt (S.V n) ≤ s))
      atTop (𝓝 (stdNormalCdf s)) := by
  classical
  refine (tendsto_cdf_of_wassersteinEDist hW s).congr fun n => ?_
  rw [MeasureTheory.map_measureReal_apply (measurable_of_finite _) measurableSet_Iic,
    ← (S.P n).toMeasure_real_setOf]
  congr 1

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **Thm 4.3 (asymptotic normality of ERL), as printed.** Under the hypotheses of
`erl_wasserstein_tendsto` ([Assumptions 1–3](hyp:hq,hpq,hM0,hM,hκ,hc,hfloor), [degree
bounds](hyp:hD,hO) and [`d_div⁴ d_out¹⁰ = o(n)`](hyp:hgrowth)),
[`Pr[(τ̂ − τ)/√Var τ̂ ≤ s] → Φ(s)` for every `s`](goal). -/
theorem erl_clt (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ᶠ n in atTop, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hgrowth : Tendsto (fun n => ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10) / (Fintype.card (O n) : ℝ))
      atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun n => (S.P n).Pr (fun z => (S.est n z - S.tau n) / Real.sqrt (S.V n) ≤ s))
      atTop (𝓝 (stdNormalCdf s)) :=
  erl_cdf_of_wasserstein S
    (erl_wasserstein_tendsto S q hq hpq M hM0 hM κ hκ dD dO hD hO c hc hfloor hgrowth) s

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **The remark after Thm 4.3.** If [every exposure variance is at least a constant
`v > 0`](hyp:hv0,hv), then under [Assumptions 1–3](hyp:hq,hpq,hM0,hM,hκ,hc,hfloor) and
[degree bounds](hyp:hD,hO) the growth condition [`d_div⁴ d_out⁴ = o(n)`](hyp:hgrowth) suffices:
[`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) → 0`](goal). -/
theorem erl_wasserstein_var_floor (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (v : ℝ) (hv0 : 0 < v) (hv : ∀ n i, v ≤ (S.P n).Var (S.X n i))
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ᶠ n in atTop, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hgrowth : Tendsto (fun n => ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 4) / (Fintype.card (O n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => TauCeti.wassersteinEDist 1 ((S.P n).toMeasure.map fun z =>
      (S.est n z - S.tau n) / Real.sqrt (S.V n)) (gaussianReal 0 1)) atTop (𝓝 0) := by
  classical
  set A : ℝ := M * (2 + 1 / v) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hbound : ∀ (a b : ℕ) (C₀ : ℝ), (∀ n, 0 < Fintype.card (O n) →
      ((κ * dD n * dO n : ℕ) : ℝ) ^ a * A ^ b ≤ C₀ * ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 4)) →
      Tendsto (fun n => ((κ * dD n * dO n : ℕ) : ℝ) ^ a * A ^ b / Fintype.card (O n))
        atTop (𝓝 0) := by
    intro a b C₀ h
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa using hgrowth.const_mul C₀)
    rcases Nat.eq_zero_or_pos (Fintype.card (O n)) with h0 | hn
    · simp [h0]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg _)
  refine erl_wasserstein_tendsto_of_bound S q hq hpq c hc hfloor (fun _ => A) (fun _ => hA0)
    (fun n i z => ?_) (fun n => κ * dD n * dO n)
    (fun n i => card_dep_le (S.G n) (S.clus n) κ (dD n) (dO n) (hκ n) (hD n) (hO n) i)
    (hbound 4 6 ((κ : ℝ) ^ 4 * A ^ 6) fun n hn => ?_)
    (hbound 3 4 ((κ : ℝ) ^ 3 * A ^ 4) fun n hn => ?_)
  · exact abs_tauI_sub_le_of_var (S.p n) (S.hp0 n) (S.hp1 n) (S.G n) (S.clus n) (S.α n)
      (S.β n) M (hM n) v hv0 (hv n) i z
  · push_cast
    exact le_of_eq (by ring)
  · obtain ⟨h1, h2⟩ := one_le_degs S dD dO hD hO n hn
    push_cast
    calc ((κ : ℝ) * dD n * dO n) ^ 3 * A ^ 4
        = (κ : ℝ) ^ 3 * A ^ 4 * (((dD n : ℝ) * dO n) ^ 3) := by ring
      _ ≤ (κ : ℝ) ^ 3 * A ^ 4 * (((dD n : ℝ) * dO n) ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h1 h2)
            (by norm_num)) (by positivity)
      _ = _ := by ring

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **The remark after Thm 4.3, in distribution.** Under the hypotheses of
`erl_wasserstein_var_floor` ([a variance floor `Var xᵢ ≥ v > 0`](hyp:hv0,hv),
[Assumptions 1–3](hyp:hq,hpq,hM0,hM,hκ,hc,hfloor), [degree bounds](hyp:hD,hO) and
[`d_div⁴ d_out⁴ = o(n)`](hyp:hgrowth)), [`Pr[(τ̂ − τ)/√Var τ̂ ≤ s] → Φ(s)` for every
`s`](goal). -/
theorem erl_clt_var_floor (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (v : ℝ) (hv0 : 0 < v) (hv : ∀ n i, v ≤ (S.P n).Var (S.X n i))
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ᶠ n in atTop, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hgrowth : Tendsto (fun n => ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 4) / (Fintype.card (O n) : ℝ))
      atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun n => (S.P n).Pr (fun z => (S.est n z - S.tau n) / Real.sqrt (S.V n) ≤ s))
      atTop (𝓝 (stdNormalCdf s)) :=
  erl_cdf_of_wasserstein S (erl_wasserstein_var_floor S q hq hpq M hM0 hM κ hκ dD dO hD hO v hv0
    hv c hc hfloor hgrowth) s

end Asymptotic

end Bipartite

end Papers.arxiv_2103_06392
