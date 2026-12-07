module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, "Learning in Markets: Greed Leads to Chaos but Following the Price is
   Right", arXiv:2103.08529 (v2), https://arxiv.org/abs/2103.08529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08529.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Equilibrium Characterizations, Convex Duality, and Approximate Nash Equilibria

First-order equilibrium characterizations, Shmyrev convex duality, market equilibrium existence
and price uniqueness, and the approximate-Nash reduction for large quasi-linear Fisher markets
from `arXiv:2103.08529v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_08529.concaveOn_tcUtility_unilateral`,
  `Papers.arxiv_2103_08529.pos_otherGoodSpending_and_valuation_of_tcNash_pos`,
  `Papers.arxiv_2103_08529.pos_totalGoodSpending_of_tcNash`,
  `Papers.arxiv_2103_08529.tullock_nash_foc`: unilateral concavity, boundary positivity, and
  first-order conditions for pure Nash equilibria of Tullock contests and Cournot games.
- `Papers.arxiv_2103_08529.dualPrice_equiv_transformedDual`,
  `Papers.arxiv_2103_08529.transformedDualLagrangian_inf_eq_shmyrevMaxObj`,
  `Papers.arxiv_2103_08529.shmyrev_weak_duality`,
  `Papers.arxiv_2103_08529.shmyrev_strong_duality`: equivalence of `(D)` and `(TD)` and
  Lagrangian/weak/strong duality with the Shmyrev spending program `(SH)`.
- `Papers.arxiv_2103_08529.marketEquilibrium_foc`,
  `Papers.arxiv_2103_08529.isMarketEquilibriumSpending_iff_isMinOn_shmyrevObj`,
  `Papers.arxiv_2103_08529.nonempty_marketEquilibriumSpendings`,
  `Papers.arxiv_2103_08529.isCompact_marketEquilibriumSpendings`,
  `Papers.arxiv_2103_08529.marketEquilibrium_price_unique`: market equilibrium KKT conditions,
  variational Shmyrev equivalence, existence, compactness, and equilibrium price uniqueness.
- `Papers.arxiv_2103_08529.approxNashDelta`,
  `Papers.arxiv_2103_08529.tendsto_approxNashFactor_atTop`,
  `Papers.arxiv_2103_08529.marketEquilibrium_to_approxNash_of_ne_one`,
  `Papers.arxiv_2103_08529.marketEquilibrium_to_approxNash`,
  `Papers.arxiv_2103_08529.exists_counterexample_me_to_ane_beta_eq_one`,
  `Papers.arxiv_2103_08529.exists_nontrivial_marketEquilibrium_to_approxNash`: approximate-Nash
  bound for market equilibria in large economies, asymptotic limit, $\beta_k = 1$ boundary
  counterexample, and multi-good non-vacuity witness.

## Source correspondence

- `appendix_equilibria.tex:15-59` (`prop:foc`) — Tullock/Cournot Nash concavity and FOCs.
- `appendix_equilibria.tex:63-112` (`lem:dual`) — `(D)`, `(TD)`, and Shmyrev dual `(SH)`.
- `appendix_equilibria.tex:116-165` (`prop:foc2`) — Market equilibrium FOCs and `(SH)`
  equivalence.
- `model.tex:91-102`, `appendix_equilibria.tex:167-198` (`pr:me-to-ane`) — Market equilibria as
  multiplicative approximate Nash equilibria in large economies.

## Formalization notes

- In `arXiv:2103.08529v2`, `model.tex:91-97` (`pr:me-to-ane`) excludes $1 - \delta < \beta_k < 1$
  with strict upper inequality, leaving $\beta_k = 1$ permitted; when $\beta_k = 1$, firm $k$
  attains zero market-equilibrium utility yet can earn strictly positive Tullock utility
  (`exists_counterexample_me_to_ane_beta_eq_one`). Excluding $\beta_k = 1$ repairs the statement
  (`marketEquilibrium_to_approxNash_of_ne_one`, `marketEquilibrium_to_approxNash`).
-/

public section

namespace Papers.arxiv_2103_08529

open Set Filter Topology BigOperators Optimization

/-! ### Shared Budget Perturbation and Linear KKT Helpers -/

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum {α ι : Type*} [TopologicalSpace α] {x₀ : α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonpos_at_zero_of_continuousAt {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousAt φ 0) (hle : ∀ δ, 0 < δ → δ ≤ r → δ * φ δ ≤ 0) : φ 0 ≤ 0 := by
  by_contra! hpos
  obtain ⟨ε, hε, hdist⟩ := Metric.continuousAt_iff.mp hc (φ 0 / 2) (by linarith)
  have hδ : 0 < min r (ε / 2) := lt_min hr (by positivity)
  have hd := hdist (by
    rw [Real.dist_0_eq_abs, abs_of_pos hδ]; exact (min_le_right _ _).trans_lt (by linarith))
  rw [Real.dist_eq, abs_lt] at hd
  linarith [hle _ hδ (min_le_left _ _), mul_pos hδ (show 0 < φ (min r (ε / 2)) by linarith)]

private lemma sum_update_eq {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℝ) (a : α) (x : ℝ) :
    ∑ k, Function.update g a x k = (∑ k, g k) - g a + x := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update g a x) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have heq := Finset.sum_congr (s₁ := Finset.univ.erase a) rfl fun k hk ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hk) x g
  rw [Function.update_self, heq] at h1; linarith

private lemma sum_comp_update_sub {α β : Type*} [Fintype α] [DecidableEq α] (F : α → β → ℝ)
    (g : α → β) (a : α) (x : β) :
    (∑ k, F k (Function.update g a x k)) - ∑ k, F k (g k) = F a x - F a (g a) := by
  have h : (fun k ↦ F k (Function.update g a x k)) =
      Function.update (fun k ↦ F k (g k)) a (F a x) := by
    ext k; by_cases hk : k = a <;> simp [hk]
  rw [h, sum_update_eq]; ring

private lemma update_mem_budgetSet {N M : Type*} [Fintype M] [DecidableEq M] {K : N → ℝ} {i : N}
    {b_i : M → ℝ} (hb : b_i ∈ budgetSet K i) {j : M} {x : ℝ} (hx0 : 0 ≤ x)
    (hsum : (∑ k, b_i k) - b_i j + x ≤ K i) : Function.update b_i j x ∈ budgetSet K i := by
  rw [mem_budgetSet_iff] at hb ⊢; refine ⟨fun k ↦ ?_, by rwa [sum_update_eq]⟩
  by_cases hk : k = j <;> [ (subst hk; simp [hx0]); simp [hk, hb.1 k] ]

private lemma update_transfer_mem_budgetSet {N M : Type*} [Fintype M] [DecidableEq M]
    {K : N → ℝ} {i : N} {b_i : M → ℝ} (hb : b_i ∈ budgetSet K i) {j₀ j : M} (hne : j ≠ j₀)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ b_i j₀) :
    Function.update (Function.update b_i j₀ (b_i j₀ - ε)) j (b_i j + ε) ∈ budgetSet K i := by
  obtain ⟨hb_nn, hb_sum⟩ := mem_budgetSet_iff.mp hb
  refine update_mem_budgetSet (update_mem_budgetSet hb (by linarith) (by linarith))
    (by linarith [hb_nn j]) ?_
  rw [sum_update_eq, Function.update_of_ne hne]; linarith

private lemma fmUtility_eq_sum {N M : Type*} [Fintype M] (v : N → M → ℝ) (p : M → ℝ) (i : N)
    (b_i : M → ℝ) : fmUtility v p i b_i = ∑ j, b_i j * (v i j / p j - 1) := by
  rw [fmUtility_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isOptimalBudgetAllocation_of_const_ratio {N M : Type*} [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {i : N} {b_i : M → ℝ} {c : ℝ}
    (hb : b_i ∈ budgetSet K i) (hsum : ∑ j, b_i j = K i) (hc : 1 ≤ c)
    (hv : ∀ j, v i j / p j = c) : IsOptimalBudgetAllocation K v p i b_i := by
  refine isOptimalBudgetAllocation_iff.mpr ⟨hb, fun b' hb' ↦ ?_⟩
  rw [fmUtility_eq_sum, fmUtility_eq_sum]; simp_rw [hv, ← Finset.sum_mul, hsum]
  exact mul_le_mul_of_nonneg_right (mem_budgetSet_iff.mp hb').2 (by linarith)

private lemma isOptimalBudgetAllocation_iff_foc {N M : Type*} [Fintype M] {K : N → ℝ}
    {v : N → M → ℝ} {p : M → ℝ} {i : N} {b_i : M → ℝ} (hKi : 0 ≤ K i) :
    IsOptimalBudgetAllocation K v p i b_i ↔ b_i ∈ budgetSet K i ∧
      ((∑ j, b_i j = K i → ∃ C ≥ 1, (∀ j, v i j / p j ≤ C) ∧ (∀ j, 0 < b_i j → v i j / p j = C)) ∧
       (∑ j, b_i j < K i → (∀ j, v i j / p j ≤ 1) ∧ (∀ j, 0 < b_i j → v i j / p j = 1))) := by
  classical
  rw [isOptimalBudgetAllocation_iff]
  refine ⟨fun ⟨hb_mem, hopt⟩ ↦ ?_, fun ⟨hb_mem, hexh, hslack⟩ ↦ ⟨hb_mem, ?_⟩⟩
  · obtain ⟨hb_nn, hb_sum⟩ := mem_budgetSet_iff.mp hb_mem
    have hge1 : ∀ j, 0 < b_i j → 1 ≤ v i j / p j := fun j hpos ↦ by
      have hle := hopt _ (update_mem_budgetSet hb_mem le_rfl (by linarith))
      have hd := sum_comp_update_sub (fun k x ↦ x * (v i k / p k - 1)) b_i j 0
      rw [fmUtility_eq_sum, fmUtility_eq_sum] at hle; nlinarith
    refine ⟨hb_mem, fun hsum ↦ ?_, fun hlt ↦ ?_⟩
    · rcases eq_or_lt_of_le hKi with hK0 | hKpos
      · let f : M → ℝ := fun k ↦ max 0 (v i k / p k)
        have hf0 : ∀ k, 0 ≤ f k := fun _ ↦ le_max_left 0 _
        exact ⟨1 + ∑ k, f k, by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hf0 k],
          fun j ↦ by linarith [le_max_right 0 (v i j / p j),
            Finset.single_le_sum (fun k _ ↦ hf0 k) (Finset.mem_univ j)],
          fun j hpos ↦ False.elim <| by
            linarith [Finset.single_le_sum (fun k _ ↦ hb_nn k) (Finset.mem_univ j)]⟩
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < b_i j₀ := by
          by_contra! hall0; linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hall0 k]
        have htr : ∀ {a c : M}, 0 < b_i a → v i c / p c ≤ v i a / p a := fun {a c} ha ↦ by
          by_cases hca : c = a
          · subst hca; exact le_rfl
          have hle := hopt _ (update_transfer_mem_budgetSet hb_mem hca ha.le le_rfl)
          let g₁ := Function.update b_i a (b_i a - b_i a)
          have hd1 := sum_comp_update_sub (fun k x ↦ x * (v i k / p k - 1)) g₁ c (b_i c + b_i a)
          have hd2 := sum_comp_update_sub (fun k x ↦ x * (v i k / p k - 1)) b_i a (b_i a - b_i a)
          rw [show g₁ c = b_i c from Function.update_of_ne hca _ _] at hd1
          rw [fmUtility_eq_sum, fmUtility_eq_sum] at hle; nlinarith
        exact ⟨v i j₀ / p j₀, hge1 j₀ hj₀, fun j ↦ htr hj₀,
          fun j hpos ↦ le_antisymm (htr hj₀) (htr hpos)⟩
    · have hle1 : ∀ j, v i j / p j ≤ 1 := fun j ↦ by
        let δ := K i - ∑ k, b_i k
        have hδ : 0 < δ := sub_pos.mpr hlt
        have hle := hopt _ (update_mem_budgetSet hb_mem (j := j) (x := b_i j + δ)
          (by linarith [hb_nn j]) (by dsimp [δ]; linarith))
        have hd := sum_comp_update_sub (fun k x ↦ x * (v i k / p k - 1)) b_i j (b_i j + δ)
        rw [fmUtility_eq_sum, fmUtility_eq_sum] at hle; nlinarith
      exact ⟨hle1, fun j hpos ↦ le_antisymm (hle1 j) (hge1 j hpos)⟩
  · obtain ⟨hbi_nn, hbi_sum⟩ := mem_budgetSet_iff.mp hb_mem
    obtain ⟨C, hC1, hle, hpos, hcomp⟩ : ∃ C ≥ 1, (∀ j, v i j / p j ≤ C) ∧
        (∀ j, 0 < b_i j → v i j / p j = C) ∧ (C - 1) * (K i - ∑ j, b_i j) = 0 := by
      rcases eq_or_lt_of_le hbi_sum with heq | hlt
      · obtain ⟨C, hC1, hle, hpos⟩ := hexh heq; exact ⟨C, hC1, hle, hpos, by rw [heq]; ring⟩
      · obtain ⟨hle, hpos⟩ := hslack hlt; exact ⟨1, le_rfl, hle, hpos, by ring⟩
    intro b' hb'; obtain ⟨hb'_nn, hb'_sum⟩ := mem_budgetSet_iff.mp hb'
    rw [fmUtility_eq_sum, fmUtility_eq_sum]
    have h1 : ∑ j, b' j * (v i j / p j - 1) ≤ (∑ j, b' j) * (C - 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hle j]) (hb'_nn j)
    have h3 : ∑ j, b_i j * (v i j / p j - 1) = (∑ j, b_i j) * (C - 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hbi_nn j) with h0 | hp <;> [ (rw [← h0]; ring); rw [hpos j hp] ]
    linarith [mul_le_mul_of_nonneg_right hb'_sum (show 0 ≤ C - 1 by linarith)]

/-! ### Concavity and First-Order Conditions for Tullock / Cournot Nash Equilibria -/

/-- Each firm's budget set $B_i(K_i) = \{b_i \ge 0 : \sum_j b_{ij} \le K_i\}$ is convex. -/
theorem convex_budgetSet {N M : Type*} [Fintype M] (K : N → ℝ) (i : N) :
    Convex ℝ (budgetSet (M := M) K i) := by
  intro x hx y hy a b ha hb hab; rw [mem_budgetSet_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
    show a * K i + b * K i = K i by linear_combination K i * hab]

private lemma totalGoodSpending_update {N M : Type*} [Fintype N] [DecidableEq N]
    (b : N → M → ℝ) (i : N) (b_i : M → ℝ) (j : M) :
    totalGoodSpending (Function.update b i b_i) j = b_i j + otherGoodSpending b i j := by
  rw [totalGoodSpending_apply, otherGoodSpending_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (b_i j + ·) <| Finset.sum_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma totalGoodSpending_eq_add_otherGoodSpending {N M : Type*} [Fintype N] [DecidableEq N]
    (b : N → M → ℝ) (i : N) (j : M) :
    totalGoodSpending b j = b i j + otherGoodSpending b i j := by
  have h := totalGoodSpending_update b i (b i) j; rwa [Function.update_eq_self] at h

private lemma otherGoodSpending_nonneg {N M : Type*} [Fintype N] [DecidableEq N]
    {b : N → M → ℝ} (hb : ∀ k j, 0 ≤ b k j) (i : N) (j : M) : 0 ≤ otherGoodSpending b i j := by
  rw [otherGoodSpending_apply]; exact Finset.sum_nonneg fun k _ ↦ hb k j

private lemma tcShare_concave_aux {s x y a b : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (x / (x + s)) + b * (y / (y + s)) ≤ (a * x + b * y) / (a * x + b * y + s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [add_zero]; by_cases hz : a * x + b * y = 0
    · have h1 : a * (x / x) = 0 := by
        rcases mul_eq_zero.mp (by nlinarith : a * x = 0) with rfl | rfl <;> simp
      have h2 : b * (y / y) = 0 := by
        rcases mul_eq_zero.mp (by nlinarith : b * y = 0) with rfl | rfl <;> simp
      simp [hz, h1, h2]
    · rw [div_self hz]
      have hx1 : x / x ≤ 1 := by by_cases h0 : x = 0 <;> simp [h0]
      have hy1 : y / y ≤ 1 := by by_cases h0 : y = 0 <;> simp [h0]
      linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · have hxs : 0 < x + s := by linarith
    have hys : 0 < y + s := by linarith
    have hzs : 0 < a * x + b * y + s := by nlinarith
    suffices hdiff : 0 ≤ (a * x + b * y) / (a * x + b * y + s) -
        (a * (x / (x + s)) + b * (y / (y + s))) by linarith
    rw [show (a * x + b * y) / (a * x + b * y + s) - (a * (x / (x + s)) + b * (y / (y + s))) =
        s * a * b * (x - y) ^ 2 / ((x + s) * (y + s) * (a * x + b * y + s)) by
      field_simp [hxs.ne', hys.ne', hzs.ne']; rw [show b = 1 - a by linarith]; ring]
    positivity

/-- Unilateral Tullock contest utility $b_i \mapsto u_i(b_i; b_{-i})$ is concave on firm $i$'s
budget set when valuations and rival spendings are nonnegative. -/
theorem concaveOn_tcUtility_unilateral {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ} {i : N}
    (hv : ∀ j, 0 ≤ v i j) (hb : ∀ k j, 0 ≤ b k j) :
    ConcaveOn ℝ (budgetSet K i) (fun b_i ↦ tcUtility v i (Function.update b i b_i)) := by
  refine ⟨convex_budgetSet K i, fun x hx y hy t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  rw [mem_budgetSet_iff] at hx hy
  simp only [tcUtility_apply, marketShare_apply, totalGoodSpending_update, Function.update_self,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : t₁ * ∑ j, x j + t₂ * ∑ j, y j = ∑ j, (t₁ * x j + t₂ * y j) := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices hsum : t₁ * (∑ j, v i j * (x j / (x j + otherGoodSpending b i j))) +
      t₂ * (∑ j, v i j * (y j / (y j + otherGoodSpending b i j))) ≤
      ∑ j, v i j * ((t₁ * x j + t₂ * y j) / (t₁ * x j + t₂ * y j + otherGoodSpending b i j)) by
    linarith
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  linarith [mul_le_mul_of_nonneg_left
    (tcShare_concave_aux (otherGoodSpending_nonneg hb i j) (hx.1 j) (hy.1 j) ht₁ ht₂ ht) (hv j)]

private lemma tcUtility_unilateral_eq_sum {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (v : N → M → ℝ) (b : N → M → ℝ) (i : N) (b_i : M → ℝ) :
    tcUtility v i (Function.update b i b_i) =
      ∑ j, (v i j * (b_i j / (b_i j + otherGoodSpending b i j)) - b_i j) := by
  rw [tcUtility_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [marketShare_apply, totalGoodSpending_update, Function.update_self]

/-- At any pure Nash equilibrium of a Tullock contest with nonnegative valuations, if
$b_{ij} > 0$, then rival spending $\sum_{k \neq i} b_{kj}$ and valuation $v_{ij}$ are positive. -/
theorem pos_otherGoodSpending_and_valuation_of_tcNash_pos {N M : Type*} [Fintype N]
    [DecidableEq N] [Fintype M] {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ} {i : N} {j : M}
    (hv : ∀ i j, 0 ≤ v i j)
    (hne : GameTheory.IsNashEquilibriumOn (budgetSet K) (tcUtility v) b) (hbij : 0 < b i j) :
    0 < otherGoodSpending b i j ∧ 0 < v i j := by
  classical
  rw [GameTheory.isNashEquilibriumOn_iff] at hne
  have hbi := hne.1 i; obtain ⟨_, hbi_sum⟩ := mem_budgetSet_iff.mp hbi
  have hb_nn : ∀ k j', 0 ≤ b k j' := fun k j' ↦ (mem_budgetSet_iff.mp (hne.1 k)).1 j'
  let F : M → ℝ → ℝ := fun k z ↦ v i k * (z / (z + otherGoodSpending b i k)) - z
  have hu0 := tcUtility_unilateral_eq_sum v b i (b i); rw [Function.update_eq_self] at hu0
  have hv_pos : 0 < v i j := by
    by_contra! hv0
    have hle := hne.2 i _ (update_mem_budgetSet hbi (j := j) le_rfl (by linarith))
    have hd := sum_comp_update_sub F (b i) j 0
    rw [tcUtility_unilateral_eq_sum, hu0] at hle; dsimp [F] at hd
    simp only [le_antisymm hv0 (hv i j), zero_mul, zero_sub] at hd; linarith
  refine ⟨?_, hv_pos⟩; by_contra! hs0
  have hle := hne.2 i _
    (update_mem_budgetSet hbi (j := j) (x := b i j / 2) (by positivity) (by linarith))
  have hd := sum_comp_update_sub F (b i) j (b i j / 2)
  rw [tcUtility_unilateral_eq_sum, hu0] at hle; dsimp [F] at hd
  simp only [le_antisymm hs0 (otherGoodSpending_nonneg hb_nn i j), add_zero,
    div_self (half_pos hbij).ne', div_self hbij.ne'] at hd; linarith

/-- At any pure Nash equilibrium of a Tullock contest, if $K_i > 0$ and $v_{ij} > 0$, then
aggregate spending $\sum_k b_{kj}$ on good $j$ is strictly positive. -/
theorem pos_totalGoodSpending_of_tcNash {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ} {i : N} {j : M}
    (hKi : 0 < K i) (hvij : 0 < v i j)
    (hne : GameTheory.IsNashEquilibriumOn (budgetSet K) (tcUtility v) b) :
    0 < totalGoodSpending b j := by
  classical
  rw [GameTheory.isNashEquilibriumOn_iff] at hne; have hbi := hne.1 i
  have hb_nn : ∀ k m, 0 ≤ b k m := fun k m ↦ (mem_budgetSet_iff.mp (hne.1 k)).1 m
  have hp_nn : 0 ≤ totalGoodSpending b j := by
    rw [totalGoodSpending_apply]; exact Finset.sum_nonneg fun k _ ↦ hb_nn k j
  by_contra! hp_le; have hp0 : totalGoodSpending b j = 0 := le_antisymm hp_le hp_nn
  have hbij0 : b i j = 0 := le_antisymm
    (by have h := Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i)
        rwa [← totalGoodSpending_apply, hp0] at h) (hb_nn i j)
  have hs0 : otherGoodSpending b i j = 0 := by
    linarith [totalGoodSpending_eq_add_otherGoodSpending b i j]
  let g : M → ℝ := fun m ↦ if m = j then K i else 0
  have hg : g ∈ budgetSet K i := mem_budgetSet_iff.mpr
    ⟨fun m ↦ by dsimp [g]; split_ifs <;> linarith, by simp [g]⟩
  let F : M → ℝ → ℝ := fun m z ↦ v i m * (z / (z + otherGoodSpending b i m)) - z
  let Φ : ℝ → ℝ := fun t ↦ v i j - t * K i +
    ∑ m ∈ Finset.univ.erase j, (F m ((1 - t) * b i m) - F m (b i m))
  have hc : ContinuousAt Φ 0 := (continuousAt_const.sub
      (continuousAt_id.mul continuousAt_const)).add <| continuousAt_sum _ _ fun m _ ↦ by
    by_cases hbm : b i m = 0
    · simp only [hbm, mul_zero, sub_self]; exact continuousAt_const
    · have hpos : 0 < b i m := lt_of_le_of_ne (hb_nn i m) (Ne.symm hbm)
      have hsm := otherGoodSpending_nonneg hb_nn i m
      have hd : ContinuousAt (fun t : ℝ ↦ (1 - t) * b i m) 0 :=
        (continuousAt_const.sub continuousAt_id).mul continuousAt_const
      exact ((continuousAt_const.mul (hd.div (hd.add continuousAt_const)
        (by dsimp; linarith))).sub hd).sub continuousAt_const
  have hΦ0 := nonpos_at_zero_of_continuousAt (by norm_num : (0 : ℝ) < 1 / 2) hc fun t ht0 ht1 ↦ ?_
  · dsimp [Φ] at hΦ0
    simp only [zero_mul, sub_zero, one_mul, sub_self, Finset.sum_const_zero, add_zero] at hΦ0
    linarith
  · let g_t : M → ℝ := (1 - t) • b i + t • g
    have hle := hne.2 i g_t (convex_budgetSet K i hbi hg (by linarith) ht0.le (by ring))
    have hu0 := tcUtility_unilateral_eq_sum v b i (b i); rw [Function.update_eq_self] at hu0
    rw [tcUtility_unilateral_eq_sum, hu0] at hle
    change (∑ m, F m (g_t m)) ≤ ∑ m, F m (b i m) at hle
    have hdiff : (∑ m, F m (g_t m)) - ∑ m, F m (b i m) = Φ t := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; dsimp [Φ]
      congr 1
      · change (v i j * (g_t j / (g_t j + otherGoodSpending b i j)) - g_t j) -
          (v i j * (b i j / (b i j + otherGoodSpending b i j)) - b i j) = v i j - t * K i
        have hgtj : g_t j = t * K i := by
          simp [g_t, g, hbij0]
        rw [hgtj, hbij0, hs0, add_zero, div_self (mul_pos ht0 hKi).ne']; ring
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [show g_t m = (1 - t) * b i m by simp [g_t, g, Finset.ne_of_mem_erase hm]]
    exact mul_nonpos_of_nonneg_of_nonpos ht0.le (by linarith)

/-- First-order characterization of pure Nash equilibria in simultaneous Tullock contests and
multi-good Cournot competitions; `0 < totalGoodSpending b j` holds whenever some firm $k$ has
$K_k > 0$ and $v_{kj} > 0$ by `pos_totalGoodSpending_of_tcNash`. -/
theorem tullock_nash_foc {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hp : ∀ j, 0 < totalGoodSpending b j)
    (hne : GameTheory.IsNashEquilibriumOn (budgetSet K) (tcUtility v) b) (i : N) :
    ((∑ j, b i j = K i) → ∃ C_i ≥ 1,
      (∀ j, (v i j / totalGoodSpending b j) * (1 - b i j / totalGoodSpending b j) ≤ C_i) ∧
      (∀ j, 0 < b i j →
        (v i j / totalGoodSpending b j) * (1 - b i j / totalGoodSpending b j) = C_i)) ∧
    ((∑ j, b i j < K i) →
      (∀ j, (v i j / totalGoodSpending b j) * (1 - b i j / totalGoodSpending b j) ≤ 1) ∧
      (∀ j, 0 < b i j →
        (v i j / totalGoodSpending b j) * (1 - b i j / totalGoodSpending b j) = 1)) := by
  let p := totalGoodSpending b; let s := otherGoodSpending b i
  let m : M → ℝ := fun j ↦ (v i j / p j) * (1 - b i j / p j)
  suffices hopt : IsOptimalBudgetAllocation K (fun _ j ↦ m j) (fun _ ↦ 1) i (b i) by
    simpa only [div_one] using ((isOptimalBudgetAllocation_iff_foc (hK i)).mp hopt).2
  rw [GameTheory.isNashEquilibriumOn_iff] at hne; have hbi := hne.1 i
  have hb_nn : ∀ k j, 0 ≤ b k j := fun k j ↦ (mem_budgetSet_iff.mp (hne.1 k)).1 j
  have hbj_le_p : ∀ j, b i j ≤ p j := fun j ↦ by
    dsimp [p]; rw [totalGoodSpending_apply]
    exact Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i)
  refine isOptimalBudgetAllocation_iff.mpr ⟨hbi, fun g hg ↦ ?_⟩
  rw [fmUtility_eq_sum, fmUtility_eq_sum]; simp only [div_one]
  obtain ⟨hg_nn, _⟩ := mem_budgetSet_iff.mp hg
  suffices hlin : ∑ j, (g j - b i j) * (m j - 1) ≤ 0 by
    have hsub : ∑ j, g j * (m j - 1) - ∑ j, b i j * (m j - 1) =
        ∑ j, (g j - b i j) * (m j - 1) := by simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  let φ : ℝ → ℝ := fun t ↦ ∑ j, (g j - b i j) *
    (v i j * s j / (p j * (p j + t * (g j - b i j))) - 1)
  have hc : ContinuousAt φ 0 := continuousAt_sum _ _ fun j _ ↦ continuousAt_const.mul <|
    (ContinuousAt.div continuousAt_const (continuousAt_const.mul
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
      (mul_pos (hp j) (by dsimp; linarith [hp j])).ne').sub continuousAt_const
  have hφ0 := nonpos_at_zero_of_continuousAt (by norm_num : (0 : ℝ) < 1 / 2) hc fun t ht0 ht1 ↦ ?_
  · convert hφ0 using 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zero_mul, add_zero, ← sq]; congr 2; dsimp [m]
    rw [show b i j = p j - s j by linarith [totalGoodSpending_eq_add_otherGoodSpending b i j]]
    have hpj : p j ≠ 0 := (hp j).ne'
    field_simp [hpj]; ring
  · let g_t : M → ℝ := (1 - t) • b i + t • g
    have hle := hne.2 i g_t (convex_budgetSet K i hbi hg (by linarith) ht0.le (by ring))
    have hu_0 := tcUtility_unilateral_eq_sum v b i (b i); rw [Function.update_eq_self] at hu_0
    have heq_t : tcUtility v i (Function.update b i g_t) - tcUtility v i b = t * φ t := by
      rw [tcUtility_unilateral_eq_sum, hu_0, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp_pos : 0 < p j := hp j
      have hp_eq : p j = b i j + s j := totalGoodSpending_eq_add_otherGoodSpending b i j
      have hgt_j : g_t j = b i j + t * (g j - b i j) := by
        simp only [g_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hden_pos : 0 < p j + t * (g j - b i j) := by nlinarith [hbj_le_p j, hg_nn j]
      change (v i j * (g_t j / (g_t j + s j)) - g_t j) -
          (v i j * (b i j / (b i j + s j)) - b i j) = _
      rw [hgt_j, hp_eq.symm, show b i j + t * (g j - b i j) + s j =
          p j + t * (g j - b i j) by linarith]
      field_simp [hp_pos.ne', hden_pos.ne']
      rw [show s j = p j - b i j by linarith]; ring
    linarith

/-! ### Convex Programs `(D)`, `(TD)`, and Shmyrev Dual `(SH)` -/

/-- The exponential change of variables $p_j = \exp(q_j)$, $\beta_i = \exp(-\gamma_i)$ identifies
feasibility and objective values of `(TD)` and `(D)` under positive valuations. -/
theorem transformedDual_equiv_dualPrice_exp {N M : Type*} [Fintype N] [Fintype M]
    (K : N → ℝ) {v : N → M → ℝ} (hv : ∀ i j, 0 < v i j) (q : M → ℝ) (γ : N → ℝ) :
    (IsDualPriceFeasible v (fun j ↦ Real.exp (q j)) (fun i ↦ Real.exp (-γ i)) ↔
      IsTransformedDualFeasible v q γ) ∧
    dualPriceObj K (fun j ↦ Real.exp (q j)) (fun i ↦ Real.exp (-γ i)) =
      transformedDualObj K q γ := by
  refine ⟨?_, by
    rw [dualPriceObj_def, transformedDualObj_def]
    simp only [Real.log_exp, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]⟩
  rw [isDualPriceFeasible_def, isTransformedDualFeasible_def]
  refine ⟨fun h ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
    fun h ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _, fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · have hij := h.2.2.1 i j
    rw [← Real.exp_log (hv i j), ← Real.exp_add, Real.exp_le_exp] at hij; linarith
  · have hi := h.2.2.2 i; rw [Real.exp_le_one_iff] at hi; linarith
  · rw [← Real.exp_log (hv i j), ← Real.exp_add, Real.exp_le_exp]; linarith [h.1 i j]
  · rw [Real.exp_le_one_iff]; linarith [h.2 i]

/-- The logarithmic change of variables $q_j = \ln p_j$, $\gamma_i = -\ln \beta_i$ preserves
feasibility and objective values between `(D)` and `(TD)` for positive prices, multipliers, and
valuations. -/
theorem dualPrice_equiv_transformedDual {N M : Type*} [Fintype N] [Fintype M]
    (K : N → ℝ) {v : N → M → ℝ} {p : M → ℝ} {β : N → ℝ}
    (hv : ∀ i j, 0 < v i j) (hp : ∀ j, 0 < p j) (hβ : ∀ i, 0 < β i) :
    (IsDualPriceFeasible v p β ↔
      IsTransformedDualFeasible v (fun j ↦ Real.log (p j)) (fun i ↦ -Real.log (β i))) ∧
    dualPriceObj K p β =
      transformedDualObj K (fun j ↦ Real.log (p j)) (fun i ↦ -Real.log (β i)) := by
  have heq_p : (fun j ↦ Real.exp (Real.log (p j))) = p := funext fun j ↦ Real.exp_log (hp j)
  have heq_β : (fun i ↦ Real.exp (- -Real.log (β i))) = β :=
    funext fun i ↦ by simp [Real.exp_log (hβ i)]
  simpa only [heq_p, heq_β] using
    transformedDual_equiv_dualPrice_exp K hv (fun j ↦ Real.log (p j)) (fun i ↦ -Real.log (β i))

private lemma conjugate_exp_le {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    p - p * Real.log p ≤ Real.exp q - p * q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [(Real.exp_pos q).le]
  · have hexp := Real.add_one_le_exp (q - Real.log p)
    rw [Real.exp_sub, Real.exp_log hp_pos] at hexp
    linarith [mul_le_mul_of_nonneg_left hexp hp_pos.le, mul_div_cancel₀ (Real.exp q) hp_pos.ne']

private lemma transformedDualLagrangian_eq_of_budget {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} (v : N → M → ℝ) (q : M → ℝ) (γ : N → ℝ) {b : N → M → ℝ} {w : N → ℝ}
    (hbudget : ∀ i, (∑ j, b i j) + w i = K i) :
    transformedDualLagrangian K v q γ b w = (∑ i, ∑ j, b i j * Real.log (v i j)) +
      ∑ j, (Real.exp (q j) - totalGoodSpending b j * q j) := by
  rw [transformedDualLagrangian_def]
  have h1 : ∀ i, ∑ j, b i j * (Real.log (v i j) - γ i - q j) =
      (∑ j, b i j * Real.log (v i j)) - (∑ j, b i j) * γ i - ∑ j, b i j * q j := fun _ ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hq : ∑ i, ∑ j, b i j * q j = ∑ j, totalGoodSpending b j * q j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [totalGoodSpending_apply, Finset.sum_mul]
  have hγ : (∑ i, K i * γ i) - (∑ i, (∑ j, b i j) * γ i) + ∑ i, w i * (-γ i) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by linear_combination -γ i * hbudget i
  simp_rw [h1, Finset.sum_sub_distrib, hq]; linarith

private lemma shmyrevMaxObj_add_sum_eq_of_budget {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} (v : N → M → ℝ) {b : N → M → ℝ} {w : N → ℝ}
    (hbudget : ∀ i, (∑ j, b i j) + w i = K i) :
    shmyrevMaxObj v b w + ∑ i, K i = (∑ i, ∑ j, b i j * Real.log (v i j)) +
      ∑ j, (totalGoodSpending b j -
        totalGoodSpending b j * Real.log (totalGoodSpending b j)) := by
  rw [shmyrevMaxObj_def, Finset.sum_sub_distrib]
  have hsum_p : ∑ i, K i - ∑ i, w i = ∑ j, totalGoodSpending b j := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ (by linarith [hbudget i] : K i - w i = ∑ j, b i j),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (totalGoodSpending_apply b j).symm
  linarith

/-- Lagrangian duality between `(TD)` and `(SH)` under nonnegative spendings and budget
balance. -/
theorem transformedDualLagrangian_inf_eq_shmyrevMaxObj {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} (_hv : ∀ i j, 0 < v i j) {b : N → M → ℝ} {w : N → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hbudget : ∀ i, (∑ j, b i j) + w i = K i) :
    (∀ q γ, shmyrevMaxObj v b w + ∑ i, K i ≤ transformedDualLagrangian K v q γ b w) ∧
    sInf (Set.range fun qγ : (M → ℝ) × (N → ℝ) ↦
      transformedDualLagrangian K v qγ.1 qγ.2 b w) = shmyrevMaxObj v b w + ∑ i, K i := by
  have hp_nn : ∀ j, 0 ≤ totalGoodSpending b j := fun j ↦ by
    rw [totalGoodSpending_apply]; exact Finset.sum_nonneg fun i _ ↦ hb i j
  have hlb : ∀ q γ, shmyrevMaxObj v b w + ∑ i, K i ≤ transformedDualLagrangian K v q γ b w :=
    fun q γ ↦ by
      rw [transformedDualLagrangian_eq_of_budget v q γ hbudget,
        shmyrevMaxObj_add_sum_eq_of_budget v hbudget]
      linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ conjugate_exp_le (hp_nn j) (q j)]
  refine ⟨hlb, csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, ⟨(0, 0), rfl⟩⟩
    (by rintro _ ⟨⟨q, γ⟩, rfl⟩; exact hlb q γ) fun B hB ↦ ?_⟩
  by_cases hM : (0 : ℝ) < Fintype.card M
  · let δ := (B - (shmyrevMaxObj v b w + ∑ i, K i)) / (2 * Fintype.card M)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hB) (by positivity)
    let q : M → ℝ := fun j ↦
      if 0 < totalGoodSpending b j then Real.log (totalGoodSpending b j) else Real.log δ
    refine ⟨transformedDualLagrangian K v q 0 b w, ⟨(q, 0), rfl⟩, ?_⟩
    have hdiff : transformedDualLagrangian K v q 0 b w -
        (shmyrevMaxObj v b w + ∑ i, K i) ≤ ∑ _j : M, δ := by
      rw [transformedDualLagrangian_eq_of_budget v q 0 hbudget,
        shmyrevMaxObj_add_sum_eq_of_budget v hbudget, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp [q]; split_ifs with hpj
      · rw [Real.exp_log hpj]; linarith
      · rw [le_antisymm (not_lt.mp hpj) (hp_nn j), Real.exp_log hδ_pos]; norm_num
    have hhalf : (∑ _j : M, δ) = (B - (shmyrevMaxObj v b w + ∑ i, K i)) / 2 := by
      simp [δ]; field_simp [hM.ne']
    linarith
  · have huniv : (Finset.univ : Finset M) = ∅ := Finset.card_eq_zero.mp <| by
      exact_mod_cast le_antisymm (not_lt.mp hM) (Nat.cast_nonneg _)
    refine ⟨transformedDualLagrangian K v 0 0 b w, ⟨(0, 0), rfl⟩, ?_⟩
    rw [transformedDualLagrangian_eq_of_budget v 0 0 hbudget]
    rw [shmyrevMaxObj_add_sum_eq_of_budget v hbudget] at hB; simpa [huniv] using hB

/-- Weak duality between `(SH)` and `(TD)` for `(TD)`-feasible `(q, γ)` and `(SH)`-feasible
`(b, w)`. -/
theorem shmyrev_weak_duality {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {q : M → ℝ} {γ : N → ℝ} {b : N → M → ℝ} {w : N → ℝ}
    (hv : ∀ i j, 0 < v i j) (htd : IsTransformedDualFeasible v q γ)
    (hb : ∀ i j, 0 ≤ b i j) (hw : ∀ i, 0 ≤ w i) (hbudget : ∀ i, (∑ j, b i j) + w i = K i) :
    shmyrevMaxObj v b w + ∑ i, K i ≤ transformedDualObj K q γ := by
  rw [isTransformedDualFeasible_def] at htd
  have h1 := (transformedDualLagrangian_inf_eq_shmyrevMaxObj hv hb hbudget).1 q γ
  rw [transformedDualLagrangian_def] at h1; rw [transformedDualObj_def]
  have hs1 : ∑ i, ∑ j, b i j * (Real.log (v i j) - γ i - q j) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hb i j) (by linarith [htd.1 i j])
  have hs2 : ∑ i, w i * (-γ i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw i) (by linarith [htd.2 i])
  linarith

/-! ### Market Equilibrium FOCs, Shmyrev Equivalence, and Price Uniqueness -/

/-- First-order characterization of quasi-linear Fisher market equilibria. -/
theorem marketEquilibrium_foc {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {b : N → M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hme : IsMarketEquilibriumPair K v p b) (i : N) :
    ((∑ j, b i j = K i) →
      ∃ C_tilde ≥ 1, (∀ j, v i j / p j ≤ C_tilde) ∧ (∀ j, 0 < b i j → v i j / p j = C_tilde)) ∧
    ((∑ j, b i j < K i) → (∀ j, v i j / p j ≤ 1) ∧ (∀ j, 0 < b i j → v i j / p j = 1)) :=
  ((isOptimalBudgetAllocation_iff_foc (hK i)).mp ((isMarketEquilibriumPair_iff.mp hme).2.1 i)).2

/-- Strong duality between `(TD)` and `(SH)` at any market equilibrium spending `b`. -/
theorem shmyrev_strong_duality {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hv : ∀ i j, 0 < v i j) (hme : IsMarketEquilibriumSpending K v b) :
    ∃ q γ, IsTransformedDualFeasible v q γ ∧
      transformedDualObj K q γ = shmyrevMaxObj v b (shmyrevUnspent K b) + ∑ i, K i := by
  obtain ⟨p, hpair⟩ := isMarketEquilibriumSpending_iff.mp hme
  obtain ⟨hp, hopt, hclear⟩ := isMarketEquilibriumPair_iff.mp hpair
  have hfoc := fun i ↦ ((isOptimalBudgetAllocation_iff_foc (hK i)).mp (hopt i)).2
  let q : M → ℝ := fun j ↦ Real.log (p j)
  let γ : N → ℝ := fun i ↦ if h : ∑ j, b i j = K i then Real.log ((hfoc i).1 h).choose else 0
  have hbi_le : ∀ i, ∑ k, b i k ≤ K i := fun i ↦
    (mem_budgetSet_iff.mp (isOptimalBudgetAllocation_iff.mp (hopt i)).1).2
  have hfeas : IsTransformedDualFeasible v q γ := by
    rw [isTransformedDualFeasible_def]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [q, γ]; split_ifs with h
      · obtain ⟨hC1, hle, _⟩ := ((hfoc i).1 h).choose_spec
        have hlog := Real.log_le_log (hv i j) ((div_le_iff₀ (hp j)).mp (hle j))
        rw [Real.log_mul (by linarith) (hp j).ne'] at hlog; linarith
      · linarith [Real.log_le_log (hv i j)
          ((div_le_one (hp j)).mp (((hfoc i).2 (lt_of_le_of_ne (hbi_le i) h)).1 j))]
    · dsimp [γ]; split_ifs with h
      · exact Real.log_nonneg ((hfoc i).1 h).choose_spec.1
      · exact le_rfl
  refine ⟨q, γ, hfeas, ?_⟩
  have hbudget : ∀ i, (∑ j, b i j) + shmyrevUnspent K b i = K i := fun i ↦ by
    rw [shmyrevUnspent_apply]; ring
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦
    (mem_budgetSet_iff.mp (isOptimalBudgetAllocation_iff.mp (hopt i)).1).1 j
  have hlag_eq : transformedDualObj K q γ =
      transformedDualLagrangian K v q γ b (shmyrevUnspent K b) := by
    rw [transformedDualLagrangian_def, transformedDualObj_def]
    have hs1 : ∑ i, ∑ j, b i j * (Real.log (v i j) - γ i - q j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rcases eq_or_lt_of_le (hb_nn i j) with h0 | hpos
        · rw [← h0, zero_mul]
        · dsimp [q, γ]; split_ifs with h
          · obtain ⟨hC1, _, heq⟩ := ((hfoc i).1 h).choose_spec
            rw [(div_eq_iff (hp j).ne').mp (heq j hpos), Real.log_mul (by linarith) (hp j).ne']
            ring
          · rw [(div_eq_one_iff_eq (hp j).ne').mp
              (((hfoc i).2 (lt_of_le_of_ne (hbi_le i) h)).2 j hpos)]; ring
    have hs2 : ∑ i, shmyrevUnspent K b i * (-γ i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      dsimp [γ]; split_ifs with h
      · rw [shmyrevUnspent_apply, show K i - ∑ j, b i j = 0 by linarith, zero_mul]
      · simp
    linarith
  rw [hlag_eq, transformedDualLagrangian_eq_of_budget v q γ hbudget,
    shmyrevMaxObj_add_sum_eq_of_budget v hbudget]
  exact congrArg (_ + ·) <| Finset.sum_congr rfl fun j _ ↦ by
    dsimp [q]; rw [hclear j, Real.exp_log (hp j)]

private lemma shmyrevObj_eq_alt {N M : Type*} [Fintype N] [Fintype M]
    (K : N → ℝ) (v : N → M → ℝ) (b : N → M → ℝ) :
    shmyrevObj K v b = (∑ i, K i) - (∑ i, ∑ j, b i j * Real.log (v i j)) +
      ∑ j, (totalGoodSpending b j * Real.log (totalGoodSpending b j) -
        totalGoodSpending b j) := by
  have h := shmyrevMaxObj_add_sum_eq_of_budget (K := K) v (b := b) (w := shmyrevUnspent K b)
    fun i ↦ by rw [shmyrevUnspent_apply]; ring
  have hs : ∑ j, (totalGoodSpending b j * Real.log (totalGoodSpending b j) -
      totalGoodSpending b j) = -∑ j, (totalGoodSpending b j -
        totalGoodSpending b j * Real.log (totalGoodSpending b j)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [shmyrevObj_eq_neg_shmyrevMaxObj, hs]; linarith

private lemma klScalar_expand {a p : ℝ} (hp : p ≠ 0) :
    (a * Real.log a - a) - (p * Real.log p - p) =
      (a - p) * Real.log p + klDivergenceScalar a p := by
  rw [klDivergenceScalar_def]
  by_cases ha : a = 0 <;> [(simp [ha]; ring); (rw [Real.log_div ha hp]; ring)]

private lemma shmyrevObj_sub_eq_grad_add_kl {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} (hv : ∀ i j, 0 < v i j)
    {b : N → M → ℝ} (hp : ∀ j, 0 < totalGoodSpending b j) (b' : N → M → ℝ) :
    shmyrevObj K v b' - shmyrevObj K v b =
      (∑ i, ∑ j, (b' i j - b i j) * (-Real.log (v i j / totalGoodSpending b j))) +
        ∑ j, klDivergenceScalar (totalGoodSpending b' j) (totalGoodSpending b j) := by
  let p := totalGoodSpending b; let p' := totalGoodSpending b'
  rw [shmyrevObj_eq_alt K v b', shmyrevObj_eq_alt K v b]
  change ((∑ i, K i) - (∑ i, ∑ j, b' i j * Real.log (v i j)) +
      ∑ j, (p' j * Real.log (p' j) - p' j)) -
    ((∑ i, K i) - (∑ i, ∑ j, b i j * Real.log (v i j)) +
      ∑ j, (p j * Real.log (p j) - p j)) =
    (∑ i, ∑ j, (b' i j - b i j) * (-Real.log (v i j / p j))) +
      ∑ j, klDivergenceScalar (p' j) (p j)
  have hkl : (∑ j, (p' j * Real.log (p' j) - p' j)) - ∑ j, (p j * Real.log (p j) - p j) =
      (∑ j, (p' j - p j) * Real.log (p j)) + ∑ j, klDivergenceScalar (p' j) (p j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ klScalar_expand (hp j).ne'
  have hgrad : (∑ j, (p' j - p j) * Real.log (p j)) -
      ((∑ i, ∑ j, b' i j * Real.log (v i j)) - ∑ i, ∑ j, b i j * Real.log (v i j)) =
      ∑ i, ∑ j, (b' i j - b i j) * (-Real.log (v i j / p j)) := by
    rw [show ∑ j, (p' j - p j) * Real.log (p j) = ∑ i, ∑ j, (b' i j - b i j) * Real.log (p j) by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [p, p']
      rw [totalGoodSpending_apply, totalGoodSpending_apply, ← Finset.sum_sub_distrib,
        Finset.sum_mul]]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_div (hv i j).ne' (hp j).ne']; ring
  linarith

private lemma klDivergenceScalar_add_le_sq_div {p δ : ℝ} (hp : 0 < p) (hpδ : 0 < p + δ) :
    klDivergenceScalar (p + δ) p ≤ δ ^ 2 / p := by
  rw [klDivergenceScalar_def]
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpδ hp)) hpδ.le
  have hid : (p + δ) * ((p + δ) / p - 1) + p - (p + δ) = δ ^ 2 / p := by field_simp [hp.ne']; ring
  linarith

private lemma shmyrev_kl_le_sub_of_me {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {b b' : N → M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hv : ∀ i j, 0 < v i j)
    (hme : IsMarketEquilibriumPair K v p b) (hb' : IsFeasibleSpending K b') :
    ∑ j, klDivergenceScalar (totalGoodSpending b' j) (p j) ≤
      shmyrevObj K v b' - shmyrevObj K v b := by
  obtain ⟨hp, hopt, hclear⟩ := isMarketEquilibriumPair_iff.mp hme
  rw [shmyrevObj_sub_eq_grad_add_kl hv (fun j ↦ by rw [hclear j]; exact hp j) b',
    show ∑ j, klDivergenceScalar (totalGoodSpending b' j) (totalGoodSpending b j) =
      ∑ j, klDivergenceScalar (totalGoodSpending b' j) (p j) from
      Finset.sum_congr rfl fun j _ ↦ by rw [hclear j]]
  suffices hgrad_nn : 0 ≤ ∑ i, ∑ j,
      (b' i j - b i j) * (-Real.log (v i j / totalGoodSpending b j)) by linarith
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hfoc := ((isOptimalBudgetAllocation_iff_foc (hK i)).mp (hopt i)).2
  obtain ⟨hb_nn, hb_sum⟩ := mem_budgetSet_iff.mp (isOptimalBudgetAllocation_iff.mp (hopt i)).1
  obtain ⟨hb'_nn, hb'_sum⟩ := mem_budgetSet_iff.mp (isFeasibleSpending_iff.mp hb' i)
  rw [show ∑ j, (b' i j - b i j) * (-Real.log (v i j / totalGoodSpending b j)) =
    ∑ j, (b' i j - b i j) * (-Real.log (v i j / p j)) from
    Finset.sum_congr rfl fun j _ ↦ by rw [hclear j]]
  rcases eq_or_lt_of_le hb_sum with hexh | hslack
  · obtain ⟨C, hC1, hle, heq⟩ := hfoc.1 hexh
    have h1 : (∑ j, b' i j) * (-Real.log C) ≤ ∑ j, b' i j * (-Real.log (v i j / p j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (neg_le_neg (Real.log_le_log (div_pos (hv i j) (hp j)) (hle j))) (hb'_nn j)
    have h2 : K i * (-Real.log C) ≤ (∑ j, b' i j) * (-Real.log C) :=
      mul_le_mul_of_nonpos_right hb'_sum (neg_nonpos.mpr (Real.log_nonneg hC1))
    have h3 : ∑ j, b i j * (-Real.log (v i j / p j)) = K i * (-Real.log C) := by
      rw [← hexh, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hb_nn j) with h0 | hpos <;>
        [rw [← h0, zero_mul, zero_mul]; rw [heq j hpos]]
    have hsub : ∑ j, (b' i j - b i j) * (-Real.log (v i j / p j)) =
        (∑ j, b' i j * (-Real.log (v i j / p j))) - ∑ j, b i j * (-Real.log (v i j / p j)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  · obtain ⟨hle, heq⟩ := hfoc.2 hslack; refine Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hb_nn j) with h0 | hpos
    · rw [← h0, sub_zero]
      exact mul_nonneg (hb'_nn j)
        (neg_nonneg.mpr (Real.log_nonpos (div_nonneg (hv i j).le (hp j).le) (hle j)))
    · rw [heq j hpos, Real.log_one, neg_zero, mul_zero]

private lemma pos_totalGoodSpending_of_isMinOn_shmyrevObj {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] {K : N → ℝ} {v b : N → M → ℝ} (hK : ∀ i, 0 < K i)
    (hb_feas : IsFeasibleSpending K b)
    (hmin : IsMinOn (shmyrevObj K v) {b' | IsFeasibleSpending K b'} b) (j₀ : M) :
    0 < totalGoodSpending b j₀ := by
  classical
  let p := totalGoodSpending b
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by
    dsimp [p]; rw [totalGoodSpending_apply]
    exact Finset.sum_nonneg fun i _ ↦
      (mem_budgetSet_iff.mp (isFeasibleSpending_iff.mp hb_feas i)).1 j
  by_contra! hp0_le; have hp0 : p j₀ = 0 := le_antisymm hp0_le (hp_nn j₀)
  let b₁ : N → M → ℝ := fun i m ↦ if m = j₀ then K i else 0
  have hb₁_feas : IsFeasibleSpending K b₁ := isFeasibleSpending_iff.mpr fun i ↦
    mem_budgetSet_iff.mpr ⟨fun m ↦ by dsimp [b₁]; split_ifs <;> linarith [hK i], by simp [b₁]⟩
  let P : ℝ := ∑ i, K i
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hP_pos : 0 < P :=
    (hK i₀).trans_le (Finset.single_le_sum (fun i _ ↦ (hK i).le) (Finset.mem_univ i₀))
  let C : ℝ := -(∑ i, ∑ j, (b₁ i j - b i j) * Real.log (v i j)) - (P - ∑ j, p j) -
    ∑ j ∈ Finset.univ.erase j₀, p j * Real.log (p j)
  let t := min (1 / 2) (Real.exp (-(|C| + 1) / P) / P)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (Real.exp_pos _) hP_pos)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  let b_t : N → M → ℝ := fun i ↦ (1 - t) • b i + t • b₁ i
  have hmin_le : shmyrevObj K v b ≤ shmyrevObj K v b_t := hmin <|
    isFeasibleSpending_iff.mpr fun i ↦ convex_budgetSet K i
      (isFeasibleSpending_iff.mp hb_feas i) (isFeasibleSpending_iff.mp hb₁_feas i)
      (by linarith) ht_pos.le (by ring)
  have hpt_eq : ∀ j, totalGoodSpending b_t j = (1 - t) * p j + t * (if j = j₀ then P else 0) :=
    fun j ↦ by simp [totalGoodSpending_apply, b_t, b₁, p, P, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hlin1 : (∑ i, ∑ j, b_t i j * Real.log (v i j)) - ∑ i, ∑ j, b i j * Real.log (v i j) =
      t * ∑ i, ∑ j, (b₁ i j - b i j) * Real.log (v i j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlin2 : (∑ j, totalGoodSpending b_t j) - ∑ j, p j = t * (P - ∑ j, p j) := by
    simp_rw [hpt_eq]; simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hnl_t : (∑ j, totalGoodSpending b_t j * Real.log (totalGoodSpending b_t j)) -
      ∑ j, p j * Real.log (p j) ≤
      (t * P) * Real.log (t * P) - t * ∑ j ∈ Finset.univ.erase j₀, p j * Real.log (p j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      show (t * P) * Real.log (t * P) - t * ∑ j ∈ Finset.univ.erase j₀, p j * Real.log (p j) =
        (t * P) * Real.log (t * P) + ∑ j ∈ Finset.univ.erase j₀, -(t * (p j * Real.log (p j))) by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring]
    refine add_le_add (by rw [hpt_eq j₀, hp0]; simp) (Finset.sum_le_sum fun j hj ↦ ?_)
    have hptj : totalGoodSpending b_t j = (1 - t) * p j := by
      rw [hpt_eq j]; simp [Finset.ne_of_mem_erase hj]
    rw [hptj]
    rcases eq_or_lt_of_le (hp_nn j) with h0 | hpj
    · simp [← h0]
    · rw [Real.log_mul (by linarith) hpj.ne']
      have hlog_np : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hm : (1 - t) * p j * Real.log (1 - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hpj.le) hlog_np
      linarith [show (1 - t) * p j * (Real.log (1 - t) + Real.log (p j)) =
        (1 - t) * p j * Real.log (1 - t) + (1 - t) * (p j * Real.log (p j)) by ring]
  have hlog_t : P * Real.log (t * P) ≤ -(|C| + 1) := by
    have hl := Real.log_le_log (mul_pos ht_pos hP_pos)
      ((le_div_iff₀ hP_pos).mp (min_le_right _ _))
    rw [Real.log_exp] at hl
    simpa only [mul_div_cancel₀ _ hP_pos.ne'] using mul_le_mul_of_nonneg_left hl hP_pos.le
  have hC_le : C ≤ |C| := le_abs_self C
  rw [shmyrevObj_eq_alt K v b, shmyrevObj_eq_alt K v b_t, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib] at hmin_le
  change (∑ i, K i) - (∑ i, ∑ j, b i j * Real.log (v i j)) +
      ((∑ j, p j * Real.log (p j)) - ∑ j, p j) ≤ _ at hmin_le
  have hsum_ub : -(∑ i, ∑ j, (b₁ i j - b i j) * Real.log (v i j)) - (P - ∑ j, p j) -
      (∑ j ∈ Finset.univ.erase j₀, p j * Real.log (p j)) + P * Real.log (t * P) ≤ -1 := by
    dsimp [C] at hC_le; linarith
  linarith [mul_le_mul_of_nonneg_left hsum_ub ht_pos.le, hlin1, hlin2, hnl_t]

/-- Variational characterization of market equilibrium spendings via the Shmyrev convex program
`(SH)`: under positive budgets and valuations, `b` is a market equilibrium spending if and only if
`b` minimizes `shmyrevObj K v` over feasible spendings. -/
theorem isMarketEquilibriumSpending_iff_isMinOn_shmyrevObj {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ}
    (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j) :
    IsMarketEquilibriumSpending K v b ↔
      b ∈ {b' | IsFeasibleSpending K b'} ∧
        IsMinOn (shmyrevObj K v) {b' | IsFeasibleSpending K b'} b := by
  classical
  refine ⟨fun hme ↦ ?_, fun ⟨hb_feas, hmin⟩ ↦ ?_⟩
  · obtain ⟨p, hpair⟩ := isMarketEquilibriumSpending_iff.mp hme
    have hb_feas : IsFeasibleSpending K b := isFeasibleSpending_iff.mpr fun i ↦
      (isOptimalBudgetAllocation_iff.mp ((isMarketEquilibriumPair_iff.mp hpair).2.1 i)).1
    refine ⟨hb_feas, fun b' hb' ↦ ?_⟩; change shmyrevObj K v b ≤ shmyrevObj K v b'
    have hkl_le := shmyrev_kl_le_sub_of_me (fun i ↦ (hK i).le) hv hpair hb'
    have hkl_nn : 0 ≤ ∑ j, klDivergenceScalar (totalGoodSpending b' j) (p j) :=
      Finset.sum_nonneg fun j _ ↦ klDivergenceScalar_nonneg
        (by rw [totalGoodSpending_apply]; exact Finset.sum_nonneg fun i _ ↦
            (mem_budgetSet_iff.mp (isFeasibleSpending_iff.mp hb' i)).1 j)
        ((isMarketEquilibriumPair_iff.mp hpair).1 j)
    linarith
  · let p := totalGoodSpending b
    have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦
      (mem_budgetSet_iff.mp (isFeasibleSpending_iff.mp hb_feas i)).1 j
    have hp_pos : ∀ j, 0 < p j := pos_totalGoodSpending_of_isMinOn_shmyrevObj hK hb_feas hmin
    rw [isMarketEquilibriumSpending_iff]
    refine ⟨p, isMarketEquilibriumPair_iff.mpr ⟨hp_pos, fun i ↦ ?_, fun _ ↦ rfl⟩⟩
    have hbi := isFeasibleSpending_iff.mp hb_feas i
    have hlog_opt : IsOptimalBudgetAllocation K
        (fun _ j ↦ Real.log (v i j / p j) + 1) (fun _ ↦ 1) i (b i) := by
      refine isOptimalBudgetAllocation_iff.mpr ⟨hbi, fun g hg ↦ ?_⟩
      rw [fmUtility_eq_sum, fmUtility_eq_sum]; simp only [div_one, add_sub_cancel_right]
      suffices hlin : ∑ m, (g m - b i m) * Real.log (v i m / p m) ≤ 0 by
        have hsub : ∑ m, g m * Real.log (v i m / p m) - ∑ m, b i m * Real.log (v i m / p m) =
            ∑ m, (g m - b i m) * Real.log (v i m / p m) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        linarith
      let φ : ℝ → ℝ := fun t ↦ (∑ m, (g m - b i m) * Real.log (v i m / p m)) -
        t * ∑ m, (g m - b i m) ^ 2 / p m
      have hc : ContinuousAt φ 0 :=
        continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
      have hφ0 := nonpos_at_zero_of_continuousAt (by norm_num : (0 : ℝ) < 1 / 2) hc
        fun t ht0 ht1 ↦ ?_
      · dsimp [φ] at hφ0; linarith
      · let g_t : M → ℝ := (1 - t) • b i + t • g; let b_t := Function.update b i g_t
        have hbt_feas : IsFeasibleSpending K b_t := isFeasibleSpending_iff.mpr fun k ↦ by
          by_cases hk : k = i
          · subst hk; rw [show b_t k = g_t from Function.update_self _ _ _]
            exact convex_budgetSet K k hbi hg (by linarith) ht0.le (by ring)
          · simp [b_t, hk, isFeasibleSpending_iff.mp hb_feas k]
        have hmin_le : 0 ≤ shmyrevObj K v b_t - shmyrevObj K v b := sub_nonneg.mpr (hmin hbt_feas)
        rw [shmyrevObj_sub_eq_grad_add_kl hv hp_pos b_t] at hmin_le
        have hgrad_t : ∑ k, ∑ m, (b_t k m - b k m) * (-Real.log (v k m / p m)) =
            -t * ∑ m, (g m - b i m) * Real.log (v i m / p m) := by
          have h1 := sum_comp_update_sub (fun k (x : M → ℝ) ↦
            ∑ m, (x m - b k m) * (-Real.log (v k m / p m))) b i g_t
          simp only [sub_self, zero_mul, Finset.sum_const_zero, sub_zero] at h1
          dsimp only [b_t]; rw [h1, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by
            simp only [g_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hkl_t : ∑ m, klDivergenceScalar (totalGoodSpending b_t m) (p m) ≤
            t ^ 2 * ∑ m, (g m - b i m) ^ 2 / p m := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
          have hpt : totalGoodSpending b_t m = p m + t * (g m - b i m) := by
            simp only [b_t, totalGoodSpending_update, g_t, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            linarith [totalGoodSpending_eq_add_otherGoodSpending b i m]
          have hbm_le : b i m ≤ p m := by
            dsimp [p]; rw [totalGoodSpending_apply]
            exact Finset.single_le_sum (fun k _ ↦ hb_nn k m) (Finset.mem_univ i)
          rw [hpt]; exact (klDivergenceScalar_add_le_sq_div (hp_pos m)
            (by nlinarith [hp_pos m, (mem_budgetSet_iff.mp hg).1 m])).trans_eq (by ring)
        change 0 ≤ (∑ k, ∑ m, (b_t k m - b k m) * (-Real.log (v k m / p m))) +
          ∑ m, klDivergenceScalar (totalGoodSpending b_t m) (p m) at hmin_le
        dsimp [φ]; nlinarith
    have hfoc_log := ((isOptimalBudgetAllocation_iff_foc (hK i).le).mp hlog_opt).2
    refine (isOptimalBudgetAllocation_iff_foc (hK i).le).mpr ⟨hbi, fun hexh ↦ ?_, fun hslack ↦ ?_⟩
    · obtain ⟨C', hC'1, hle', heq'⟩ := hfoc_log.1 hexh
      refine ⟨Real.exp (C' - 1), Real.one_le_exp (by linarith), fun j ↦ ?_, fun j hj ↦ ?_⟩
      · have hj' := hle' j; simp only [div_one] at hj'
        exact (Real.log_le_iff_le_exp (div_pos (hv i j) (hp_pos j))).mp (by linarith)
      · have hj' := heq' j hj; simp only [div_one] at hj'
        rw [← Real.exp_log (div_pos (hv i j) (hp_pos j))]; congr 1; linarith
    · obtain ⟨hle', heq'⟩ := hfoc_log.2 hslack; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · have hj' := hle' j; simp only [div_one] at hj'
        exact (Real.log_nonpos_iff (div_nonneg (hv i j).le (hp_pos j).le)).mp (by linarith)
      · have hj' := heq' j hj; simp only [div_one] at hj'
        rw [← Real.exp_log (div_pos (hv i j) (hp_pos j)),
          show Real.log (v i j / p j) = 0 by linarith, Real.exp_zero]

private lemma continuous_coord {N M : Type*} (i : N) (j : M) :
    Continuous fun b : N → M → ℝ ↦ b i j := (continuous_apply j).comp (continuous_apply i)

private lemma continuous_shmyrevObj {N M : Type*} [Fintype N] [Fintype M]
    (K : N → ℝ) (v : N → M → ℝ) : Continuous (shmyrevObj K v) := by
  rw [funext (shmyrevObj_def K v)]
  refine ((Continuous.neg ?_).add ?_).add ?_
  · exact continuous_sum _ _ fun i _ ↦ continuous_sum _ _ fun j _ ↦
      (continuous_coord i j).mul continuous_const
  · exact continuous_sum _ _ fun i _ ↦ by
      simp only [shmyrevUnspent_apply]
      exact continuous_const.sub (continuous_sum _ _ fun j _ ↦ continuous_coord i j)
  · exact continuous_sum _ _ fun j _ ↦ Real.continuous_mul_log.comp (by
      simp only [totalGoodSpending_apply]
      exact continuous_sum _ _ fun i _ ↦ continuous_coord i j)

private lemma isCompact_setOf_isFeasibleSpending {N M : Type*} [Fintype M]
    (K : N → ℝ) : IsCompact {b : N → M → ℝ | IsFeasibleSpending K b} := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    ?_ (s := Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 (K i))
    fun b hb i _ j _ ↦ ?_
  · simp only [isFeasibleSpending_iff, mem_budgetSet_iff, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i ↦ (isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_coord i j)).inter
      (isClosed_le (continuous_sum _ _ fun j _ ↦ continuous_coord i j) continuous_const)
  · obtain ⟨hnn, hsum⟩ := mem_budgetSet_iff.mp (isFeasibleSpending_iff.mp hb i)
    exact ⟨hnn j, (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)).trans hsum⟩

/-- Existence of market equilibrium spendings under positive budgets and valuations. -/
theorem nonempty_marketEquilibriumSpendings {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j) :
    (marketEquilibriumSpendings K v).Nonempty := by
  obtain ⟨b, hb_mem, hb_min⟩ := (isCompact_setOf_isFeasibleSpending K).exists_isMinOn
    ⟨0, isFeasibleSpending_iff.mpr fun i ↦
      mem_budgetSet_iff.mpr ⟨fun _ ↦ le_rfl, by simp [(hK i).le]⟩⟩
    (continuous_shmyrevObj K v).continuousOn
  exact ⟨b, mem_marketEquilibriumSpendings_iff.mpr <|
    (isMarketEquilibriumSpending_iff_isMinOn_shmyrevObj hK hv).mpr ⟨hb_mem, hb_min⟩⟩

/-- Compactness of market equilibrium spendings under positive budgets and valuations. -/
theorem isCompact_marketEquilibriumSpendings {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j) :
    IsCompact (marketEquilibriumSpendings K v) := by
  have heq : marketEquilibriumSpendings K v = {b | IsFeasibleSpending K b} ∩
      ⋂ (b' : N → M → ℝ) (_ : IsFeasibleSpending K b'),
        {b | shmyrevObj K v b ≤ shmyrevObj K v b'} := by
    ext b; simp [mem_marketEquilibriumSpendings_iff,
      isMarketEquilibriumSpending_iff_isMinOn_shmyrevObj hK hv, IsMinOn, IsMinFilter]
  rw [heq]; exact (isCompact_setOf_isFeasibleSpending K).inter_right <|
    isClosed_iInter fun b' ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_shmyrevObj K v) continuous_const

/-- Uniqueness of market equilibrium prices across all market equilibrium spendings. -/
theorem marketEquilibrium_price_unique {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {b₁ b₂ : N → M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hv : ∀ i j, 0 < v i j)
    (hb₁ : b₁ ∈ marketEquilibriumSpendings K v) (hb₂ : b₂ ∈ marketEquilibriumSpendings K v) :
    totalGoodSpending b₁ = totalGoodSpending b₂ := by
  obtain ⟨p₁, hp₁⟩ := isMarketEquilibriumSpending_iff.mp
    (mem_marketEquilibriumSpendings_iff.mp hb₁)
  obtain ⟨p₂, hp₂⟩ := isMarketEquilibriumSpending_iff.mp
    (mem_marketEquilibriumSpendings_iff.mp hb₂)
  have hf₁ : IsFeasibleSpending K b₁ := isFeasibleSpending_iff.mpr fun i ↦
    (isOptimalBudgetAllocation_iff.mp ((isMarketEquilibriumPair_iff.mp hp₁).2.1 i)).1
  have hf₂ : IsFeasibleSpending K b₂ := isFeasibleSpending_iff.mpr fun i ↦
    (isOptimalBudgetAllocation_iff.mp ((isMarketEquilibriumPair_iff.mp hp₂).2.1 i)).1
  have h12 := shmyrev_kl_le_sub_of_me hK hv hp₁ hf₂
  have h21 := shmyrev_kl_le_sub_of_me hK hv hp₂ hf₁
  obtain ⟨hp1_pos, _, hc1⟩ := isMarketEquilibriumPair_iff.mp hp₁
  obtain ⟨hp2_pos, _, hc2⟩ := isMarketEquilibriumPair_iff.mp hp₂
  have hkl2_nn : 0 ≤ ∑ j, klDivergenceScalar (totalGoodSpending b₁ j) (p₂ j) :=
    Finset.sum_nonneg fun j _ ↦
      klDivergenceScalar_nonneg (by rw [hc1 j]; exact (hp1_pos j).le) (hp2_pos j)
  have hnn1 : ∀ j ∈ (Finset.univ : Finset M),
      0 ≤ klDivergenceScalar (totalGoodSpending b₂ j) (p₁ j) := fun j _ ↦
    klDivergenceScalar_nonneg (by rw [hc2 j]; exact (hp2_pos j).le) (hp1_pos j)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn1))
  ext j; rw [hc1 j, (klDivergenceScalar_eq_zero_iff
    (by rw [hc2 j]; exact (hp2_pos j).le) (hp1_pos j)).mp (hall0 j (Finset.mem_univ j))]

/-! ### Market Equilibria Are Approximate Nash Equilibria -/

/-- Multiplicative approximate-Nash tolerance
$\delta' = \max_{i : \beta_i > 1} ((\beta_i / (1 - \delta) - 1) / (\beta_i - 1) - 1)$,
defaulting to $0$ when no firm has bang-per-buck ratio $\beta_i > 1$. -/
noncomputable def approxNashDelta {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (v : N → M → ℝ) (p : M → ℝ) (δ : ℝ) : ℝ :=
  let S := Finset.univ.filter fun i : N ↦ 1 < bangPerBuck v p i
  if hS : S.Nonempty then
    S.sup' hS fun i ↦ (bangPerBuck v p i / (1 - δ) - 1) / (bangPerBuck v p i - 1) - 1
  else 0

/-- Definitional unfolding of `approxNashDelta`. -/
theorem approxNashDelta_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (v : N → M → ℝ) (p : M → ℝ) (δ : ℝ) :
    approxNashDelta v p δ =
      let S := Finset.univ.filter fun i : N ↦ 1 < bangPerBuck v p i
      if hS : S.Nonempty then
        S.sup' hS fun i ↦ (bangPerBuck v p i / (1 - δ) - 1) / (bangPerBuck v p i - 1) - 1
      else 0 := by rfl

/-- For $\delta < 1$, $((\beta / (1 - \delta) - 1) / (\beta - 1)) - 1 \to \delta / (1 - \delta)$
as $\beta \to +\infty$. -/
theorem tendsto_approxNashFactor_atTop {δ : ℝ} (hδ1 : δ < 1) :
    Tendsto (fun β : ℝ ↦ (β / (1 - δ) - 1) / (β - 1) - 1) atTop (𝓝 (δ / (1 - δ))) := by
  have h1δ : 1 - δ ≠ 0 := by linarith
  have hev : (fun β : ℝ ↦ (β / (1 - δ) - 1) / (β - 1) - 1) =ᶠ[atTop]
      fun β : ℝ ↦ (δ / (1 - δ)) * (1 + (β - 1)⁻¹) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
    field_simp [h1δ, (show β - 1 ≠ 0 by linarith)]; ring
  have hinv : Tendsto (fun β : ℝ ↦ (β - 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp <|
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).congr fun β ↦
      (sub_eq_add_neg β 1).symm
  have hlim : Tendsto (fun β : ℝ ↦ (δ / (1 - δ)) * (1 + (β - 1)⁻¹)) atTop
      (𝓝 ((δ / (1 - δ)) * (1 + 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
  rw [add_zero, mul_one] at hlim; exact hlim.congr' hev.symm

/-- Any market equilibrium pair $(p, b)$ satisfying $K_i / p_j \le \delta < 1$ and
$\beta_k \neq 1$ for every firm $k$ is an `approxNashDelta v p δ`-Nash equilibrium of the Tullock
contest. -/
theorem marketEquilibrium_to_approxNash_of_ne_one {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [Nonempty M] {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {b : N → M → ℝ} {δ : ℝ}
    (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 ≤ v i j) (hme : IsMarketEquilibriumPair K v p b)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hlarge : ∀ i j, K i / p j ≤ δ)
    (hne_one : ∀ k, bangPerBuck v p k ≠ 1) :
    0 ≤ approxNashDelta v p δ ∧ IsMulApproxNashEquilibrium K v (approxNashDelta v p δ) b := by
  obtain ⟨hp, hopt, hclear⟩ := isMarketEquilibriumPair_iff.mp hme
  let β := bangPerBuck v p
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hterm_nn : ∀ i, 1 < β i → 0 ≤ (β i / (1 - δ) - 1) / (β i - 1) - 1 := fun i hβ ↦ by
    rw [show (β i / (1 - δ) - 1) / (β i - 1) - 1 = δ * β i / ((1 - δ) * (β i - 1)) by
      field_simp [h1δ_pos.ne', (sub_pos.mpr hβ).ne']; ring]
    have : 0 < β i := by linarith
    positivity
  have hΔ_nn : 0 ≤ approxNashDelta v p δ := by
    rw [approxNashDelta_def]; dsimp only; split_ifs with hS
    · obtain ⟨i₀, hi₀⟩ := hS
      exact (hterm_nn i₀ (Finset.mem_filter.mp hi₀).2).trans <|
        Finset.le_sup' (fun k ↦ (β k / (1 - δ) - 1) / (β k - 1) - 1) hi₀
    · exact le_rfl
  refine ⟨hΔ_nn, isMulApproxNashEquilibrium_iff.mpr ⟨isFeasibleSpending_iff.mpr fun i ↦
    (isOptimalBudgetAllocation_iff.mp (hopt i)).1, fun i b_i hb_i ↦ ?_⟩⟩
  rw [tcUtility_eq_fmUtility_of_isMarketEquilibriumPair hme i]
  have hfoc := marketEquilibrium_foc (fun k ↦ (hK k).le) hme i
  obtain ⟨hb_nn, hb_sum⟩ := mem_budgetSet_iff.mp (isOptimalBudgetAllocation_iff.mp (hopt i)).1
  obtain ⟨hbi_nn, hbi_sum⟩ := mem_budgetSet_iff.mp hb_i
  have hvp_le : ∀ j, v i j / p j ≤ β i := fun j ↦ by
    dsimp [β]; rw [bangPerBuck_def]
    exact Finset.le_sup' (fun k ↦ v i k / p k) (Finset.mem_univ j)
  rcases lt_trichotomy (β i) 1 with hβ_lt | hβ_eq | hβ_gt
  · have hb_zero : ∀ j, b i j = 0 := fun j ↦ by
      by_contra! hne0; have hpos : 0 < b i j := lt_of_le_of_ne (hb_nn j) (Ne.symm hne0)
      rcases eq_or_lt_of_le hb_sum with hexh | hslack
      · obtain ⟨C, hC1, _, heq⟩ := hfoc.1 hexh; linarith [heq j hpos, hvp_le j]
      · linarith [(hfoc.2 hslack).2 j hpos, hvp_le j]
    rw [show fmUtility v p i (b i) = 0 by simp [fmUtility_apply, hb_zero], mul_zero,
      tcUtility_unilateral_eq_sum]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [show otherGoodSpending b i j = p j by
      linarith [totalGoodSpending_eq_add_otherGoodSpending b i j, hclear j, hb_zero j]]
    have hsh_le : b_i j / (b_i j + p j) ≤ b_i j / p j := by
      rcases eq_or_lt_of_le (hbi_nn j) with h0 | hpos <;>
        [simp [← h0]; exact div_le_div_of_nonneg_left hpos.le (hp j) (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hsh_le (hv i j)
    have hv_lt : v i j / p j < 1 := (hvp_le j).trans_lt hβ_lt
    nlinarith [show v i j * (b_i j / p j) = b_i j * (v i j / p j) by ring,
      mul_nonpos_of_nonneg_of_nonpos (hbi_nn j) (show v i j / p j - 1 ≤ 0 by linarith)]
  · exact False.elim (hne_one i hβ_eq)
  · have hexh : ∑ j, b i j = K i := by
      rcases eq_or_lt_of_le hb_sum with hexh | hslack
      · exact hexh
      · exfalso; dsimp [β] at hβ_gt; rw [bangPerBuck_def] at hβ_gt
        linarith [Finset.sup'_le (s := Finset.univ) Finset.univ_nonempty
          (f := fun j ↦ v i j / p j) fun j _ ↦ (hfoc.2 hslack).1 j]
    obtain ⟨C, _, hC_le, hC_eq⟩ := hfoc.1 hexh
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < b i j₀ := by
      by_contra! hall0; linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hall0 k, hK i]
    have hC_β : C = β i := le_antisymm (by rw [← hC_eq j₀ hj₀]; exact hvp_le j₀)
      (by dsimp [β]; rw [bangPerBuck_def]; exact Finset.sup'_le _ _ fun j _ ↦ hC_le j)
    have hfm_eq : fmUtility v p i (b i) = (β i - 1) * K i := by
      rw [fmUtility_eq_sum, ← hexh, mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hb_nn j) with h0 | hpos <;>
        [rw [← h0, zero_mul, zero_mul]; rw [hC_eq j hpos, hC_β]]
    have hdev_le : tcUtility v i (Function.update b i b_i) ≤ (β i / (1 - δ) - 1) * K i := by
      rw [tcUtility_unilateral_eq_sum]
      have h1 : ∑ j, (v i j * (b_i j / (b_i j + otherGoodSpending b i j)) - b_i j) ≤
          ∑ j, b_i j * (β i / (1 - δ) - 1) := Finset.sum_le_sum fun j _ ↦ by
        have hs_lb : (1 - δ) * p j ≤ otherGoodSpending b i j := by
          have hKj : K i ≤ δ * p j := (div_le_iff₀ (hp j)).mp (hlarge i j)
          have hbij : b i j ≤ K i :=
            (Finset.single_le_sum (fun k _ ↦ hb_nn k) (Finset.mem_univ j)).trans hb_sum
          linarith [totalGoodSpending_eq_add_otherGoodSpending b i j, hclear j]
        have hsh_le : b_i j / (b_i j + otherGoodSpending b i j) ≤ b_i j / ((1 - δ) * p j) :=
          div_le_div_of_nonneg_left (hbi_nn j) (mul_pos h1δ_pos (hp j)) (by linarith [hbi_nn j])
        have hmul := mul_le_mul_of_nonneg_left hsh_le (hv i j)
        have hvp_δ : v i j / ((1 - δ) * p j) ≤ β i / (1 - δ) := by
          rw [mul_comm, ← div_div]; exact div_le_div_of_nonneg_right (hvp_le j) h1δ_pos.le
        nlinarith [show v i j * (b_i j / ((1 - δ) * p j)) =
          b_i j * (v i j / ((1 - δ) * p j)) by ring, mul_le_mul_of_nonneg_left hvp_δ (hbi_nn j)]
      rw [← Finset.sum_mul, mul_comm] at h1
      exact h1.trans <| mul_le_mul_of_nonneg_left hbi_sum <|
        sub_nonneg.mpr ((one_le_div h1δ_pos).mpr (show 1 - δ ≤ β i by linarith))
    have hi_mem : i ∈ Finset.univ.filter (fun k : N ↦ 1 < β k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hβ_gt⟩
    have hΔ_ge : (β i / (1 - δ) - 1) / (β i - 1) - 1 ≤ approxNashDelta v p δ := by
      rw [approxNashDelta_def]; dsimp only; split_ifs with hS
      · exact Finset.le_sup' (fun k ↦ (β k / (1 - δ) - 1) / (β k - 1) - 1) hi_mem
      · exact False.elim (hS ⟨i, hi_mem⟩)
    rw [hfm_eq]; refine hdev_le.trans ?_
    rw [show (β i / (1 - δ) - 1) * K i =
      (1 + ((β i / (1 - δ) - 1) / (β i - 1) - 1)) * ((β i - 1) * K i) by
      field_simp [(sub_pos.mpr hβ_gt).ne']; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (hK i).le)

/-- Under $\max_{i,j} K_i / p_j \le \delta < 1$ and exclusion of $1 - \delta < \beta_k \le 1$, any
market equilibrium spending `b` is an `approxNashDelta v p δ`-Nash equilibrium of the Tullock
contest. -/
theorem marketEquilibrium_to_approxNash {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [Nonempty M] {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {b : N → M → ℝ} {δ : ℝ}
    (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 ≤ v i j) (hme : IsMarketEquilibriumPair K v p b)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hlarge : ∀ i j, K i / p j ≤ δ)
    (hno_one : ∀ k, ¬ (1 - δ < bangPerBuck v p k ∧ bangPerBuck v p k ≤ 1)) :
    0 ≤ approxNashDelta v p δ ∧ IsMulApproxNashEquilibrium K v (approxNashDelta v p δ) b := by
  refine marketEquilibrium_to_approxNash_of_ne_one hK hv hme hδ0 hδ1 hlarge fun k hk ↦ ?_
  obtain ⟨j₀⟩ := ‹Nonempty M›
  have hδ_pos : 0 < δ := (div_pos (hK k) ((isMarketEquilibriumPair_iff.mp hme).1 j₀)).trans_le
    (hlarge k j₀)
  exact hno_one k ⟨by linarith, hk.le⟩

/-- On a 3-firm, 1-good market with positive budgets and valuations, excluding only strict
inequalities $1 - \delta < \beta_k < 1$ permits a market equilibrium with $\beta_k = 1$ that fails
to be a multiplicative $\delta'$-Nash equilibrium for every $\delta' \in \mathbb{R}$. -/
theorem exists_counterexample_me_to_ane_beta_eq_one :
    ∃ (K : Fin 3 → ℝ) (v : Fin 3 → Fin 1 → ℝ) (p : Fin 1 → ℝ) (b : Fin 3 → Fin 1 → ℝ) (δ : ℝ),
      (∀ i, 0 < K i) ∧ (∀ i j, 0 < v i j) ∧ IsMarketEquilibriumPair K v p b ∧
      (0 < δ ∧ δ < 1) ∧ (∀ i j, K i / p j ≤ δ) ∧ {i : Fin 3 | 1 < bangPerBuck v p i}.Nonempty ∧
      (¬ ∃ k : Fin 3, 1 - δ < bangPerBuck v p k ∧ bangPerBuck v p k < 1) ∧
      ∀ δ' : ℝ, ¬ IsMulApproxNashEquilibrium K v δ' b := by
  let K : Fin 3 → ℝ := ![9 / 2, 9 / 2, 1]
  let v : Fin 3 → Fin 1 → ℝ := fun i _ ↦ ![20, 20, 10] i
  let p : Fin 1 → ℝ := fun _ ↦ 10
  let b : Fin 3 → Fin 1 → ℝ := fun i _ ↦ ![9 / 2, 9 / 2, 1] i
  refine ⟨K, v, p, b, 9 / 20, fun i ↦ by fin_cases i <;> norm_num [K],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [v], ?_, ⟨by norm_num, by norm_num⟩,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [K, p],
    ⟨0, by simp [bangPerBuck_def, v, p]; norm_num⟩, ?_, ?_⟩
  · refine isMarketEquilibriumPair_iff.mpr ⟨fun _ ↦ by norm_num [p], fun i ↦ ?_, fun j ↦ ?_⟩
    · exact isOptimalBudgetAllocation_of_const_ratio (c := ![2, 2, 1] i)
        (mem_budgetSet_iff.mpr ⟨fun _ ↦ by fin_cases i <;> norm_num [b],
          by fin_cases i <;> norm_num [b, K]⟩)
        (by fin_cases i <;> norm_num [b, K]) (by fin_cases i <;> norm_num)
        fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [v, p]
    · fin_cases j; simp [totalGoodSpending_apply, Fin.sum_univ_three, b, p]; norm_num
  · rintro ⟨k, _, hk2⟩
    rw [show bangPerBuck v p k = v k 0 / p 0 by simp [bangPerBuck_def]] at hk2
    fin_cases k <;> norm_num [v, p] at hk2
  · intro δ' hmul
    have hdev := (isMulApproxNashEquilibrium_iff.mp hmul).2 2 (fun _ ↦ 1 / 5)
      (mem_budgetSet_iff.mpr ⟨fun _ ↦ by norm_num, by simp [K]; norm_num⟩)
    have hu_eq : tcUtility v 2 b = 0 := by
      simp [tcUtility_apply, marketShare_apply, totalGoodSpending_apply, Fin.sum_univ_three, v, b]
      norm_num
    have hu_dev : tcUtility v 2 (Function.update b 2 (fun _ ↦ 1 / 5)) = 2 / 115 := by
      simp [tcUtility_apply, marketShare_apply, totalGoodSpending_apply, Fin.sum_univ_three, v, b]
      norm_num
    rw [hu_eq, hu_dev, mul_zero] at hdev; norm_num at hdev

/-- Non-vacuity witness for `marketEquilibrium_to_approxNash` on a genuine 3-firm, 2-good market
with distinct equilibrium prices across goods. -/
theorem exists_nontrivial_marketEquilibrium_to_approxNash :
    ∃ (K : Fin 3 → ℝ) (v : Fin 3 → Fin 2 → ℝ) (p : Fin 2 → ℝ) (b : Fin 3 → Fin 2 → ℝ) (δ : ℝ),
      (∀ i, 0 < K i) ∧ (∀ i j, 0 < v i j) ∧ p 0 ≠ p 1 ∧ IsMarketEquilibriumPair K v p b ∧
      0 < δ ∧ δ < 1 ∧ (∀ i j, K i / p j ≤ δ) ∧
      (∀ k, ¬ (1 - δ < bangPerBuck v p k ∧ bangPerBuck v p k ≤ 1)) ∧
      0 < approxNashDelta v p δ ∧ IsMulApproxNashEquilibrium K v (approxNashDelta v p δ) b := by
  let K : Fin 3 → ℝ := ![2, 2, 2]
  let p : Fin 2 → ℝ := ![14 / 5, 16 / 5]
  let v : Fin 3 → Fin 2 → ℝ := fun _ ↦ ![28 / 5, 32 / 5]
  let b : Fin 3 → Fin 2 → ℝ := fun _ ↦ ![14 / 15, 16 / 15]
  have hK : ∀ i, 0 < K i := fun i ↦ by fin_cases i <;> norm_num [K]
  have hv : ∀ i j, 0 < v i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [v]
  have hme : IsMarketEquilibriumPair K v p b := isMarketEquilibriumPair_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [p], fun i ↦ isOptimalBudgetAllocation_of_const_ratio
      (c := 2) (mem_budgetSet_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [b],
        by fin_cases i <;> simp [Fin.sum_univ_two, b, K] <;> norm_num⟩)
      (by fin_cases i <;> simp [Fin.sum_univ_two, b, K] <;> norm_num) (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [v, p]),
    fun j ↦ by fin_cases j <;> simp [totalGoodSpending_apply, b, p] <;> norm_num⟩
  have hlarge : ∀ i j, K i / p j ≤ 5 / 7 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [K, p]
  have hβ : ∀ k : Fin 3, bangPerBuck v p k = 2 := fun k ↦ by
    rw [bangPerBuck_def]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [v, p]) ?_
    have h0 := Finset.le_sup' (fun j : Fin 2 ↦ v k j / p j) (Finset.mem_univ 0)
    norm_num [v, p] at h0; exact h0
  have hno_one : ∀ k, ¬ (1 - (5 / 7 : ℝ) < bangPerBuck v p k ∧ bangPerBuck v p k ≤ 1) := by
    intro k; rw [hβ k]; norm_num
  have hmain := marketEquilibrium_to_approxNash hK (fun i j ↦ (hv i j).le) hme
    (by norm_num) (by norm_num) hlarge hno_one
  have hΔ_pos : 0 < approxNashDelta v p (5 / 7) := by
    rw [approxNashDelta_def]; dsimp only
    have hmem : (0 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 ↦ 1 < bangPerBuck v p i) := by
      simp [hβ 0]
    split_ifs with hS
    · have hle := Finset.le_sup'
        (fun i : Fin 3 ↦ (bangPerBuck v p i / (1 - 5 / 7) - 1) / (bangPerBuck v p i - 1) - 1) hmem
      rw [hβ 0] at hle; linarith
    · exact False.elim (hS ⟨0, hmem⟩)
  exact ⟨K, v, p, b, 5 / 7, hK, hv, by norm_num [p], hme, by norm_num, by norm_num, hlarge,
    hno_one, hΔ_pos, hmain.2⟩

end Papers.arxiv_2103_08529
