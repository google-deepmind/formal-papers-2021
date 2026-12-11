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

public import Papers.arxiv_2103_06392.Bipartite.Conservative

/-
The finite-sample step of Thm 4.2 (consistency).

Under an independent cluster design with `0 < p < 1`, cluster sizes `≤ κ`, outcome degrees
`≤ d_O`, diversion degrees `≤ d_D` and `|y| ≤ M`, the intermediate bound

  `E[(τ̂ − τ)²] ≤ κ d_D d_O · M² d_O / (p(1−p)) / n`   (`mse_le`)

holds; the printed bound `κ d_div d_out [M(2 + d_out/(p(1−p)))]²/n` (`mse_le_paper`) follows
from it. Each unit's error is controlled through its second moment
`E τ̂ᵢ² ≤ M²/Var xᵢ` (`E_tau_sq_le`). Ingredients:
- `Cov_tau_eq_zero_of_not_dep`: units that share no cluster have uncorrelated terms
  (`ClusterMoments`);
- `card_dep_le`: at most `κ d_D d_O` units share a cluster with `i` (App. A's dependency
  degree lemma);
- `Cov ≤ ½(Var + Var) ≤ M² d_O/(p(1−p))`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

/-- The [diversion degree](goal) of `j`: the number of incident outcome units. -/
@[expose] noncomputable def BGraph.divdeg (G : BGraph O D) (j : D) : ℕ :=
  (univ.filter fun i => G.w i j ≠ 0).card

/-- The [dependency neighborhood](goal) of `i`: outcome units sharing a cluster with `i`. -/
@[expose] noncomputable def BGraph.dep (G : BGraph O D) (clus : D → C) (i : O) : Finset O :=
  univ.filter fun k => ∑ c, G.s clus i c * G.s clus k c ≠ 0

omit [DecidableEq D] [DecidableEq O] in
/-- **Dependency degree** (App. A). `|Nᵢ| ≤ κ d_D d_O`. -/
theorem card_dep_le (G : BGraph O D) (clus : D → C) (κ dD dO : ℕ)
    (hκ : ∀ c, (univ.filter fun j => clus j = c).card ≤ κ)
    (hD : ∀ j, G.divdeg j ≤ dD) (hO : ∀ i, G.outdeg i ≤ dO) (i : O) :
    (G.dep clus i).card ≤ κ * dD * dO := by
  classical
  classical
  set suppI := univ.filter fun j => G.w i j ≠ 0
  have hsub : G.dep clus i ⊆ suppI.biUnion fun j =>
      (univ.filter fun j' => clus j' = clus j).biUnion fun j' =>
        univ.filter fun k => G.w k j' ≠ 0 := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk'
    have hsi : G.s clus i c ≠ 0 := left_ne_zero_of_mul hc
    have hsk : G.s clus k c ≠ 0 := right_ne_zero_of_mul hc
    obtain ⟨j, hj, hwj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsi
    obtain ⟨j', hj', hwj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsk
    have hcj : clus j = c := (Finset.mem_filter.1 hj).2
    have hcj' : clus j' = c := (Finset.mem_filter.1 hj').2
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, by simpa [suppI] using hwj, j', hcj'.trans hcj.symm, hwj'⟩
  calc (G.dep clus i).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ suppI, ((univ.filter fun j' => clus j' = clus j).biUnion fun j' =>
          univ.filter fun k => G.w k j' ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ suppI, κ * dD := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc _ ≤ ∑ j' ∈ univ.filter (fun j' => clus j' = clus j),
              (univ.filter fun k => G.w k j' ≠ 0).card := Finset.card_biUnion_le
          _ ≤ ∑ _j' ∈ univ.filter (fun j' => clus j' = clus j), dD :=
              Finset.sum_le_sum fun j' _ => hD j'
          _ = (univ.filter fun j' => clus j' = clus j).card * dD := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ κ * dD := Nat.mul_le_mul_right _ (hκ _)
    _ = suppI.card * (κ * dD) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ dO * (κ * dD) := Nat.mul_le_mul_right _ (hO i)
    _ = κ * dD * dO := by ring

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [DecidableEq O] [DecidableEq D] in
/-- Units outside `i`'s dependency neighborhood have uncorrelated ERL terms. -/
theorem Cov_tau_eq_zero_of_not_dep (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D)
    (clus : D → C) (α β : O → ℝ) (i k : O) (hk : k ∉ G.dep clus i) :
    (cdesign p hp0 hp1).Cov (tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i)
      (tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) k) = 0 := by
  classical
  have h0 : (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0 := by
    rw [Cov_xc]
    have : ∑ c, G.s clus i c * G.s clus k c = 0 := by
      by_contra h; exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [this, mul_zero]
  exact Cov_tauI_zero p hp0 hp1 hp0' hp1' G clus (fun l t => α l + β l * t) i k h0

omit [DecidableEq O] [DecidableEq D] in
/-- Intermediate step for Thm 4.2's finite-sample bound. Under an independent cluster design,
`E[(τ̂ − τ)²] ≤ κ d_D d_O · (M² d_O/(p(1−p))) / n`. -/
theorem mse_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (κ dD dO : ℕ) (hκ : ∀ c, (univ.filter fun j => clus j = c).card ≤ κ)
    (hD : ∀ j, G.divdeg j ≤ dD) (hO : ∀ i, G.outdeg i ≤ dO) (hn : 0 < Fintype.card O) :
    (cdesign p hp0 hp1).E (fun z =>
        (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) z
          - atte (G.y α β)) ^ 2) ≤
      (κ * dD * dO : ℝ) * (M ^ 2 * dO / (p * (1 - p))) / Fintype.card O := by
  classical
  set P := cdesign (C := C) p hp0 hp1
  set τ := tauI P (G.xc clus) (linY (G.xc clus) α β)
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hdeg : ∀ k, 0 < (G.outdeg k : ℝ) := by
    intro k
    have hne : (univ.filter fun j => G.w k j ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have := G.row_sum k
      rw [Finset.sum_eq_zero fun j _ => not_not.1 (h (Finset.mem_univ j))] at this
      norm_num at this
    unfold BGraph.outdeg; exact_mod_cast hne.card_pos
  have hVpos : ∀ k, 0 < P.Var (G.xc clus k) := fun k =>
    lt_of_lt_of_le (div_pos hpq (hdeg k)) (Var_xc_ge p hp0 hp1 G clus k)
  set B : ℝ := M ^ 2 * dO / (p * (1 - p))
  -- Each term's variance is at most `B`.
  have hvarB : ∀ k, P.Var (τ k) ≤ B := by
    intro k
    have h1 := E_tau_sq_le P (G.xc clus) α β M hM k (hVpos k)
    rw [E_tau_sq P (G.xc clus) α β k (hVpos k).ne'] at h1
    have h2 : M ^ 2 / P.Var (G.xc clus k) ≤ B := by
      have hV := Var_xc_ge p hp0 hp1 G clus k
      have hdk : (G.outdeg k : ℝ) ≤ dO := by exact_mod_cast hO k
      rw [div_le_div_iff₀ (hVpos k) hpq]
      rw [div_le_iff₀ (hdeg k)] at hV
      calc M ^ 2 * (p * (1 - p)) ≤ M ^ 2 * (P.Var (G.xc clus k) * G.outdeg k) :=
            mul_le_mul_of_nonneg_left hV (sq_nonneg M)
        _ ≤ M ^ 2 * (P.Var (G.xc clus k) * dO) := by
            gcongr
            exact (hVpos k).le
        _ = M ^ 2 * dO * P.Var (G.xc clus k) := by ring
    nlinarith [sq_nonneg (β k)]
  -- `Cov ≤ ½(Var + Var) ≤ B`.
  have hcovB : ∀ i k, P.Cov (τ i) (τ k) ≤ B := by
    intro i k
    have hvar : 0 ≤ P.Var (fun z => τ i z - τ k z) := P.E_nonneg fun z => sq_nonneg _
    rw [P.Var_sub] at hvar
    linarith [hvarB i, hvarB k]
  -- MSE = Var(τ̂).
  have hmse : P.E (fun z => (erl P (G.xc clus) (linY (G.xc clus) α β) z - atte (G.y α β)) ^ 2)
      = P.Var (erl P (G.xc clus) (linY (G.xc clus) α β)) := by
    have hunb : P.E (erl P (G.xc clus) (linY (G.xc clus) α β)) = atte (G.y α β) := by
      rw [atte_linear]
      exact E_erl_linear P (G.xc clus) α β fun i => (hVpos i).ne'
    rw [← hunb]; rfl
  rw [hmse, Var_erl]
  have hrow : ∀ i, ∑ k, P.Cov (τ i) (τ k) ≤ (κ * dD * dO : ℝ) * B := by
    intro i
    rw [← Finset.sum_subset (Finset.subset_univ (G.dep clus i)) fun k _ hk =>
      Cov_tau_eq_zero_of_not_dep p hp0 hp1 hp0' hp1' G clus α β i k hk]
    calc ∑ k ∈ G.dep clus i, P.Cov (τ i) (τ k) ≤ ∑ _k ∈ G.dep clus i, B :=
          Finset.sum_le_sum fun k _ => hcovB i k
      _ = (G.dep clus i).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (κ * dD * dO : ℝ) * B := by
          have hB : 0 ≤ B := div_nonneg (mul_nonneg (sq_nonneg M) (Nat.cast_nonneg _)) hpq.le
          have := card_dep_le G clus κ dD dO hκ hD hO i
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hB
  have hn' : (0 : ℝ) < Fintype.card O := by exact_mod_cast hn
  calc (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ k, P.Cov (τ i) (τ k)
      ≤ (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ _i : O, (κ * dD * dO : ℝ) * B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by positivity)
    _ = (κ * dD * dO : ℝ) * B / Fintype.card O := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end Bipartite

end Papers.arxiv_2103_06392
