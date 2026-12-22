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

public import Papers.arxiv_2103_06392.ExposureVariance
public import Papers.arxiv_2103_06392.Bipartite.FallbackAsymptotic
public import Papers.arxiv_2103_06392.Bipartite.VarConsistency

/-
Non-vacuity witness for Prop 5.2 (`fallback_asymp_unbiased`, `varHat'_asymp_unbiased`) with a
non-empty set of degenerate pairs.

The sequence `Mix`: experiment `n` has `n + 1` outcome units. Unit `0` is linked to one private
diversion unit with weight `1`, so its exposure is binary and `det Σ₀₀ = 0`; every other unit is
linked to two private diversion units with weight `1/2` each. Clusters are singletons, `p = 1/2` and
`y = 1 + x`. The degenerate pairs are exactly `𝓔 = {(0, 0)}` (`degPairs_mix`), so
`|𝓔|/n = 1/(n + 1) → 0`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Bipartite

namespace NetworkInterference
namespace Harshaw
namespace WitnessFallback

/-- Weights: unit `0` puts weight `1` on `(0, false)`; unit `i ≠ 0` puts `1/2` on each of
`(i, false)` and `(i, true)`. -/
noncomputable def wt (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 1) × Bool) : ℝ :=
  if j.1 = i then (if i = 0 then (if j.2 then 0 else 1) else 1 / 2) else 0

/-- The bipartite graph of experiment `n`. -/
noncomputable def graph (n : ℕ) : BGraph (Fin (n + 1)) (Fin (n + 1) × Bool) where
  w := wt n
  w_nonneg i j := by unfold wt; split_ifs <;> norm_num
  row_sum i := by
    simp only [wt, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> norm_num

/-- **The witness sequence.** -/
@[expose] noncomputable def Mix : BipSeq (fun n => Fin (n + 1)) (fun n => Fin (n + 1) × Bool)
    (fun n => Fin (n + 1) × Bool) where
  G n := graph n
  clus _ := id
  p _ := 1 / 2
  hp0 _ := by norm_num
  hp1 _ := by norm_num
  α _ _ := 1
  β _ _ := 1

/-- The exposure of unit `i` in terms of its two coordinates. -/
lemma X_eq (n : ℕ) (i : Fin (n + 1)) (z : Fin (n + 1) × Bool → Bool) :
    Mix.X n i z = if i = 0 then ind (z (i, false))
      else (ind (z (i, false)) + ind (z (i, true))) / 2 := by
  simp only [BipSeq.X, BGraph.xc, BGraph.x, Mix, id, graph, wt, Fintype.sum_prod_type,
    Fintype.sum_bool, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Bool.false_eq_true, ite_false]
  split_ifs
  · ring
  · ring

/-- Distinct units have distinct exposures. -/
lemma X_ne (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) : Mix.X n j ≠ Mix.X n i := by
  intro h
  have h' := congrFun h fun c => decide (c.1 = i)
  rw [X_eq, X_eq] at h'
  simp [hij.symm] at h'

lemma p_pos (n : ℕ) (z : Fin (n + 1) × Bool → Bool) : 0 < (Mix.P n).p z :=
  cdesign_p_pos (Mix.p n) (Mix.hp0 n) (Mix.hp1 n) (by simp only [Mix]; norm_num)
    (by simp only [Mix]; norm_num) z

/-- Unit `0`'s exposure is binary, so its determinant vanishes. -/
lemma detD_zero (n : ℕ) : detD (Mix.P n) (Mix.X n 0) = 0 := by
  rw [detD_eq_zero_iff _ (p_pos n)]
  refine ⟨0, 1, fun z => ?_⟩
  rw [X_eq, ite_eq_left rfl]
  cases z (0, false) <;> simp

/-- Every other unit's exposure takes the three values `0`, `1/2` and `1`. -/
lemma detD_ne_zero (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ 0) :
    detD (Mix.P n) (Mix.X n i) ≠ 0 := by
  rw [Ne, detD_eq_zero_iff _ (p_pos n)]
  rintro ⟨a, b, h⟩
  have h0 := h fun _ => false
  have h1 := h fun _ => true
  have h2 := h fun c => c.2
  rw [X_eq, ite_eq_right hi] at h0 h1 h2
  simp only [ind_true, ind_false] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

lemma detSigma_ne_zero (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    detSigma (Mix.P n) (Mix.X n) i j ≠ 0 := fun h =>
  X_ne n i j hij (eq_of_detSigma_eq_zero (Mix.p n) (Mix.hp0 n) (Mix.hp1 n)
    (by simp only [Mix]; norm_num) (by simp only [Mix]; norm_num) (Mix.G n) (Mix.clus n) i j h)

/-- **The degenerate set is non-empty:** [`𝓔 = {(0, 0)}`](goal). -/
theorem degPairs_mix (n : ℕ) : degPairs (Mix.P n) (Mix.X n) = {(0, 0)} := by
  ext ⟨i, j⟩
  rw [mem_degPairs, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨hij, h⟩)
    · have hi : i = 0 := by_contra fun hi => detD_ne_zero n i hi h
      exact ⟨hi, hi⟩
    · exact absurd h (detSigma_ne_zero n i j hij)
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, detD_zero n⟩

lemma hpq (n : ℕ) : (1 / 4 : ℝ) ≤ Mix.p n * (1 - Mix.p n) := by simp only [Mix]; norm_num

lemma hM (n : ℕ) (k : Fin (n + 1)) (z : Fin (n + 1) × Bool → Bool) : |Mix.Y n k z| ≤ 2 := by
  have h := (Mix.G n).x_mem_Icc k (fun j => z (Mix.clus n j))
  change |1 + 1 * (Mix.G n).x k (fun j => z (Mix.clus n j))| ≤ 2
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

lemma hO (n : ℕ) (i : Fin (n + 1)) : (Mix.G n).outdeg i ≤ 2 := by
  unfold BGraph.outdeg
  have hsub : (univ.filter fun j => (Mix.G n).w i j ≠ 0) ⊆ {(i, false), (i, true)} := by
    rintro ⟨k, b⟩ hj
    have hj' : wt n i (k, b) ≠ 0 := (Finset.mem_filter.1 hj).2
    have hk : k = i := by_contra fun hk => hj' (by simp [wt, hk])
    subst hk
    cases b <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- The pairs outside `𝓔`, on which App. B.1's coefficients solve the normal equations. -/
@[expose] def good (n : ℕ) (i j : Fin (n + 1)) : Prop := ¬ (i = 0 ∧ j = 0)

instance (n : ℕ) : DecidableRel (good n) := fun _ _ => inferInstanceAs (Decidable (¬ _))

lemma solves_good (n : ℕ) (i j : Fin (n + 1)) (h : good n i j) :
    Solves (Mix.P n) (Mix.X n) i j (aC (Mix.P n) (Mix.X n) i j) (bC (Mix.P n) (Mix.X n) i j)
      (cC (Mix.P n) (Mix.X n) i j) := by
  refine solves_C _ _ i j (fun hij => ?_) (detSigma_ne_zero n i j)
  rw [detDiag_eq_detD]
  exact detD_ne_zero n i fun hi => h ⟨hi, hij ▸ hi⟩

lemma badPairs_good (n : ℕ) : badPairs (good n) = {(0, 0)} := by
  ext ⟨i, j⟩
  rw [mem_badPairs, Finset.mem_singleton, Prod.mk.injEq]
  exact not_not

lemma hcard : ∀ᶠ n in atTop, 0 < Fintype.card (Fin (n + 1)) :=
  Eventually.of_forall fun n => by simp

/-- **Prop 5.2 (printed estimator) is non-vacuous.** [Along `Mix`, where `𝓔 = {(0, 0)}`,
`E[n V̂'] − n Var τ̂ → 0`](goal). -/
theorem witness_prop_5_2 :
    Tendsto (fun n => (Fintype.card (Fin (n + 1)) : ℝ) *
      ((Mix.P n).E (varHatLit (Mix.P n) (Mix.X n) (aC (Mix.P n) (Mix.X n))
        (bC (Mix.P n) (Mix.X n)) (cC (Mix.P n) (Mix.X n)) (Mix.Y n)) - Mix.V n))
      atTop (𝓝 0) := by
  refine fallback_asymp_unbiased Mix (1 / 4) (by norm_num) hpq 2 hM _ _ _
    (fun n i j hij _ => solves_good n i j fun h => hij (h.1.trans h.2.symm)) hcard ?_
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => ?_
  rw [degPairs_mix, Finset.card_singleton, Fintype.card_fin]
  push_cast
  rfl

/-- **The repaired fallback's limit is non-vacuous.** [Along `Mix`, with `d_out = 2` and bad set
`{(0, 0)}`, `E[n V̂'] − n Var τ̂ → 0` for the fallback `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`](goal). -/
theorem witness_prop_5_2_repaired :
    Tendsto (fun n => (Fintype.card (Fin (n + 1)) : ℝ) *
      ((Mix.P n).E (varHat' (Mix.P n) (Mix.X n) (Mix.Y n) (good n) (aC (Mix.P n) (Mix.X n))
        (bC (Mix.P n) (Mix.X n)) (cC (Mix.P n) (Mix.X n))) - Mix.V n))
      atTop (𝓝 0) := by
  refine varHat'_asymp_unbiased Mix (1 / 4) (by norm_num) hpq 2 hM (fun _ => 2) hO good _ _ _
    solves_good hcard ?_
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [badPairs_good, Finset.card_singleton, Fintype.card_fin]
  push_cast
  ring

end WitnessFallback
end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
