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

public import Papers.arxiv_2103_06392.Bipartite.VarianceEst
public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.ProductBlock
public import Mathlib.Algebra.Order.Chebyshev

/-
Exposure moments under the independent cluster design (§3.4), used in §5, §7 and
App. A.
- `xc_eq`: `xᵢ = ∑_C sᵢC 1[z_C]` with `sᵢC = ∑_{j ∈ C} wᵢⱼ`.
- `E_xc`: `E xᵢ = p`.
- `Cov_xc`: `Cov(xᵢ, xₖ) = p(1−p) ∑_C sᵢC sₖC`, so `Cov_xc_nonneg`: no negative correlation
  (the remark at the end of §7.2).
- `Var_xc_ge`: `Var xᵢ ≥ p(1−p)/d_out(i)`; `Var_xc_pos`: `Var xᵢ > 0` for `0 < p < 1`.
- `sum_sum_ite_mem`: a double sum of a constant over a set of pairs.
- `Cov_fun_xc_zero`: if `Cov(xᵢ, xₖ) = 0` (and `0 < p < 1`), any functions of `xᵢ` and `xₖ`
  are uncorrelated. In particular `Cov(τ̂ᵢ, τ̂ₖ) = 0` (`Cov_tauI_zero`), so §5.1's zero rule is
  valid under cluster designs (compare `ZeroCovRule`).
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

/-- Summing a constant over the pairs in `E` gives `|E|` times the constant. -/
lemma sum_sum_ite_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Finset (ι × ι)) (r : ℝ) :
    ∑ i, ∑ j, (if (i, j) ∈ E then r else 0) = E.card * r := by
  rw [← Fintype.sum_prod_type' fun i j => if (i, j) ∈ E then r else 0]
  simp

variable {O D C : Type*} [Fintype O] [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]

/-- The [independent cluster design](goal) with a common treatment probability `p`. -/
@[expose] noncomputable def cdesign (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteDesign (C → Bool) :=
  clusterDesign (fun _ => p) (fun _ => hp0) (fun _ => hp1)

/-- The [cluster mass](goal) `sᵢC = ∑_{j : clus j = C} wᵢⱼ`. -/
@[expose] noncomputable def BGraph.s (G : BGraph O D) (clus : D → C) (i : O) (c : C) : ℝ :=
  ∑ j ∈ univ.filter (fun j => clus j = c), G.w i j

/-- The [exposure as a function of the cluster assignment](goal). -/
@[expose] def BGraph.xc (G : BGraph O D) (clus : D → C) (i : O) (zc : C → Bool) : ℝ :=
  G.x i (fun j => zc (clus j))

omit [DecidableEq D] [Fintype C] in
lemma BGraph.s_nonneg (G : BGraph O D) (clus : D → C) (i : O) (c : C) : 0 ≤ G.s clus i c :=
  Finset.sum_nonneg fun j _ => G.w_nonneg i j

omit [DecidableEq D] in
lemma BGraph.sum_s (G : BGraph O D) (clus : D → C) (i : O) : ∑ c, G.s clus i c = 1 := by
  unfold BGraph.s
  rw [Finset.sum_fiberwise]
  exact G.row_sum i

omit [DecidableEq D] in
lemma BGraph.xc_eq (G : BGraph O D) (clus : D → C) (i : O) (zc : C → Bool) :
    G.xc clus i zc = ∑ c, G.s clus i c * treatInd c zc := by
  unfold BGraph.xc BGraph.x BGraph.s
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := univ) (g := clus) (f := fun j => G.w i j * ind (zc (clus j)))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]
  rfl

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

lemma E_treatInd (c : C) : (cdesign p hp0 hp1).E (treatInd c) = p := by
  have h := bernoulliDesign_E_treatInd (fun _ : C => p) (fun _ => hp0) (fun _ => hp1) c
    (fun b => if b then (1 : ℝ) else 0)
  simp only [ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, add_zero] at h
  exact h

lemma Cov_treatInd (c c' : C) :
    (cdesign p hp0 hp1).Cov (treatInd c) (treatInd c') = if c = c' then p * (1 - p) else 0 := by
  split_ifs with h
  · subst h
    rw [FiniteDesign.Cov_self]
    exact bernoulliDesign_Var_treatInd (fun _ : C => p) (fun _ => hp0) (fun _ => hp1) c
  · exact bernoulliDesign_Cov_treatInd (fun _ : C => p) (fun _ => hp0) (fun _ => hp1) h

omit [DecidableEq D] in
/-- `E xᵢ = p` under the cluster design. -/
theorem E_xc (G : BGraph O D) (clus : D → C) (i : O) :
    (cdesign p hp0 hp1).E (G.xc clus i) = p := by
  classical
  have h : G.xc clus i = fun zc => ∑ c, G.s clus i c * treatInd c zc := by
    funext zc; exact G.xc_eq clus i zc
  rw [h, FiniteDesign.E_sum]
  simp_rw [FiniteDesign.E_const_mul, E_treatInd]
  rw [← Finset.sum_mul, G.sum_s, one_mul]

omit [DecidableEq D] in
/-- **Exposure covariance under a cluster design.** `Cov(xᵢ, xₖ) = p(1−p) ∑_C sᵢC sₖC`. -/
theorem Cov_xc (G : BGraph O D) (clus : D → C) (i k : O) :
    (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) =
      p * (1 - p) * ∑ c, G.s clus i c * G.s clus k c := by
  classical
  have h : ∀ i, G.xc clus i = fun zc => ∑ c, G.s clus i c * treatInd c zc := by
    intro i; funext zc; exact G.xc_eq clus i zc
  rw [h i, h k, FiniteDesign.Cov_linear_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Cov_treatInd]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [DecidableEq D] in
/-- Exposures are never negatively correlated under a cluster design. -/
theorem Cov_xc_nonneg (G : BGraph O D) (clus : D → C) (i k : O) :
    0 ≤ (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) := by
  classical
  rw [Cov_xc]
  exact mul_nonneg (mul_nonneg hp0 (by linarith)) (Finset.sum_nonneg fun c _ =>
    mul_nonneg (G.s_nonneg clus i c) (G.s_nonneg clus k c))

/-- The [out-degree](goal) of outcome unit `i`: the number of incident diversion units. -/
@[expose] noncomputable def BGraph.outdeg (G : BGraph O D) (i : O) : ℕ :=
  (univ.filter fun j => G.w i j ≠ 0).card

omit [DecidableEq D] in
/-- **Exposure variance lower bound.** `Var xᵢ ≥ p(1−p)/d_out(i)` (by Cauchy–Schwarz over the
clusters that `i` touches, of which there are at most `d_out(i)`). -/
theorem Var_xc_ge (G : BGraph O D) (clus : D → C) (i : O) :
    p * (1 - p) / G.outdeg i ≤ (cdesign p hp0 hp1).Var (G.xc clus i) := by
  classical
  classical
  rw [← FiniteDesign.Cov_self, Cov_xc]
  set T := (univ.filter fun j => G.w i j ≠ 0).image clus with hT
  have hsupp : ∀ c ∉ T, G.s clus i c = 0 := by
    intro c hc
    unfold BGraph.s
    refine Finset.sum_eq_zero fun j hj => ?_
    by_contra hw
    exact hc (Finset.mem_image.2 ⟨j, by simpa using hw, (Finset.mem_filter.1 hj).2⟩)
  have hsumT : ∑ c ∈ T, G.s clus i c = 1 := by
    rw [← G.sum_s clus i]
    exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hsupp c hc
  have hsq : ∑ c, G.s clus i c * G.s clus i c = ∑ c ∈ T, G.s clus i c ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) fun c _ hc => by rw [hsupp c hc]; ring]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun c => G.s clus i c)
  rw [hsumT, one_pow] at hcs
  have hTcard : (T.card : ℝ) ≤ G.outdeg i := by
    unfold BGraph.outdeg; exact_mod_cast Finset.card_image_le
  have hTpos : (0 : ℝ) < T.card := by
    rcases Finset.eq_empty_or_nonempty T with h | h
    · rw [h, Finset.sum_empty] at hsumT; norm_num at hsumT
    · exact_mod_cast h.card_pos
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  rw [hsq]
  calc p * (1 - p) / G.outdeg i ≤ p * (1 - p) / T.card :=
        div_le_div_of_nonneg_left hpq hTpos hTcard
    _ ≤ p * (1 - p) * ∑ c ∈ T, G.s clus i c ^ 2 := by
        rw [div_le_iff₀ hTpos]
        nlinarith [mul_le_mul_of_nonneg_left hcs hpq]

omit [DecidableEq D] in
/-- Exposure variances are positive under a cluster design with `0 < p < 1`. -/
lemma Var_xc_pos (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (k : O) : 0 < (cdesign p hp0 hp1).Var (G.xc clus k) := by
  classical
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hne : (univ.filter fun j => G.w k j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have := G.row_sum k
    rw [Finset.sum_eq_zero fun j _ => not_not.1 (h (Finset.mem_univ j))] at this
    norm_num at this
  have hdeg : 0 < (G.outdeg k : ℝ) := by unfold BGraph.outdeg; exact_mod_cast hne.card_pos
  exact lt_of_lt_of_le (div_pos hpq hdeg) (Var_xc_ge p hp0 hp1 G clus k)

omit [DecidableEq D] in
/-- `xᵢ` depends only on the clusters it touches. -/
lemma xc_dep (G : BGraph O D) (clus : D → C) (i : O) (zc zc' : C → Bool)
    (h : ∀ c ∈ univ.filter (fun c => G.s clus i c ≠ 0), zc c = zc' c) :
    G.xc clus i zc = G.xc clus i zc' := by
  classical
  rw [G.xc_eq, G.xc_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hs : G.s clus i c = 0
  · simp [hs]
  · unfold treatInd; rw [h c (by simpa using hs)]

omit [DecidableEq D] in
/-- **Zero exposure covariance implies independence under a cluster design.** If
`Cov(xᵢ, xₖ) = 0` and `0 < p < 1`, every function of `xᵢ` is uncorrelated with every
function of `xₖ`. -/
theorem Cov_fun_xc_zero (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (i k : O) (h0 : (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0)
    (F H : (C → Bool) → ℝ)
    (hF : ∀ zc zc', G.xc clus i zc = G.xc clus i zc' → F zc = F zc')
    (hH : ∀ zc zc', G.xc clus k zc = G.xc clus k zc' → H zc = H zc') :
    (cdesign p hp0 hp1).Cov F H = 0 := by
  classical
  classical
  rw [Cov_xc] at h0
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hsum : ∑ c, G.s clus i c * G.s clus k c = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hpq.ne'
    · exact h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (G.s_nonneg clus i c) (G.s_nonneg clus k c)).1 hsum
  refine FiniteDesign.Cov_prod_disjoint_zero _
    (univ.filter fun c => G.s clus i c ≠ 0) (univ.filter fun c => G.s clus k c ≠ 0) ?_ F H
    (fun w w' hw => hF w w' (xc_dep G clus i w w' hw))
    (fun w w' hw => hH w w' (xc_dep G clus k w w' hw))
  rw [Finset.disjoint_filter]
  intro c _ hi hk
  exact hk ((mul_eq_zero.1 (hterm c (Finset.mem_univ c))).resolve_left hi)

omit [DecidableEq D] in
/-- §5.1's zero rule is valid under an independent cluster design: `Cov(xᵢ, xₖ) = 0` implies
`Cov(τ̂ᵢ, τ̂ₖ) = 0` for any outcomes that are functions of the unit's own exposure. -/
theorem Cov_tauI_zero (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (μ : O → ℝ → ℝ) (i k : O)
    (h0 : (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0) :
    (cdesign p hp0 hp1).Cov
      (tauI (cdesign p hp0 hp1) (G.xc clus) (fun l z => μ l (G.xc clus l z)) i)
      (tauI (cdesign p hp0 hp1) (G.xc clus) (fun l z => μ l (G.xc clus l z)) k) = 0 :=
  Cov_fun_xc_zero p hp0 hp1 hp0' hp1' G clus i k h0 _ _
    (fun zc zc' h => by simp only [tauI, h])
    (fun zc zc' h => by simp only [tauI, h])

end Bipartite

end Papers.arxiv_2103_06392
