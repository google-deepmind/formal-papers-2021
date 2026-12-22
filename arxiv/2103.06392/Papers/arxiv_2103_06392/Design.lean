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

public import Papers.arxiv_2103_06392.Bipartite.ExposureDesign

/-
Harshaw et al. (arXiv:2103.06392v3), §7 and Appendix C: the Exposure-Design objective, its
Corr-Clust reformulation, beyond what `Bipartite/ExposureDesign.lean`
proves (Prop 7.1 as an identity, Prop C.1 for `{0,1}` assignments, Prop C.2 corrected).

- `exposureDesign_le_iff`, `exposureDesign_isMax_iff` (**Prop 7.1, "equivalent"**): for
  `0 < p < 1` the two objectives order clusterings identically, so they have the same maximizers.
- `corrClust_eq_sum_ite`: Corr-Clust is `∑ⱼ ∑ⱼ' 1[same cluster] ωⱼⱼ'` (App. C, `tr(Ω Z_𝒞)`).
- `phi_zero_single_cluster` (**§7.2, "when φ = 0 … the optimal solution is often a single
  cluster"**): at `φ = 0` all weights are non-negative and one cluster is always optimal.
- `edObj_le_sum_var`, `edObj_eq_sum_var_iff` (**§7.2, last remark**: "it is impossible to
  induce a negative correlation between exposures in the class of independent cluster designs,
  so the second term of the objective attains its maximum when the exposures are
  uncorrelated"): under a cluster design and `φ > 0`, the penalty term is `≤ 0`, with equality
  iff all exposures are uncorrelated.
- `E_spreadPM_cluster`, `exposureSpread_le_iff` (**Prop C.1 as printed, with `z ∈ {±1}ᵐ`**): the
  expected `±1` spread is `4 (n−1)/n` times Exposure-Design at `φ = 1/(n−1)`, so the two
  designs have the same maximizers.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Bipartite

namespace NetworkInterference
namespace Harshaw

section Cluster

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

omit [DecidableEq D] in
/-- **Prop 7.1, as an equivalence of problems.** For [`0 < p < 1`](hyp:hp0',hp1'), [clustering
`𝒞` has Exposure-Design objective at most that of `𝒞'`](goal) iff [its Corr-Clust objective is at
most that of `𝒞'`](goal). -/
theorem exposureDesign_le_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
    (G : BGraph O D) (φ : ℝ) (clus clus' : D → C) :
    edObj (cdesign p hp0 hp1) (G.xc clus) φ ≤ edObj (cdesign p hp0 hp1) (G.xc clus') φ ↔
      corrClust (omega G φ) clus ≤ corrClust (omega G φ) clus' := by
  classical
  rw [exposureDesign_eq_corrClust, exposureDesign_eq_corrClust]
  exact mul_le_mul_iff_right₀ (mul_pos hp0' (by linarith))

omit [DecidableEq D] in
/-- **Prop 7.1: the same maximizers.** For [`0 < p < 1`](hyp:hp0',hp1'), [`𝒞` maximizes
Exposure-Design over clusterings into `C`](goal) iff [it maximizes Corr-Clust](goal). The
quantifier ranges over maps `D → C` for a fixed label type `C`; this covers every partition of the
diversion units when `card C ≥ card D`. -/
theorem exposureDesign_isMax_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p)
    (hp1' : p < 1) (G : BGraph O D) (φ : ℝ) (clus : D → C) :
    (∀ clus' : D → C, edObj (cdesign p hp0 hp1) (G.xc clus') φ ≤
        edObj (cdesign p hp0 hp1) (G.xc clus) φ) ↔
      ∀ clus' : D → C, corrClust (omega G φ) clus' ≤ corrClust (omega G φ) clus :=
  forall_congr' fun clus' => exposureDesign_le_iff p hp0 hp1 hp0' hp1' G φ clus' clus

omit [DecidableEq D] in
/-- Corr-Clust is the sum of `ω` over ordered pairs in a common cluster. -/
theorem corrClust_eq_sum_ite (ω : D → D → ℝ) (clus : D → C) :
    corrClust ω clus = ∑ j, ∑ j', if clus j = clus j' then ω j j' else 0 := by
  unfold corrClust
  rw [← Finset.sum_fiberwise (s := univ) (g := clus)
    (f := fun j => ∑ j', if clus j = clus j' then ω j j' else 0)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : clus j = c := (Finset.mem_filter.1 hj).2
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j' _ => by rw [hj']; simp only [eq_comm]

omit [DecidableEq O] [DecidableEq D] in
/-- At `φ = 0` every Corr-Clust weight is non-negative. -/
lemma omega_zero_nonneg (G : BGraph O D) (j j' : D) : 0 ≤ omega G 0 j j' := by
  unfold omega
  simp only [zero_mul, sub_zero, add_zero, one_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (G.w_nonneg i j) (G.w_nonneg i j')

omit [DecidableEq D] in
/-- **At `φ = 0` a single cluster is optimal** (§7.2). For [any `p ∈ [0, 1]`](hyp:hp0,hp1),
[every clustering has Exposure-Design objective at most that of the one-cluster design
`𝒞 ≡ c₀`](goal), which treats all diversion units together. -/
theorem phi_zero_single_cluster (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D)
    (clus : D → C) (c₀ : C) :
    edObj (cdesign p hp0 hp1) (G.xc clus) 0 ≤
      edObj (cdesign p hp0 hp1) (G.xc (fun _ => c₀)) 0 := by
  classical
  rw [exposureDesign_eq_corrClust, exposureDesign_eq_corrClust]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 (by linarith))
  rw [corrClust_eq_sum_ite, corrClust_eq_sum_ite]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  simp only [ite_true]
  split_ifs
  · exact le_refl _
  · exact omega_zero_nonneg G j j'

omit [DecidableEq D] in
/-- **The penalty never helps under a cluster design** (§7.2, last remark). For [`φ ≥ 0`](hyp:hφ),
[the Exposure-Design objective is at most `∑ᵢ Var xᵢ`](goal), because cluster designs cannot
induce negative exposure correlations. -/
theorem edObj_le_sum_var (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D) (clus : D → C)
    (φ : ℝ) (hφ : 0 ≤ φ) :
    edObj (cdesign p hp0 hp1) (G.xc clus) φ ≤ ∑ i, (cdesign p hp0 hp1).Var (G.xc clus i) := by
  classical
  unfold edObj
  have : 0 ≤ ∑ i, ∑ k ∈ univ.erase i, (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Cov_xc_nonneg p hp0 hp1 G clus i k
  nlinarith

omit [DecidableEq D] in
/-- **When the penalty vanishes.** For [`φ > 0`](hyp:hφ), [the Exposure-Design objective equals
`∑ᵢ Var xᵢ`](goal) iff [all distinct exposures are uncorrelated](goal). -/
theorem edObj_eq_sum_var_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D)
    (clus : D → C) (φ : ℝ) (hφ : 0 < φ) :
    edObj (cdesign p hp0 hp1) (G.xc clus) φ = ∑ i, (cdesign p hp0 hp1).Var (G.xc clus i) ↔
      ∀ i k, i ≠ k → (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0 := by
  classical
  unfold edObj
  have hnn : ∀ i k, 0 ≤ (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) :=
    fun i k => Cov_xc_nonneg p hp0 hp1 G clus i k
  constructor
  · intro h i k hik
    have h0 : ∑ i, ∑ k ∈ univ.erase i, (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0 := by
      have : φ * ∑ i, ∑ k ∈ univ.erase i,
          (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hφ.ne'
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      hnn i k).1 h0 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn i k).1 h1 k
      (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩)
  · intro h
    have : ∑ i, ∑ k ∈ univ.erase i, (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus k) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk =>
        h i k (Ne.symm (Finset.mem_erase.1 hk).1)
    rw [this, mul_zero, sub_zero]

end Cluster

/-! ### Prop C.1 with `±1` assignments -/

section Spread

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

/-- The [`±1` exposure](goal) `∑ⱼ wᵢⱼ (2zⱼ − 1)` that Exposure-Spread uses (App. C: "`z ∈
{±1}ᵐ`"). -/
noncomputable def _root_.Papers.arxiv_2103_06392.Bipartite.BGraph.xpm (G : BGraph O D) (clus : D →
    C) (i : O) (zc : C → Bool) : ℝ :=
  ∑ j, G.w i j * (2 * ind (zc (clus j)) - 1)

omit [DecidableEq O] [DecidableEq D] [Fintype C] [DecidableEq C] in
lemma _root_.Papers.arxiv_2103_06392.Bipartite.BGraph.xpm_eq (G : BGraph O D) (clus : D →
    C) (i : O) (zc : C → Bool) :
    G.xpm clus i zc = 2 * G.xc clus i zc - 1 := by
  unfold BGraph.xpm BGraph.xc BGraph.x
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, G.row_sum i, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq O] in
/-- The spread is invariant under shifts and scales quadratically. -/
lemma spread_affine {Ω : Type*} (X : O → Ω → ℝ) (a b : ℝ) (z : Ω) :
    spread (fun i z => a * X i z + b) z = a ^ 2 * spread X z := by
  unfold spread
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hn : (Fintype.card O : ℝ) ≠ 0 := by
    have : 0 < Fintype.card O := Fintype.card_pos_iff.2 ⟨i⟩
    positivity
  field_simp
  ring

omit [DecidableEq D] in
/-- **Prop C.1 as printed (`z ∈ {±1}ᵐ`), cluster design.** [The expected `±1` exposure spread is
`4 (n−1)/n` times the Exposure-Design objective at `φ = 1/(n−1)`](goal). -/
theorem E_spreadPM_cluster (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D) (clus : D → C)
    (hn : 1 < Fintype.card O) :
    (cdesign p hp0 hp1).E (spread (G.xpm clus)) =
      4 * ((Fintype.card O - 1) / Fintype.card O : ℝ) *
        edObj (cdesign p hp0 hp1) (G.xc clus) (1 / (Fintype.card O - 1)) := by
  classical
  have h : spread (G.xpm clus) = fun z => 4 * spread (G.xc clus) z := by
    funext z
    have hx : G.xpm clus = fun i z => 2 * G.xc clus i z + (-1) := by
      funext i z; rw [G.xpm_eq]; ring
    rw [hx, spread_affine]; norm_num
  rw [h, FiniteDesign.E_const_mul, E_spread_cluster p hp0 hp1 G clus hn]
  ring

omit [DecidableEq D] in
/-- **Prop C.1: Exposure-Spread and Exposure-Design at `φ = 1/(n−1)` have the same
maximizers.** [Clustering `𝒞` has expected `±1` spread at most that of `𝒞'`](goal) iff [its
Exposure-Design objective at `φ = 1/(n−1)` is at most that of `𝒞'`](goal). -/
theorem exposureSpread_le_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D)
    (clus clus' : D → C) (hn : 1 < Fintype.card O) :
    (cdesign p hp0 hp1).E (spread (G.xpm clus)) ≤ (cdesign p hp0 hp1).E (spread (G.xpm clus')) ↔
      edObj (cdesign p hp0 hp1) (G.xc clus) (1 / (Fintype.card O - 1)) ≤
        edObj (cdesign p hp0 hp1) (G.xc clus') (1 / (Fintype.card O - 1)) := by
  classical
  rw [E_spreadPM_cluster p hp0 hp1 G clus hn, E_spreadPM_cluster p hp0 hp1 G clus' hn]
  have hn' : (1 : ℝ) < Fintype.card O := by exact_mod_cast hn
  exact mul_le_mul_iff_right₀ (by
    have : (0 : ℝ) < (Fintype.card O - 1) / Fintype.card O :=
      div_pos (by linarith) (by linarith)
    positivity)

end Spread

end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
