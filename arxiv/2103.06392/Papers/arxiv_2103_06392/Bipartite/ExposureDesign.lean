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

public import Papers.arxiv_2103_06392.Bipartite.ClusterMoments

/-
§7 and Appendix C.
- `exposureDesign_eq_corrClust` (**Prop 7.1**, with the factor `p(1−p)` that the paper's proof
  drops by writing `Cov(z)` entries as `1/2`): the Exposure-Design objective equals
  `p(1−p) ∑_C ∑_{j,j'∈C} ω_{jj'}`, with the ω sums running over the `n` outcome units.
- `E_spread` (**Prop C.1**, any design):
  `E[∑ᵢ (xᵢ − x̄)²] = ((n−1)/n)·obj(1/(n−1)) + ∑ᵢ (E xᵢ − Ē)²`;
  `E_spread_cluster`: under a {0,1} cluster design the constant is 0.
- `corrClust_cs` (**Prop C.2**, corrected): with `w_in = max{0, ω}` and `w_out = −min{0, ω}`;
  `corrClust_cs_paper_false`: the printed `w_out = min{0, ω}` fails.
- `mse_aa` (**§7.1**, A/A test): with zero slopes, `MSE = (1/n²) ∑ᵢ ∑ⱼ αᵢαⱼ Cov(xᵢ,xⱼ)/(VᵢVⱼ)`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

section General

variable {Ω O : Type*} [Fintype Ω] [Fintype O] [DecidableEq O]

/-- The [Exposure-Design objective](goal) `∑ᵢ Var xᵢ − φ ∑ᵢ ∑_{k≠i} Cov(xᵢ, xₖ)`. -/
@[expose] noncomputable def edObj (P : FiniteDesign Ω) (X : O → Ω → ℝ) (φ : ℝ) : ℝ :=
  ∑ i, P.Var (X i) - φ * ∑ i, ∑ k ∈ univ.erase i, P.Cov (X i) (X k)

lemma edObj_eq (P : FiniteDesign Ω) (X : O → Ω → ℝ) (φ : ℝ) :
    edObj P X φ = (1 + φ) * ∑ i, P.Var (X i) - φ * ∑ i, ∑ k, P.Cov (X i) (X k) := by
  unfold edObj
  have h : ∀ i, ∑ k ∈ univ.erase i, P.Cov (X i) (X k) =
      ∑ k, P.Cov (X i) (X k) - P.Var (X i) := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), P.Cov_self]; ring
  simp_rw [h, Finset.sum_sub_distrib]
  ring

/-- The [exposure spread](goal) `∑ᵢ (xᵢ − x̄)²` of Pouget-Abadie et al. (2019). -/
@[expose] noncomputable def spread (X : O → Ω → ℝ) (z : Ω) : ℝ :=
  ∑ i, (X i z - (1 / (Fintype.card O : ℝ)) * ∑ k, X k z) ^ 2

/-- **Prop C.1, any design.** The expected spread is `((n−1)/n)` times the Exposure-Design
objective at `φ = 1/(n−1)`, plus the spread of the exposure means. -/
theorem E_spread (P : FiniteDesign Ω) (X : O → Ω → ℝ) (hn : 1 < Fintype.card O) :
    P.E (spread X) =
      ((Fintype.card O - 1) / Fintype.card O : ℝ) * edObj P X (1 / (Fintype.card O - 1))
        + ∑ i, (P.E (X i) - (1 / (Fintype.card O : ℝ)) * ∑ k, P.E (X k)) ^ 2 := by
  set n : ℝ := (Fintype.card O : ℝ) with hn_def
  have hn0 : n ≠ 0 := by rw [hn_def]; positivity
  have hn1 : n - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by rw [hn_def]; exact_mod_cast hn
    linarith
  -- ∑ (aᵢ − ā)² = ∑ aᵢ² − (1/n)(∑ aᵢ)².
  have hid : ∀ a : O → ℝ, ∑ i, (a i - 1 / n * ∑ k, a k) ^ 2 =
      ∑ i, a i ^ 2 - 1 / n * (∑ k, a k) ^ 2 := by
    intro a
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Finset.sum_mul, ← Finset.mul_sum, nsmul_eq_mul, ← hn_def]
    field_simp
    ring
  have hsp : spread X = fun z => ∑ i, X i z ^ 2 - 1 / n * (∑ k, X k z) ^ 2 := by
    funext z; unfold spread; rw [hid (fun i => X i z)]
  rw [hsp, hid (fun i => P.E (X i)), P.E_sub, P.E_sum, P.E_const_mul, edObj_eq]
  -- E xᵢ² = Var xᵢ + (E xᵢ)², and E (∑ xₖ)² = ∑∑ Cov + (∑ E xₖ)².
  have hsq : ∀ i, P.E (fun z => X i z ^ 2) = P.Var (X i) + P.E (X i) ^ 2 := by
    intro i; rw [P.Var_eq]; ring
  have hsum2 : P.E (fun z => (∑ k, X k z) ^ 2) =
      ∑ i, ∑ k, P.Cov (X i) (X k) + (∑ k, P.E (X k)) ^ 2 := by
    have hv := P.Var_linear_comb univ (fun _ => (1 : ℝ)) X
    simp only [one_mul] at hv
    rw [P.Var_eq, P.E_sum] at hv
    linarith
  simp_rw [hsq]
  rw [hsum2, Finset.sum_add_distrib]
  field_simp
  ring

omit [DecidableEq O] in
/-- [The A/A mean squared error](goal) (§7.1, with the sum over the `n` outcome units): with zero
slopes, `E[τ̂²] = (1/n²) ∑ᵢ ∑ⱼ αᵢ αⱼ Cov(xᵢ, xⱼ)/(Var xᵢ Var xⱼ)`. -/
theorem mse_aa (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α : O → ℝ) (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.E (fun z => (erl P X (linY X α 0) z - 0) ^ 2) =
      (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j,
        α i * α j * P.Cov (X i) (X j) / (P.Var (X i) * P.Var (X j)) := by
  have hE : P.E (erl P X (linY X α 0)) = 0 := (E_erl_linear P X α 0 hV).trans (by simp)
  have h2 : P.E (fun z => (erl P X (linY X α 0) z - 0) ^ 2) = P.Var (erl P X (linY X α 0)) := by
    rw [P.Var_eq, hE]; simp
  rw [h2, Var_erl]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hEi : P.E (tauI P X (linY X α 0) i) = 0 := E_tauI_linear P X α 0 i (hV i)
  have hEj : P.E (tauI P X (linY X α 0) j) = 0 := E_tauI_linear P X α 0 j (hV j)
  unfold FiniteDesign.Cov
  rw [hEi, hEj]
  rw [show (α i * α j * P.E (fun z => (X i z - P.E (X i)) * (X j z - P.E (X j)))
      / (P.Var (X i) * P.Var (X j))) =
      (α i * α j / (P.Var (X i) * P.Var (X j))) *
        P.E (fun z => (X i z - P.E (X i)) * (X j z - P.E (X j))) by ring, ← P.E_const_mul]
  refine P.E_congr fun z => ?_
  simp only [tauI, linY, Pi.zero_apply, zero_mul, add_zero, sub_zero]
  field_simp

end General

section Cluster

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

/-- The [correlation-clustering weight](goal)
`ω_{jj'} = (1+φ) ∑ᵢ wᵢⱼ wᵢⱼ' − φ (∑ᵢ wᵢⱼ)(∑ᵢ wᵢⱼ')`, with `i` over the outcome units. -/
@[expose] noncomputable def omega (G : BGraph O D) (φ : ℝ) (j j' : D) : ℝ :=
  (1 + φ) * ∑ i, G.w i j * G.w i j' - φ * (∑ i, G.w i j) * (∑ i, G.w i j')

/-- The [Corr-Clust objective](goal) `∑_C ∑_{j,j' ∈ C} ω_{jj'}`. -/
@[expose] noncomputable def corrClust (ω : D → D → ℝ) (clus : D → C) : ℝ :=
  ∑ c, ∑ j ∈ univ.filter (fun j => clus j = c), ∑ j' ∈ univ.filter (fun j => clus j = c), ω j j'

omit [DecidableEq D] in
/-- **Prop 7.1.** The Exposure-Design objective of the cluster design is `p(1−p)` times the
Corr-Clust objective. -/
theorem exposureDesign_eq_corrClust (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D)
    (clus : D → C) (φ : ℝ) :
    edObj (cdesign p hp0 hp1) (G.xc clus) φ = p * (1 - p) * corrClust (omega G φ) clus := by
  classical
  -- Both sides are `p(1−p) ∑_C [(1+φ) ∑ᵢ sᵢC² − φ (∑ᵢ sᵢC)²]`.
  have hin : ∀ c, ∑ j ∈ univ.filter (fun j => clus j = c),
      ∑ j' ∈ univ.filter (fun j => clus j = c), omega G φ j j' =
      (1 + φ) * ∑ i, G.s clus i c * G.s clus i c - φ * (∑ i, G.s clus i c) ^ 2 := by
    intro c
    set F := univ.filter (fun j => clus j = c)
    have P1 : ∑ j ∈ F, ∑ j' ∈ F, ∑ i, G.w i j * G.w i j' = ∑ i, G.s clus i c * G.s clus i c := by
      unfold BGraph.s
      simp_rw [Finset.sum_mul_sum]
      calc ∑ j ∈ F, ∑ j' ∈ F, ∑ i, G.w i j * G.w i j'
          = ∑ j ∈ F, ∑ i, ∑ j' ∈ F, G.w i j * G.w i j' :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i, ∑ j ∈ F, ∑ j' ∈ F, G.w i j * G.w i j' := Finset.sum_comm
    have P2 : ∑ j ∈ F, ∑ j' ∈ F, (∑ i, G.w i j) * (∑ i, G.w i j') = (∑ i, G.s clus i c) ^ 2 := by
      have hd : ∑ j ∈ F, ∑ i, G.w i j = ∑ i, G.s clus i c := by
        unfold BGraph.s; exact Finset.sum_comm
      rw [sq, ← hd, Finset.sum_mul_sum]
    calc ∑ j ∈ F, ∑ j' ∈ F, omega G φ j j'
        = (1 + φ) * ∑ j ∈ F, ∑ j' ∈ F, ∑ i, G.w i j * G.w i j'
          - φ * ∑ j ∈ F, ∑ j' ∈ F, (∑ i, G.w i j) * (∑ i, G.w i j') := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j' _ => by unfold omega; ring
      _ = _ := by rw [P1, P2]
  have hL1 : ∑ i, p * (1 - p) * ∑ c, G.s clus i c * G.s clus i c =
      p * (1 - p) * ∑ c, ∑ i, G.s clus i c * G.s clus i c := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hL2 : ∑ i, ∑ k, p * (1 - p) * ∑ c, G.s clus i c * G.s clus k c =
      p * (1 - p) * ∑ c, (∑ i, G.s clus i c) ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    calc ∑ i, ∑ k, ∑ c, p * (1 - p) * (G.s clus i c * G.s clus k c)
        = ∑ i, ∑ c, ∑ k, p * (1 - p) * (G.s clus i c * G.s clus k c) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ c, ∑ i, ∑ k, p * (1 - p) * (G.s clus i c * G.s clus k c) := Finset.sum_comm
  rw [edObj_eq]
  simp_rw [← FiniteDesign.Cov_self, Cov_xc]
  unfold corrClust
  simp_rw [hin]
  rw [hL1, hL2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [DecidableEq D] in
/-- **Prop C.1 under a cluster design.** All exposure means equal `p`, so the constant vanishes
and the expected spread is exactly `((n−1)/n)·obj(1/(n−1))`. -/
theorem E_spread_cluster (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : BGraph O D) (clus : D → C)
    (hn : 1 < Fintype.card O) :
    (cdesign p hp0 hp1).E (spread (G.xc clus)) =
      ((Fintype.card O - 1) / Fintype.card O : ℝ) *
        edObj (cdesign p hp0 hp1) (G.xc clus) (1 / (Fintype.card O - 1)) := by
  classical
  rw [E_spread _ _ hn]
  simp_rw [E_xc]
  have hn0 : (Fintype.card O : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn0]

end Cluster

section CS

variable {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]

omit [DecidableEq D] [Fintype C] in
/-- **Prop C.2, corrected.** With `w_in = max{0, ω}` on in-cluster pairs and
`w_out = −min{0, ω} ≥ 0` on out-cluster pairs, Corr-Clust minus the constant `∑ min{0, ω}`
is the CS objective. -/
theorem corrClust_cs (ω : D → D → ℝ) (clus : D → C) :
    (∑ j, ∑ j', if clus j = clus j' then ω j j' else 0) - ∑ j, ∑ j', min 0 (ω j j') =
      ∑ j, ∑ j', if clus j = clus j' then max 0 (ω j j') else -min 0 (ω j j') := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  split_ifs
  · have := max_add_min 0 (ω j j'); linarith
  · ring

/-- **The printed Prop C.2 is false.** Two diversion units in different clusters with
`ω = [[0, −1], [−1, 0]]`: the left side is 2, the printed right side (`w_out = min{0, ω}`) is −2. -/
theorem corrClust_cs_paper_false :
    let ω : Fin 2 → Fin 2 → ℝ := fun j j' => if j = j' then 0 else -1
    let clus : Fin 2 → Fin 2 := id
    (∑ j, ∑ j', if clus j = clus j' then ω j j' else 0) - ∑ j, ∑ j', min 0 (ω j j') ≠
      ∑ j, ∑ j', if clus j = clus j' then max 0 (ω j j') else min 0 (ω j j') := by
  intro ω clus
  simp [ω, clus, Fin.sum_univ_two]
  norm_num

end CS

end Bipartite

end Papers.arxiv_2103_06392
