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

public import Papers.arxiv_2103_06392.Consistency
public import Papers.arxiv_2103_06392.ExposureVariance
public import Papers.arxiv_2103_06392.VarianceLemmas
public import Papers.arxiv_2103_06392.Design
public import Papers.arxiv_2103_06392.Bipartite.NonVacuity

/-
Non-vacuity witnesses on a small graph with overlapping exposures and on a sequence with
clusters of size two, for Harshaw et al. (arXiv:2103.06392v3). `Witness.lean` uses
`Bipartite.NonVacuity.W`, whose outcome units have private diversion units and singleton
clusters, so its summands are independent. These witnesses exercise the dependent case.

**The two-unit graph `G2`.** Two outcome units and two diversion units, singleton clusters,
`p = 1/2`, `y = 1 + x`:
`x₀ = (z₀ + z₁)/2`, `x₁ = (2z₀ + z₁)/3`. Both outcome units touch both diversion units, so
`d_div = d_out = 2`, and `Cov(x₀, x₁) = 1/8 ≠ 0`. The off-diagonal determinant is
`det Σ₀₁ = 1/36864 > 0`.

- `witness_B4_offdiag` (Lemma B.4 on the dependent pair `(0, 1)`), `witness_B3_offdiag`
  (Lemma B.3), `witness_B2` (Lemma B.2), `witness_A2` (Lemma A.2), `witness_mse_paper`
  (Thm 4.2, finite form).
- `witness_prop_7_1` (Prop 7.1's order equivalence: at `φ = 0`, merging the two singleton
  clusters does not decrease the Exposure-Design objective).

**The cycle sequence `Cyc`.** Experiment `n` has `n + 1` outcome and diversion units on a cycle,
`wᵢᵢ = wᵢ,ᵢ₊₁ = 1/2`, clusters `{2k, 2k+1}`, `p = 1/2`, `y = 1 + x`. Clusters have two units and
diversion units two neighbours (`cyc_cluster_two`, `cyc_divdeg_two`).

- `witness_cycle_consistent`: `erl_consistent_paper` (Thm 4.2) along `Cyc`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Bipartite

namespace NetworkInterference
namespace Harshaw
namespace WitnessSmall

/-! ### The two-unit graph -/

/-- The weights of `G2`. -/
noncomputable def w2 : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![2 / 3, 1 / 3]]

/-- The [two-unit graph](goal) with overlapping exposures. -/
noncomputable def G2 : BGraph (Fin 2) (Fin 2) where
  w := w2
  w_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [w2]
  row_sum i := by fin_cases i <;> simp [w2, Fin.sum_univ_two] <;> norm_num

/-- The design: independent fair coins on two singleton clusters. -/
noncomputable abbrev P2 : FiniteDesign (Fin 2 → Bool) :=
  cdesign (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)

/-- Exposure of unit 0 as a function of the two coins. -/
noncomputable def f0 (a b : Bool) : ℝ := 1 / 2 * ind a + 1 / 2 * ind b
/-- Exposure of unit 1 as a function of the two coins. -/
noncomputable def f1 (a b : Bool) : ℝ := 2 / 3 * ind a + 1 / 3 * ind b

lemma hX0 : G2.xc id 0 = fun z => f0 (z 0) (z 1) := by
  funext z; simp [BGraph.xc, BGraph.x, G2, w2, f0, Fin.sum_univ_two]

lemma hX1 : G2.xc id 1 = fun z => f1 (z 0) (z 1) := by
  funext z; simp [BGraph.xc, BGraph.x, G2, w2, f1, Fin.sum_univ_two]

/-- The average of a function of two fair coins. -/
noncomputable def A (F : Bool → Bool → ℝ) : ℝ :=
  (F false false + F false true + F true false + F true true) / 4

lemma E2 (F : Bool → Bool → ℝ) : P2.E (fun z => F (z 0) (z 1)) = A F := by
  rw [NonVacuity.E_two (1 / 2) _ _ (by decide : (0 : Fin 2) ≠ 1) F, A]
  ring

lemma Cov2 (F G : Bool → Bool → ℝ) :
    P2.Cov (fun z => F (z 0) (z 1)) (fun z => G (z 0) (z 1)) =
      A (fun a b => F a b * G a b) - A F * A G := by
  rw [FiniteDesign.Cov_eq, E2, E2]
  exact congrArg (· - A F * A G) (E2 fun a b => F a b * G a b)

lemma Cov2m (F G H : Bool → Bool → ℝ) :
    P2.Cov (fun z => F (z 0) (z 1) * G (z 0) (z 1)) (fun z => H (z 0) (z 1)) =
      A (fun a b => F a b * G a b * H a b) - A (fun a b => F a b * G a b) * A H :=
  Cov2 (fun a b => F a b * G a b) H

lemma Cov2mm (F G : Bool → Bool → ℝ) :
    P2.Cov (fun z => F (z 0) (z 1) * G (z 0) (z 1)) (fun z => F (z 0) (z 1) * G (z 0) (z 1)) =
      A (fun a b => F a b * G a b * (F a b * G a b)) - A (fun a b => F a b * G a b) ^ 2 := by
  rw [Cov2 (fun a b => F a b * G a b) (fun a b => F a b * G a b), sq]

/-- `Cov(x₀, x₁) = 1/8`: the two outcome units are dependent. -/
theorem Cov_x01 : P2.Cov (G2.xc id 0) (G2.xc id 1) = 1 / 8 := by
  rw [hX0, hX1, Cov2]; norm_num [A, f0, f1, ind]

/-- `det Σ₀₁ = 1/36864`. -/
theorem detSigma01 : detSigma P2 (G2.xc id) 0 1 = 1 / 36864 := by
  unfold detSigma prod
  simp only [hX0, hX1, ← FiniteDesign.Cov_self]
  rw [Cov2mm, Cov2m, Cov2m, Cov2, Cov2, Cov2]
  norm_num [A, f0, f1, ind]

lemma hM2 : ∀ k z, |linY (G2.xc id) (fun _ => 1) (fun _ => 1) k z| ≤ 2 := by
  intro k z
  have h := G2.x_mem_Icc k (fun j => z (id j))
  simp only [linY, BGraph.xc] at h ⊢
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma hO2 : ∀ i, G2.outdeg i ≤ 2 := fun i =>
  (card_filter_le _ _).trans (by simp)

lemma hD2 : ∀ j, G2.divdeg j ≤ 2 := fun j =>
  (card_filter_le _ _).trans (by simp)

lemma hκ2 : ∀ c : Fin 2, (univ.filter fun j : Fin 2 => id j = c).card ≤ 2 := fun c =>
  (card_filter_le _ _).trans (by simp)

/-- **Lemma B.4 on a dependent off-diagonal pair.** [On `G2`, `Var ĉ₀₁ ≤ 2 · 2⁴ ((2/(1/4))⁴ +
36864²)`](goal) for the closed-form coefficients. -/
theorem witness_B4_offdiag :
    P2.Var (covHat P2 (G2.xc id) (linY (G2.xc id) (fun _ => 1) (fun _ => 1)) 0 1
        (aC P2 (G2.xc id) 0 1) (bC P2 (G2.xc id) 0 1) (cC P2 (G2.xc id) 0 1)) ≤
      2 * 2 ^ 4 * (((2 : ℕ) / (1 / 2 * (1 - 1 / 2))) ^ 4 + 1 / (1 / 36864) ^ 2) :=
  Var_covHat_le_paper (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) G2 id
    (fun _ => 1) (fun _ => 1) 2 hM2 2 hO2 0 1 (1 / 36864) (by norm_num)
    (by rw [ite_eq_right_of_eq_false _ _ (by decide)]; exact detSigma01.symm.le)

/-- **Lemma B.3 on the off-diagonal pair.** [On `G2`, each closed-form coefficient of the pair
`(0, 1)` is at most `2 · 36864` in absolute value](goal). -/
theorem witness_B3_offdiag :
    |aC P2 (G2.xc id) 0 1| ≤ 2 / (1 / 36864) ∧ |bC P2 (G2.xc id) 0 1| ≤ 2 / (1 / 36864) ∧
      |cC P2 (G2.xc id) 0 1| ≤ 2 / (1 / 36864) :=
  abs_coef_le_paper P2 (G2.xc id) (fun k z => (G2.x_mem_Icc k _).1)
    (fun k z => (G2.x_mem_Icc k _).2) 0 1 (1 / 36864) (by norm_num)
    (by rw [ite_eq_right_of_eq_false _ _ (by decide)]; exact detSigma01.symm.le)

/-- **Lemma B.2 on `G2`.** [At most `4 · 2²` pairs touch `𝒩₀ ∪ 𝒩₁`](goal). -/
theorem witness_B2 : (b2Pairs G2 id 0 1).card ≤ 4 * 2 ^ 2 :=
  card_B2_pairs_le G2 id 2 (fun i => (card_filter_le _ _).trans (by simp)) 0 1

/-- **Lemma A.2 on `G2`.** [`Var xᵢ ≥ (1/4)/d_out(i)`](goal) under fair independent coins. -/
theorem witness_A2 (i : Fin 2) : 1 / 2 * (1 - 1 / 2) / G2.outdeg i ≤ P2.Var (G2.x i) :=
  Var_x_ge_paper P2 G2 i (1 / 2) (by norm_num) (by norm_num)
    (fun j => by
      have h := Cov_treatInd (1 / 2 : ℝ) (by norm_num) (by norm_num) j j
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), FiniteDesign.Cov_self] at h
      exact h)
    (fun j l hjl => by
      have h := Cov_treatInd (1 / 2 : ℝ) (by norm_num) (by norm_num) j l
      rw [ite_eq_right_of_eq_false _ _ (eq_false hjl)] at h
      exact h.ge)

/-- **Thm 4.2, finite form, on `G2`.** [The MSE of ERL is at most `2·2·2·(2(2 + 2·4))²/2`](goal). -/
theorem witness_mse_paper :
    P2.E (fun z => (erl P2 (G2.xc id) (linY (G2.xc id) (fun _ => 1) (fun _ => 1)) z
        - atte (G2.y (fun _ => 1) (fun _ => 1))) ^ 2) ≤
      ((2 : ℕ) * (2 : ℕ) * (2 : ℕ) : ℝ) * (2 * (2 + (2 : ℕ) / (1 / 2 * (1 - 1 / 2)))) ^ 2 /
        Fintype.card (Fin 2) :=
  mse_le_paper (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) G2 id
    (fun _ => 1) (fun _ => 1) 2 hM2 2 2 2 hκ2 hD2 hO2 (by simp)

/-- `ω₀₁ > 0` at `φ = 0` on `G2`. -/
lemma omega01_pos : 0 < omega G2 0 0 1 := by
  simp [omega, G2, w2, Fin.sum_univ_two]; norm_num

/-- **Prop 7.1 on `G2`.** [The merged clustering has Exposure-Design objective at least that of
the singleton clustering](goal), read off from Corr-Clust. -/
theorem witness_prop_7_1 :
    edObj P2 (G2.xc id) 0 ≤ edObj P2 (G2.xc (Function.update id 1 0)) 0 :=
  (exposureDesign_le_iff (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) G2 0
    (id : Fin 2 → Fin 2) (Function.update id 1 0)).2 (by
      have h10 : 0 < omega G2 0 1 0 := by simp [omega, G2, w2, Fin.sum_univ_two]; norm_num
      rw [corrClust_eq_sum_ite, corrClust_eq_sum_ite]
      simp [Fin.sum_univ_two, Function.update_apply]
      linarith [omega01_pos, h10])

/-! ### The cycle sequence -/

/-- Cycle weights on `n + 1` units: `wᵢᵢ = wᵢ,ᵢ₊₁ = 1/2`. -/
noncomputable def cycW (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  (if j = i then 1 / 2 else 0) + (if j = i + 1 then 1 / 2 else 0)

/-- The [cycle graph](goal) of experiment `n`. -/
noncomputable def cyc (n : ℕ) : BGraph (Fin (n + 1)) (Fin (n + 1)) where
  w := cycW n
  w_nonneg i j := by unfold cycW; split_ifs <;> norm_num
  row_sum i := by
    simp only [cycW, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num

/-- Clusters `{2k, 2k+1}`. -/
def cycClus (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) := ⟨j.val / 2, by omega⟩

/-- **The cycle sequence.** -/
noncomputable def Cyc : BipSeq (fun n => Fin (n + 1)) (fun n => Fin (n + 1))
    (fun n => Fin (n + 1)) where
  G n := cyc n
  clus n := cycClus n
  p _ := 1 / 2
  hp0 _ := by norm_num
  hp1 _ := by norm_num
  α _ _ := 1
  β _ _ := 1

lemma cyc_κ : ∀ n (c : Fin (n + 1)), (univ.filter fun j => Cyc.clus n j = c).card ≤ 2 := by
  intro n c
  have h := card_le_card_of_injOn (fun j : Fin (n + 1) => (⟨j.val % 2, by omega⟩ : Fin 2))
    (s := univ.filter fun j => Cyc.clus n j = c) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
    (by
      intro a ha b hb hab
      have ha' : a.val / 2 = c.val := by
        have := (mem_filter.1 (mem_coe.1 ha)).2
        simpa [Cyc, cycClus, Fin.ext_iff] using this
      have hb' : b.val / 2 = c.val := by
        have := (mem_filter.1 (mem_coe.1 hb)).2
        simpa [Cyc, cycClus, Fin.ext_iff] using this
      have hab' : a.val % 2 = b.val % 2 := by simpa using congrArg Fin.val hab
      ext; omega)
  simpa using h

lemma cyc_w_ne (n : ℕ) (i j : Fin (n + 1)) (h : (cyc n).w i j ≠ 0) : j = i ∨ j = i + 1 := by
  by_cases h1 : j = i
  · exact Or.inl h1
  by_cases h2 : j = i + 1
  · exact Or.inr h2
  exact absurd (by simp [cyc, cycW, h1, h2]) h

lemma cyc_D : ∀ n (j : Fin (n + 1)), (Cyc.G n).divdeg j ≤ 2 := by
  intro n j
  unfold BGraph.divdeg
  have hsub : (univ.filter fun i => (Cyc.G n).w i j ≠ 0) ⊆ {j, j - 1} := by
    intro i hi
    rcases cyc_w_ne n i j (mem_filter.1 hi).2 with h | h
    · simp [h]
    · simp [h]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

lemma cyc_O : ∀ n (i : Fin (n + 1)), (Cyc.G n).outdeg i ≤ 2 := by
  intro n i
  unfold BGraph.outdeg
  have hsub : (univ.filter fun j => (Cyc.G n).w i j ≠ 0) ⊆ {i, i + 1} := by
    intro j hj
    rcases cyc_w_ne n i j (mem_filter.1 hj).2 with h | h
    · simp [h]
    · simp [h]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

lemma cyc_M : ∀ n k z, |Cyc.Y n k z| ≤ 2 := by
  intro n k z
  have h := (cyc n).x_mem_Icc k (fun j => z (cycClus n j))
  simp only [BipSeq.Y, linY, BipSeq.X, BGraph.xc, Cyc] at h ⊢
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma cyc_growth : Tendsto (fun n => (((fun _ => 2 : ℕ → ℕ) n : ℝ) *
    ((fun _ => 2 : ℕ → ℕ) n : ℝ) ^ 3) / (Fintype.card (Fin (n + 1)) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((2 : ℝ) * 2 ^ 3)).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp [Fintype.card_fin]

/-- **Thm 4.2 along a sequence with clusters of size two.** [Along `Cyc`, the MSE of ERL tends to
zero and ERL is consistent](goal). -/
theorem witness_cycle_consistent :
    Tendsto (fun n => (Cyc.P n).E (fun z => (Cyc.est n z - Cyc.tau n) ^ 2)) atTop (𝓝 0) ∧
    FiniteDesign.TendstoInProb (fun n => Cyc.P n) (fun n => Cyc.est n) (fun n => Cyc.tau n) :=
  erl_consistent_paper Cyc (1 / 4) (by norm_num) (fun n => by simp only [Cyc]; norm_num) 2 cyc_M 2
    cyc_κ (fun _ => 2) (fun _ => 2) cyc_D cyc_O
    (Eventually.of_forall fun n => by simp [Fintype.card_fin]) cyc_growth

/-- In experiment `3` (four units), cluster `0` is `{0, 1}`. -/
theorem cyc_cluster_two : 2 ≤ (univ.filter fun j : Fin 4 => Cyc.clus 3 j = 0).card := by
  have : ({0, 1} : Finset (Fin 4)) ⊆ univ.filter fun j => Cyc.clus 3 j = 0 := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [Cyc, cycClus, Fin.ext_iff]
  exact (card_le_card this).trans' (by decide)

/-- In experiment `3`, diversion unit `1` is linked to outcome units `0` and `1`. -/
theorem cyc_divdeg_two : 2 ≤ (Cyc.G 3).divdeg 1 := by
  unfold BGraph.divdeg
  have : ({0, 1} : Finset (Fin 4)) ⊆ univ.filter fun i => (Cyc.G 3).w i 1 ≠ 0 := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [Cyc, cyc, cycW]
  exact (card_le_card this).trans' (by decide)

end WitnessSmall
end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
