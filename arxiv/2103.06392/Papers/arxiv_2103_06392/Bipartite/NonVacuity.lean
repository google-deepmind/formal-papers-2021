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

public import Papers.arxiv_2103_06392.Bipartite.CIValidity

/-
Non-vacuity of the asymptotic theorems (`erl_clt`, `varHat_consistent`, `ci_valid`).

We build one explicit sequence of bipartite experiments `W` satisfying every hypothesis of the
three theorems, and instantiate them.

The witness: experiment `n` has outcome units `Fin n` and diversion units `Fin n × Bool`;
unit `i` puts weight `1/2` on each of its two private diversion units `(i, false)`, `(i, true)`;
every diversion unit is its own cluster (`clus = id`, `κ = 1`); `p = 1/2` (`q = 1/4`);
`yᵢ = 1 + xᵢ` (`αᵢ = βᵢ = 1`, `M = 2`). Then `xᵢ ∈ {0, 1/2, 1}` w.p. `1/4, 1/2, 1/4`,
`d_div = 1`, `d_out = 2`, units are independent, and
- `E xᵢ = 1/2`, `Var xᵢ = 1/8`, `det Σᵢᵢ = 1/512` (so `Δ = 1/512`);
- `Cov(xᵢ, xⱼ) = 0` for `i ≠ j` (so `hΔoff` is vacuous);
- `Var τ̂ᵢ = 19`, `Var τ̂ = 19/n` (`W_V`), so `n Var τ̂ = 19` (the floor, `c = 19`);
- the growth conditions are `2¹⁰/n`, `2⁷/n`, `8·512²/n → 0`.
For `ci_valid`, `witness_exists_z` shows that for every `α ∈ (0, 1)` some `z ≥ 0` has
`Φ(z) = 1 − α/2` (intermediate value theorem), and `witness_ci_valid_exists` packages it.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace Bipartite

namespace NonVacuity

/-! ### Two-coordinate expectations under the cluster design -/

/-- Expectation of a function of two distinct coordinates under the independent cluster
design. -/
lemma E_two {C : Type*} [Fintype C] [DecidableEq C] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : C} (huv : u ≠ v) (F : Bool → Bool → ℝ) :
    (cdesign p hp0 hp1).E (fun z => F (z u) (z v)) =
      (1 - p) ^ 2 * F false false + (1 - p) * p * F false true + p * (1 - p) * F true false
        + p ^ 2 * F true true := by
  set P := cdesign (C := C) p hp0 hp1
  have hpt : (fun z : C → Bool => F (z u) (z v)) = fun z =>
      F false false + ((F true false - F false false) * treatInd u z
        + ((F false true - F false false) * treatInd v z
          + (F true true - F true false - F false true + F false false) *
            (treatInd u z * treatInd v z))) := by
    funext z
    unfold treatInd
    cases z u <;> cases z v <;> simp
  have hEu : P.E (fun z => treatInd u z) = p := E_treatInd p hp0 hp1 u
  have hEv : P.E (fun z => treatInd v z) = p := E_treatInd p hp0 hp1 v
  have huv' : P.E (fun z => treatInd u z * treatInd v z) = p ^ 2 := by
    have h := Cov_treatInd p hp0 hp1 u v
    rw [ite_eq_right huv, FiniteDesign.Cov_eq] at h
    have h1 : P.E (treatInd u) = p := E_treatInd p hp0 hp1 u
    have h2 : P.E (treatInd v) = p := E_treatInd p hp0 hp1 v
    rw [h1, h2] at h
    linear_combination h
  rw [hpt, P.E_add, P.E_const, P.E_add, P.E_const_mul, P.E_add, P.E_const_mul, P.E_const_mul,
    hEu, hEv, huv']
  ring

/-! ### The witness sequence -/

/-- Weights: unit `i` puts `1/2` on each of `(i, false)`, `(i, true)`. -/
noncomputable def wt (n : ℕ) (i : Fin n) (j : Fin n × Bool) : ℝ := if j.1 = i then 1 / 2 else 0

/-- The bipartite graph of experiment `n`. -/
noncomputable def graph (n : ℕ) : BGraph (Fin n) (Fin n × Bool) where
  w := wt n
  w_nonneg i j := by unfold wt; split_ifs <;> norm_num
  row_sum i := by
    simp only [wt, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- **The witness sequence.** -/
@[expose] noncomputable def W :
    BipSeq (fun n => Fin n) (fun n => Fin n × Bool) (fun n => Fin n × Bool) where
  G n := graph n
  clus _ := id
  p _ := 1 / 2
  hp0 _ := by norm_num
  hp1 _ := by norm_num
  α _ _ := 1
  β _ _ := 1

@[simp] lemma W_G (n : ℕ) : W.G n = graph n := rfl
@[simp] lemma W_clus (n : ℕ) : W.clus n = id := rfl
@[simp] lemma W_p (n : ℕ) : W.p n = 1 / 2 := rfl
@[simp] lemma W_α (n : ℕ) (i : Fin n) : W.α n i = 1 := rfl
@[simp] lemma W_β (n : ℕ) (i : Fin n) : W.β n i = 1 := rfl

lemma pair_ne {n : ℕ} (i : Fin n) : ((i, false) : Fin n × Bool) ≠ (i, true) := by simp

/-- Expectations of functions of unit `i`'s two coordinates. -/
lemma E_pair (n : ℕ) (i : Fin n) (F : Bool → Bool → ℝ) :
    (W.P n).E (fun z => F (z (i, false)) (z (i, true))) =
      (F false false + F false true + F true false + F true true) / 4 := by
  rw [BipSeq.P, E_two (W.p n) (W.hp0 n) (W.hp1 n) (pair_ne i) F, W_p]
  ring

/-- The exposure of unit `i` as a function of its two coordinates. -/
noncomputable def xv (a b : Bool) : ℝ := (ind a + ind b) / 2

lemma X_eq (n : ℕ) (i : Fin n) : W.X n i = fun z => xv (z (i, false)) (z (i, true)) := by
  funext z
  simp only [BipSeq.X, BGraph.xc, BGraph.x, W_G, W_clus, id, graph, wt, xv,
    Fintype.sum_prod_type, Fintype.sum_bool, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma E_X (n : ℕ) (i : Fin n) : (W.P n).E (W.X n i) = 1 / 2 := by
  rw [X_eq, E_pair]; norm_num [xv, ind]

lemma Var_X (n : ℕ) (i : Fin n) : (W.P n).Var (W.X n i) = 1 / 8 := by
  rw [FiniteDesign.Var_eq, E_X, X_eq, E_pair (F := fun a b => xv a b ^ 2)]
  norm_num [xv, ind]

/-- `det Σᵢᵢ = 1/512`. -/
lemma detDiag_eq (n : ℕ) (i : Fin n) : detDiag (W.P n) (W.X n) i = 1 / 512 := by
  have hprod : prod (W.X n) i i =
      fun z => xv (z (i, false)) (z (i, true)) * xv (z (i, false)) (z (i, true)) := by
    funext z; simp only [prod, X_eq]
  unfold detDiag
  rw [Var_X, hprod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_X, X_eq]
  rw [E_pair n i (fun a b => (xv a b * xv a b) ^ 2),
    E_pair n i (fun a b => xv a b * xv a b),
    E_pair n i (fun a b => xv a b * (xv a b * xv a b))]
  norm_num [xv, ind]

/-- The clusters of distinct units are disjoint, so their exposures are uncorrelated. -/
lemma Cov_X_zero (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (W.P n).Cov (W.X n i) (W.X n j) = 0 := by
  rw [BipSeq.P, BipSeq.X, Cov_xc]
  have hs : ∀ k c, (W.G n).s (W.clus n) k c = wt n k c := by
    intro k c
    unfold BGraph.s
    rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j => W.clus n j = c)
      (f := fun j => (W.G n).w k j) c (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (fun b hb hbc => by
        have h := (Finset.mem_filter.1 hb).2
        exact absurd h hbc)]
    rfl
  have h0 : ∀ c, (W.G n).s (W.clus n) i c * (W.G n).s (W.clus n) j c = 0 := by
    intro c
    rw [hs, hs]
    unfold wt
    split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hij | norm_num
  rw [Finset.sum_eq_zero fun c _ => h0 c, mul_zero]

/-- `τ̂ᵢ` as a function of unit `i`'s two coordinates. -/
noncomputable def tv (a b : Bool) : ℝ := (1 + 1 * xv a b) * (xv a b - 1 / 2) / (1 / 8)

lemma tau_eq (n : ℕ) (i : Fin n) :
    tauI (W.P n) (W.X n) (W.Y n) i = fun z => tv (z (i, false)) (z (i, true)) := by
  funext z
  simp only [tauI, BipSeq.Y, linY, W_α, W_β]
  rw [E_X, Var_X, X_eq]
  rfl

lemma Var_tau (n : ℕ) (i : Fin n) : (W.P n).Var (tauI (W.P n) (W.X n) (W.Y n) i) = 19 := by
  rw [tau_eq, FiniteDesign.Var_eq, E_pair (F := fun a b => tv a b ^ 2), E_pair]
  norm_num [tv, xv, ind]

lemma Cov_tau (n : ℕ) (i j : Fin n) :
    (W.P n).Cov (tauI (W.P n) (W.X n) (W.Y n) i) (tauI (W.P n) (W.X n) (W.Y n) j) =
      if i = j then 19 else 0 := by
  split_ifs with h
  · subst h; rw [FiniteDesign.Cov_self, Var_tau]
  · exact Cov_tauI_zero (W.p n) (W.hp0 n) (W.hp1 n) (by norm_num) (by norm_num) (W.G n)
      (W.clus n) (fun l t => W.α n l + W.β n l * t) i j (Cov_X_zero n i j h)

/-- **The variance of ERL in the witness:** `Var τ̂ = 19/n`. -/
theorem W_V (n : ℕ) : W.V n = 19 / n := by
  rw [BipSeq.V, BipSeq.est, Var_erl]
  simp only [Cov_tau, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

/-- The ATTE of the witness is `1` (for `n ≥ 1`). -/
theorem W_tau (n : ℕ) (hn : 0 < n) : W.tau n = 1 := by
  rw [BipSeq.tau, atte_linear]
  simp only [W_β, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### The hypotheses -/

lemma hpq : ∀ n, (1 / 4 : ℝ) ≤ W.p n * (1 - W.p n) := fun n => by rw [W_p]; norm_num

lemma hM : ∀ n k z, |W.Y n k z| ≤ 2 := by
  intro n k z
  have h := (W.G n).x_mem_Icc k (fun j => z (W.clus n j))
  simp only [BipSeq.Y, linY, W_α, W_β, BipSeq.X, BGraph.xc] at h ⊢
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

lemma hκ : ∀ n c, (univ.filter fun j => W.clus n j = c).card ≤ 1 := by
  intro n c
  exact Finset.card_le_one.2 fun a ha b hb =>
    (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm

lemma hD : ∀ n j, (W.G n).divdeg j ≤ 1 := by
  intro n j
  unfold BGraph.divdeg
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have ha' : wt n a j ≠ 0 := (Finset.mem_filter.1 ha).2
  have hb' : wt n b j ≠ 0 := (Finset.mem_filter.1 hb).2
  unfold wt at ha' hb'
  split_ifs at ha' hb' with h1 h2
  · exact h1.symm.trans h2
  · exact absurd rfl hb'
  · exact absurd rfl ha'
  · exact absurd rfl ha'

lemma hO : ∀ n i, (W.G n).outdeg i ≤ 2 := by
  intro n i
  unfold BGraph.outdeg
  have hsub : (univ.filter fun j => (W.G n).w i j ≠ 0) ⊆ {(i, false), (i, true)} := by
    intro j hj
    have hj' : wt n i j ≠ 0 := (Finset.mem_filter.1 hj).2
    unfold wt at hj'
    split_ifs at hj' with h
    · obtain ⟨k, b⟩ := j
      simp only at h
      subst h
      cases b <;> simp
    · exact absurd rfl hj'
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_pair (pair_ne i)]

lemma hfloor : ∀ᶠ n in atTop, (19 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) * W.V n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [W_V, Fintype.card_fin]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mul_div_cancel₀ _ this]

lemma hgrowth : Tendsto (fun n => (((fun _ => 1 : ℕ → ℕ) n : ℝ) ^ 4 *
    ((fun _ => 2 : ℕ → ℕ) n : ℝ) ^ 10) / (Fintype.card (Fin n) : ℝ)) atTop (𝓝 0) := by
  simp only [Fintype.card_fin]
  exact tendsto_const_div_atTop_nhds_zero_nat _

lemma hgrowth1 : Tendsto (fun n => (((fun _ => 1 : ℕ → ℕ) n : ℝ) ^ 3 *
    ((fun _ => 2 : ℕ → ℕ) n : ℝ) ^ 7) / (Fintype.card (Fin n) : ℝ)) atTop (𝓝 0) := by
  simp only [Fintype.card_fin]
  exact tendsto_const_div_atTop_nhds_zero_nat _

lemma hΔdiag : ∀ n i, (fun _ => (1 / 512 : ℝ)) n ≤ detDiag (W.P n) (W.X n) i := by
  intro n i; rw [detDiag_eq]

lemma hΔoff : ∀ n (i j : Fin n), i ≠ j → (W.P n).Cov (W.X n i) (W.X n j) ≠ 0 →
    (fun _ => (1 / 512 : ℝ)) n ≤ detSigma (W.P n) (W.X n) i j :=
  fun n i j hij h => absurd (Cov_X_zero n i j hij) h

lemma hΔgrowth : Tendsto (fun n => (((fun _ => 1 : ℕ → ℕ) n : ℝ) ^ 3 *
    ((fun _ => 2 : ℕ → ℕ) n : ℝ) ^ 3) / ((fun _ => (1 / 512 : ℝ)) n ^ 2 *
      Fintype.card (Fin n))) atTop (𝓝 0) := by
  simp only [Fintype.card_fin]
  have := tendsto_const_div_atTop_nhds_zero_nat ((1 : ℝ) ^ 3 * 2 ^ 3 / (1 / 512) ^ 2)
  refine this.congr fun n => ?_
  push_cast
  rw [div_div]

/-! ### The three theorems, instantiated -/

/-- **Thm 4.3 is non-vacuous.** For the witness, `Pr[(τ̂ − τ)/√Var τ̂ ≤ s] → Φ(s)`. -/
theorem witness_clt (s : ℝ) :
    Tendsto (fun n => (W.P n).Pr (fun z => (W.est n z - W.tau n) / Real.sqrt (W.V n) ≤ s))
      atTop (𝓝 (stdNormalCdf s)) :=
  erl_clt W (1 / 4) (by norm_num) hpq 2 (by norm_num) hM 1 hκ (fun _ => 1) (fun _ => 2) hD hO
    19 (by norm_num) hfloor hgrowth s

/-- **Thm 5.3 (corrected) is non-vacuous.** For the witness, `E[(n V̂ − n Var τ̂)²] → 0` and
`n V̂ − n Var τ̂ → 0` in probability (here `n Var τ̂ = 19`). -/
theorem witness_consistent :
    Tendsto (fun n => (W.P n).E (fun z => ((Fintype.card (Fin n) : ℝ) * W.vhat n z
        - (Fintype.card (Fin n) : ℝ) * W.V n) ^ 2)) atTop (𝓝 0) ∧
    FiniteDesign.TendstoInProb (fun n => W.P n)
      (fun n z => (Fintype.card (Fin n) : ℝ) * W.vhat n z)
      (fun n => (Fintype.card (Fin n) : ℝ) * W.V n) :=
  varHat_consistent W (1 / 4) (by norm_num) hpq 2 hM 1 hκ (fun _ => 1) (fun _ => 2) hD hO
    (fun _ => 1 / 512) (fun _ => by norm_num) hΔdiag hΔoff hgrowth1 hΔgrowth

/-- **Cor 5.4 (corrected) is non-vacuous**, for every `α` and every `z ≥ 0` with
`Φ(z) = 1 − α/2`: the coverage of `τ̂ ± z √V̂` tends to `1 − α`. -/
theorem witness_ci_valid (α z : ℝ) (hz0 : 0 ≤ z) (hz : stdNormalCdf z = 1 - α / 2) :
    Tendsto (fun n => (W.P n).Pr
      (fun ω => |W.tau n - W.est n ω| ≤ z * Real.sqrt (W.vhat n ω))) atTop (𝓝 (1 - α)) :=
  ci_valid W (1 / 4) (by norm_num) hpq 2 (by norm_num) hM 1 hκ (fun _ => 1) (fun _ => 2) hD hO
    19 (by norm_num) hfloor hgrowth (fun _ => 1 / 512) (fun _ => by norm_num) hΔdiag hΔoff
    hΔgrowth α z hz0 hz

/-- For every `α ∈ (0, 1)` there is a `z ≥ 0` with `Φ(z) = 1 − α/2`. -/
theorem witness_exists_z (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z, 0 ≤ z ∧ stdNormalCdf z = 1 - α / 2 := by
  have hcdf : stdNormalCdf = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) :=
    funext fun t => (ProbabilityTheory.cdf_eq_real _ t).symm
  have hlim : Tendsto stdNormalCdf atTop (𝓝 1) := by
    rw [hcdf]; exact ProbabilityTheory.tendsto_cdf_atTop _
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually (lt_mem_nhds (show 1 - α / 2 < 1 by linarith))).and
    (eventually_ge_atTop 0)).exists
  have h0 : stdNormalCdf 0 = 1 / 2 := by
    have := stdNormalCdf_neg 0
    rw [neg_zero] at this
    linarith
  obtain ⟨z, ⟨hz0, -⟩, hz⟩ := intermediate_value_Icc hT0 continuous_stdNormalCdf.continuousOn
    ⟨by rw [h0]; linarith, hT.le⟩
  exact ⟨z, hz0, hz⟩

/-- **Cor 5.4 for the witness, with `z` supplied:** for every `α ∈ (0, 1)` there is `z ≥ 0` with
`Φ(z) = 1 − α/2` and coverage of `τ̂ ± z √V̂` tending to `1 − α`. -/
theorem witness_ci_valid_exists (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z, 0 ≤ z ∧ stdNormalCdf z = 1 - α / 2 ∧
      Tendsto (fun n => (W.P n).Pr
        (fun ω => |W.tau n - W.est n ω| ≤ z * Real.sqrt (W.vhat n ω))) atTop (𝓝 (1 - α)) := by
  obtain ⟨z, hz0, hz⟩ := witness_exists_z α hα0 hα1
  exact ⟨z, hz0, hz, witness_ci_valid α z hz0 hz⟩

/-- The 95% interval: `α = 0.05`. -/
theorem witness_ci_valid_95 :
    ∃ z, 0 ≤ z ∧ stdNormalCdf z = 0.975 ∧
      Tendsto (fun n => (W.P n).Pr
        (fun ω => |W.tau n - W.est n ω| ≤ z * Real.sqrt (W.vhat n ω))) atTop (𝓝 0.95) := by
  obtain ⟨z, hz0, hz, h⟩ := witness_ci_valid_exists 0.05 (by norm_num) (by norm_num)
  refine ⟨z, hz0, by rw [hz]; norm_num, ?_⟩
  convert h using 2; norm_num

end NonVacuity

end Bipartite

end Papers.arxiv_2103_06392
