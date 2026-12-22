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
public import Papers.arxiv_2103_06392.VarianceLemmas
public import Papers.arxiv_2103_06392.Bipartite.NonVacuity

/-
Non-vacuity witnesses for the Harshaw et al. (arXiv:2103.06392v3) results proved in this
directory. They reuse the sequence `Bipartite.NonVacuity.W`: experiment `n` has `n` outcome
units, each linked with weight `1/2` to two private diversion units, singleton clusters,
`p = 1/2` and `y = 1 + x`. So `κ = d_div = 1`, `d_out = 2`, `M = 2`, `Var xᵢ = 1/8`,
`n Var τ̂ = 19` and `det Σᵢᵢ = 1/512`.

- `witness_consistent`: `erl_consistent_paper` (Thm 4.2).
- `witness_wasserstein`: `erl_wasserstein_tendsto` (`Paper.thm_4_3_limit`, the Wasserstein form
  of Thm 4.3).
- `witness_var_floor`: `erl_clt_var_floor` (`Paper.remark_4_3`, the remark after Thm 4.3).
- `witness_lemma_A_4`: the hypotheses of `ross_wasserstein_le` (Lemma A.4) hold together for the
  errors `eᵢ = τ̂ᵢ − βᵢ` of one experiment, with `D = 2` and `σ = √(19/n) > 0`.
- `witness_wasserstein_finite`: `erl_wasserstein_of_bound` for one experiment, with every
  constant explicit.
- `witness_B4`: `Var_covHat_le_paper` (Lemma B.4) on a diagonal pair.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Bipartite Bipartite.NonVacuity

namespace NetworkInterference
namespace Harshaw
namespace Witness

lemma hgrowth_cons : Tendsto (fun n => (((fun _ => 1 : ℕ → ℕ) n : ℝ) *
    ((fun _ => 2 : ℕ → ℕ) n : ℝ) ^ 3) / (Fintype.card (Fin n) : ℝ)) atTop (𝓝 0) := by
  simp only [Fintype.card_fin]
  exact tendsto_const_div_atTop_nhds_zero_nat _

lemma hgrowth_floor : Tendsto (fun n => (((fun _ => 1 : ℕ → ℕ) n : ℝ) ^ 4 *
    ((fun _ => 2 : ℕ → ℕ) n : ℝ) ^ 4) / (Fintype.card (Fin n) : ℝ)) atTop (𝓝 0) := by
  simp only [Fintype.card_fin]
  exact tendsto_const_div_atTop_nhds_zero_nat _

/-- **Thm 4.2 is non-vacuous.** [On `W`, the MSE of ERL tends to
zero and ERL is consistent](goal). -/
theorem witness_consistent :
    Tendsto (fun n => (W.P n).E (fun z => (W.est n z - W.tau n) ^ 2)) atTop (𝓝 0) ∧
    FiniteDesign.TendstoInProb (fun n => W.P n) (fun n => W.est n) (fun n => W.tau n) :=
  erl_consistent_paper W (1 / 4) (by norm_num) hpq 2 hM 1 hκ (fun _ => 1) (fun _ => 2) hD hO
    hcard hgrowth_cons

/-- **Thm 4.3 is non-vacuous (Wasserstein form, `Paper.thm_4_3_limit`).** [On `W`,
`d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) → 0`](goal). -/
theorem witness_wasserstein :
    Tendsto (fun n => TauCeti.wassersteinEDist 1 ((W.P n).toMeasure.map fun z =>
      (W.est n z - W.tau n) / Real.sqrt (W.V n)) (ProbabilityTheory.gaussianReal 0 1))
      atTop (𝓝 0) :=
  erl_wasserstein_tendsto W (1 / 4) (by norm_num) hpq 2 (by norm_num) hM 1 hκ (fun _ => 1)
    (fun _ => 2) hD hO 19 (by norm_num) hfloor hgrowth

/-- **The remark after Thm 4.3 is non-vacuous.** [On `W` (where `Var xᵢ = 1/8`),
`Pr[(τ̂ − τ)/√Var τ̂ ≤ s] → Φ(s)` for every `s`](goal) under the relaxed growth condition. -/
theorem witness_var_floor (s : ℝ) :
    Tendsto (fun n => (W.P n).Pr (fun z => (W.est n z - W.tau n) / Real.sqrt (W.V n) ≤ s))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF s)) :=
  erl_clt_var_floor W (1 / 4) (by norm_num) hpq 2 (by norm_num) hM 1 hκ (fun _ => 1)
    (fun _ => 2) hD hO (1 / 8) (by norm_num) (fun n i => (Var_X n i).symm.le) 19 (by norm_num)
    hfloor hgrowth_floor s

lemma hK_W (n : ℕ) : ∀ i z, |tauI (W.P n) (W.X n) (W.Y n) i z - W.β n i| ≤ 20 := by
  intro i z
  refine (abs_tauI_sub_le (W.p n) (W.hp0 n) (W.hp1 n) (by rw [W_p]; norm_num)
    (by rw [W_p]; norm_num) (W.G n) (W.clus n) (W.α n) (W.β n) 2 (hM n) 2 (hO n) i z).trans ?_
  rw [W_p]; norm_num

lemma hm_W (n : ℕ) : ∀ i, ((W.G n).dep (W.clus n) i).card ≤ 2 := fun i =>
  (card_dep_le (W.G n) (W.clus n) 1 1 2 (hκ n) (hD n) (hO n) i).trans (by norm_num)

lemma hV_W (n : ℕ) (hn : 1 ≤ n) : 0 < W.V n := by
  rw [W_V n hn]; exact div_pos (by norm_num) (by exact_mod_cast hn)

/-- **Lemma A.4 is non-vacuous.** [For `W`'s experiment with `n ≥ 1` units, the errors
`eᵢ = τ̂ᵢ − βᵢ` satisfy every hypothesis of `ross_wasserstein_le` at once: dependency
neighbourhoods in PaperLib's pair sense of size at most `2`, finite fourth moments, mean zero,
and `Var((1/n) ∑ᵢ eᵢ) = σ²` with `σ = √(19/n) > 0`](goal). -/
theorem witness_lemma_A_4 (n : ℕ) (hn : 1 ≤ n) :
    let e := fun (i : Fin n) z => tauI (W.P n) (W.X n) (W.Y n) i z - W.β n i
    ProbabilityTheory.IsPairDependencyNeighborhood ((W.G n).dep (W.clus n)) e
        (W.P n).toMeasure ∧
      (∀ i, (((W.G n).dep (W.clus n)) i).card ≤ 2) ∧
      (∀ i, MeasureTheory.MemLp (e i) 4 (W.P n).toMeasure) ∧
      (∀ i, ∫ z, e i z ∂(W.P n).toMeasure = 0) ∧
      0 < Real.sqrt (19 / n) ∧
      ProbabilityTheory.variance (fun z => (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, e i z)
        (W.P n).toMeasure = Real.sqrt (19 / n) ^ 2 := by
  obtain ⟨hpd, h4, hmean, -, hvar⟩ := erl_errors_lemma_A_4 (W.p n) (W.hp0 n) (W.hp1 n)
    (by rw [W_p]; norm_num) (by rw [W_p]; norm_num) (W.G n) (W.clus n) (W.α n) (W.β n) 20
    (hK_W n) (hV_W n hn)
  refine ⟨hpd, hm_W n, h4, hmean, Real.sqrt_pos.2 ?_, ?_⟩
  · exact div_pos (by norm_num) (by exact_mod_cast hn)
  · rw [hvar]
    exact congrArg (· ^ 2) (congrArg Real.sqrt (W_V n hn))

/-- **The finite-sample Wasserstein bound, one experiment.** [For `W`'s experiment with
`n ≥ 1` units, `d_W((τ̂ − τ)/√Var τ̂, N(0, 1)) ≤ rossErr(2, n, 20, √(19/n))`](goal). -/
theorem witness_wasserstein_finite (n : ℕ) (hn : 1 ≤ n) :
    TauCeti.wassersteinEDist 1 ((W.P n).toMeasure.map fun z =>
        (W.est n z - W.tau n) / Real.sqrt (W.V n)) (ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal (rossErr 2 n 20 (Real.sqrt (19 / n))) := by
  have h := erl_wasserstein_of_bound (W.p n) (W.hp0 n) (W.hp1 n) (by rw [W_p]; norm_num)
    (by rw [W_p]; norm_num) (W.G n) (W.clus n) (W.α n) (W.β n) 20 (hK_W n) 2 (hm_W n)
    (hV_W n hn)
  rw [Fintype.card_fin] at h
  rw [show Real.sqrt (19 / n) = Real.sqrt (W.V n) by rw [W_V n hn]]
  exact h

/-- **Lemma B.4 is non-vacuous.** [On `W` (`p = 1/2`),
`Var ĉᵢᵢ ≤ 2 · 2⁴ ((2/(p(1−p)))⁴ + 512²)`](goal) for the closed-form diagonal coefficients. -/
theorem witness_B4 (n : ℕ) (i : Fin n) :
    (W.P n).Var (covHat (W.P n) (W.X n) (W.Y n) i i (aC (W.P n) (W.X n) i i)
        (bC (W.P n) (W.X n) i i) (cC (W.P n) (W.X n) i i)) ≤
      2 * 2 ^ 4 * (((2 : ℕ) / (W.p n * (1 - W.p n))) ^ 4 + 1 / (1 / 512) ^ 2) := by
  have h := Var_covHat_le_paper (W.p n) (W.hp0 n) (W.hp1 n) (by rw [W_p]; norm_num)
    (by rw [W_p]; norm_num) (W.G n) (W.clus n) (W.α n) (W.β n) 2 (hM n) 2 (hO n) i i (1 / 512)
    (by norm_num) (by simp only [ite_true]; exact (detDiag_eq n i).symm.le)
  exact h

end Witness
end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
