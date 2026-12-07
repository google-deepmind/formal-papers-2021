module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. H. Liu, "Asynchronous finite differences
   in most probable distribution with finite numbers of particles", arXiv:2110.04155 (v2),
   https://arxiv.org/abs/2110.04155, DOI: https://doi.org/10.1016/j.aop.2022.168884. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2110_04155.DiscreteCalculus
public import Papers.arxiv_2110_04155.BoseDistribution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for Discrete Bose-Einstein Variations

This module formalizes concrete, genuine-carrier counterexamples to three mathematical claims in
Q. H. Liu, "Asynchronous finite differences in most probable distribution with finite numbers of
particles" (`arXiv:2110.04155v2`), under standard Lean axioms and all standing hypotheses of the
paper (`1 ≤ g`, integer occupations, real parameters):

1. `erratum_sol_distinct_branches_counterexample` and
   `erratum_sol_distinct_branches_diverge_witness`: evaluating the Section II second-order
   selection criterion Eq. (`Sol`) (`main.tex:314-327`) at the
   distinct branch solutions `n^ξ` rather than at a common occupation `n` fails to select the
   `1f2b` Bose-Einstein branch. At `g = 2`, `α = 0`, `β = 1`, `ε = Real.log (6 / 5)`, both
   `1f2b` (`n₂ = 10`) and `1b2b` (`n₄ = 5`) satisfy their stationary equations and `Δ² < 0`, yet
   `|pairDiff2FB ... 10| = Real.log (40 / 39) < Real.log (25 / 24) = |pairDiff2BB ... 5|`.
   At `g = 2`, `α = 0`, `β = 1`, `ε = Real.log 2`, `1f2b` yields finite `n₂ = 2` while `1b2b`
   yields `n₄ = 1` where the second-order `1b2b` branch diverges to `-∞` as `x → 1⁺`.
2. `erratum_tableV_deg_one_oneBtwoB_not_divergent` and
   `erratum_tableV_deg_one_oneBtwoF_boundary`: in Table V (`main.tex:596-619`) at the valid
   nondegenerate level `g = 1`, `boseSingleOmega 1 n = 1` for all `n`, `boseSecondArgBB 1 x = 1`
   for `x > 1`, and `-Real.log (boseSecondArgBB 1 x) → 0` (not `-∞`) as `x → 1⁺`, while the
   `1b2f` argument `(3 / 2) * (g - 1) / g` vanishes at `g = 1` and leaves `(0, ∞)`.
3. `erratum_tableV_n_zero_arg_eq_zero`: in the Table V caption (`main.tex:600-603`) at `n = 0`,
   the `1f2b` and `1b2b` second-order log arguments evaluate with nonzero denominators to `0`,
   not `-1`.
-/

public section

namespace Papers.arxiv_2110_04155

open Filter
open scoped fwdDiff Topology

section AsymptoticHelpers

private theorem tendsto_sub_one_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hlim : Tendsto (fun x : ℝ ↦ x - 1) (nhds (1 : ℝ)) (nhds ((1 : ℝ) - 1)) :=
      (continuous_sub_right (1 : ℝ)).tendsto 1
    rw [sub_self] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx

private theorem tendsto_neg_log_mul_div_sub_one_atBot {a b : ℝ}
    (ha : 0 < 1 + a) (hb : 0 < 1 + b) :
    Tendsto (fun x : ℝ ↦ -Real.log ((x / (x - 1)) * ((x + a) / (x + b))))
      (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have hinv : Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) (nhdsWithin 1 (Set.Ioi 1)) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_sub_one_nhdsGT_zero
  have hnum : Tendsto (fun x : ℝ ↦ x * ((x + a) / (x + b))) (nhds (1 : ℝ))
      (nhds (1 * ((1 + a) / (1 + b)))) := by
    refine tendsto_id.mul (Tendsto.div (tendsto_id.add tendsto_const_nhds)
      (tendsto_id.add tendsto_const_nhds) hb.ne')
  rw [one_mul] at hnum
  have hcoeff : Tendsto (fun x : ℝ ↦ x * ((x + a) / (x + b))) (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((1 + a) / (1 + b))) := hnum.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ ↦ (x / (x - 1)) * ((x + a) / (x + b)))
      (nhdsWithin 1 (Set.Ioi 1)) atTop := by
    have hmul := hcoeff.pos_mul_atTop (div_pos ha hb) hinv
    refine hmul.congr (fun x ↦ ?_)
    ring
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((x / (x - 1)) * ((x + a) / (x + b))))
      (nhdsWithin 1 (Set.Ioi 1)) atTop := Real.tendsto_log_atTop.comp hprod
  exact tendsto_neg_atTop_atBot.comp hlog

end AsymptoticHelpers

section ErrataCounterexamples

/-- Counterexample to evaluating Section II Eq. (`Sol`) (`main.tex:314-327`) at distinct
stationary branch solutions `n^ξ`: for `g = 2`, `α = 0`, `β = 1`, `ε = Real.log (6 / 5)`,
`n₂ = 10` solves the `1f2b` stationary equation (yielding the Bose-Einstein distribution) and
`n₄ = 5` solves the `1b2b` stationary equation; both satisfy `Δ² < 0`, yet `1b2b` at `n₄ = 5`
has strictly larger second-order magnitude `Real.log (25 / 24)` than `1f2b` at `n₂ = 10`
(`Real.log (40 / 39)`). -/
theorem erratum_sol_distinct_branches_counterexample :
    pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10 - (0 + 1 * Real.log (6 / 5)) = 0 ∧
      1 < Real.exp (0 + 1 * Real.log (6 / 5)) ∧
      ((10 : ℤ) : ℝ) = (2 : ℝ) / (Real.exp (0 + 1 * Real.log (6 / 5)) - 1) ∧
      pairDiffBB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5 - (0 + 1 * Real.log (6 / 5)) = 0 ∧
      pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10 < 0 ∧
      pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5 < 0 ∧
      |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10| = Real.log (40 / 39) ∧
      |pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5| = Real.log (25 / 24) ∧
      |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10| <
        |pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5| := by
  have hstat_fb :
      pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10 -
        (0 + 1 * Real.log (6 / 5)) = 0 := by
    rw [pairDiffFB_bose_stationary_iff (by omega) (by omega)]
    norm_num [Real.exp_log]
  have hbed := (boseDistribution_eq_of_oneFtwoB (g := 2) (n := 10) (by omega) (by omega)
    0 1 (Real.log (6 / 5))).mp hstat_fb
  have hstat_bb :
      pairDiffBB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5 -
        (0 + 1 * Real.log (6 / 5)) = 0 := by
    rw [pairDiffBB_bose_stationary_iff (by omega) (by omega)]
    norm_num [Real.exp_log]
  have h2fb_val :
      pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10 = -Real.log (40 / 39) := by
    rw [pairDiff2FB_bose (by omega) (by omega), boseSecondArgFB_apply]
    norm_num
  have h2bb_val :
      pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5 = -Real.log (25 / 24) := by
    rw [pairDiff2BB_bose (by omega) (by omega), boseSecondArgBB_apply]
    norm_num
  have h2fb_neg : pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10 < 0 := by
    rw [h2fb_val, neg_lt_zero]
    exact Real.log_pos (by norm_num)
  have h2bb_neg : pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5 < 0 := by
    rw [h2bb_val, neg_lt_zero]
    exact Real.log_pos (by norm_num)
  have habs_fb :
      |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10| = Real.log (40 / 39) := by
    rw [h2fb_val, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
  have habs_bb :
      |pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5| = Real.log (25 / 24) := by
    rw [h2bb_val, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
  have hlt :
      |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 10| <
        |pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 5| := by
    rw [habs_fb, habs_bb]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨hstat_fb, hbed.1, hbed.2, hstat_bb, h2fb_neg, h2bb_neg, habs_fb, habs_bb, hlt⟩

/-- Divergence witness for Eq. (`Sol`) and Remark 2 (`main.tex:314-335`) evaluated at distinct
stationary solutions: at `g = 2`, `α = 0`, `β = 1`, `ε = Real.log 2`, `n₂ = 2` solves `1f2b`
with finite `|Δ²| = Real.log (8 / 5)`, while `n₄ = 1` solves `1b2b` where the `1b2b`
second-order branch diverges to `-∞` as `x → 1⁺`. -/
theorem erratum_sol_distinct_branches_diverge_witness :
    pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 - (0 + 1 * Real.log 2) = 0 ∧
      1 < Real.exp (0 + 1 * Real.log 2) ∧
      ((2 : ℤ) : ℝ) = (2 : ℝ) / (Real.exp (0 + 1 * Real.log 2) - 1) ∧
      pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 < 0 ∧
      |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| = Real.log (8 / 5) ∧
      pairDiffBB (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (0 + 1 * Real.log 2) = 0 ∧
      Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB 2 x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have hstat_fb :
      pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 - (0 + 1 * Real.log 2) = 0 := by
    rw [pairDiffFB_bose_stationary_iff (by omega) (by omega)]
    norm_num [Real.exp_log]
  have hbed := (boseDistribution_eq_of_oneFtwoB (g := 2) (n := 2) (by omega) (by omega)
    0 1 (Real.log 2)).mp hstat_fb
  have h2fb_val :
      pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 = -Real.log (8 / 5) := by
    rw [pairDiff2FB_bose (by omega) (by omega), boseSecondArgFB_apply]
    norm_num
  have h2fb_neg : pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 < 0 := by
    rw [h2fb_val, neg_lt_zero]
    exact Real.log_pos (by norm_num)
  have habs_fb :
      |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| = Real.log (8 / 5) := by
    rw [h2fb_val, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
  have hstat_bb :
      pairDiffBB (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (0 + 1 * Real.log 2) = 0 := by
    rw [pairDiffBB_bose_stationary_iff (by omega) (by omega)]
    norm_num [Real.exp_log]
  have htend :
      Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB 2 x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot := by
    have hbase := tendsto_neg_log_mul_div_sub_one_atBot (a := (0 : ℝ)) (b := (1 : ℝ))
      (by norm_num) (by norm_num)
    refine hbase.congr (fun x ↦ ?_)
    rw [boseSecondArgBB_apply]
    have h1 : x + (2 : ℕ) - 2 = x + 0 := by push_cast; ring
    have h2 : x + (2 : ℕ) - 1 = x + 1 := by push_cast; ring
    rw [h1, h2]
  exact ⟨hstat_fb, hbed.1, hbed.2, h2fb_neg, habs_fb, hstat_bb, htend⟩

/-- Counterexample to Table V (`main.tex:596-619`) claiming `δ²f = -∞` for `1b2b` at `n = 1`
without excluding nondegenerate level `g = 1`: at `g = 1`, `boseSingleOmega 1 n = 1` identically,
`boseSecondArgBB 1 x = 1` for all `x > 1`, and `-Real.log (boseSecondArgBB 1 x)` converges to
`0` rather than `-∞` as `x → 1⁺`, whereas `-Real.log (boseSecondArgFB 1 x)` diverges to `-∞`. -/
theorem erratum_tableV_deg_one_oneBtwoB_not_divergent :
    (∀ n : ℕ, boseSingleOmega 1 n = 1) ∧
      (∀ n : ℕ, Real.log (boseSingleOmega 1 n : ℝ) = 0) ∧
      (∀ x : ℝ, 1 < x → boseSecondArgBB 1 x = 1 ∧ -Real.log (boseSecondArgBB 1 x) = 0) ∧
      Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB 1 x))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) ∧
      ¬ Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB 1 x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot ∧
      Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgFB 1 x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have homega : ∀ n : ℕ, boseSingleOmega 1 n = 1 := by
    intro n
    rw [boseSingleOmega_apply, Nat.add_sub_cancel, Nat.choose_self]
  have hlog_omega : ∀ n : ℕ, Real.log (boseSingleOmega 1 n : ℝ) = 0 := by
    intro n
    rw [homega n, Nat.cast_one, Real.log_one]
  have hbb_val : ∀ x : ℝ, 1 < x →
      boseSecondArgBB 1 x = 1 ∧ -Real.log (boseSecondArgBB 1 x) = 0 := by
    intro x hx
    have harg : boseSecondArgBB 1 x = 1 :=
      boseSecondArgBB_one x (by linarith) (by linarith)
    refine ⟨harg, ?_⟩
    rw [harg, Real.log_one, neg_zero]
  have htend_zero :
      Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB 1 x))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun x hx ↦ (hbb_val x hx).2.symm
  have hnot_bot :
      ¬ Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB 1 x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot := by
    intro hbot
    have hgt : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        (-1 : ℝ) < -Real.log (boseSecondArgBB 1 x) :=
      htend_zero (Ioi_mem_nhds (by norm_num))
    have hle : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        -Real.log (boseSecondArgBB 1 x) ≤ (-2 : ℝ) :=
      hbot (Iic_mem_atBot (-2 : ℝ))
    have hne : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨x, hx1, hx2⟩ := (hgt.and hle).exists
    linarith
  have htend_fb :
      Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgFB 1 x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot := by
    have hbase := tendsto_neg_log_mul_div_sub_one_atBot (a := (1 : ℝ)) (b := (2 : ℝ))
      (by norm_num) (by norm_num)
    refine hbase.congr (fun x ↦ ?_)
    rw [boseSecondArgFB_apply]
    congr 2
    push_cast
    ring
  exact ⟨homega, hlog_omega, hbb_val, htend_zero, hnot_bot, htend_fb⟩

/-- Boundary omission in Table V (`main.tex:596-619`) for `1b2f` at `g = 1`: the formula
`((3 : ℝ) / 2) * (g - 1) / g` vanishes at `g = 1`, leaving the positive real-log domain `(0, ∞)`,
and `pairDiff2BF` at `n = 1` requires `3 ≤ 1 + (g : ℤ)` (`2 ≤ g`). -/
theorem erratum_tableV_deg_one_oneBtwoF_boundary :
    ((3 : ℝ) / 2) * (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) = 0 ∧
      boseSecondArgBF 1 1 = 0 ∧
      boseSecondArgBF 1 1 ∉ Set.Ioi (0 : ℝ) ∧
      (∀ g : ℕ, (3 : ℤ) ≤ 1 + (g : ℤ) ↔ 2 ≤ g) ∧
      (∀ g : ℕ, 2 ≤ g →
        boseSecondArgBF g 1 ∈ Set.Ioi (0 : ℝ) ∧
          pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 =
            -Real.log (((3 : ℝ) / 2) * ((g : ℝ) - 1) / (g : ℝ))) := by
  refine ⟨by norm_num, ?_, ?_, fun g ↦ by omega, ?_⟩
  · rw [boseSecondArgBF_apply]
    norm_num
  · rw [boseSecondArgBF_apply]
    norm_num
  · intro g hg
    have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hpos : 0 < boseSecondArgBF g 1 := by
      refine boseSecondArgBF_pos (by norm_num) ?_
      linarith
    have harg :
        boseSecondArgBF g 1 = ((3 : ℝ) / 2) * ((g : ℝ) - 1) / (g : ℝ) := by
      have hg0 : (g : ℝ) ≠ 0 := by linarith
      have hden : (1 : ℝ) + (g : ℝ) - 1 = (g : ℝ) := by ring
      rw [boseSecondArgBF_apply, hden]
      field_simp
      ring
    refine ⟨hpos, ?_⟩
    rw [pairDiff2BF_bose (by omega) (by omega), Int.cast_one, harg]

/-- Refutation of the Table V caption (`main.tex:600-603`) claim that at `n = 0` the `1f2b` and
`1b2b` second-order variations run into `ln(-1)`: for `1 ≤ g`, `boseSecondArgFB g 0 = 0 ≠ -1`
with nonzero denominators `-1` and `g + 1`, and for `2 ≤ g`, `boseSecondArgBB g 0 = 0 ≠ -1`
with nonzero denominators `-1` and `g - 1`. -/
theorem erratum_tableV_n_zero_arg_eq_zero :
    (∀ g : ℕ, 1 ≤ g →
      (boseSecondArgFB g 0 = 0 ∧ boseSecondArgFB g 0 ≠ -1 ∧
        (0 : ℝ) - 1 ≠ 0 ∧ (0 : ℝ) + (g : ℝ) + 1 ≠ 0)) ∧
    (∀ g : ℕ, 2 ≤ g →
      (boseSecondArgBB g 0 = 0 ∧ boseSecondArgBB g 0 ≠ -1 ∧
        (0 : ℝ) - 1 ≠ 0 ∧ (0 : ℝ) + (g : ℝ) - 1 ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hfb : boseSecondArgFB g 0 = 0 := by
      rw [boseSecondArgFB_apply]
      ring
    refine ⟨hfb, ?_, by norm_num, by linarith⟩
    rw [hfb]
    norm_num
  · intro g hg
    have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hbb : boseSecondArgBB g 0 = 0 := by
      rw [boseSecondArgBB_apply]
      ring
    refine ⟨hbb, ?_, by norm_num, by linarith⟩
    rw [hbb]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2110_04155

end
