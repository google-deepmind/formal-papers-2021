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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2110_04155.DiscreteCalculus
public import Papers.arxiv_2110_04155.BoseDistribution
public import Papers.arxiv_2110_04155.BoltzmannFermi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Distributions with Finite Numbers of Particles (`n = 1` and Unified `n ≥ 1`)

This module formalizes Section IV of Q. H. Liu, "Asynchronous finite differences in most probable
distribution with finite numbers of particles" (`arXiv:2110.04155v2`), extending the exact
Bose-Einstein, Boltzmann, and Fermi-Dirac distributions to occupation numbers `n_i = 1` and
arbitrary finite particle numbers `N ≥ 1` under standard Lean axioms.

## Main declarations

* `totalParticles`, `totalEnergy`, `occupationProb`: total particle-number and energy constraints
  with occupation probability `ρ_i = n_i / N`, zero-occupation term elimination, and
  single-particle asymptotic probability vanishing.
* `bose_occupation_antitone`, `boltz_occupation_antitone`, `fermi_occupation_antitone`:
  monotone nonincreasing occupation ordering along ordered energy levels when degeneracies are
  nonincreasing.
* `tableV_oneFtwoF_stationary_iff`, `tableV_oneFtwoB_stationary_iff`,
  `tableV_oneBtwoF_stationary_iff`, `tableV_oneBtwoB_stationary_iff`,
  `tableV_oneFtwoF_secondOrder`, `tableV_oneBtwoF_secondOrder`,
  `tableV_oneFtwoB_tendsto_atBot`, `tableV_oneBtwoB_tendsto_atBot`: Table V first-order
  stationary equations and second-order variations at `n = 1` (noting that the denominator
  `g_i + 2` in the `1f2f` entry of Table V is a minor typographical subscript omission for
  `g_{i_max} + 2`).
* `bose_unified_delta_one_iff`, `singleParticle_unique_occupied_level`,
  `exists_other_occupied_level_of_two_le_totalParticles`, `boseDistribution_all_pos_int`:
  unified `δ ∈ {0, 1}` selection equation, single-particle distinguishability reduction to the
  Boltzmann `1b2b` branch, multi-particle exchangeability, and unified `n ≥ 1` Bose-Einstein
  distribution.
* `fermiSecondArgFB`, `fermiSecondArgBB`, `fermi_n_one_branches`,
  `fermi_n_one_secondOrder_finite`, `fermi_n_one_tendsto_atBot`, `fermiDistribution_all_pos_int`:
  `n = 1` Fermi-Dirac branches, finite vs negative-infinity second-order variations, and unified
  `n ≥ 1` Fermi-Dirac distribution.
* `nonvacuity_finiteParticles_single_and_tableV`: concrete joint non-vacuity witness.

## Source correspondence (`main.tex:571-664`)

* Constraints & probabilities (`Eq. LM`, `main.tex:573-591`): `totalParticles`, `totalEnergy`,
  `occupationProb`, `bose_occupation_antitone`, `boltz_occupation_antitone`,
  `fermi_occupation_antitone`.
* Table V (`main.tex:596-619`): `tableV_oneFtwoF_stationary_iff`–`tableV_oneBtwoB_stationary_iff`,
  `tableV_oneFtwoF_secondOrder`, `tableV_oneBtwoF_secondOrder`,
  `tableV_oneFtwoB_tendsto_atBot`, `tableV_oneBtwoB_tendsto_atBot`.
* Unified `δ ∈ {0, 1}` equation & single-particle limit (`main.tex:620-646`, `Eq. 643`):
  `bose_unified_delta_one_iff`, `singleParticle_unique_occupied_level`,
  `boseDistribution_all_pos_int`.
* Fermi `n ≥ 1` extension (`main.tex:648-664`, `Eq. 651`): `fermi_n_one_branches`,
  `fermi_n_one_tendsto_atBot`, `fermiDistribution_all_pos_int`.
-/

public section

namespace Papers.arxiv_2110_04155

open Filter
open scoped fwdDiff Topology

section ConstraintsAndMonotonicity

/-- Total particle count `N = ∑ i ≤ i_max, n i` across energy levels `0, ..., i_max`. -/
def totalParticles (i_max : ℕ) (n : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (i_max + 1), n i

/-- Unfolded definition of `totalParticles`. -/
theorem totalParticles_def (i_max : ℕ) :
    totalParticles i_max = fun n ↦ ∑ i ∈ Finset.range (i_max + 1), n i := by rfl

/-- Evaluation of `totalParticles`. -/
@[simp, grind =]
theorem totalParticles_apply (i_max : ℕ) (n : ℕ → ℕ) :
    totalParticles i_max n = ∑ i ∈ Finset.range (i_max + 1), n i := by rfl

/-- Total energy `E = ∑ i ≤ i_max, n i * ε i` across energy levels `0, ..., i_max`. -/
def totalEnergy (i_max : ℕ) (n : ℕ → ℕ) (ε : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (i_max + 1), (n i : ℝ) * ε i

/-- Unfolded definition of `totalEnergy`. -/
theorem totalEnergy_def (i_max : ℕ) :
    totalEnergy i_max = fun n ε ↦ ∑ i ∈ Finset.range (i_max + 1), (n i : ℝ) * ε i := by rfl

/-- Evaluation of `totalEnergy`. -/
@[simp, grind =]
theorem totalEnergy_apply (i_max : ℕ) (n : ℕ → ℕ) (ε : ℕ → ℝ) :
    totalEnergy i_max n ε = ∑ i ∈ Finset.range (i_max + 1), (n i : ℝ) * ε i := by rfl

/-- Occupation probability `ρ_i = n_i / N` relative to `totalParticles i_max n`. -/
noncomputable def occupationProb (i_max : ℕ) (n : ℕ → ℕ) (i : ℕ) : ℝ :=
  (n i : ℝ) / (totalParticles i_max n : ℝ)

/-- Unfolded definition of `occupationProb`. -/
theorem occupationProb_def (i_max : ℕ) (n : ℕ → ℕ) :
    occupationProb i_max n = fun i ↦ (n i : ℝ) / (totalParticles i_max n : ℝ) := by rfl

/-- Evaluation of `occupationProb`. -/
@[simp, grind =]
theorem occupationProb_apply (i_max : ℕ) (n : ℕ → ℕ) (i : ℕ) :
    occupationProb i_max n i = (n i : ℝ) / (totalParticles i_max n : ℝ) := by rfl

/-- Occupation probabilities are always nonnegative. -/
theorem occupationProb_nonneg (i_max : ℕ) (n : ℕ → ℕ) (i : ℕ) :
    0 ≤ occupationProb i_max n i := by
  rw [occupationProb_apply]
  positivity

/-- Occupation probabilities across levels `0, ..., i_max` sum to `1` whenever `1 ≤ N`. -/
theorem sum_occupationProb_eq_one {i_max : ℕ} {n : ℕ → ℕ}
    (hN : 1 ≤ totalParticles i_max n) :
    ∑ i ∈ Finset.range (i_max + 1), occupationProb i_max n i = 1 := by
  simp only [occupationProb_apply, div_eq_mul_inv, ← Finset.sum_mul]
  have hcast : (∑ i ∈ Finset.range (i_max + 1), (n i : ℝ)) = (totalParticles i_max n : ℝ) := by
    rw [totalParticles_apply, Nat.cast_sum]
  have hne : (totalParticles i_max n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : totalParticles i_max n ≠ 0)
  rw [hcast, mul_inv_cancel₀ hne]

/-- At any level with `n i = 1`, `occupationProb i_max n i` equals `N⁻¹`. -/
theorem occupationProb_eq_inv_of_one {i_max : ℕ} {n : ℕ → ℕ} {i : ℕ} (hni : n i = 1) :
    occupationProb i_max n i = (totalParticles i_max n : ℝ)⁻¹ := by
  rw [occupationProb_apply, hni, Nat.cast_one, one_div]

/-- Zero-occupation levels (`n i = 0`) contribute nothing to `totalParticles`. -/
theorem totalParticles_filter_pos (i_max : ℕ) (n : ℕ → ℕ) :
    totalParticles i_max n =
      ∑ i ∈ (Finset.range (i_max + 1)).filter (fun i ↦ 0 < n i), n i := by
  rw [totalParticles_apply, ← Finset.sum_filter_add_sum_filter_not (p := fun i ↦ 0 < n i)]
  have hzero : ∑ i ∈ (Finset.range (i_max + 1)).filter (fun i ↦ ¬ 0 < n i), n i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, not_lt, Nat.le_zero] at hi
    exact hi.2
  rw [hzero, add_zero]

/-- Zero-occupation levels (`n i = 0`) contribute nothing to `totalEnergy`. -/
theorem totalEnergy_filter_pos (i_max : ℕ) (n : ℕ → ℕ) (ε : ℕ → ℝ) :
    totalEnergy i_max n ε =
      ∑ i ∈ (Finset.range (i_max + 1)).filter (fun i ↦ 0 < n i), (n i : ℝ) * ε i := by
  rw [totalEnergy_apply, ← Finset.sum_filter_add_sum_filter_not (p := fun i ↦ 0 < n i)]
  have hzero :
      ∑ i ∈ (Finset.range (i_max + 1)).filter (fun i ↦ ¬ 0 < n i), (n i : ℝ) * ε i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, not_lt, Nat.le_zero] at hi
    rw [hi.2, Nat.cast_zero, zero_mul]
  rw [hzero, add_zero]

/-- A singly occupied level (`n k (i k) = 1`) has probability tending to `0` as total particle
number `N k → ∞`. -/
theorem occupationProb_tendsto_zero_of_one {i_max : ℕ → ℕ} {n : ℕ → ℕ → ℕ} {i : ℕ → ℕ}
    (hni : ∀ k, n k (i k) = 1)
    (htop : Tendsto (fun k ↦ totalParticles (i_max k) (n k)) atTop atTop) :
    Tendsto (fun k ↦ occupationProb (i_max k) (n k) (i k)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun k ↦ (totalParticles (i_max k) (n k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop
  refine (Tendsto.inv_tendsto_atTop hcast).congr fun k ↦ ?_
  exact (occupationProb_eq_inv_of_one (hni k)).symm

/-- Bose-Einstein occupation numbers are antitone along ordered energy levels when `0 ≤ β`,
degeneracies are nonincreasing, and `0 < α + β * ε 0`. -/
theorem bose_occupation_antitone {g : ℕ → ℕ} {ε : ℕ → ℝ} {α β : ℝ}
    (hε : ∀ {i j : ℕ}, i ≤ j → ε i ≤ ε j) (hβ : 0 ≤ β)
    (hg : ∀ {i j : ℕ}, i ≤ j → g j ≤ g i) (hα : 0 < α + β * ε 0)
    {i j : ℕ} (hij : i ≤ j) :
    (g j : ℝ) / (Real.exp (α + β * ε j) - 1) ≤ (g i : ℝ) / (Real.exp (α + β * ε i) - 1) := by
  have h0i : α + β * ε 0 ≤ α + β * ε i := by
    gcongr; exact hε (Nat.zero_le i)
  have hij_arg : α + β * ε i ≤ α + β * ε j := by
    gcongr; exact hε hij
  have hexp_gt : 1 < Real.exp (α + β * ε i) := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hα h0i)
  have hden_pos : 0 < Real.exp (α + β * ε i) - 1 := sub_pos.mpr hexp_gt
  have hden_le : Real.exp (α + β * ε i) - 1 ≤ Real.exp (α + β * ε j) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hij_arg) 1
  have hg_le : (g j : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hg hij
  exact div_le_div₀ (by positivity) hg_le hden_pos hden_le

/-- Boltzmann occupation numbers are antitone along ordered energy levels when `0 ≤ β` and
degeneracies are nonincreasing. -/
theorem boltz_occupation_antitone {g : ℕ → ℕ} {ε : ℕ → ℝ} (α : ℝ) {β : ℝ}
    (hε : ∀ {i j : ℕ}, i ≤ j → ε i ≤ ε j) (hβ : 0 ≤ β)
    (hg : ∀ {i j : ℕ}, i ≤ j → g j ≤ g i) {i j : ℕ} (hij : i ≤ j) :
    (g j : ℝ) * Real.exp (-(α + β * ε j)) ≤ (g i : ℝ) * Real.exp (-(α + β * ε i)) := by
  have hij_arg : α + β * ε i ≤ α + β * ε j := by
    gcongr; exact hε hij
  have hexp_le : Real.exp (-(α + β * ε j)) ≤ Real.exp (-(α + β * ε i)) :=
    Real.exp_le_exp.mpr (neg_le_neg hij_arg)
  have hg_le : (g j : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hg hij
  exact mul_le_mul hg_le hexp_le (Real.exp_pos _).le (by positivity)

/-- Fermi-Dirac occupation numbers are antitone along ordered energy levels when `0 ≤ β` and
degeneracies are nonincreasing. -/
theorem fermi_occupation_antitone {g : ℕ → ℕ} {ε : ℕ → ℝ} (α : ℝ) {β : ℝ}
    (hε : ∀ {i j : ℕ}, i ≤ j → ε i ≤ ε j) (hβ : 0 ≤ β)
    (hg : ∀ {i j : ℕ}, i ≤ j → g j ≤ g i) {i j : ℕ} (hij : i ≤ j) :
    (g j : ℝ) / (Real.exp (α + β * ε j) + 1) ≤ (g i : ℝ) / (Real.exp (α + β * ε i) + 1) := by
  have hij_arg : α + β * ε i ≤ α + β * ε j := by
    gcongr; exact hε hij
  have hden_pos : 0 < Real.exp (α + β * ε i) + 1 := by positivity
  have hden_le : Real.exp (α + β * ε i) + 1 ≤ Real.exp (α + β * ε j) + 1 :=
    add_le_add_left (Real.exp_le_exp.mpr hij_arg) 1
  have hg_le : (g j : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hg hij
  exact div_le_div₀ (by positivity) hg_le hden_pos hden_le

end ConstraintsAndMonotonicity

section TableFive

/-- Table V (`1f2f`) first-order stationary equation at `n = 1` (`1 ≤ g`). -/
theorem tableV_oneFtwoF_stationary_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) :
    pairDiffFF (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / (2 * Real.exp (α + β * ε) - 1) := by
  rw [pairDiffFF_bose_stationary_iff hg (by omega) α β ε]
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  set u : ℝ := Real.exp (α + β * ε)
  have hu : 0 < u := Real.exp_pos _
  norm_num only [Int.cast_one]
  constructor
  · intro h
    have hmul : 1 + (g : ℝ) = 2 * u := by linarith
    have hden : 2 * u - 1 ≠ 0 := by linarith
    exact (eq_div_iff hden).mpr (by linarith)
  · intro h
    have hden : 2 * u - 1 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      norm_num at h
    have hmul := (eq_div_iff hden).mp h
    linarith

/-- Table V (`1f2b`) first-order stationary equation at `n = 1` (`1 ≤ g`). -/
theorem tableV_oneFtwoB_stationary_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) :
    pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      1 < Real.exp (α + β * ε) ∧ (1 : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 1) := by
  simpa using boseDistribution_eq_of_oneFtwoB (g := g) (n := 1) hg (by omega) α β ε

/-- Table V (`1b2f`) first-order stationary equation at `n = 1` (`1 ≤ g`). -/
theorem tableV_oneBtwoF_stationary_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) :
    pairDiffBF (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / (2 * Real.exp (α + β * ε)) := by
  rw [pairDiffBF_bose_stationary_iff (by omega) (by omega) α β ε]
  set u : ℝ := Real.exp (α + β * ε)
  have hden : 2 * u ≠ 0 := mul_ne_zero two_ne_zero (Real.exp_pos _).ne'
  norm_num only [Int.cast_one]
  have h1 : (1 + (g : ℝ) - 1) / 2 = (g : ℝ) / 2 := by ring
  rw [h1]
  constructor
  · intro h
    have hmul : (g : ℝ) = 2 * u := by linarith
    exact (eq_div_iff hden).mpr (by linarith)
  · intro h
    have hmul := (eq_div_iff hden).mp h
    linarith

/-- Table V (`1b2b`) first-order stationary equation at `n = 1` (`1 ≤ g`). -/
theorem tableV_oneBtwoB_stationary_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) :
    pairDiffBB (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / Real.exp (α + β * ε) := by
  rw [pairDiffBB_bose_stationary_iff (by omega) (by omega) α β ε]
  have hden : Real.exp (α + β * ε) ≠ 0 := (Real.exp_pos _).ne'
  norm_num only [Int.cast_one]
  have h1 : (1 + (g : ℝ) - 1) / 1 = (g : ℝ) := by ring
  rw [h1, eq_div_iff hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Table V (`1f2f`) second-order variation at `n = 1` (`1 ≤ g`). Note that the source table
writes `g_i + 2` in the denominator as a subscript typo for `g_{i_max} + 2`. -/
theorem tableV_oneFtwoF_secondOrder {g : ℕ} (hg : 1 ≤ g) :
    pairDiff2FF (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 =
      -Real.log ((3 : ℝ) / 2 * (((g : ℝ) + 1) / ((g : ℝ) + 2))) := by
  rw [pairDiff2FF_bose hg (by omega), boseSecondArgFF_apply]
  norm_num only [Int.cast_one]
  congr 2
  ring

/-- Table V (`1b2f`) second-order variation at `n = 1` (`2 ≤ g`). -/
theorem tableV_oneBtwoF_secondOrder {g : ℕ} (hg : 2 ≤ g) :
    pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 =
      -Real.log ((3 : ℝ) / 2 * (((g : ℝ) - 1) / (g : ℝ))) := by
  rw [pairDiff2BF_bose (by omega) (by omega), boseSecondArgBF_apply]
  norm_num only [Int.cast_one]
  congr 2
  ring

private theorem tendsto_id_nhdsWithin_one_Ioi :
    Tendsto (fun x : ℝ ↦ x) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
  (tendsto_id : Tendsto id (nhds (1 : ℝ)) (nhds 1)).mono_left nhdsWithin_le_nhds

private theorem tendsto_neg_log_pole_mul_atBot {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Tendsto f (nhdsWithin 1 (Set.Ioi 1)) (nhds L))
    (hpos : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1), 0 < f x) :
    Tendsto (fun x : ℝ ↦ -Real.log ((x / (x - 1)) * f x)) (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have hid := tendsto_id_nhdsWithin_one_Ioi
  have h1 : Tendsto (fun x : ℝ ↦ (x - 1) / x) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := (hid.sub (tendsto_const_nhds (x := (1 : ℝ)))).div hid one_ne_zero
    rw [sub_self, zero_div] at h
    exact h
  have hprod0 : Tendsto (fun x : ℝ ↦ ((x - 1) / x) * (f x)⁻¹)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := h1.mul (hf.inv₀ hL.ne')
    rwa [zero_mul] at h
  have hprod : Tendsto (fun x : ℝ ↦ ((x - 1) / x) * (f x)⁻¹)
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod0 ?_
    filter_upwards [self_mem_nhdsWithin, hpos] with x hx hfx
    have hxgt : (1 : ℝ) < x := hx
    exact mul_pos (div_pos (by linarith) (by linarith)) (inv_pos.mpr hfx)
  refine (Real.tendsto_log_nhdsGT_zero.comp hprod).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [Function.comp_apply]
  rw [← Real.log_inv, mul_inv, inv_div]

/-- Divergence of the `1f2b` second-order variation to `-∞` as `x → 1⁺` (`1 ≤ g`). -/
theorem tableV_oneFtwoB_tendsto_atBot {g : ℕ} (hg : 1 ≤ g) :
    Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgFB g x)) (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hid := tendsto_id_nhdsWithin_one_Ioi
  have hf : Tendsto (fun x : ℝ ↦ (x + (g : ℝ)) / (x + (g : ℝ) + 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((1 + (g : ℝ)) / (1 + (g : ℝ) + 1))) :=
    (hid.add tendsto_const_nhds).div ((hid.add tendsto_const_nhds).add tendsto_const_nhds)
      (by linarith)
  have hpos : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1), 0 < (x + (g : ℝ)) / (x + (g : ℝ) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxgt : (1 : ℝ) < x := hx
    exact div_pos (by linarith) (by linarith)
  refine (tendsto_neg_log_pole_mul_atBot (div_pos (by linarith) (by linarith)) hf hpos).congr
    fun x ↦ by rw [boseSecondArgFB_apply]

/-- Divergence of the `1b2b` second-order variation to `-∞` as `x → 1⁺` (`2 ≤ g`). -/
theorem tableV_oneBtwoB_tendsto_atBot {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgBB g x)) (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hid := tendsto_id_nhdsWithin_one_Ioi
  have hf : Tendsto (fun x : ℝ ↦ (x + (g : ℝ) - 2) / (x + (g : ℝ) - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((1 + (g : ℝ) - 2) / (1 + (g : ℝ) - 1))) :=
    ((hid.add tendsto_const_nhds).sub tendsto_const_nhds).div
      ((hid.add tendsto_const_nhds).sub tendsto_const_nhds) (by linarith)
  have hpos : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1),
      0 < (x + (g : ℝ) - 2) / (x + (g : ℝ) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxgt : (1 : ℝ) < x := hx
    exact div_pos (by linarith) (by linarith)
  refine (tendsto_neg_log_pole_mul_atBot (div_pos (by linarith) (by linarith)) hf hpos).congr
    fun x ↦ by rw [boseSecondArgBB_apply]

end TableFive

section UnifiedBoseAndSingleParticle

/-- Unified `δ ∈ {0, 1}` occupation equation at `n = 1` (`1 ≤ g`), specializing at `δ = 1`
to `1f2b` and at `δ = 0` to `1b2b` (and the Boltzmann distribution). -/
theorem bose_unified_delta_one_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) {δ : ℝ}
    (hδ : δ = 0 ∨ δ = 1) :
    (1 : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - δ) ↔
      (δ = 1 ∧ pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0) ∨
      (δ = 0 ∧ pairDiffBB (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ∧
        (1 : ℝ) = (g : ℝ) * Real.exp (-(α + β * ε))) := by
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  rcases hδ with rfl | rfl
  · constructor
    · intro h
      right
      refine ⟨rfl, ?_, ?_⟩
      · rw [tableV_oneBtwoB_stationary_iff hg α β ε]
        simpa only [sub_zero] using h
      · have hne : Real.exp (α + β * ε) ≠ 0 := (Real.exp_pos _).ne'
        rw [sub_zero, eq_div_iff hne] at h
        rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff hne]
        exact h
    · rintro (⟨h01, _⟩ | ⟨_, hbb, _⟩)
      · norm_num at h01
      · rw [tableV_oneBtwoB_stationary_iff hg α β ε] at hbb
        simpa only [sub_zero] using hbb
  · constructor
    · intro h
      left
      refine ⟨rfl, ?_⟩
      rw [tableV_oneFtwoB_stationary_iff hg α β ε]
      have hne : Real.exp (α + β * ε) - 1 ≠ 0 := by
        intro h0
        rw [h0, div_zero] at h
        norm_num at h
      have hmul := (eq_div_iff hne).mp h
      exact ⟨by linarith, h⟩
    · rintro (⟨_, hfb⟩ | ⟨h10, _⟩)
      · exact ((tableV_oneFtwoB_stationary_iff hg α β ε).mp hfb).2
      · norm_num at h10

/-- Specialization of `bose_unified_delta_one_iff` at `δ = 1` (`1f2b` Bose branch). -/
theorem bose_unified_delta_one_eq_one_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) :
    (1 : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 1) ↔
      pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 := by
  rw [bose_unified_delta_one_iff hg α β ε (Or.inr rfl)]
  simp

/-- Specialization of `bose_unified_delta_one_iff` at `δ = 0` (`1b2b` Boltzmann branch). -/
theorem bose_unified_delta_one_eq_zero_iff {g : ℕ} (hg : 1 ≤ g) (α β ε : ℝ) :
    (1 : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 0) ↔
      pairDiffBB (1 : ℤ) (bosePsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ∧
      (1 : ℝ) = (g : ℝ) * Real.exp (-(α + β * ε)) := by
  rw [bose_unified_delta_one_iff hg α β ε (Or.inl rfl)]
  simp

/-- When `totalParticles i_max n = 1`, there is a unique occupied level `i₀ ≤ i_max` with
`n i₀ = 1`; all other levels `j ≤ i_max` have `n j = 0`, `occupationProb i_max n i₀ = 1`,
`totalEnergy i_max n ε = ε i₀`, and `1b2b` stationarity at `i₀` is equivalent to the Boltzmann
distribution `(1 : ℝ) = (g i₀ : ℝ) * Real.exp (-(α + β * ε i₀))`. -/
theorem singleParticle_unique_occupied_level {i_max : ℕ} {n : ℕ → ℕ}
    (hN : totalParticles i_max n = 1) (ε : ℕ → ℝ) (g : ℕ → ℕ) (α β : ℝ) :
    (∃! i₀, i₀ ∈ Finset.range (i_max + 1) ∧ n i₀ = 1) ∧
    ∃ i₀ ∈ Finset.range (i_max + 1),
      n i₀ = 1 ∧
      (∀ j ∈ Finset.range (i_max + 1), j ≠ i₀ → n j = 0) ∧
      occupationProb i_max n i₀ = 1 ∧
      totalEnergy i_max n ε = ε i₀ ∧
      (1 ≤ g i₀ →
        (pairDiffBB (1 : ℤ) (bosePsi1 (g i₀)) (-logFactorial) 1 - (α + β * ε i₀) = 0 ↔
          (1 : ℝ) = (g i₀ : ℝ) * Real.exp (-(α + β * ε i₀)))) := by
  have hex : ∃ i₀ ∈ Finset.range (i_max + 1), n i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : totalParticles i_max n = 0 := by
      rw [totalParticles_apply]
      exact Finset.sum_eq_zero hall
    omega
  rcases hex with ⟨i₀, hi₀, hni₀_ne⟩
  have hle : n i₀ ≤ totalParticles i_max n := by
    rw [totalParticles_apply]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀
  have hni₀ : n i₀ = 1 := by omega
  have hothers : ∀ j ∈ Finset.range (i_max + 1), j ≠ i₀ → n j = 0 := by
    intro j hj hne
    have hadd :
        n i₀ + ∑ x ∈ (Finset.range (i_max + 1)).erase i₀, n x = totalParticles i_max n := by
      rw [totalParticles_apply]
      exact Finset.add_sum_erase (Finset.range (i_max + 1)) n hi₀
    have hj_mem : j ∈ (Finset.range (i_max + 1)).erase i₀ := Finset.mem_erase.mpr ⟨hne, hj⟩
    have hle' : n j ≤ ∑ x ∈ (Finset.range (i_max + 1)).erase i₀, n x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_mem
    omega
  have huniq : ∃! i, i ∈ Finset.range (i_max + 1) ∧ n i = 1 := by
    refine ⟨i₀, ⟨hi₀, hni₀⟩, ?_⟩
    rintro j ⟨hj, hnj⟩
    by_contra hne
    have hz := hothers j hj hne
    omega
  have hprob : occupationProb i_max n i₀ = 1 := by
    rw [occupationProb_apply, hni₀, hN, Nat.cast_one, div_one]
  have henergy : totalEnergy i_max n ε = ε i₀ := by
    rw [totalEnergy_apply, Finset.sum_eq_single i₀]
    · rw [hni₀, Nat.cast_one, one_mul]
    · intro j hj hne
      rw [hothers j hj hne, Nat.cast_zero, zero_mul]
    · intro hnot
      exact absurd hi₀ hnot
  have hboltz : 1 ≤ g i₀ →
      (pairDiffBB (1 : ℤ) (bosePsi1 (g i₀)) (-logFactorial) 1 - (α + β * ε i₀) = 0 ↔
        (1 : ℝ) = (g i₀ : ℝ) * Real.exp (-(α + β * ε i₀))) := by
    intro hgi₀
    rw [tableV_oneBtwoB_stationary_iff hgi₀ α β (ε i₀), Real.exp_neg, ← div_eq_mul_inv]
  exact ⟨huniq, i₀, hi₀, hni₀, hothers, hprob, henergy, hboltz⟩

/-- When `2 ≤ totalParticles i_max n` and level `i₀ ≤ i_max` has `n i₀ = 1`, there exists
another level `j ≤ i_max` (`j ≠ i₀`) with `1 ≤ n j`, allowing quantum exchange with the
particle at `i₀` and selecting the Bose-Einstein `1f2b` branch. -/
theorem exists_other_occupied_level_of_two_le_totalParticles {i_max : ℕ} {n : ℕ → ℕ} {i₀ : ℕ}
    (hN : 2 ≤ totalParticles i_max n) (hi₀ : i₀ ∈ Finset.range (i_max + 1)) (hni₀ : n i₀ = 1) :
    ∃ j ∈ Finset.range (i_max + 1), j ≠ i₀ ∧ 1 ≤ n j := by
  have hadd :
      n i₀ + ∑ x ∈ (Finset.range (i_max + 1)).erase i₀, n x = totalParticles i_max n := by
    rw [totalParticles_apply]
    exact Finset.add_sum_erase (Finset.range (i_max + 1)) n hi₀
  have hpos : ∑ x ∈ (Finset.range (i_max + 1)).erase i₀, n x ≠ 0 := by omega
  obtain ⟨j, hj_mem, hnj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  obtain ⟨hj_ne, hj_range⟩ := Finset.mem_erase.mp hj_mem
  exact ⟨j, hj_range, hj_ne, Nat.pos_of_ne_zero hnj⟩

/-- Unified exact Bose-Einstein distribution for all positive integer occupations `n ≥ 1`
(`1 ≤ g`), linking the `n = 1` `1f2b` divergence and `n ≥ 2` strict second-order selection. -/
theorem boseDistribution_all_pos_int {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) (α β ε : ℝ) :
    (pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ) - (α + β * ε) = 0 ↔
      1 < Real.exp (α + β * ε) ∧ (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 1)) ∧
    (n = 1 → Tendsto (fun x : ℝ ↦ -Real.log (boseSecondArgFB g x))
      (nhdsWithin 1 (Set.Ioi 1)) atBot) ∧
    (2 ≤ n →
      pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ) < 0 ∧
      |pairDiff2FF (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ)| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ)| ∧
      |pairDiff2BB (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ)| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ)| ∧
      (2 ≤ g → |pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ)| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) (n : ℤ)|)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Int.cast_natCast] using
      boseDistribution_eq_of_oneFtwoB (g := g) (n := (n : ℤ)) hg (by exact_mod_cast hn) α β ε
  · intro _
    exact tableV_oneFtwoB_tendsto_atBot hg
  · intro hn2
    have hn2' : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
    exact ⟨pairDiff2FB_bose_neg hg hn2', abs_pairDiff2FF_lt_abs_pairDiff2FB_bose hg hn2',
      abs_pairDiff2BB_lt_abs_pairDiff2FB_bose hg hn2',
      fun hg2 ↦ abs_pairDiff2BF_lt_abs_pairDiff2FB_bose hg2 hn2'⟩

end UnifiedBoseAndSingleParticle

section FermiExtension

/-- Continuous argument inside `-Real.log` for the `1f2b` second-order Fermi variation. -/
noncomputable def fermiSecondArgFB (g : ℕ) (x : ℝ) : ℝ :=
  (((g : ℝ) - x) / ((g : ℝ) - x - 1)) * (x / (x - 1))

/-- Unfolded definition of `fermiSecondArgFB`. -/
theorem fermiSecondArgFB_def (g : ℕ) :
    fermiSecondArgFB g = fun x : ℝ ↦ (((g : ℝ) - x) / ((g : ℝ) - x - 1)) * (x / (x - 1)) := by
  rfl

/-- Evaluation of `fermiSecondArgFB`. -/
@[simp, grind =]
theorem fermiSecondArgFB_apply (g : ℕ) (x : ℝ) :
    fermiSecondArgFB g x = (((g : ℝ) - x) / ((g : ℝ) - x - 1)) * (x / (x - 1)) := by rfl

/-- Continuous argument inside `-Real.log` for the `1b2b` second-order Fermi variation. -/
noncomputable def fermiSecondArgBB (g : ℕ) (x : ℝ) : ℝ :=
  (((g : ℝ) - x + 2) / ((g : ℝ) - x + 1)) * (x / (x - 1))

/-- Unfolded definition of `fermiSecondArgBB`. -/
theorem fermiSecondArgBB_def (g : ℕ) :
    fermiSecondArgBB g =
      fun x : ℝ ↦ (((g : ℝ) - x + 2) / ((g : ℝ) - x + 1)) * (x / (x - 1)) := by rfl

/-- Evaluation of `fermiSecondArgBB`. -/
@[simp, grind =]
theorem fermiSecondArgBB_apply (g : ℕ) (x : ℝ) :
    fermiSecondArgBB g x = (((g : ℝ) - x + 2) / ((g : ℝ) - x + 1)) * (x / (x - 1)) := by rfl

/-- All four Fermi-Dirac first-order variational branches at `n = 1` (`2 ≤ g`). -/
theorem fermi_n_one_branches {g : ℕ} (hg : 2 ≤ g) (α β ε : ℝ) :
    (pairDiffFF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / (2 * Real.exp (α + β * ε) + 1)) ∧
    (pairDiffFB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) + 1)) ∧
    (pairDiffBF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / (2 * Real.exp (α + β * ε))) ∧
    (pairDiffBB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 - (α + β * ε) = 0 ↔
      (1 : ℝ) = (g : ℝ) / Real.exp (α + β * ε)) := by
  set u : ℝ := Real.exp (α + β * ε)
  have hu : 0 < u := Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairDiffFF_fermi_eq_zero_iff (by omega) (by omega) α β ε]
    norm_num only [Int.cast_one]
    have hden : 2 * u + 1 ≠ 0 := by linarith
    rw [eq_div_iff hden]
    constructor <;> intro h <;> linarith
  · simpa only [Int.cast_one] using
      fermiDistribution_eq_of_oneFtwoB (g := g) (n := 1) (by omega) (by omega) α β ε
  · rw [pairDiffBF_fermi_eq_zero_iff (by omega) (by omega) α β ε]
    norm_num only [Int.cast_one]
    have h1 : ((g : ℝ) - 1 + 1) / 2 = (g : ℝ) / 2 := by ring
    have hden : 2 * u ≠ 0 := by linarith
    rw [h1, eq_div_iff hden]
    constructor <;> intro h <;> linarith
  · rw [pairDiffBB_fermi_eq_zero_iff (by omega) (by omega) α β ε]
    norm_num only [Int.cast_one]
    have h1 : ((g : ℝ) - 1 + 1) / 1 = (g : ℝ) := by ring
    rw [h1, eq_div_iff hu.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `n = 1` (`3 ≤ g`), the `1f2f` and `1b2f` second-order Fermi variations take finite strictly
negative values (in contrast to the `-∞` divergence of `1f2b` and `1b2b`). -/
theorem fermi_n_one_secondOrder_finite {g : ℕ} (hg : 3 ≤ g) :
    pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 =
      -Real.log ((3 : ℝ) / 2 * (((g : ℝ) - 1) / ((g : ℝ) - 2))) ∧
    pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 =
      -Real.log ((3 : ℝ) / 2 * (((g : ℝ) + 1) / (g : ℝ))) ∧
    pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 < 0 ∧
    pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 < 0 := by
  have hg' : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hff_eq : pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 =
      -Real.log ((3 : ℝ) / 2 * (((g : ℝ) - 1) / ((g : ℝ) - 2))) := by
    rw [pairDiff2FF_apply]
    have hf1 : (fwdDiff (1 : ℤ))^[2] (-fermiPsi1 g) 1 =
        -(fwdDiff (1 : ℤ))^[2] (fermiPsi1 g) 1 := by
      simp only [fwdDiff_iter_two_real_apply, Pi.neg_apply]; ring
    have hf2 : (fwdDiff (1 : ℤ))^[2] (-logFactorial) 1 =
        -(fwdDiff (1 : ℤ))^[2] logFactorial 1 := by
      simp only [fwdDiff_iter_two_real_apply, Pi.neg_apply]; ring
    rw [hf1, hf2, fwdDiff_iter_two_fermiPsi1 (by omega), fwdDiff_iter_two_logFactorial (by omega)]
    norm_num only [Int.cast_one]
    have hsub : (g : ℝ) - 1 - 1 = (g : ℝ) - 2 := by ring
    have ha : (0 : ℝ) < ((g : ℝ) - 1) / ((g : ℝ) - 2) := div_pos (by linarith) (by linarith)
    have hb : (0 : ℝ) < (3 : ℝ) / 2 := by norm_num
    rw [hsub, ← neg_add, ← Real.log_mul ha.ne' hb.ne', mul_comm]
  have hbf_eq : pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 =
      -Real.log ((3 : ℝ) / 2 * (((g : ℝ) + 1) / (g : ℝ))) := by
    rw [pairDiff2BF_apply, backwardDiff_iter_neg, Pi.neg_apply]
    have hf2 : (fwdDiff (1 : ℤ))^[2] (-logFactorial) 1 =
        -(fwdDiff (1 : ℤ))^[2] logFactorial 1 := by
      simp only [fwdDiff_iter_two_real_apply, Pi.neg_apply]; ring
    rw [hf2, backwardDiff_iter_two_fermiPsi1 (by omega), fwdDiff_iter_two_logFactorial (by omega)]
    norm_num only [Int.cast_one]
    have h1 : (g : ℝ) - 1 + 2 = (g : ℝ) + 1 := by ring
    have h2 : (g : ℝ) - 1 + 1 = (g : ℝ) := by ring
    rw [h1, h2]
    have ha : (0 : ℝ) < ((g : ℝ) + 1) / (g : ℝ) := div_pos (by linarith) (by linarith)
    have hb : (0 : ℝ) < (3 : ℝ) / 2 := by norm_num
    rw [← neg_add, ← Real.log_mul ha.ne' hb.ne', mul_comm]
  have hff_neg : pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 < 0 := by
    rw [hff_eq, neg_lt_zero]
    refine Real.log_pos ?_
    have hdiff : (3 : ℝ) / 2 * (((g : ℝ) - 1) / ((g : ℝ) - 2)) - 1 =
        ((g : ℝ) + 1) / (2 * ((g : ℝ) - 2)) := by
      have hne : (g : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    have hpos : 0 < ((g : ℝ) + 1) / (2 * ((g : ℝ) - 2)) := div_pos (by linarith) (by linarith)
    linarith
  have hbf_neg : pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) 1 < 0 := by
    rw [hbf_eq, neg_lt_zero]
    refine Real.log_pos ?_
    have hdiff : (3 : ℝ) / 2 * (((g : ℝ) + 1) / (g : ℝ)) - 1 =
        ((g : ℝ) + 3) / (2 * (g : ℝ)) := by
      have hne : (g : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    have hpos : 0 < ((g : ℝ) + 3) / (2 * (g : ℝ)) := div_pos (by linarith) (by linarith)
    linarith
  exact ⟨hff_eq, hbf_eq, hff_neg, hbf_neg⟩

/-- Divergence of both the `1f2b` and `1b2b` second-order Fermi variations to `-∞` as `x → 1⁺`
for `3 ≤ g`. -/
theorem fermi_n_one_tendsto_atBot {g : ℕ} (hg : 3 ≤ g) :
    Tendsto (fun x : ℝ ↦ -Real.log (fermiSecondArgFB g x)) (nhdsWithin 1 (Set.Ioi 1)) atBot ∧
    Tendsto (fun x : ℝ ↦ -Real.log (fermiSecondArgBB g x)) (nhdsWithin 1 (Set.Ioi 1)) atBot := by
  have hg' : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hid := tendsto_id_nhdsWithin_one_Ioi
  have hlt_fb : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1), x < (g : ℝ) - 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have hlt_bb : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1), x < (g : ℝ) + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  refine ⟨?_, ?_⟩
  · have hf : Tendsto (fun x : ℝ ↦ ((g : ℝ) - x) / ((g : ℝ) - x - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (((g : ℝ) - 1) / ((g : ℝ) - 1 - 1))) :=
      (tendsto_const_nhds.sub hid).div
        ((tendsto_const_nhds.sub hid).sub tendsto_const_nhds) (by linarith)
    have hpos : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1),
        0 < ((g : ℝ) - x) / ((g : ℝ) - x - 1) := by
      filter_upwards [self_mem_nhdsWithin, hlt_fb] with x hxgt hxlt
      have hx1 : (1 : ℝ) < x := hxgt
      exact div_pos (by linarith) (by linarith)
    refine (tendsto_neg_log_pole_mul_atBot (div_pos (by linarith) (by linarith)) hf hpos).congr
      fun x ↦ by rw [fermiSecondArgFB_apply, mul_comm]
  · have hf : Tendsto (fun x : ℝ ↦ ((g : ℝ) - x + 2) / ((g : ℝ) - x + 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (((g : ℝ) - 1 + 2) / ((g : ℝ) - 1 + 1))) :=
      ((tendsto_const_nhds.sub hid).add tendsto_const_nhds).div
        ((tendsto_const_nhds.sub hid).add tendsto_const_nhds) (by linarith)
    have hpos : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1),
        0 < ((g : ℝ) - x + 2) / ((g : ℝ) - x + 1) := by
      filter_upwards [self_mem_nhdsWithin, hlt_bb] with x hxgt hxlt
      have hx1 : (1 : ℝ) < x := hxgt
      exact div_pos (by linarith) (by linarith)
    refine (tendsto_neg_log_pole_mul_atBot (div_pos (by linarith) (by linarith)) hf hpos).congr
      fun x ↦ by rw [fermiSecondArgBB_apply, mul_comm]

/-- Unified exact Fermi-Dirac distribution for all positive integer occupations `n ≥ 1` with
`n + 1 ≤ g`, combining the `n = 1` negative-infinity branch (`3 ≤ g`) and `n ≥ 2` strict
second-order selection (`n + 2 ≤ g`). -/
theorem fermiDistribution_all_pos_int {g n : ℕ} (hn : 1 ≤ n) (hng : n + 1 ≤ g) (α β ε : ℝ) :
    (pairDiffFB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ) - (α + β * ε) = 0 ↔
      (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) + 1)) ∧
    (n = 1 → 3 ≤ g →
      Tendsto (fun x : ℝ ↦ -Real.log (fermiSecondArgFB g x))
        (nhdsWithin 1 (Set.Ioi 1)) atBot) ∧
    (2 ≤ n → n + 2 ≤ g →
      |pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ)| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ)| ∧
      |pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ)| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ)| ∧
      |pairDiff2BB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ)| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) (n : ℤ)|) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Int.cast_natCast] using
      fermiDistribution_eq_of_oneFtwoB (g := g) (n := (n : ℤ))
        (by exact_mod_cast hn) (by exact_mod_cast hng) α β ε
  · intro _ hg3
    exact (fermi_n_one_tendsto_atBot hg3).1
  · intro hn2 hng2
    exact pairDiff2FB_fermi_strict_max (g := g) (n := (n : ℤ))
      (by exact_mod_cast hn2) (by exact_mod_cast hng2)

end FermiExtension

section NonVacuity

/-- Concrete non-vacuity witness instantiating both the single-particle system
`totalParticles 1 n = 1` (with `n 0 = 1`, `n 1 = 0`) and all four Table V branches at `g = 2`. -/
theorem nonvacuity_finiteParticles_single_and_tableV :
    let n : ℕ → ℕ := fun i ↦ if i = 0 then 1 else 0
    let ε : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    let g : ℕ → ℕ := fun _ ↦ 2
    totalParticles 1 n = 1 ∧
      totalEnergy 1 n ε = 0 ∧
      occupationProb 1 n 0 = 1 ∧
      occupationProb 1 n 1 = 0 ∧
      (1 : ℝ) = (g 0 : ℝ) * Real.exp (-(Real.log 2 + 0 * ε 0)) ∧
      pairDiffFF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (Real.log (3 / 2) + 0 * 0) = 0 ∧
      pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (Real.log 3 + 0 * 0) = 0 ∧
      pairDiffBF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (0 + 0 * 0) = 0 ∧
      pairDiffBB (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (Real.log 2 + 0 * 0) = 0 ∧
      pairDiff2FF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 = -Real.log (9 / 8) ∧
      pairDiff2BF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 = -Real.log (3 / 4) := by
  intro n ε g
  have hN : totalParticles 1 n = 1 := by
    rw [totalParticles_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [n]
  have hsingle := singleParticle_unique_occupied_level hN ε g (Real.log 2) 0
  rcases hsingle with ⟨_, i₀, hi₀, hni₀, hothers, hprob, hE, hboltz⟩
  have hi₀_eq : i₀ = 0 := by
    by_contra hne
    have hmem : i₀ ∈ Finset.range 2 := hi₀
    simp only [Finset.mem_range] at hmem
    have h1 : i₀ = 1 := by omega
    subst h1
    simp [n] at hni₀
  subst hi₀_eq
  have hprob1 : occupationProb 1 n 1 = 0 := by
    rw [occupationProb_apply]
    simp [n]
  have hsol_boltz : (1 : ℝ) = (g 0 : ℝ) * Real.exp (-(Real.log 2 + 0 * ε 0)) := by
    have hg0 : g 0 = 2 := rfl
    have hε0 : ε 0 = 0 := rfl
    rw [hg0, hε0, mul_zero, add_zero, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hff : pairDiffFF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (Real.log (3 / 2) + 0 * 0) =
      0 := by
    rw [tableV_oneFtwoF_stationary_iff (by omega : 1 ≤ 2)]
    rw [mul_zero, add_zero, Real.exp_log (by norm_num)]
    norm_num
  have hfb : pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (Real.log 3 + 0 * 0) = 0 := by
    rw [tableV_oneFtwoB_stationary_iff (by omega : 1 ≤ 2)]
    rw [mul_zero, add_zero, Real.exp_log (by norm_num)]
    norm_num
  have hbf : pairDiffBF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (0 + 0 * 0) = 0 := by
    rw [tableV_oneBtwoF_stationary_iff (by omega : 1 ≤ 2)]
    norm_num
  have hbb : pairDiffBB (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 - (Real.log 2 + 0 * 0) = 0 := by
    rw [tableV_oneBtwoB_stationary_iff (by omega : 1 ≤ 2)]
    rw [mul_zero, add_zero, Real.exp_log (by norm_num)]
    norm_num
  have h2ff : pairDiff2FF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 = -Real.log (9 / 8) := by
    rw [tableV_oneFtwoF_secondOrder (by omega : 1 ≤ 2)]
    norm_num
  have h2bf : pairDiff2BF (1 : ℤ) (bosePsi1 2) (-logFactorial) 1 = -Real.log (3 / 4) := by
    rw [tableV_oneBtwoF_secondOrder (by omega : 2 ≤ 2)]
    norm_num
  exact ⟨hN, hE, hprob, hprob1, hsol_boltz, hff, hfb, hbf, hbb, h2ff, h2bf⟩

end NonVacuity

end Papers.arxiv_2110_04155

end
