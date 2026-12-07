module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pakman, Amin Nejatbakhsh, Dar Gilboa,
   Abdullah Makkeh, Luca Mazzucato, Michael Wibral, Elad Schneidman, "Estimating the Unique
   Information of Continuous Variables", arXiv:2102.00218 (v5),
   https://arxiv.org/abs/2102.00218. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00218.Defs
public import PaperLib.Probability.Decision.BlackwellComparison

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.Sequences
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Decision-Theoretic Motivation for BROJA Unique Information and Blackwell Sufficiency

This module formalizes the decision-theoretic motivation connecting BROJA unique information
`U(Y : X₁ \ X₂)` to Blackwell sufficiency and maximal expected reward on finite decision
problems, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_00218.maxExpectedReward`,
  `Papers.arxiv_2102_00218.maxExpectedReward_eq_sum_sup_cond`,
  `Papers.arxiv_2102_00218.bayesRisk_complement_eq_ofReal_sub_maxExpectedReward`,
  `Papers.arxiv_2102_00218.bayesRiskDominatesOn_iff_maxExpectedReward_le`:
  finite-space maximal expected reward and its exact equivalence with complementary-loss
  `ProbabilityTheory.bayesRisk` and universal `ProbabilityTheory.BayesRiskDominatesOn`.
* `Papers.arxiv_2102_00218.brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient`:
  general standard-Borel converse showing that Blackwell sufficiency of `P₂` for `P₁` implies
  `brojaUniqueInfoOne μ = 0` via the Markov-chain conditional-independence coupling `Y ⊥ X₁ | X₂`.
* `Papers.arxiv_2102_00218.exists_mem_brojaFamily_condIndepMutualInfo_eq_zero`,
  `Papers.arxiv_2102_00218.isBlackwellSufficient_of_brojaUniqueInfoOne_eq_zero`,
  `Papers.arxiv_2102_00218.tfae_brojaUniqueInfoOne_eq_zero_finite`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne_eq_zero_iff_isBlackwellSufficient`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne_eq_zero_iff_maxExpectedReward_le`:
  finite-space attainment via Pinsker's inequality and compactness, channel extraction, and the
  full three-way equivalence between `brojaUniqueInfoOne μ = 0`, Blackwell sufficiency
  `IsBlackwellSufficient P₂ P₁`, and universal maximal-expected-reward dominance.
* `Papers.arxiv_2102_00218.exists_blackwell_uniqueInfo_bool_witnesses`:
  concrete non-vacuity and non-tautology witnesses on `Bool × Bool × Bool`.

## Source correspondence

* `arXiv:2102.00218v5`, `unique_info_camera_ready.tex`, lines 362–392 (``):
  decision-theoretic maximal expected reward `R₁`, universal reward dominance `R₂ ≥ R₁`,
  Blackwell garbling `p(x₁ | y) = ∑_{x₂} p(x₂ | y) q(x₁ | x₂)`, and vanishing BROJA unique
  information `U(Y : X₁ \ X₂) = 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00218

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Helpers

private lemma finset_sum_dirac_apply {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (w : α → ℝ≥0∞) (a : α) :
    (∑ a' : α, w a' • Measure.dirac a') {a} = w a := by
  classical
  have h : (∑ a' : α, w a' • Measure.dirac a') {a} =
      ∑ a' : α, w a' * Measure.dirac a' {a} := by simp
  rw [h, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [Measure.dirac_apply' _ (measurableSet_singleton a), ha']
  · simp

private lemma finset_sum_dirac_univ {α : Type*} [MeasurableSpace α] [Fintype α] (w : α → ℝ≥0∞) :
    (∑ a' : α, w a' • Measure.dirac a') Set.univ = ∑ a' : α, w a' := by
  simp

private lemma measure_eq_of_real_singleton_eq {α : Type*}
    [MeasurableSpace α] [Countable α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : α, μ.real {a} = ν.real {a}) : μ = ν := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν), h a]

private lemma setLIntegral_singleton_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (f : α → ℝ≥0∞) (a : α) :
    ∫⁻ x in ({a} : Set α), f x ∂μ = μ {a} * f a := by
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma not_eventually_nat_subseq_mul_le {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {c R : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) (hR : R ≠ ∞)
    (h : ∀ᶠ k in atTop, (φ k : ℝ≥0∞) * c ≤ R) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R.toReal / c.toReal)
  obtain ⟨k, hk_le, hkN⟩ := (h.and (eventually_ge_atTop N)).exists
  have hto := ENNReal.toReal_mono hR hk_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
  have hlt : R.toReal / c.toReal < (φ k : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (hkN.trans (hφ.id_le k)))
  exact (not_lt_of_ge hto) ((div_lt_iff₀ hc_pos).mp hlt)

private lemma bayesRisk_smul {Y X A : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace A] (ℓ : Y → A → ℝ≥0∞) (P : Kernel Y X) (π : Measure Y)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) :
    bayesRisk ℓ P (c • π) = c * bayesRisk ℓ P π := by
  simp only [bayesRisk, avgRisk, lintegral_smul_measure, smul_eq_mul,
    ENNReal.mul_iInf_of_ne hc0 hc_top]

end Helpers

section MaxExpectedRewardAndBayesRisk

/-- Maximal expected reward `R = ∑ x, max_a ∑ y, p(y) p(x | y) u(a, y)` of a decision maker
observing a signal `x` sampled from channel `P : Kernel Y X` under prior `π : Measure Y`. -/
noncomputable def maxExpectedReward {Y X A : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [Fintype Y] [Fintype X] [Fintype A] [Nonempty A]
    (π : Measure Y) (P : Kernel Y X) (u : A → Y → ℝ) : ℝ :=
  ∑ x : X, Finset.univ.sup' Finset.univ_nonempty
    (fun a : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a y)

/-- Definitional unfolding of `maxExpectedReward`. -/
theorem maxExpectedReward_def {Y X A : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [Fintype Y] [Fintype X] [Fintype A] [Nonempty A]
    (π : Measure Y) (P : Kernel Y X) (u : A → Y → ℝ) :
    maxExpectedReward π P u =
      ∑ x : X, Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a y) :=
  (rfl)

private lemma comp_measure_apply_singleton {Y X : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (π : Measure Y) (P : Kernel Y X) (x : X) :
    (P ∘ₘ π) {x} = ∑ y : Y, π {y} * P y {x} := by
  rw [Measure.bind_apply (measurableSet_singleton x) P.aemeasurable, lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm]

private lemma comp_measure_real_singleton {Y X : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (π : Measure Y) [IsFiniteMeasure π] (P : Kernel Y X) [IsFiniteKernel P] (x : X) :
    (P ∘ₘ π).real {x} = ∑ y : Y, π.real {y} * (P y).real {x} := by
  rw [Measure.real_def, comp_measure_apply_singleton,
    ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, Measure.real_def, Measure.real_def]

private lemma nonneg_mul_finset_sup' {A : Type*} [Fintype A] [Nonempty A]
    {c : ℝ} (hc : 0 ≤ c) (f : A → ℝ) :
    c * Finset.univ.sup' Finset.univ_nonempty f =
      Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ c * f a) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [ha₀]
    exact Finset.le_sup' (fun a : A ↦ c * f a) (Finset.mem_univ a₀)
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ a)) hc

/-- Conditional-posterior form of the maximal expected reward:
`R = ∑ x, p(x) * max_a ∑ y, p(y | x) u(a, y)`. -/
theorem maxExpectedReward_eq_sum_sup_cond {Y X A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [Fintype A] [Nonempty A]
    (π : Measure Y) [IsFiniteMeasure π] (P : Kernel Y X) [IsFiniteKernel P]
    (u : A → Y → ℝ) :
    maxExpectedReward π P u =
      ∑ x : X, (P ∘ₘ π).real {x} *
        Finset.univ.sup' Finset.univ_nonempty
          (fun a : A ↦ ∑ y : Y,
            (condDistrib Prod.fst Prod.snd (π ⊗ₘ P) x).real {y} * u a y) := by
  rw [maxExpectedReward_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [nonneg_mul_finset_sup' measureReal_nonneg]
  by_cases hx : (P ∘ₘ π) {x} = 0
  · have hpx : (P ∘ₘ π).real {x} = 0 := by simp [Measure.real_def, hx]
    have hsum0 : ∑ y : Y, π.real {y} * (P y).real {x} = 0 := by
      rw [← comp_measure_real_singleton π P x, hpx]
    have hzero : ∀ y : Y, π.real {y} * (P y).real {x} = 0 := by
      intro y
      have hge : 0 ≤ π.real {y} * (P y).real {x} :=
        mul_nonneg measureReal_nonneg measureReal_nonneg
      have hle := Finset.single_le_sum (fun y' _ ↦
        mul_nonneg (measureReal_nonneg (μ := π) (s := {y'}))
          (measureReal_nonneg (μ := P y') (s := {x}))) (Finset.mem_univ y)
      linarith
    simp [hpx, hzero]
  · have hmap_snd : (π ⊗ₘ P).map Prod.snd = P ∘ₘ π := Measure.snd_compProd π P
    have hx_map : (π ⊗ₘ P).map Prod.snd {x} ≠ 0 := by rwa [hmap_snd]
    have hterm : ∀ y : Y, π.real {y} * (P y).real {x} =
        (P ∘ₘ π).real {x} * (condDistrib Prod.fst Prod.snd (π ⊗ₘ P) x).real {y} := by
      intro y
      rw [Measure.real_def (μ := condDistrib Prod.fst Prod.snd (π ⊗ₘ P) x),
        condDistrib_apply_of_ne_zero measurable_snd measurable_fst x hx_map {y},
        ENNReal.toReal_mul, ENNReal.toReal_inv, hmap_snd, ← Measure.real_def]
      have hpair : (π ⊗ₘ P).map (fun p : Y × X ↦ (p.2, p.1)) ({x} ×ˢ {y}) =
          π {y} * P y {x} := by
        rw [Measure.map_apply (by fun_prop)
          ((measurableSet_singleton x).prod (measurableSet_singleton y))]
        have hpre : (fun p : Y × X ↦ (p.2, p.1)) ⁻¹' ({x} ×ˢ {y}) = {y} ×ˢ {x} := by
          ext ⟨y', x'⟩; simp [and_comm]
        rw [hpre, Measure.compProd_apply_prod (measurableSet_singleton y)
          (measurableSet_singleton x), setLIntegral_singleton_eq, mul_comm]
      rw [hpair, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
      have hpos : (P ∘ₘ π).real {x} ≠ 0 :=
        (ENNReal.toReal_pos hx (measure_ne_top _ _)).ne'
      field_simp [hpos]
    congr 1; funext a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hterm y, mul_assoc]

/-- For a probability prior `π`, Markov channel `P`, and reward bounded above by `C`,
`maxExpectedReward π P u ≤ C`. -/
theorem maxExpectedReward_le_const {Y X A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [Fintype A] [Nonempty A]
    (π : Measure Y) [IsProbabilityMeasure π] (P : Kernel Y X) [IsMarkovKernel P]
    {u : A → Y → ℝ} {C : ℝ} (hC : ∀ a y, u a y ≤ C) :
    maxExpectedReward π P u ≤ C := by
  rw [maxExpectedReward_def]
  have h1 : ∀ x : X, Finset.univ.sup' Finset.univ_nonempty
      (fun a : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a y) ≤
      ∑ y : Y, π.real {y} * (P y).real {x} * C := by
    intro x
    refine Finset.sup'_le _ _ fun a _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hC a y) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  calc ∑ x : X, Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a y)
      ≤ ∑ x : X, ∑ y : Y, π.real {y} * (P y).real {x} * C :=
        Finset.sum_le_sum fun x _ ↦ h1 x
    _ = (∑ y : Y, π.real {y} * ∑ x : X, (P y).real {x}) * C := by
        rw [Finset.sum_comm]
        have hsumC : ∀ y : Y, (∑ x : X, π.real {y} * (P y).real {x} * C) =
            (π.real {y} * ∑ x : X, (P y).real {x}) * C := fun y ↦ by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [hsumC, ← Finset.sum_mul]
    _ = C := by
        have hP : ∀ y : Y, ∑ x : X, (P y).real {x} = 1 := fun y ↦ by
          rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
        have hπ : ∑ y : Y, π.real {y} = 1 := by
          rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
        simp_rw [hP, mul_one, hπ, one_mul]

private lemma avgRisk_complement_eq_ofReal {Y X A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A]
    (P : Kernel Y X) [IsMarkovKernel P] (κ : Kernel X A) [IsMarkovKernel κ]
    (π : Measure Y) [IsProbabilityMeasure π]
    {u : A → Y → ℝ} {C : ℝ} (hC : ∀ a y, u a y ≤ C) :
    avgRisk (fun y a ↦ ENNReal.ofReal (C - u a y)) P κ π =
      ENNReal.ofReal (C - ∑ x : X, ∑ a : A, (κ x).real {a} *
        ∑ y : Y, π.real {y} * (P y).real {x} * u a y) := by
  have hnonneg : ∀ y x a, 0 ≤ π.real {y} * (P y).real {x} * (κ x).real {a} * (C - u a y) :=
    fun y x a ↦ mul_nonneg
      (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg)
      (sub_nonneg.mpr (hC a y))
  have hP : ∀ y : Y, ∑ x : X, (P y).real {x} = 1 := fun y ↦ by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hκ : ∀ x : X, ∑ a : A, (κ x).real {a} = 1 := fun x ↦ by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hπ : ∑ y : Y, π.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsum :
      ∑ y : Y, ∑ x : X, ∑ a : A,
          π.real {y} * (P y).real {x} * (κ x).real {a} * (C - u a y) =
        C - ∑ x : X, ∑ a : A, (κ x).real {a} *
          ∑ y : Y, π.real {y} * (P y).real {x} * u a y := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hCsum :
        ∑ y : Y, ∑ x : X, ∑ a : A, π.real {y} * (P y).real {x} * (κ x).real {a} * C = C := by
      have h1 : ∀ y x, ∑ a : A, π.real {y} * (P y).real {x} * (κ x).real {a} * C =
          π.real {y} * (P y).real {x} * C := fun y x ↦ by
        simp_rw [mul_right_comm _ _ C, ← Finset.mul_sum, hκ x, mul_one]
      have h2 : ∀ y, ∑ x : X, π.real {y} * (P y).real {x} * C = π.real {y} * C := fun y ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hP y, mul_one]
      simp_rw [h1, h2, ← Finset.sum_mul, hπ, one_mul]
    rw [hCsum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [← hsum, ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun a _ ↦ hnonneg y x a)]
  rw [avgRisk, lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lintegral_fintype]
  have hcomp : ∀ a : A, ((κ ∘ₖ P) y) {a} = ∑ x : X, P y {x} * κ x {a} := by
    intro a
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton a), lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm]
  simp_rw [hcomp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun a _ ↦ hnonneg y x a)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg y x a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
    measureReal_nonneg), ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg measureReal_nonneg),
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
    ofReal_measureReal]
  ring

/-- Link between `ProbabilityTheory.bayesRisk` for complementary bounded loss `C - u(a, y)` and
the finite-space maximal expected reward: `bayesRisk (fun y a ↦ ENNReal.ofReal (C - u a y)) P π`
equals `ENNReal.ofReal (C - maxExpectedReward π P u)`. -/
theorem bayesRisk_complement_eq_ofReal_sub_maxExpectedReward {Y X A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A] [Nonempty A]
    (P : Kernel Y X) [IsMarkovKernel P] (π : Measure Y) [IsProbabilityMeasure π]
    (u : A → Y → ℝ) {C : ℝ} (hC : ∀ a y, u a y ≤ C) :
    bayesRisk (fun y a ↦ ENNReal.ofReal (C - u a y)) P π =
      ENNReal.ofReal (C - maxExpectedReward π P u) := by
  refine le_antisymm ?_ ?_
  · classical
    choose a_opt _ ha_opt using fun x : X ↦
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a y)
    let κ₀ : Kernel X A := Kernel.deterministic a_opt Measurable.of_discrete
    refine (bayesRisk_le_avgRisk _ P κ₀ π).trans_eq ?_
    rw [avgRisk_complement_eq_ofReal P κ₀ π hC]
    congr 2
    rw [maxExpectedReward_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ha_opt x]
    have hκ₀ : ∀ a : A, (κ₀ x).real {a} = if a = a_opt x then 1 else 0 := by
      intro a
      rw [Measure.real_def, Kernel.deterministic_apply,
        Measure.dirac_apply' _ (measurableSet_singleton a)]
      by_cases h : a = a_opt x <;> simp [h]
    simp_rw [hκ₀]
    simp
  · refine le_iInf₂ fun κ hκ ↦ ?_
    rw [avgRisk_complement_eq_ofReal P κ π hC]
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ C)
    rw [maxExpectedReward_def]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hκx : ∑ a : A, (κ x).real {a} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    calc ∑ a : A, (κ x).real {a} * ∑ y : Y, π.real {y} * (P y).real {x} * u a y
        ≤ ∑ a : A, (κ x).real {a} * Finset.univ.sup' Finset.univ_nonempty
            (fun a' : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a' y) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun a' : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a' y)
              (Finset.mem_univ a))
            measureReal_nonneg
      _ = Finset.univ.sup' Finset.univ_nonempty
            (fun a' : A ↦ ∑ y : Y, π.real {y} * (P y).real {x} * u a' y) := by
          rw [← Finset.sum_mul, hκx, one_mul]

private lemma bayesRisk_truncate_le {Y X₁ X₂ A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Fintype X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Fintype X₂]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A] [Nonempty A]
    (P₁ : Kernel Y X₁) [IsMarkovKernel P₁] (P₂ : Kernel Y X₂) [IsMarkovKernel P₂]
    (hmax : ∀ (u : A → Y → ℝ) (π : Measure Y) [IsProbabilityMeasure π],
      maxExpectedReward π P₁ u ≤ maxExpectedReward π P₂ u)
    (ℓ : Y → A → ℝ≥0∞) (hC : ∃ C : ℝ≥0, ∀ y a, ℓ y a ≤ C)
    (π : Measure Y) [IsProbabilityMeasure π] :
    bayesRisk ℓ P₂ π ≤ bayesRisk ℓ P₁ π := by
  rcases hC with ⟨C, hℓC⟩
  let u : A → Y → ℝ := fun a y ↦ (C : ℝ) - (ℓ y a).toReal
  have hu : ∀ a y, u a y ≤ C := fun a y ↦ sub_le_self _ ENNReal.toReal_nonneg
  have hℓ_eq : (fun y a ↦ ENNReal.ofReal ((C : ℝ) - u a y)) = ℓ := by
    ext y a
    have hfin : ℓ y a ≠ ∞ := (hℓC y a |>.trans_lt ENNReal.coe_lt_top).ne
    simp [u, ENNReal.ofReal_toReal hfin]
  rw [← hℓ_eq, bayesRisk_complement_eq_ofReal_sub_maxExpectedReward P₂ π u hu,
    bayesRisk_complement_eq_ofReal_sub_maxExpectedReward P₁ π u hu]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hmax u π) C)

private lemma avgRisk_eq_sum_fintype {Y X A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A]
    (P : Kernel Y X) (κ : Kernel X A) (ℓ : Y → A → ℝ≥0∞) (π : Measure Y) :
    avgRisk ℓ P κ π =
      ∑ p : Y × X × A, π {p.1} * P p.1 {p.2.1} * κ p.2.1 {p.2.2} * ℓ p.1 p.2.2 := by
  rw [avgRisk, lintegral_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lintegral_fintype, Fintype.sum_prod_type]
  have hcomp : ∀ a : A, ((κ ∘ₖ P) y) {a} = ∑ x : X, P y {x} * κ x {a} := by
    intro a
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton a), lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm]
  simp_rw [hcomp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma bayesRisk_le_of_maxExpectedReward_le_aux {Y X₁ X₂ A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Fintype X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Fintype X₂]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A] [Nonempty A]
    (P₁ : Kernel Y X₁) [IsMarkovKernel P₁] (P₂ : Kernel Y X₂) [IsMarkovKernel P₂]
    (hmax : ∀ (u : A → Y → ℝ) (π : Measure Y) [IsProbabilityMeasure π],
      maxExpectedReward π P₁ u ≤ maxExpectedReward π P₂ u)
    (ℓ : Y → A → ℝ≥0∞) (π : Measure Y) :
    bayesRisk ℓ P₂ π ≤ bayesRisk ℓ P₁ π := by
  rcases eq_or_ne (bayesRisk ℓ P₁ π) ∞ with htop | hne_top
  · rw [htop]; exact le_top
  let B : ℝ≥0∞ := bayesRisk ℓ P₁ π
  let π_n : ℕ → Measure Y := fun n ↦
    ∑ y : Y, (if π {y} = ∞ then (n + 1 : ℝ≥0∞) else π {y}) • Measure.dirac y
  let ℓ_n : ℕ → Y → A → ℝ≥0∞ := fun n y a ↦ min (ℓ y a) (n : ℝ≥0∞)
  have hπ_apply : ∀ n y, π_n n {y} = if π {y} = ∞ then (n + 1 : ℝ≥0∞) else π {y} :=
    fun n y ↦ finset_sum_dirac_apply _ y
  have hπ_le : ∀ n y, π_n n {y} ≤ π {y} := fun n y ↦ by
    rw [hπ_apply]
    split_ifs with h
    · rw [h]; exact le_top
    · exact le_rfl
  have hπ_fin : ∀ n, IsFiniteMeasure (π_n n) := fun n ↦ by
    refine ⟨?_⟩
    rw [finset_sum_dirac_univ]
    refine ENNReal.sum_lt_top.mpr fun y _ ↦ ?_
    split_ifs with h
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩
    · exact lt_top_iff_ne_top.mpr h
  have hbayes_le : ∀ n, bayesRisk (ℓ_n n) P₂ (π_n n) ≤ B := by
    intro n
    have h1 : bayesRisk (ℓ_n n) P₂ (π_n n) ≤ bayesRisk (ℓ_n n) P₁ (π_n n) := by
      by_cases h0 : π_n n = 0
      · simp [h0]
      · have hne0 : π_n n Set.univ ≠ 0 := fun hu ↦ h0 (Measure.measure_univ_eq_zero.mp hu)
        have hfin_u : π_n n Set.univ ≠ ∞ := measure_ne_top _ _
        let c : ℝ≥0∞ := π_n n Set.univ
        let π' : Measure Y := c⁻¹ • π_n n
        have hπ' : IsProbabilityMeasure π' :=
          ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hfin_u]⟩
        have h_pi : π_n n = c • π' := by
          dsimp [π']
          rw [smul_smul, ENNReal.mul_inv_cancel hne0 hfin_u, one_smul]
        rw [h_pi, bayesRisk_smul (ℓ_n n) P₂ π' hne0 hfin_u,
          bayesRisk_smul (ℓ_n n) P₁ π' hne0 hfin_u]
        gcongr
        exact bayesRisk_truncate_le P₁ P₂ hmax (ℓ_n n) ⟨n, fun y a ↦ min_le_right _ _⟩ π'
    have h2 : bayesRisk (ℓ_n n) P₁ (π_n n) ≤ B := by
      refine le_iInf₂ fun κ hκ ↦ (iInf₂_le κ hκ).trans ?_
      rw [avgRisk_eq_sum_fintype P₁ κ (ℓ_n n) (π_n n), avgRisk_eq_sum_fintype P₁ κ ℓ π]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hπ_le n p.1) le_rfl) le_rfl) (min_le_left _ _)
    exact h1.trans h2
  have hκ_seq : ∀ n : ℕ, ∃ κ : Kernel X₂ A, IsMarkovKernel κ ∧
      avgRisk (ℓ_n n) P₂ κ (π_n n) < B + ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hlt : bayesRisk (ℓ_n n) P₂ (π_n n) < B + ((n : ℝ≥0∞) + 1)⁻¹ :=
      (hbayes_le n).trans_lt (ENNReal.lt_add_right hne_top
        (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
          ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)))
    simpa [bayesRisk, iInf_lt_iff] using hlt
  choose κ_n hκ_n havg_n using hκ_seq
  let m_n : ℕ → X₂ × A → ℝ := fun n p ↦ (κ_n n p.1).real {p.2}
  have hm_mem : ∀ n, m_n n ∈ Set.pi Set.univ (fun _ : X₂ × A ↦ Set.Icc (0 : ℝ) 1) :=
    fun n p _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨m, hm_box, φ, hφ_mono, hm_tend⟩ :=
    (isCompact_univ_pi fun _ : X₂ × A ↦ isCompact_Icc).tendsto_subseq hm_mem
  have hm_sum : ∀ x : X₂, ∑ a : A, m (x, a) = 1 := by
    intro x
    have ht : Tendsto (fun k ↦ ∑ a : A, m_n (φ k) (x, a)) atTop (𝓝 (∑ a : A, m (x, a))) :=
      tendsto_finsetSum _ fun a _ ↦ (continuous_apply (x, a)).continuousAt.tendsto.comp hm_tend
    have hconst : ∀ k, ∑ a : A, m_n (φ k) (x, a) = 1 := fun k ↦ by
      have _ := hκ_n (φ k)
      dsimp [m_n]
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    simp_rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let κ_lim : Kernel X₂ A :=
    { toFun := fun x ↦ ∑ a : A, ENNReal.ofReal (m (x, a)) • Measure.dirac a
      measurable' := Measurable.of_discrete }
  have hκ_lim : IsMarkovKernel κ_lim := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    change (∑ a : A, ENNReal.ofReal (m (x, a)) • Measure.dirac a) Set.univ = 1
    rw [finset_sum_dirac_univ,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (hm_box (x, a) trivial).1), hm_sum x,
      ENNReal.ofReal_one]
  have hκ_lim_apply : ∀ x a, κ_lim x {a} = ENNReal.ofReal (m (x, a)) :=
    fun x a ↦ finset_sum_dirac_apply _ a
  refine (bayesRisk_le_avgRisk ℓ P₂ κ_lim π).trans ?_
  rw [avgRisk_eq_sum_fintype P₂ κ_lim ℓ π]
  let term : Y × X₂ × A → ℝ≥0∞ := fun p ↦
    π {p.1} * P₂ p.1 {p.2.1} * κ_lim p.2.1 {p.2.2} * ℓ p.1 p.2.2
  let term_n : ℕ → Y × X₂ × A → ℝ≥0∞ := fun n p ↦
    π_n n {p.1} * P₂ p.1 {p.2.1} * κ_n n p.2.1 {p.2.2} * ℓ_n n p.1 p.2.2
  let S_pos : Finset (Y × X₂ × A) := Finset.univ.filter fun p ↦ term p ≠ 0
  have hterm_tend : ∀ p ∈ S_pos, Tendsto (fun k ↦ term_n (φ k) p) atTop (𝓝 (term p)) := by
    intro p hp
    have hne0 : term p ≠ 0 := (Finset.mem_filter.mp hp).2
    have hp1 : π {p.1} ≠ 0 := fun h ↦ hne0 (by simp [term, h])
    have hP : P₂ p.1 {p.2.1} ≠ 0 := fun h ↦ hne0 (by simp [term, h])
    have hκp : κ_lim p.2.1 {p.2.2} ≠ 0 := fun h ↦ hne0 (by simp [term, h])
    have hℓp : ℓ p.1 p.2.2 ≠ 0 := fun h ↦ hne0 (by simp [term, h])
    have hm_pos : 0 < m (p.2.1, p.2.2) := by
      rw [hκ_lim_apply] at hκp
      exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hκp)
    have hκ_ev : ∀ᶠ k in atTop,
        ENNReal.ofReal (m (p.2.1, p.2.2) / 2) ≤ κ_n (φ k) p.2.1 {p.2.2} := by
      have ht := (continuous_apply (p.2.1, p.2.2)).continuousAt.tendsto.comp hm_tend
      refine (ht.eventually (Ioi_mem_nhds (half_lt_self hm_pos))).mono fun k hk ↦ ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hk.le
    have hle_B : ∀ k, term_n (φ k) p ≤ B + 1 := fun k ↦ by
      have hsum_le : term_n (φ k) p ≤ ∑ q : Y × X₂ × A, term_n (φ k) q :=
        Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ p)
      rw [← avgRisk_eq_sum_fintype P₂ (κ_n (φ k)) (ℓ_n (φ k)) (π_n (φ k))] at hsum_le
      have hinv : ((φ k : ℝ≥0∞) + 1)⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; exact le_add_self
      exact hsum_le.trans ((havg_n (φ k)).le.trans (add_le_add le_rfl hinv))
    have hπ_fin_p : π {p.1} ≠ ∞ := by
      intro hinf
      let c₀ : ℝ≥0∞ := P₂ p.1 {p.2.1} * ENNReal.ofReal (m (p.2.1, p.2.2) / 2) * min (ℓ p.1 p.2.2) 1
      have hc0 : c₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hP (ENNReal.ofReal_pos.mpr (half_pos hm_pos)).ne')
          (ne_of_gt (lt_min (pos_iff_ne_zero.mpr hℓp) zero_lt_one))
      have hc_top : c₀ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
          (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
      refine not_eventually_nat_subseq_mul_le hφ_mono hc0 hc_top
        (ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.one_ne_top⟩) ?_
      refine (hκ_ev.and (eventually_ge_atTop 1)).mono fun k ⟨hk, hk1⟩ ↦ ?_
      have hφ1 : (1 : ℝ≥0∞) ≤ (φ k : ℝ≥0∞) := by
        exact_mod_cast (le_trans hk1 (hφ_mono.id_le k))
      have hπk : π_n (φ k) {p.1} = (φ k : ℝ≥0∞) + 1 := by simp [hπ_apply, hinf]
      calc (φ k : ℝ≥0∞) * c₀
          ≤ ((φ k : ℝ≥0∞) + 1) * c₀ := by gcongr; exact le_self_add
        _ ≤ π_n (φ k) {p.1} * (P₂ p.1 {p.2.1} * κ_n (φ k) p.2.1 {p.2.2} *
              min (ℓ p.1 p.2.2) (φ k : ℝ≥0∞)) := by
            rw [hπk]; dsimp [c₀]; gcongr
        _ = term_n (φ k) p := by simp [term_n, ℓ_n, mul_assoc]
        _ ≤ B + 1 := hle_B k
    have hℓ_fin_p : ℓ p.1 p.2.2 ≠ ∞ := by
      intro hinf
      let c₀ : ℝ≥0∞ := min (π {p.1}) 1 * P₂ p.1 {p.2.1} * ENNReal.ofReal (m (p.2.1, p.2.2) / 2)
      have hc0 : c₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt (lt_min (pos_iff_ne_zero.mpr hp1) zero_lt_one)) hP)
          (ENNReal.ofReal_pos.mpr (half_pos hm_pos)).ne'
      have hc_top : c₀ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne (measure_ne_top _ _))
          ENNReal.ofReal_ne_top
      refine not_eventually_nat_subseq_mul_le hφ_mono hc0 hc_top
        (ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.one_ne_top⟩) ?_
      refine hκ_ev.mono fun k hk ↦ ?_
      have hπk : min (π {p.1}) 1 ≤ π_n (φ k) {p.1} := by simp [hπ_apply, hπ_fin_p]
      have hℓk : ℓ_n (φ k) p.1 p.2.2 = (φ k : ℝ≥0∞) := by simp [ℓ_n, hinf]
      calc (φ k : ℝ≥0∞) * c₀
          ≤ (φ k : ℝ≥0∞) * (π_n (φ k) {p.1} * P₂ p.1 {p.2.1} * κ_n (φ k) p.2.1 {p.2.2}) := by
            dsimp [c₀]; gcongr
        _ = term_n (φ k) p := by simp [term_n, hℓk]; ring
        _ ≤ B + 1 := hle_B k
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hℓ_fin_p
    have hev : ∀ᶠ k in atTop,
        term_n (φ k) p = (π {p.1} * P₂ p.1 {p.2.1} * ℓ p.1 p.2.2) *
          ENNReal.ofReal (m_n (φ k) (p.2.1, p.2.2)) := by
      refine (eventually_ge_atTop N).mono fun k hk ↦ ?_
      have hπk : π_n (φ k) {p.1} = π {p.1} := by simp [hπ_apply, hπ_fin_p]
      have hℓk : ℓ_n (φ k) p.1 p.2.2 = ℓ p.1 p.2.2 :=
        min_eq_left (hN.le.trans (Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))))
      dsimp [term_n, m_n]
      rw [hπk, hℓk, ofReal_measureReal]
      ring
    have hconst_ne : π {p.1} * P₂ p.1 {p.2.1} * ℓ p.1 p.2.2 ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hπ_fin_p (measure_ne_top _ _)) hℓ_fin_p
    have hm_enn : Tendsto (fun k ↦ ENNReal.ofReal (m_n (φ k) (p.2.1, p.2.2))) atTop
        (𝓝 (κ_lim p.2.1 {p.2.2})) := by
      rw [hκ_lim_apply]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_apply (p.2.1, p.2.2)).continuousAt.tendsto.comp hm_tend)
    have hmul := ENNReal.Tendsto.const_mul hm_enn (Or.inr hconst_ne)
    have hterm_eq : (π {p.1} * P₂ p.1 {p.2.1} * ℓ p.1 p.2.2) * κ_lim p.2.1 {p.2.2} = term p := by
      simp [term]; ring
    rw [hterm_eq] at hmul
    exact hmul.congr' (hev.mono fun k hk ↦ hk.symm)
  have hsum_tend : Tendsto (fun k ↦ ∑ p ∈ S_pos, term_n (φ k) p) atTop
      (𝓝 (∑ p ∈ S_pos, term p)) :=
    tendsto_finsetSum S_pos hterm_tend
  have hrhs_tend : Tendsto (fun k ↦ B + ((φ k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 B) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((φ k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have hcast : ∀ k : ℕ, ((φ k : ℝ≥0∞) + 1)⁻¹ = ((φ k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦ by
        simp
      simp_rw [hcast]
      exact ENNReal.tendsto_inv_nat_nhds_zero.comp (hφ_mono.add_const 1).tendsto_atTop
    simpa using tendsto_const_nhds.add h0
  change ∑ p : Y × X₂ × A, term p ≤ B
  rw [← Finset.sum_filter_ne_zero (f := term)]
  refine le_of_tendsto_of_tendsto' hsum_tend hrhs_tend fun k ↦ ?_
  have h1 : ∑ p ∈ S_pos, term_n (φ k) p ≤ ∑ p : Y × X₂ × A, term_n (φ k) p :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
  rw [← avgRisk_eq_sum_fintype P₂ (κ_n (φ k)) (ℓ_n (φ k)) (π_n (φ k))] at h1
  exact h1.trans (havg_n (φ k)).le

/-- Equivalence between `BayesRiskDominatesOn A P₂ P₁` and universal maximal-expected-reward
dominance for bounded-action decision problems on finite discrete spaces. -/
theorem bayesRiskDominatesOn_iff_maxExpectedReward_le {Y X₁ X₂ A : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Fintype X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Fintype X₂]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A] [Nonempty A]
    (P₁ : Kernel Y X₁) [IsMarkovKernel P₁] (P₂ : Kernel Y X₂) [IsMarkovKernel P₂] :
    BayesRiskDominatesOn A P₂ P₁ ↔
      ∀ (u : A → Y → ℝ) (π : Measure Y) [IsProbabilityMeasure π],
        maxExpectedReward π P₁ u ≤ maxExpectedReward π P₂ u := by
  constructor
  · intro hdom u π hπ
    let C : ℝ := ∑ a : A, ∑ y : Y, |u a y|
    have hC : ∀ a y, u a y ≤ C := by
      intro a y
      have h1 : |u a y| ≤ ∑ y' : Y, |u a y'| :=
        Finset.single_le_sum (fun y' _ ↦ abs_nonneg (u a y')) (Finset.mem_univ y)
      have h2 : ∑ y' : Y, |u a y'| ≤ C :=
        Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun y' _ ↦ abs_nonneg (u a' y'))
          (Finset.mem_univ a)
      exact (le_abs_self (u a y)).trans (h1.trans h2)
    have hbr := bayesRiskDominatesOn_iff.mp hdom (fun y a ↦ ENNReal.ofReal (C - u a y)) π
    rw [bayesRisk_complement_eq_ofReal_sub_maxExpectedReward P₂ π u hC,
      bayesRisk_complement_eq_ofReal_sub_maxExpectedReward P₁ π u hC] at hbr
    have hnonneg : 0 ≤ C - maxExpectedReward π P₁ u :=
      sub_nonneg.mpr (maxExpectedReward_le_const π P₁ hC)
    have hle := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hbr
    linarith
  · rw [bayesRiskDominatesOn_iff]
    exact fun hmax ℓ π ↦ bayesRisk_le_of_maxExpectedReward_le_aux P₁ P₂ hmax ℓ π

end MaxExpectedRewardAndBayesRisk

section ChannelSufficiencyToUniqueInfo

/-- Standard-Borel converse: if `P₁, P₂` represent the `(Y, X₁)` and `(Y, X₂)` conditional
marginals of `μ` and `P₂` is Blackwell sufficient for `P₁`, then there is a conditional
independence coupling `q ∈ brojaFamily μ` with `condIndepMutualInfo q = 0`, hence
`brojaUniqueInfoOne μ = 0`. -/
theorem brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient_marginals
    {Y X₁ X₂ : Type*} [MeasurableSpace Y] [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₁] [Nonempty X₁]
    {μ : Measure (Y × X₁ × X₂)} [IsProbabilityMeasure μ]
    {P₁ : Kernel Y X₁} [IsMarkovKernel P₁] {P₂ : Kernel Y X₂} [IsMarkovKernel P₂]
    (hP₁ : (μ.map Prod.fst) ⊗ₘ P₁ = μ.map fun p ↦ (p.1, p.2.1))
    (hP₂ : (μ.map Prod.fst) ⊗ₘ P₂ = μ.map fun p ↦ (p.1, p.2.2))
    (hblack : IsBlackwellSufficient P₂ P₁) :
    brojaUniqueInfoOne μ = 0 := by
  rcases isBlackwellSufficient_iff.mp hblack with ⟨M, hM, hcomp⟩
  let π : Measure Y := μ.map Prod.fst
  have hπ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let q₀ : Measure (Y × X₂ × X₁) := π ⊗ₘ (P₂ ⊗ₖ M.prodMkLeft Y)
  let e : (Y × X₂ × X₁) ≃ᵐ (Y × X₁ × X₂) := swapSourcesEquiv Y X₂ X₁
  let q : Measure (Y × X₁ × X₂) := q₀.map e
  have hq₀ : IsProbabilityMeasure q₀ := inferInstance
  have hq : IsProbabilityMeasure q :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hq₁ : q.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, p.2.1)) := by
    rw [← hP₁]
    have : IsFiniteMeasure (q.map fun p ↦ (p.1, p.2.1)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (π ⊗ₘ P₁) := inferInstance
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hs.prod ht),
      Measure.map_apply e.measurable ((by fun_prop : Measurable fun p : Y × X₁ × X₂ ↦
        (p.1, p.2.1)) (hs.prod ht))]
    have hpre : e ⁻¹' ((fun p : Y × X₁ × X₂ ↦ (p.1, p.2.1)) ⁻¹' (s ×ˢ t)) =
        s ×ˢ (Set.univ ×ˢ t) := by
      ext ⟨y, x₂, x₁⟩; simp [e]
    rw [hpre, Measure.compProd_apply_prod hs (MeasurableSet.univ.prod ht),
      Measure.compProd_apply_prod hs ht]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    have hsnd_pre : (Set.univ ×ˢ t : Set (X₂ × X₁)) = Prod.snd ⁻¹' t := by
      ext ⟨_, _⟩; simp
    rw [hsnd_pre, ← Kernel.snd_apply' _ _ ht, Kernel.snd_compProd_prodMkLeft, ← hcomp]
  have hq₂ : q.map (fun p ↦ (p.1, p.2.2)) = μ.map (fun p ↦ (p.1, p.2.2)) := by
    rw [← hP₂]
    have : IsFiniteMeasure (q.map fun p ↦ (p.1, p.2.2)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (π ⊗ₘ P₂) := inferInstance
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hs.prod ht),
      Measure.map_apply e.measurable ((by fun_prop : Measurable fun p : Y × X₁ × X₂ ↦
        (p.1, p.2.2)) (hs.prod ht))]
    have hpre : e ⁻¹' ((fun p : Y × X₁ × X₂ ↦ (p.1, p.2.2)) ⁻¹' (s ×ˢ t)) =
        s ×ˢ (t ×ˢ Set.univ) := by
      ext ⟨y, x₂, x₁⟩; simp [e]
    rw [hpre, Measure.compProd_apply_prod hs (ht.prod MeasurableSet.univ),
      Measure.compProd_apply_prod hs ht]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [Kernel.compProd_apply_prod ht MeasurableSet.univ]
    simp [Kernel.prodMkLeft_apply]
  have hq_rect : ∀ {s₁ : Set Y} {s₂ : Set X₁} {s₃ : Set X₂},
      MeasurableSet s₁ → MeasurableSet s₂ → MeasurableSet s₃ →
      q (s₁ ×ˢ s₂ ×ˢ s₃) = ∫⁻ y in s₁, ∫⁻ x₂ in s₃, M x₂ s₂ ∂(P₂ y) ∂π := by
    intro s₁ s₂ s₃ hs₁ hs₂ hs₃
    rw [Measure.map_apply e.measurable (hs₁.prod (hs₂.prod hs₃))]
    have hpre : e ⁻¹' (s₁ ×ˢ s₂ ×ˢ s₃) = s₁ ×ˢ s₃ ×ˢ s₂ := by
      ext ⟨y, x₂, x₁⟩
      simp only [e, swapSourcesEquiv_apply, Set.mem_preimage, Set.mem_prod]
      tauto
    rw [hpre, Measure.compProd_apply_prod hs₁ (hs₃.prod hs₂)]
    refine setLIntegral_congr_fun hs₁ fun y _ ↦ ?_
    rw [Kernel.compProd_apply_prod hs₃ hs₂]
    refine setLIntegral_congr_fun hs₃ fun x₂ _ ↦ rfl
  have hq₃ : q.map (fun p ↦ p.2.2) = P₂ ∘ₘ π := by
    have h1 : q.map (fun p ↦ p.2.2) = (q.map fun p ↦ (p.1, p.2.2)).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
    rw [h1, hq₂, ← hP₂, Measure.snd_compProd]
  have hcd₂ : condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) q =ᵐ[q.map fun p ↦ p.2.2] M := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
    have : IsFiniteMeasure (q.map fun p ↦ (p.2.2, p.2.1)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((q.map fun p ↦ p.2.2) ⊗ₘ M) := inferInstance
    refine Measure.ext_prod fun {s₃ s₂} hs₃ hs₂ ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hs₃.prod hs₂),
      Measure.compProd_apply_prod hs₃ hs₂, hq₃]
    have hpre : (fun p : Y × X₁ × X₂ ↦ (p.2.2, p.2.1)) ⁻¹' (s₃ ×ˢ s₂) =
        Set.univ ×ˢ s₂ ×ˢ s₃ := by
      ext ⟨y, x₁, x₂⟩; simp [and_comm]
    rw [hpre, hq_rect MeasurableSet.univ hs₂ hs₃, setLIntegral_univ]
    have hf : Measurable (s₃.indicator fun x₂ ↦ M x₂ s₂) :=
      (Kernel.measurable_coe M hs₂).indicator hs₃
    calc ∫⁻ y, ∫⁻ x₂ in s₃, M x₂ s₂ ∂(P₂ y) ∂π
        = ∫⁻ y, ∫⁻ x₂, s₃.indicator (fun x₂ ↦ M x₂ s₂) x₂ ∂(P₂ y) ∂π := by
          refine lintegral_congr fun y ↦ (lintegral_indicator hs₃ _).symm
      _ = ∫⁻ x₂, s₃.indicator (fun x₂ ↦ M x₂ s₂) x₂ ∂(P₂ ∘ₘ π) :=
          (Measure.lintegral_bind P₂.aemeasurable hf.aemeasurable).symm
      _ = ∫⁻ x₂ in s₃, M x₂ s₂ ∂(P₂ ∘ₘ π) := lintegral_indicator hs₃ _
  have hq_ci : q = condIndepProduct q := by
    refine Measure.ext_prod₃_iff.mpr fun {s₁ s₂ s₃} hs₁ hs₂ hs₃ ↦ ?_
    rw [hq_rect hs₁ hs₂ hs₃]
    let κ₁ : Kernel X₂ Y := condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) q
    let κ₂ : Kernel X₂ X₁ := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) q
    let μ₃ : Measure X₂ := q.map fun p ↦ p.2.2
    have hci_apply : (condIndepProduct q) (s₁ ×ˢ s₂ ×ˢ s₃) =
        ∫⁻ x₂ in s₃, κ₁ x₂ s₁ * κ₂ x₂ s₂ ∂μ₃ := by
      rw [condIndepProduct_def, Measure.map_apply (by fun_prop) (hs₁.prod (hs₂.prod hs₃))]
      have hpre : (fun r : X₂ × (Y × X₁) ↦ (r.2.1, r.2.2, r.1)) ⁻¹' (s₁ ×ˢ s₂ ×ˢ s₃) =
          s₃ ×ˢ (s₁ ×ˢ s₂) := by
        ext ⟨x₂, y, x₁⟩
        simp only [Set.mem_preimage, Set.mem_prod]
        tauto
      rw [hpre, Measure.compProd_apply_prod hs₃ (hs₁.prod hs₂)]
      refine setLIntegral_congr_fun hs₃ fun x₂ _ ↦ ?_
      rw [Kernel.prod_apply, Measure.prod_prod]
    let f : X₂ → ℝ≥0∞ := s₃.indicator fun x₂ ↦ M x₂ s₂
    have hf_meas : Measurable f := (Kernel.measurable_coe M hs₂).indicator hs₃
    have hstep1 : (condIndepProduct q) (s₁ ×ˢ s₂ ×ˢ s₃) =
        ∫⁻ x₂, f x₂ * κ₁ x₂ s₁ ∂μ₃ := by
      rw [hci_apply, ← lintegral_indicator hs₃]
      refine lintegral_congr_ae ?_
      filter_upwards [hcd₂] with x₂ hx₂
      by_cases hx : x₂ ∈ s₃
      · have hx₂' : κ₂ x₂ = M x₂ := hx₂
        simp [f, hx, hx₂', mul_comm]
      · simp [f, hx]
    have hstep2 : ∫⁻ x₂, f x₂ * κ₁ x₂ s₁ ∂μ₃ =
        ∫⁻ r : X₂ × Y, f r.1 * s₁.indicator 1 r.2 ∂(μ₃ ⊗ₘ κ₁) := by
      have hf_prod : Measurable fun r : X₂ × Y ↦ f r.1 * s₁.indicator (1 : Y → ℝ≥0∞) r.2 :=
        (hf_meas.comp measurable_fst).mul ((measurable_const.indicator hs₁).comp measurable_snd)
      rw [Measure.lintegral_compProd hf_prod]
      refine lintegral_congr fun x₂ ↦ ?_
      dsimp only
      rw [lintegral_const_mul _ (measurable_one.indicator hs₁),
        lintegral_indicator hs₁]
      simp only [Pi.one_apply, setLIntegral_one]
    have hcp : μ₃ ⊗ₘ κ₁ = q.map fun p ↦ (p.2.2, p.1) :=
      compProd_map_condDistrib (by fun_prop) (by fun_prop)
    have hstep3 : ∫⁻ r : X₂ × Y, f r.1 * s₁.indicator 1 r.2 ∂(μ₃ ⊗ₘ κ₁) =
        ∫⁻ y in s₁, ∫⁻ x₂ in s₃, M x₂ s₂ ∂(P₂ y) ∂π := by
      have hmeas_g : Measurable fun r : X₂ × Y ↦ f r.1 * s₁.indicator (1 : Y → ℝ≥0∞) r.2 :=
        (hf_meas.comp measurable_fst).mul ((measurable_const.indicator hs₁).comp measurable_snd)
      rw [hcp, lintegral_map hmeas_g (by fun_prop)]
      change ∫⁻ r : Y × X₁ × X₂, f r.2.2 * s₁.indicator (1 : Y → ℝ≥0∞) r.1 ∂(q₀.map e) = _
      have hmeas_e : Measurable fun r : Y × X₁ × X₂ ↦
          f r.2.2 * s₁.indicator (1 : Y → ℝ≥0∞) r.1 :=
        (hf_meas.comp (measurable_snd.comp measurable_snd)).mul
          ((measurable_const.indicator hs₁).comp measurable_fst)
      rw [lintegral_map hmeas_e e.measurable]
      have hmeas_q₀ : Measurable fun r : Y × X₂ × X₁ ↦
          f r.2.1 * s₁.indicator (1 : Y → ℝ≥0∞) r.1 :=
        (hf_meas.comp (measurable_fst.comp measurable_snd)).mul
          ((measurable_const.indicator hs₁).comp measurable_fst)
      dsimp [q₀, e]
      simp only [swapSourcesEquiv_apply]
      rw [Measure.lintegral_compProd hmeas_q₀, ← lintegral_indicator hs₁]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ s₁
      · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
        have hf_fst : (∫⁻ w : X₂ × X₁, f w.1 ∂((P₂ ⊗ₖ M.prodMkLeft Y) y)) =
            ∫⁻ x₂, f x₂ ∂(((P₂ ⊗ₖ M.prodMkLeft Y) y).map Prod.fst) :=
          (lintegral_map hf_meas measurable_fst).symm
        rw [hf_fst, ← Kernel.fst_apply, Kernel.fst_compProd, lintegral_indicator hs₃]
      · simp [hy]
    exact (hstep1.trans (hstep2.trans hstep3)).symm
  have hcmi0 : condIndepMutualInfo q = 0 := condIndepMutualInfo_eq_zero_iff.mpr hq_ci
  refine le_antisymm ?_ bot_le
  calc brojaUniqueInfoOne μ
      ≤ condIndepMutualInfo q := brojaUniqueInfoOne_le (mem_brojaFamily_iff.mpr ⟨hq, hq₁, hq₂⟩)
    _ = 0 := hcmi0

/-- Standard-Borel converse for a joint probability measure `μ : Measure (Y × X₁ × X₂)`:
if `P₂ := condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ` is Blackwell sufficient for
`P₁ := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ`, then `brojaUniqueInfoOne μ = 0`. -/
theorem brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient
    {Y X₁ X₂ : Type*} [MeasurableSpace Y] [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₁] [Nonempty X₁]
    [StandardBorelSpace X₂] [Nonempty X₂]
    (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hblack : IsBlackwellSufficient
      (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ)
      (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ)) :
    brojaUniqueInfoOne μ = 0 :=
  brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient_marginals
    (compProd_map_condDistrib (μ := μ) (by fun_prop) (by fun_prop))
    (compProd_map_condDistrib (μ := μ) (by fun_prop) (by fun_prop))
    hblack

end ChannelSufficiencyToUniqueInfo

section FiniteBlackwellCharacterization

private lemma condIndepProduct_singleton_discrete {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂]
    (r : Measure (Y × X₁ × X₂)) [IsFiniteMeasure r] (y : Y) (x₁ : X₁) (x₂ : X₂) :
    condIndepProduct r {(y, x₁, x₂)} =
      (r.map fun p ↦ p.2.2) {x₂} *
        condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) r x₂ {y} *
          condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) r x₂ {x₁} := by
  rw [condIndepProduct_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (fun q : X₂ × (Y × X₁) ↦ (q.2.1, q.2.2, q.1)) ⁻¹' {(y, x₁, x₂)} =
      {x₂} ×ˢ ({y} ×ˢ {x₁}) := by
    ext ⟨x₂', y', x₁'⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    tauto
  rw [hpre, Measure.compProd_apply_prod (measurableSet_singleton x₂)
    ((measurableSet_singleton y).prod (measurableSet_singleton x₁)),
    setLIntegral_singleton_eq, Kernel.prod_apply, Measure.prod_prod]
  ring

private lemma condIndepProduct_real_singleton_discrete {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂]
    (r : Measure (Y × X₁ × X₂)) [IsFiniteMeasure r] (y : Y) (x₁ : X₁) (x₂ : X₂) :
    (condIndepProduct r).real {(y, x₁, x₂)} =
      ((r.map fun p ↦ (p.1, p.2.2)).real {(y, x₂)} *
        (r.map fun p ↦ (p.2.1, p.2.2)).real {(x₁, x₂)}) /
        (r.map fun p ↦ p.2.2).real {x₂} := by
  by_cases hx₂ : (r.map fun p ↦ p.2.2) {x₂} = 0
  · have hrx₂ : (r.map fun p ↦ p.2.2).real {x₂} = 0 := by simp [Measure.real_def, hx₂]
    rw [Measure.real_def, condIndepProduct_singleton_discrete, hx₂, zero_mul, zero_mul,
      ENNReal.toReal_zero, hrx₂, div_zero]
  · rw [Measure.real_def, condIndepProduct_singleton_discrete,
      condDistrib_apply_of_ne_zero (by fun_prop) (by fun_prop) x₂ hx₂ {y},
      condDistrib_apply_of_ne_zero (by fun_prop) (by fun_prop) x₂ hx₂ {x₁}]
    have hmap₁ : (r.map fun p : Y × X₁ × X₂ ↦ (p.2.2, p.1)) ({x₂} ×ˢ {y}) =
        (r.map fun p : Y × X₁ × X₂ ↦ (p.1, p.2.2)) {(y, x₂)} := by
      rw [Measure.map_apply (by fun_prop) ((measurableSet_singleton x₂).prod
        (measurableSet_singleton y)), Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      congr 1; ext ⟨y', x₁', x₂'⟩; simp [and_comm]
    have hmap₂ : (r.map fun p : Y × X₁ × X₂ ↦ (p.2.2, p.2.1)) ({x₂} ×ˢ {x₁}) =
        (r.map fun p : Y × X₁ × X₂ ↦ (p.2.1, p.2.2)) {(x₁, x₂)} := by
      rw [Measure.map_apply (by fun_prop) ((measurableSet_singleton x₂).prod
        (measurableSet_singleton x₁)), Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      congr 1; ext ⟨y', x₁', x₂'⟩; simp [and_comm]
    rw [hmap₁, hmap₂]
    have hne_top : (r.map fun p ↦ p.2.2) {x₂} ≠ ∞ := measure_ne_top _ _
    have hcancel : (r.map fun p ↦ p.2.2) {x₂} *
        (((r.map fun p ↦ p.2.2) {x₂})⁻¹ * (r.map fun p ↦ (p.1, p.2.2)) {(y, x₂)}) *
        (((r.map fun p ↦ p.2.2) {x₂})⁻¹ * (r.map fun p ↦ (p.2.1, p.2.2)) {(x₁, x₂)}) =
        ((r.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} * (r.map fun p ↦ (p.2.1, p.2.2)) {(x₁, x₂)}) *
          ((r.map fun p ↦ p.2.2) {x₂})⁻¹ := by
      calc (r.map fun p ↦ p.2.2) {x₂} *
              (((r.map fun p ↦ p.2.2) {x₂})⁻¹ * (r.map fun p ↦ (p.1, p.2.2)) {(y, x₂)}) *
              (((r.map fun p ↦ p.2.2) {x₂})⁻¹ * (r.map fun p ↦ (p.2.1, p.2.2)) {(x₁, x₂)})
          = (((r.map fun p ↦ p.2.2) {x₂} * ((r.map fun p ↦ p.2.2) {x₂})⁻¹) *
              (r.map fun p ↦ (p.1, p.2.2)) {(y, x₂)}) *
              (((r.map fun p ↦ p.2.2) {x₂})⁻¹ * (r.map fun p ↦ (p.2.1, p.2.2)) {(x₁, x₂)}) := by
            ring
        _ = (1 * (r.map fun p ↦ (p.1, p.2.2)) {(y, x₂)}) *
              (((r.map fun p ↦ p.2.2) {x₂})⁻¹ * (r.map fun p ↦ (p.2.1, p.2.2)) {(x₁, x₂)}) := by
            rw [ENNReal.mul_inv_cancel hx₂ hne_top]
        _ = ((r.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} *
              (r.map fun p ↦ (p.2.1, p.2.2)) {(x₁, x₂)}) * ((r.map fun p ↦ p.2.2) {x₂})⁻¹ := by
            ring
    rw [hcancel, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← Measure.real_def, ← Measure.real_def, ← Measure.real_def, div_eq_mul_inv]

/-- Attainment of the BROJA infimum on finite discrete spaces: if `brojaUniqueInfoOne μ = 0`,
there exists `q ∈ brojaFamily μ` with `condIndepMutualInfo q = 0`. -/
theorem exists_mem_brojaFamily_condIndepMutualInfo_eq_zero {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Finite X₂]
    (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hU : brojaUniqueInfoOne μ = 0) :
    ∃ (q : Measure (Y × X₁ × X₂)) (_ : IsProbabilityMeasure q),
      q ∈ brojaFamily μ ∧ condIndepMutualInfo q = 0 := by
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite X₂
  have hseq : ∀ n : ℕ, ∃ q : {q : Measure (Y × X₁ × X₂) // q ∈ brojaFamily μ},
      let _ : IsProbabilityMeasure q.1 := isProbabilityMeasure_of_mem_brojaFamily q.2
      condIndepMutualInfo q.1 < ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hlt : brojaUniqueInfoOne μ < ((n : ℝ≥0∞) + 1)⁻¹ := by
      rw [hU]
      exact ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr
        ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    rw [brojaUniqueInfoOne_def] at hlt
    exact iInf_lt_iff.mp hlt
  choose q_n hq_n_lt using hseq
  let m_n : ℕ → Y × X₁ × X₂ → ℝ := fun n z ↦ (q_n n).1.real {z}
  have hm_mem : ∀ n, m_n n ∈ Set.pi Set.univ (fun _ : Y × X₁ × X₂ ↦ Set.Icc (0 : ℝ) 1) :=
    fun n z _ ↦ by
      have _ := isProbabilityMeasure_of_mem_brojaFamily (q_n n).2
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨m, hm_box, φ, hφ_mono, hm_tend⟩ :=
    (isCompact_univ_pi fun _ : Y × X₁ × X₂ ↦ isCompact_Icc).tendsto_subseq hm_mem
  have hm_sum : ∑ z : Y × X₁ × X₂, m z = 1 := by
    have ht : Tendsto (fun k ↦ ∑ z : Y × X₁ × X₂, m_n (φ k) z) atTop
        (𝓝 (∑ z : Y × X₁ × X₂, m z)) :=
      tendsto_finsetSum _ fun z _ ↦ (continuous_apply z).continuousAt.tendsto.comp hm_tend
    have hconst : ∀ k, ∑ z : Y × X₁ × X₂, m_n (φ k) z = 1 := fun k ↦ by
      let r := (q_n (φ k)).1
      have : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
      change ∑ z : Y × X₁ × X₂, r.real {z} = 1
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    simp_rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let q : Measure (Y × X₁ × X₂) := ∑ z : Y × X₁ × X₂, ENNReal.ofReal (m z) • Measure.dirac z
  have hq_prob : IsProbabilityMeasure q := by
    refine ⟨?_⟩
    rw [finset_sum_dirac_univ,
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ (hm_box z trivial).1), hm_sum, ENNReal.ofReal_one]
  have hq_apply : ∀ z : Y × X₁ × X₂, q.real {z} = m z := fun z ↦ by
    rw [Measure.real_def, finset_sum_dirac_apply, ENNReal.toReal_ofReal (hm_box z trivial).1]
  have hq_tend : ∀ z : Y × X₁ × X₂, Tendsto (fun k ↦ m_n (φ k) z) atTop (𝓝 (q.real {z})) :=
    fun z ↦ by rw [hq_apply z]; exact (continuous_apply z).continuousAt.tendsto.comp hm_tend
  have hmap_fst_real : ∀ (r : Measure (Y × X₁ × X₂)) [IsFiniteMeasure r] (y : Y) (x₁ : X₁),
      (r.map fun p ↦ (p.1, p.2.1)).real {(y, x₁)} = ∑ x₂ : X₂, r.real {(y, x₁, x₂)} := by
    intro r _ y x₁
    rw [Measure.real_def, Measure.map_apply (by fun_prop) (measurableSet_singleton (y, x₁))]
    have hpre : (fun p : Y × X₁ × X₂ ↦ (p.1, p.2.1)) ⁻¹' {(y, x₁)} =
        ⋃ x₂ : X₂, ({(y, x₁, x₂)} : Set (Y × X₁ × X₂)) := by
      ext ⟨y', x₁', x₂'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x₂', h1, h2, rfl⟩, fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    rw [hpre, measure_iUnion (fun x₂ x₂' hne ↦ by simp [hne])
      (fun x₂ ↦ measurableSet_singleton _), tsum_fintype,
      ENNReal.toReal_sum (fun x₂ _ ↦ measure_ne_top _ _)]
    rfl
  have hmap_snd_real : ∀ (r : Measure (Y × X₁ × X₂)) [IsFiniteMeasure r] (y : Y) (x₂ : X₂),
      (r.map fun p ↦ (p.1, p.2.2)).real {(y, x₂)} = ∑ x₁ : X₁, r.real {(y, x₁, x₂)} := by
    intro r _ y x₂
    rw [Measure.real_def, Measure.map_apply (by fun_prop) (measurableSet_singleton (y, x₂))]
    have hpre : (fun p : Y × X₁ × X₂ ↦ (p.1, p.2.2)) ⁻¹' {(y, x₂)} =
        ⋃ x₁ : X₁, ({(y, x₁, x₂)} : Set (Y × X₁ × X₂)) := by
      ext ⟨y', x₁', x₂'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x₁', h1, rfl, h2⟩, fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hpre, measure_iUnion (fun x₁ x₁' hne ↦ by simp [hne])
      (fun x₁ ↦ measurableSet_singleton _), tsum_fintype,
      ENNReal.toReal_sum (fun x₁ _ ↦ measure_ne_top _ _)]
    rfl
  have hq_fst : q.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, p.2.1)) := by
    have : IsFiniteMeasure (q.map fun p ↦ (p.1, p.2.1)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (μ.map fun p ↦ (p.1, p.2.1)) := Measure.isFiniteMeasure_map _ _
    refine measure_eq_of_real_singleton_eq fun ⟨y, x₁⟩ ↦ ?_
    rw [hmap_fst_real q y x₁]
    have ht := tendsto_finsetSum Finset.univ fun x₂ _ ↦ hq_tend (y, x₁, x₂)
    have hconst : ∀ k, (∑ x₂ : X₂, m_n (φ k) (y, x₁, x₂)) =
        (μ.map fun p ↦ (p.1, p.2.1)).real {(y, x₁)} := fun k ↦ by
      let r := (q_n (φ k)).1
      have : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
      change (∑ x₂ : X₂, r.real {(y, x₁, x₂)}) = _
      rw [← hmap_fst_real r y x₁, (mem_brojaFamily_iff.mp (q_n (φ k)).2).2.1]
    simp_rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hq_snd : q.map (fun p ↦ (p.1, p.2.2)) = μ.map (fun p ↦ (p.1, p.2.2)) := by
    have : IsFiniteMeasure (q.map fun p ↦ (p.1, p.2.2)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (μ.map fun p ↦ (p.1, p.2.2)) := Measure.isFiniteMeasure_map _ _
    refine measure_eq_of_real_singleton_eq fun ⟨y, x₂⟩ ↦ ?_
    rw [hmap_snd_real q y x₂]
    have ht := tendsto_finsetSum Finset.univ fun x₁ _ ↦ hq_tend (y, x₁, x₂)
    have hconst : ∀ k, (∑ x₁ : X₁, m_n (φ k) (y, x₁, x₂)) =
        (μ.map fun p ↦ (p.1, p.2.2)).real {(y, x₂)} := fun k ↦ by
      let r := (q_n (φ k)).1
      have : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
      change (∑ x₁ : X₁, r.real {(y, x₁, x₂)}) = _
      rw [← hmap_snd_real r y x₂, (mem_brojaFamily_iff.mp (q_n (φ k)).2).2.2]
    simp_rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hq_mem : q ∈ brojaFamily μ := mem_brojaFamily_iff.mpr ⟨hq_prob, hq_fst, hq_snd⟩
  have hmap_x₁x₂_real : ∀ (r : Measure (Y × X₁ × X₂)) [IsFiniteMeasure r] (x₁ : X₁) (x₂ : X₂),
      (r.map fun p ↦ (p.2.1, p.2.2)).real {(x₁, x₂)} = ∑ y : Y, r.real {(y, x₁, x₂)} := by
    intro r _ x₁ x₂
    rw [Measure.real_def, Measure.map_apply (by fun_prop) (measurableSet_singleton (x₁, x₂))]
    have hpre : (fun p : Y × X₁ × X₂ ↦ (p.2.1, p.2.2)) ⁻¹' {(x₁, x₂)} =
        ⋃ y : Y, ({(y, x₁, x₂)} : Set (Y × X₁ × X₂)) := by
      ext ⟨y', x₁', x₂'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨y', rfl, h1, h2⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hpre, measure_iUnion (fun y y' hne ↦ by simp [hne])
      (fun y ↦ measurableSet_singleton _), tsum_fintype,
      ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _)]
    rfl
  have hmap_x₂_eq : ∀ {r : Measure (Y × X₁ × X₂)}, r ∈ brojaFamily μ →
      r.map (fun p ↦ p.2.2) = μ.map (fun p ↦ p.2.2) := by
    intro r hr
    have h1 : r.map (fun p ↦ p.2.2) = (r.map fun p ↦ (p.1, p.2.2)).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
    have h2 : μ.map (fun p ↦ p.2.2) = (μ.map fun p ↦ (p.1, p.2.2)).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
    rw [h1, h2, (mem_brojaFamily_iff.mp hr).2.2]
  have hci_eq : q = condIndepProduct q := by
    refine measure_eq_of_real_singleton_eq fun ⟨y, x₁, x₂⟩ ↦ ?_
    have hci_tend : Tendsto (fun k ↦
        let r := (q_n (φ k)).1
        have _ : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
        (condIndepProduct r).real {(y, x₁, x₂)})
        atTop (𝓝 ((condIndepProduct q).real {(y, x₁, x₂)})) := by
      have hform : ∀ k,
          (let r := (q_n (φ k)).1
          have _ : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
          (condIndepProduct r).real {(y, x₁, x₂)}) =
          ((μ.map fun p ↦ (p.1, p.2.2)).real {(y, x₂)} *
            ∑ y' : Y, m_n (φ k) (y', x₁, x₂)) /
            (μ.map fun p ↦ p.2.2).real {x₂} := fun k ↦ by
        dsimp only
        let r := (q_n (φ k)).1
        have : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
        change (condIndepProduct r).real {(y, x₁, x₂)} = _
        rw [condIndepProduct_real_singleton_discrete, (mem_brojaFamily_iff.mp (q_n (φ k)).2).2.2,
          hmap_x₂_eq (q_n (φ k)).2, hmap_x₁x₂_real r x₁ x₂]
      simp_rw [hform]
      rw [condIndepProduct_real_singleton_discrete q y x₁ x₂, hq_snd, hmap_x₂_eq hq_mem,
        hmap_x₁x₂_real q x₁ x₂]
      exact (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ
        fun y' _ ↦ hq_tend (y', x₁, x₂))).div_const _
    have hdiff_tend : Tendsto
        (fun k ↦ 2 * (m_n (φ k) (y, x₁, x₂) -
          (let r := (q_n (φ k)).1
          have _ : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
          (condIndepProduct r).real {(y, x₁, x₂)})) ^ 2)
        atTop (𝓝 (2 * (q.real {(y, x₁, x₂)} - (condIndepProduct q).real {(y, x₁, x₂)}) ^ 2)) :=
      ((hq_tend (y, x₁, x₂)).sub hci_tend).pow 2 |>.const_mul 2
    have hle_zero :
        2 * (q.real {(y, x₁, x₂)} - (condIndepProduct q).real {(y, x₁, x₂)}) ^ 2 ≤ 0 := by
      have hbound : ∀ k, 2 * (m_n (φ k) (y, x₁, x₂) -
          (let r := (q_n (φ k)).1
          have _ : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
          (condIndepProduct r).real {(y, x₁, x₂)})) ^ 2 ≤ ((φ k : ℝ) + 1)⁻¹ := by
        intro k
        dsimp only
        let r := (q_n (φ k)).1
        have : IsProbabilityMeasure r := isProbabilityMeasure_of_mem_brojaFamily (q_n (φ k)).2
        have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
          (μ := r) (ν := condIndepProduct r) (measurableSet_singleton (y, x₁, x₂))
        rw [← condIndepMutualInfo_def] at hpinsker
        have hle := hpinsker.trans (hq_n_lt (φ k)).le
        have hto := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity)) hle
        rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv,
          ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one] at hto
      have hzero : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto' hdiff_tend hzero hbound
    have hsq0 : (q.real {(y, x₁, x₂)} - (condIndepProduct q).real {(y, x₁, x₂)}) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact ⟨q, hq_prob, hq_mem, condIndepMutualInfo_eq_zero_iff.mpr hci_eq⟩

/-- Attainment characterization of vanishing BROJA unique information on finite discrete spaces. -/
theorem brojaUniqueInfoOne_eq_zero_iff_exists_condIndepMutualInfo_eq_zero {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Finite X₂]
    (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    brojaUniqueInfoOne μ = 0 ↔
      ∃ (q : Measure (Y × X₁ × X₂)) (_ : IsProbabilityMeasure q),
        q ∈ brojaFamily μ ∧ condIndepMutualInfo q = 0 := by
  constructor
  · exact exists_mem_brojaFamily_condIndepMutualInfo_eq_zero μ
  · rintro ⟨q, _, hq, hcmi⟩
    refine le_antisymm ?_ bot_le
    calc brojaUniqueInfoOne μ ≤ condIndepMutualInfo q := brojaUniqueInfoOne_le hq
      _ = 0 := hcmi

/-- Channel extraction on finite discrete spaces with full target support: if `q ∈ brojaFamily μ`
achieves `condIndepMutualInfo q = 0`, then `M := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) q`
is a Markov garbling kernel witnessing `IsBlackwellSufficient P₂ P₁`. -/
theorem isBlackwellSufficient_of_condIndepMutualInfo_eq_zero {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Finite X₂] [Nonempty X₂]
    {μ q : Measure (Y × X₁ × X₂)} [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (hsupp : ∀ y : Y, 0 < (μ.map Prod.fst) {y})
    (hq : q ∈ brojaFamily μ) (hcmi : condIndepMutualInfo q = 0) :
    IsBlackwellSufficient
      (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ)
      (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ) := by
  let _ := Fintype.ofFinite X₂
  let P₁ : Kernel Y X₁ := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ
  let P₂ : Kernel Y X₂ := condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ
  let M : Kernel X₂ X₁ := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) q
  refine isBlackwellSufficient_iff.mpr ⟨M, inferInstance, ?_⟩
  ext y : 1
  rw [Measure.ext_iff_singleton]
  intro x₁
  have hqy : (μ.map Prod.fst) {y} ≠ 0 := (hsupp y).ne'
  have hq_mem := mem_brojaFamily_iff.mp hq
  have hq_fst : q.map Prod.fst = μ.map Prod.fst := by
    have h1 : q.map Prod.fst = (q.map fun p ↦ (p.1, p.2.1)).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
    have h2 : μ.map Prod.fst = (μ.map fun p ↦ (p.1, p.2.1)).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
    rw [h1, h2, hq_mem.2.1]
  have hP₁ : P₁ y {x₁} = ((q.map Prod.fst) {y})⁻¹ * ∑ x₂ : X₂, q {(y, x₁, x₂)} := by
    rw [condDistrib_apply_of_ne_zero (by fun_prop) (by fun_prop) y hqy {x₁}, hq_fst]
    have hmap : (μ.map fun p : Y × X₁ × X₂ ↦ (p.1, p.2.1)) ({y} ×ˢ {x₁}) =
        ∑ x₂ : X₂, q {(y, x₁, x₂)} := by
      rw [← hq_mem.2.1, Measure.map_apply (by fun_prop)
        ((measurableSet_singleton y).prod (measurableSet_singleton x₁))]
      have hpre : (fun p : Y × X₁ × X₂ ↦ (p.1, p.2.1)) ⁻¹' ({y} ×ˢ {x₁}) =
          ⋃ x₂ : X₂, ({(y, x₁, x₂)} : Set (Y × X₁ × X₂)) := by
        ext ⟨y', x₁', x₂'⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iUnion,
          Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x₂', h1, h2, rfl⟩, fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
      rw [hpre, measure_iUnion (fun x₂ x₂' hne ↦ by simp [hne])
        (fun x₂ ↦ measurableSet_singleton _), tsum_fintype]
    rw [hmap]
  have hP₂ : ∀ x₂ : X₂, P₂ y {x₂} =
      ((q.map Prod.fst) {y})⁻¹ * (q.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} := by
    intro x₂
    rw [condDistrib_apply_of_ne_zero (by fun_prop) (by fun_prop) y hqy {x₂}, hq_fst, ← hq_mem.2.2,
      Set.singleton_prod_singleton]
  have hcomp_apply : (M ∘ₖ P₂) y {x₁} =
      ((q.map Prod.fst) {y})⁻¹ *
        ∑ x₂ : X₂, M x₂ {x₁} * (q.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} := by
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton x₁), lintegral_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [hP₂ x₂]
    ring
  change P₁ y {x₁} = (M ∘ₖ P₂) y {x₁}
  rw [hP₁, hcomp_apply]
  congr 1
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  have hq_ci : q = condIndepProduct q := condIndepMutualInfo_eq_zero_iff.mp hcmi
  by_cases hx₂ : (q.map fun p ↦ p.2.2) {x₂} = 0
  · have hq0 : q {(y, x₁, x₂)} = 0 := by
      refine le_antisymm ?_ bot_le
      calc q {(y, x₁, x₂)} ≤ (q.map fun p ↦ p.2.2) {x₂} := by
            rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x₂)]
            exact measure_mono (fun p hp ↦ by simp only [Set.mem_singleton_iff] at hp; simp [hp])
        _ = 0 := hx₂
    have hq20 : (q.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} = 0 := by
      refine le_antisymm ?_ bot_le
      calc (q.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} ≤ (q.map fun p ↦ p.2.2) {x₂} := by
            rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (y, x₂)),
              Measure.map_apply (by fun_prop) (measurableSet_singleton x₂)]
            exact measure_mono (fun p hp ↦ by
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hp
              simp [hp.2])
        _ = 0 := hx₂
    rw [hq0, hq20, mul_zero]
  · calc q {(y, x₁, x₂)} = condIndepProduct q {(y, x₁, x₂)} := by rw [← hq_ci]
      _ = (q.map fun p ↦ p.2.2) {x₂} *
            condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) q x₂ {y} * M x₂ {x₁} :=
          condIndepProduct_singleton_discrete q y x₁ x₂
      _ = (q.map fun p ↦ p.2.2) {x₂} *
            (((q.map fun p ↦ p.2.2) {x₂})⁻¹ *
              (q.map fun p ↦ (p.1, p.2.2)) {(y, x₂)}) * M x₂ {x₁} := by
          rw [condDistrib_apply_of_ne_zero (by fun_prop) (by fun_prop) x₂ hx₂ {y}]
          congr 3
          rw [Measure.map_apply (by fun_prop)
            ((measurableSet_singleton x₂).prod (measurableSet_singleton y)),
            Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
          congr 1; ext ⟨y', x₁', x₂'⟩; simp [and_comm]
      _ = M x₂ {x₁} * (q.map fun p ↦ (p.1, p.2.2)) {(y, x₂)} := by
          have hne_top : (q.map fun p ↦ p.2.2) {x₂} ≠ ∞ := measure_ne_top _ _
          rw [← mul_assoc ((q.map fun p ↦ p.2.2) {x₂}),
            ENNReal.mul_inv_cancel hx₂ hne_top, one_mul, mul_comm]

/-- Finite-space forward implication: `brojaUniqueInfoOne μ = 0` implies Blackwell sufficiency
`IsBlackwellSufficient P₂ P₁` under full target support. -/
theorem isBlackwellSufficient_of_brojaUniqueInfoOne_eq_zero {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Finite X₂] [Nonempty X₂]
    (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hsupp : ∀ y : Y, 0 < (μ.map Prod.fst) {y})
    (hU : brojaUniqueInfoOne μ = 0) :
    IsBlackwellSufficient
      (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ)
      (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ) := by
  obtain ⟨q, hq_prob, hq_mem, hcmi⟩ := exists_mem_brojaFamily_condIndepMutualInfo_eq_zero μ hU
  exact isBlackwellSufficient_of_condIndepMutualInfo_eq_zero hsupp hq_mem hcmi

/-- Explicit `iff` equivalence between vanishing BROJA unique information and Blackwell
sufficiency on finite discrete spaces with full target support. -/
theorem brojaUniqueInfoOne_eq_zero_iff_isBlackwellSufficient {Y X₁ X₂ : Type*}
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Finite X₁] [Nonempty X₁]
    [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Finite X₂] [Nonempty X₂]
    (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hsupp : ∀ y : Y, 0 < (μ.map Prod.fst) {y}) :
    brojaUniqueInfoOne μ = 0 ↔
      IsBlackwellSufficient
        (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ)
        (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ) :=
  ⟨isBlackwellSufficient_of_brojaUniqueInfoOne_eq_zero μ hsupp,
    brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient μ⟩

section Equivalence

universe u

variable {Y X₂ : Type*} {X₁ : Type u}
  [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
  [MeasurableSpace X₁] [DiscreteMeasurableSpace X₁] [Fintype X₁] [Nonempty X₁]
  [MeasurableSpace X₂] [DiscreteMeasurableSpace X₂] [Fintype X₂] [Nonempty X₂]

omit [Nonempty Y] [Nonempty X₁] [Nonempty X₂] in
private lemma maxExpectedReward_le_of_isBlackwellSufficient {A : Type u}
    [Fintype A] [Nonempty A]
    (P₁ : Kernel Y X₁) [IsMarkovKernel P₁] (P₂ : Kernel Y X₂) [IsMarkovKernel P₂]
    (hblack : IsBlackwellSufficient P₂ P₁) (u : A → Y → ℝ)
    (π : Measure Y) [IsProbabilityMeasure π] :
    maxExpectedReward π P₁ u ≤ maxExpectedReward π P₂ u := by
  let mA : MeasurableSpace A := ⊤
  have dmA : @DiscreteMeasurableSpace A mA := ⟨fun _ ↦ trivial⟩
  let C : ℝ := ∑ a : A, ∑ y : Y, |u a y|
  have hC : ∀ a y, u a y ≤ C := fun a y ↦
    (le_abs_self (u a y)).trans
      ((Finset.single_le_sum (fun y' _ ↦ abs_nonneg (u a y')) (Finset.mem_univ y)).trans
        (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun y' _ ↦ abs_nonneg (u a' y'))
          (Finset.mem_univ a)))
  have hdom : @BayesRiskDominatesOn Y X₂ X₁ _ _ _ A mA P₂ P₁ :=
    @IsBlackwellSufficient.bayesRiskDominatesOn Y X₂ X₁ _ _ _ P₂ P₁ hblack A mA
  have hbr := (@bayesRiskDominatesOn_iff Y X₂ X₁ _ _ _ A mA P₂ P₁).mp hdom
    (fun y a ↦ ENNReal.ofReal (C - u a y)) π
  rw [@bayesRisk_complement_eq_ofReal_sub_maxExpectedReward Y X₂ A _ _ _ _ _ _ mA dmA _ _
      P₂ _ π _ u C hC,
    @bayesRisk_complement_eq_ofReal_sub_maxExpectedReward Y X₁ A _ _ _ _ _ _ mA dmA _ _
      P₁ _ π _ u C hC] at hbr
  have hnonneg : 0 ≤ C - maxExpectedReward π P₁ u :=
    sub_nonneg.mpr (maxExpectedReward_le_const π P₁ hC)
  have hle := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hbr
  linarith

omit [Nonempty Y] [Nonempty X₂] in
private lemma isBlackwellSufficient_of_forall_maxExpectedReward_le
    (P₁ : Kernel Y X₁) [IsMarkovKernel P₁] (P₂ : Kernel Y X₂) [IsMarkovKernel P₂]
    (hmax : ∀ (A : Type u) [Fintype A] [Nonempty A] (u : A → Y → ℝ)
      (π : Measure Y) [IsProbabilityMeasure π],
      maxExpectedReward π P₁ u ≤ maxExpectedReward π P₂ u) :
    IsBlackwellSufficient P₂ P₁ := by
  rw [isBlackwellSufficient_iff_bayesRisk_le_finite]
  intro ℓ hC π _
  exact bayesRisk_truncate_le P₁ P₂ (hmax X₁) ℓ hC π

/-- Full decision-theoretic equivalence (`eq:blackwell`): on finite discrete spaces with full
target support, vanishing BROJA unique information `U(Y : X₁ \ X₂) = 0`, Blackwell sufficiency
`IsBlackwellSufficient P₂ P₁`, and universal maximal-expected-reward dominance `R₁ ≤ R₂` over
all finite decision problems are equivalent. -/
theorem tfae_brojaUniqueInfoOne_eq_zero_finite (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hsupp : ∀ y : Y, 0 < (μ.map Prod.fst) {y}) :
    List.TFAE
      [brojaUniqueInfoOne μ = 0,
       IsBlackwellSufficient
         (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ)
         (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ),
       ∀ (A : Type u) [Fintype A] [Nonempty A] (u : A → Y → ℝ)
         (π : Measure Y) [IsProbabilityMeasure π],
         maxExpectedReward π (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ) u ≤
           maxExpectedReward π (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ) u] := by
  tfae_have 1 → 2 := isBlackwellSufficient_of_brojaUniqueInfoOne_eq_zero μ hsupp
  tfae_have 2 → 1 := brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient μ
  tfae_have 2 → 3 := fun hblack A _ _ u π _ ↦
    maxExpectedReward_le_of_isBlackwellSufficient _ _ hblack u π
  tfae_have 3 → 2 := fun hmax ↦
    isBlackwellSufficient_of_forall_maxExpectedReward_le _ _ hmax
  tfae_finish

/-- Explicit `iff` equivalence between vanishing BROJA unique information and universal
maximal-expected-reward dominance on finite discrete spaces with full target support. -/
theorem brojaUniqueInfoOne_eq_zero_iff_maxExpectedReward_le
    (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hsupp : ∀ y : Y, 0 < (μ.map Prod.fst) {y}) :
    brojaUniqueInfoOne μ = 0 ↔
      ∀ (A : Type u) [Fintype A] [Nonempty A] (u : A → Y → ℝ)
        (π : Measure Y) [IsProbabilityMeasure π],
        maxExpectedReward π (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ) u ≤
          maxExpectedReward π (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ) u :=
  (tfae_brojaUniqueInfoOne_eq_zero_finite μ hsupp).out 1 3

end Equivalence

end FiniteBlackwellCharacterization

section BlackwellWitnesses

private lemma condDistrib_bool_map_eq
    {f : Bool → Bool × Bool} {μ : Measure (Bool × Bool × Bool)} [IsProbabilityMeasure μ]
    (hμ : μ = uniformBoolMeasure.map fun b ↦ (b, f b))
    {g : Bool × Bool × Bool → Bool} :
    (condDistrib (fun p ↦ g p) (fun p ↦ p.1) μ : Kernel Bool Bool) =
      Kernel.deterministic (fun b ↦ g (b, f b)) Measurable.of_discrete := by
  ext y : 1
  rw [Measure.ext_iff_singleton]
  intro z
  have hy : (μ.map Prod.fst) {y} ≠ 0 := by
    rw [hμ, Measure.map_map measurable_fst Measurable.of_discrete]
    change (uniformBoolMeasure.map id) {y} ≠ 0
    rw [Measure.map_id, uniformBoolMeasure_singleton]
    simp
  rw [condDistrib_apply_of_ne_zero measurable_fst Measurable.of_discrete y hy {z},
    Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton z)]
  have hfst : μ.map Prod.fst = uniformBoolMeasure := by
    rw [hμ, Measure.map_map measurable_fst Measurable.of_discrete]
    exact Measure.map_id
  have hpair : μ.map (fun p ↦ (p.1, g p)) ({y} ×ˢ {z}) =
      if z = g (y, f y) then (2 : ℝ≥0∞)⁻¹ else 0 := by
    rw [hμ, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete
        ((measurableSet_singleton y).prod (measurableSet_singleton z))]
    by_cases hz : z = g (y, f y)
    · have hpre : ((fun p : Bool × Bool × Bool ↦ (p.1, g p)) ∘ fun b ↦ (b, f b)) ⁻¹'
          ({y} ×ˢ {z}) = {y} := by
        ext b
        simp only [Function.comp_apply, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · intro ⟨hb, _⟩; exact hb
        · intro hb; subst hb; exact ⟨rfl, hz.symm⟩
      rw [hpre, uniformBoolMeasure_singleton]
      simp [hz]
    · have hpre : ((fun p : Bool × Bool × Bool ↦ (p.1, g p)) ∘ fun b ↦ (b, f b)) ⁻¹'
          ({y} ×ˢ {z}) = ∅ := by
        ext b
        simp only [Function.comp_apply, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hb; subst hb; exact Ne.symm hz
      rw [hpre, measure_empty]
      simp [hz]
  rw [hfst, hpair, uniformBoolMeasure_singleton]
  by_cases hz : z = g (y, f y)
  · simp [hz, ENNReal.mul_inv_cancel]
  · simp [hz, Ne.symm hz]

/-- Non-vacuity and non-tautology witnesses on `Bool × Bool × Bool`:
1. `μ₀` (where `X₂ = Y` is noiseless and `X₁ = false` is uninformative) satisfies
   `IsBlackwellSufficient P₂ P₁` and `brojaUniqueInfoOne μ₀ = 0`;
2. `μ₁` (where `X₁ = Y` is noiseless and `X₂ = false` is uninformative) satisfies
   `¬ IsBlackwellSufficient P₂ P₁` and `0 < brojaUniqueInfoOne μ₁`. -/
theorem exists_blackwell_uniqueInfo_bool_witnesses :
    (∃ (μ₀ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ₀),
      (∀ y : Bool, 0 < (μ₀.map Prod.fst) {y}) ∧
      IsBlackwellSufficient
        (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ₀)
        (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ₀) ∧
      brojaUniqueInfoOne μ₀ = 0) ∧
    (∃ (μ₁ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ₁),
      (∀ y : Bool, 0 < (μ₁.map Prod.fst) {y}) ∧
      ¬ IsBlackwellSufficient
        (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ₁)
        (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ₁) ∧
      0 < brojaUniqueInfoOne μ₁) := by
  let μ₀ : Measure (Bool × Bool × Bool) := uniformBoolMeasure.map fun b ↦ (b, false, b)
  let μ₁ : Measure (Bool × Bool × Bool) := uniformBoolMeasure.map fun b ↦ (b, b, false)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hμ₀_supp : ∀ y : Bool, 0 < (μ₀.map Prod.fst) {y} := fun y ↦ by
    have hfst : μ₀.map Prod.fst = uniformBoolMeasure := by
      dsimp [μ₀]
      rw [Measure.map_map measurable_fst Measurable.of_discrete]
      exact Measure.map_id
    rw [hfst, uniformBoolMeasure_singleton]
    simp
  have hμ₁_supp : ∀ y : Bool, 0 < (μ₁.map Prod.fst) {y} := fun y ↦ by
    have hfst : μ₁.map Prod.fst = uniformBoolMeasure := by
      dsimp [μ₁]
      rw [Measure.map_map measurable_fst Measurable.of_discrete]
      exact Measure.map_id
    rw [hfst, uniformBoolMeasure_singleton]
    simp
  have hμ₀_P₁ :
      condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ₀ = Kernel.const Bool (Measure.dirac false) := by
    rw [condDistrib_bool_map_eq (f := fun b ↦ (false, b)) rfl]
    ext y : 1; simp [Kernel.deterministic_apply, Kernel.const_apply]
  have hμ₀_P₂ : condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ₀ = Kernel.id := by
    rw [condDistrib_bool_map_eq (f := fun b ↦ (false, b)) rfl]
    ext y : 1; simp [Kernel.deterministic_apply, Kernel.id_apply]
  have hμ₁_P₁ : condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ₁ = Kernel.id := by
    rw [condDistrib_bool_map_eq (f := fun b ↦ (b, false)) rfl]
    ext y : 1; simp [Kernel.deterministic_apply, Kernel.id_apply]
  have hμ₁_P₂ :
      condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ₁ = Kernel.const Bool (Measure.dirac false) := by
    rw [condDistrib_bool_map_eq (f := fun b ↦ (b, false)) rfl]
    ext y : 1; simp [Kernel.deterministic_apply, Kernel.const_apply]
  have hblack₀ :
      IsBlackwellSufficient
        (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ₀)
        (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ₀) := by
    rw [hμ₀_P₁, hμ₀_P₂]
    exact isBlackwellSufficient_id_const_bool
  have hblack₁ :
      ¬ IsBlackwellSufficient
        (condDistrib (fun p ↦ p.2.2) (fun p ↦ p.1) μ₁)
        (condDistrib (fun p ↦ p.2.1) (fun p ↦ p.1) μ₁) := by
    rw [hμ₁_P₁, hμ₁_P₂]
    exact not_isBlackwellSufficient_const_id_bool
  refine ⟨⟨μ₀, hμ₀_prob, hμ₀_supp, hblack₀,
      brojaUniqueInfoOne_eq_zero_of_isBlackwellSufficient μ₀ hblack₀⟩,
    ⟨μ₁, hμ₁_prob, hμ₁_supp, hblack₁, pos_iff_ne_zero.mpr fun h0 ↦ ?_⟩⟩
  exact hblack₁ ((brojaUniqueInfoOne_eq_zero_iff_isBlackwellSufficient μ₁ hμ₁_supp).mp h0)

end BlackwellWitnesses

end Papers.arxiv_2102_00218
