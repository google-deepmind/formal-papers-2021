module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2103_07493.Defs

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2103_07493.OptimalControl
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: Probabilistic Representation

Generator `Λ_t[m, ν]` of a controlled continuous-time finite-state Markov chain, martingale-problem
definition of a motion of the representative player on `[s, r]`, derivation of the forward
Kolmogorov equation for state marginals, expected payoff identity in terms of state marginals, and
probabilistic dynamic-programming equivalence for relaxed mean field game equilibria.

## Main declarations

* `Papers.arxiv_2103_07493.MeanFieldGame.generatorOp`: generator `(Λ_t[m, ν] ψ)_i =
  ∑_j 𝒬_{i,j}(t, m, ν) ψ(j)`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRepresentativeMotion`: martingale-problem predicate for
  a filtered probability space `(Ω, ℱ, P)` and adapted finite-state process `X` on `[s, r]`.
* `Papers.arxiv_2103_07493.MeanFieldGame.processLaw`,
  `Papers.arxiv_2103_07493.MeanFieldGame.processLaw_mem_probSimplex`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRepresentativeMotion.law_solvesLinearKolmogorovOn`:
  marginal distribution curve `μ_i(t) = P(X(t) = i)` solves the linear forward Kolmogorov equation.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRepresentativeMotion.integral_payoff_eq`: expected
  payoff representation `𝔼[σ(X(T), m(T)) + ∫_{t₀}^T g(t, X(t), m(t), η(t)) dt] =
  μ(T) σ(m(T)) + ∫_{t₀}^T μ(t) g(t, m(t), η(t)) dt`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_measurable_optimal_pure_strategy`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.representativeMotion_payoff_le`:
  existence of measurable optimal pure feedback strategies and expected-payoff upper bound over all
  motions of the representative player.

## Source correspondence

`averboukh_finite_mfg_b.tex`, Section ``
(lines 163–188):
* Generator `\Lambda_t[m, \nu]` and motion of the representative player (lines 163–165):
  `MeanFieldGame.generatorOp`, `MeanFieldGame.IsRepresentativeMotion`.
* Forward Kolmogorov equation `` for marginal probabilities `\mu_i(t) = P(X(t) = i)`
  (lines 167–168): `MeanFieldGame.IsRepresentativeMotion.law_solvesLinearKolmogorovOn`.
* Expected payoff identity `` (lines 182–186):
  `MeanFieldGame.IsRepresentativeMotion.integral_payoff_eq`.
* Probabilistic upper bound for `` and ``
  (lines 172–181): `MeanFieldGame.IsRegular.representativeMotion_payoff_le`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Generator and martingale-problem motion of the representative player -/

section RepresentativeMotion

variable {d : ℕ} {U : Type*}

/-- Generator operator `(Λ_t[m, ν] ψ)_i = ∑_j 𝒬_{i, j}(t, m, ν) ψ(j)` of the controlled
continuous-time finite-state Markov chain acting on `ψ : Fin d → ℝ`. -/
def MeanFieldGame.generatorOp [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U)
    (ψ : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin d, G.relaxedRateMatrix t m ν i j * ψ j

/-- Definitional expansion of `MeanFieldGame.generatorOp`. -/
theorem MeanFieldGame.generatorOp_def [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U)
    (ψ : Fin d → ℝ) (i : Fin d) :
    G.generatorOp t m ν ψ i = ∑ j : Fin d, G.relaxedRateMatrix t m ν i j * ψ j := rfl

@[simp, grind =]
theorem MeanFieldGame.generatorOp_apply [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U)
    (ψ : Fin d → ℝ) (i : Fin d) :
    G.generatorOp t m ν ψ i = ∑ j : Fin d, G.relaxedRateMatrix t m ν i j * ψ j := rfl

/-- Martingale-problem predicate for a motion of the representative player on `[s, r]`:
`(Ω, mΩ, ℱ, P)` is a filtered probability space and `X : Icc s r → Ω → Fin d` is a jointly
measurable `ℱ`-adapted process such that for every `ψ : Fin d → ℝ`,
`t ↦ ψ(X(t)) - ∫_s^t (Λ_τ[m(τ), η(τ)] ψ)(X(τ)) dτ` is a `ℱ`-martingale under `P`. -/
def MeanFieldGame.IsRepresentativeMotion [NeZero d] [MeasurableSpace U] (G : MeanFieldGame d U)
    {s r : ℝ} (m : ℝ → EuclideanSpace ℝ (Fin d)) (η : ℝ → Fin d → ProbabilityMeasure U)
    {Ω : Type*} (mΩ : MeasurableSpace Ω) (ℱ : Filtration (Icc s r) mΩ) (P : Measure Ω)
    (X : Icc s r → Ω → Fin d) : Prop :=
  IsProbabilityMeasure P ∧
  StronglyAdapted ℱ X ∧
  Measurable (fun p : Icc s r × Ω ↦ X p.1 p.2) ∧
  ∀ ψ : Fin d → ℝ,
    MeasureTheory.Martingale
      (fun (t : Icc s r) (ω : Ω) ↦
        ψ (X t ω) -
          ∫ τ in s..t.1,
            G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0))
      ℱ P

/-- Definitional expansion of `MeanFieldGame.IsRepresentativeMotion`. -/
theorem MeanFieldGame.isRepresentativeMotion_def [NeZero d] [MeasurableSpace U]
    (G : MeanFieldGame d U) {s r : ℝ} (m : ℝ → EuclideanSpace ℝ (Fin d))
    (η : ℝ → Fin d → ProbabilityMeasure U) {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (ℱ : Filtration (Icc s r) mΩ) (P : Measure Ω) (X : Icc s r → Ω → Fin d) :
    G.IsRepresentativeMotion m η mΩ ℱ P X =
      (IsProbabilityMeasure P ∧
      StronglyAdapted ℱ X ∧
      Measurable (fun p : Icc s r × Ω ↦ X p.1 p.2) ∧
      ∀ ψ : Fin d → ℝ,
        MeasureTheory.Martingale
          (fun (t : Icc s r) (ω : Ω) ↦
            ψ (X t ω) -
              ∫ τ in s..t.1,
                G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0))
          ℱ P) := rfl

@[simp, grind =]
theorem MeanFieldGame.isRepresentativeMotion_iff [NeZero d] [MeasurableSpace U]
    {G : MeanFieldGame d U} {s r : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d)}
    {η : ℝ → Fin d → ProbabilityMeasure U} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration (Icc s r) mΩ} {P : Measure Ω} {X : Icc s r → Ω → Fin d} :
    G.IsRepresentativeMotion m η mΩ ℱ P X ↔
      IsProbabilityMeasure P ∧
      StronglyAdapted ℱ X ∧
      Measurable (fun p : Icc s r × Ω ↦ X p.1 p.2) ∧
      ∀ ψ : Fin d → ℝ,
        MeasureTheory.Martingale
          (fun (t : Icc s r) (ω : Ω) ↦
            ψ (X t ω) -
              ∫ τ in s..t.1,
                G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0))
          ℱ P := Iff.rfl

/-- Marginal distribution curve `μ(t) = (P(X(t) = i))_{i ∈ Fin d}` of a finite-state process `X`
on `Icc s r` (extended by `0` outside `Icc s r`). -/
def MeanFieldGame.processLaw {s r : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Icc s r → Ω → Fin d) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if h : t ∈ Icc s r then P.real {ω | X ⟨t, h⟩ ω = i} else 0)

/-- Definitional expansion of `MeanFieldGame.processLaw`. -/
theorem MeanFieldGame.processLaw_def {s r : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Icc s r → Ω → Fin d) (t : ℝ) :
    MeanFieldGame.processLaw P X t =
      WithLp.toLp 2 (fun i : Fin d ↦ if h : t ∈ Icc s r then P.real {ω | X ⟨t, h⟩ ω = i} else 0) :=
  rfl

@[simp, grind =]
theorem MeanFieldGame.processLaw_apply_of_mem {s r t : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Icc s r → Ω → Fin d) (ht : t ∈ Icc s r) (i : Fin d) :
    MeanFieldGame.processLaw P X t i = P.real {ω | X ⟨t, ht⟩ ω = i} := by
  simp [MeanFieldGame.processLaw, ht]

/-- At every `t ∈ [s, r]`, `MeanFieldGame.processLaw P X t` belongs to `Convex.probSimplex (Fin d)`
whenever `P` is a probability measure and `X ⟨t, ht⟩` is measurable. -/
theorem MeanFieldGame.processLaw_mem_probSimplex {s r t : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Icc s r → Ω → Fin d)
    (ht : t ∈ Icc s r) (hX : Measurable (X ⟨t, ht⟩)) :
    MeanFieldGame.processLaw P X t ∈ Convex.probSimplex (Fin d) := by
  refine Convex.mem_probSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [MeanFieldGame.processLaw_apply_of_mem P X ht i]
    exact measureReal_nonneg
  · simp_rw [MeanFieldGame.processLaw_apply_of_mem P X ht]
    have hdisj : Pairwise fun i j : Fin d ↦
        Disjoint {ω | X ⟨t, ht⟩ ω = i} {ω | X ⟨t, ht⟩ ω = j} := fun i j hij ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.symm.trans h2)
    have hmeas : ∀ i : Fin d, MeasurableSet {ω | X ⟨t, ht⟩ ω = i} := fun i ↦
      hX (measurableSet_singleton i)
    have hunion : (⋃ i : Fin d, {ω | X ⟨t, ht⟩ ω = i}) = Set.univ := by
      ext ω; simp
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)]
    have hfin_union : (⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | X ⟨t, ht⟩ ω = i}) = Set.univ := by
      simpa only [Finset.mem_univ, iUnion_true] using hunion
    rw [hfin_union, probReal_univ]

private lemma single_mem_probSimplex {d : ℕ} (k : Fin d) :
    EuclideanSpace.single k (1 : ℝ) ∈ Convex.probSimplex (Fin d) := by
  refine Convex.mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [PiLp.single_apply]; split_ifs <;> norm_num
  · simp_rw [PiLp.single_apply]; rw [Finset.sum_ite_eq' Finset.univ k]; simp

private lemma integral_state_fun_eq_sum_processLaw {s r t : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Icc s r → Ω → Fin d)
    (ht : t ∈ Icc s r) (hX : Measurable (X ⟨t, ht⟩)) (f : Fin d → ℝ) :
    ∫ ω, f (X ⟨t, ht⟩ ω) ∂P = ∑ i : Fin d, MeanFieldGame.processLaw P X t i * f i := by
  have hpoint (ω : Ω) :
      f (X ⟨t, ht⟩ ω) = ∑ i : Fin d, ({ω' | X ⟨t, ht⟩ ω' = i}).indicator (fun _ ↦ f i) ω := by
    rw [Finset.sum_eq_single (X ⟨t, ht⟩ ω)]
    · simp
    · intro i _ hi
      simp [Set.indicator_of_notMem, Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hint_ind (i : Fin d) :
      Integrable (({ω' | X ⟨t, ht⟩ ω' = i}).indicator (fun _ ↦ f i)) P :=
    (integrable_const (f i)).indicator (hX (measurableSet_singleton i))
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_ind i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : MeasurableSet {ω' | X ⟨t, ht⟩ ω' = i} := hX (measurableSet_singleton i)
  rw [integral_indicator_const _ hset, smul_eq_mul,
    MeanFieldGame.processLaw_apply_of_mem P X ht i]

private lemma measurable_Icc_dite_zero {E : Type*} [MeasurableSpace E] [Zero E]
    {s r : ℝ} (hsr : s ≤ r) {g : Icc s r → E} (hg : Measurable g) :
    Measurable fun τ : ℝ ↦ if h : τ ∈ Icc s r then g ⟨τ, h⟩ else 0 := by
  have heq : (fun τ : ℝ ↦ if h : τ ∈ Icc s r then g ⟨τ, h⟩ else 0) =
      (Icc s r).indicator (fun τ ↦ g (Set.projIcc s r hsr τ)) := by
    ext τ
    by_cases hτ : τ ∈ Icc s r
    · simp only [hτ, ↓reduceDIte, indicator_of_mem]
      congr 1; exact (Set.projIcc_val hsr ⟨τ, hτ⟩).symm
    · simp [hτ]
  rw [heq]
  exact (hg.comp continuous_projIcc.measurable).indicator measurableSet_Icc

private lemma integrable_joint_state_fun [NeZero d] {s r : ℝ} (hsr : s ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Icc s r → Ω → Fin d) (hX_joint : Measurable (fun p : Icc s r × Ω ↦ X p.1 p.2))
    (F : Icc s r → Fin d → ℝ) (hF_meas : ∀ i : Fin d, Measurable (fun τ ↦ F τ i))
    {C : ℝ} (hF_bdd : ∀ τ : Icc s r, ∀ i : Fin d, |F τ i| ≤ C) :
    Integrable
      (fun p : ℝ × Ω ↦ if h : p.1 ∈ Icc s r then F ⟨p.1, h⟩ (X ⟨p.1, h⟩ p.2) else 0)
      ((volume.restrict (Icc s r)).prod P) := by
  classical
  let Xext : ℝ × Ω → Fin d := fun p ↦ if p.1 ∈ Icc s r then X (Set.projIcc s r hsr p.1) p.2 else 0
  have hXext_meas : Measurable Xext :=
    Measurable.ite (measurable_fst measurableSet_Icc)
      (hX_joint.comp (((continuous_projIcc (a := s) (b := r) (h := hsr)).measurable.comp
        measurable_fst).prodMk measurable_snd))
      measurable_const
  have hF_ext_meas (i : Fin d) :
      Measurable (fun p : ℝ × Ω ↦ if h : p.1 ∈ Icc s r then F ⟨p.1, h⟩ i else 0) :=
    (measurable_Icc_dite_zero hsr (hF_meas i)).comp measurable_fst
  have hF_joint : Measurable
      (fun p : ℝ × Ω ↦ if h : p.1 ∈ Icc s r then F ⟨p.1, h⟩ (X ⟨p.1, h⟩ p.2) else 0) := by
    have hsum :
        (fun p : ℝ × Ω ↦ if h : p.1 ∈ Icc s r then F ⟨p.1, h⟩ (X ⟨p.1, h⟩ p.2) else 0) =
        fun p ↦ ∑ i : Fin d,
          (Xext ⁻¹' {i}).indicator (fun q ↦ if h : q.1 ∈ Icc s r then F ⟨q.1, h⟩ i else 0) p := by
      ext p
      by_cases hp : p.1 ∈ Icc s r
      · have hproj : Set.projIcc s r hsr p.1 = ⟨p.1, hp⟩ := Set.projIcc_val hsr ⟨p.1, hp⟩
        have hX_eq : Xext p = X ⟨p.1, hp⟩ p.2 := by
          dsimp only [Xext]; simp only [hp, ↓reduceIte, hproj]
        rw [Finset.sum_eq_single (X ⟨p.1, hp⟩ p.2)]
        · have hmem : p ∈ Xext ⁻¹' {X ⟨p.1, hp⟩ p.2} := hX_eq
          rw [Set.indicator_of_mem hmem]
        · intro i _ hi
          have hnot : p ∉ Xext ⁻¹' {i} := by simp [Set.mem_preimage, hX_eq, Ne.symm hi]
          rw [Set.indicator_of_notMem hnot]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hp, ↓reduceDIte]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        by_cases hmem : p ∈ Xext ⁻¹' {i}
        · rw [Set.indicator_of_mem hmem]; simp only [hp, ↓reduceDIte]
        · rw [Set.indicator_of_notMem hmem]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (hF_ext_meas i).indicator (hXext_meas (measurableSet_singleton i))
  have : IsFiniteMeasure (volume.restrict (Icc s r)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hF_joint.aestronglyMeasurable (max C 0) ?_
  refine Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hp : p.1 ∈ Icc s r
  · simp only [hp, ↓reduceDIte]
    exact (hF_bdd ⟨p.1, hp⟩ (X ⟨p.1, hp⟩ p.2)).trans (le_max_left C 0)
  · simp only [hp, ↓reduceDIte, abs_zero]
    exact le_max_right C 0

/-! ### 2. Forward Kolmogorov equation and expected payoff identity -/

section ProbabilityIdentities

variable [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

private lemma continuous_integral_prob_pair :
    Continuous fun p : C(U, ℝ) × ProbabilityMeasure U ↦ ∫ u, p.1 u ∂(p.2 : Measure U) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f₀, μ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hball : Metric.ball f₀ (ε / 2) ∈ 𝓝 f₀ := Metric.ball_mem_nhds f₀ hε2
  have hμ : {μ : ProbabilityMeasure U | |∫ u, f₀ u ∂(μ : Measure U) -
      ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2} ∈ 𝓝 μ₀ := by
    have hct := (ProbabilityMeasure.continuous_integral_continuousMap f₀).continuousAt (x := μ₀)
    exact (Metric.tendsto_nhds.mp hct) (ε / 2) hε2
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hball hμ] with p hp
  rcases p with ⟨f, μ⟩
  have hf : dist f f₀ < ε / 2 := hp.1
  have hμ' : |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2 := hp.2
  have hdiff : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| < ε / 2 := by
    rcases isEmpty_or_nonempty U with hU | hU
    · have : (μ : Measure U) = 0 := Measure.eq_zero_of_isEmpty (μ : Measure U)
      simp [this, hε2]
    · have hf_le : ∀ u : U, |f u - f₀ u| ≤ dist f f₀ := fun u ↦ by
        simpa only [Real.dist_eq] using
          (ContinuousMap.dist_apply_le_dist (f := f) (g := f₀) u)
      have hi1 : Integrable f (μ : Measure U) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable f₀ (μ : Measure U) :=
        f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hi1 hi2]
      have hnorm : ‖∫ u, (f u - f₀ u) ∂(μ : Measure U)‖ ≤
          ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) := norm_integral_le_integral_norm _
      have hmono : ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) ≤
          ∫ _u, dist f f₀ ∂(μ : Measure U) :=
        integral_mono (hi1.sub hi2).norm (integrable_const (dist f f₀)) fun u ↦ by
          simpa only [Real.norm_eq_abs] using hf_le u
      have hconst : ∫ _u, dist f f₀ ∂(μ : Measure U) = dist f f₀ := by
        simp only [integral_const, probReal_univ, one_smul]
      rw [Real.norm_eq_abs] at hnorm
      exact (hnorm.trans (hmono.trans_eq hconst)).trans_lt hf
  rw [Real.dist_eq]
  have htri : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| ≤
      |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| +
        |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| :=
    abs_sub_le _ _ _
  linarith [hdiff, hμ']

private lemma measurable_relaxedRateMatrix_sub {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) (i j : Fin d) :
    Measurable fun t : Icc s r ↦ G.relaxedRateMatrix t.1 (m t.1) (ν t.1) i j := by
  let _ : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have hν_meas : Measurable fun t : Icc s r ↦ ν t.1 i :=
    (isRelaxedStrategyOn_iff_measurable.mp hν) i
  let F : C((Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d))) × U, ℝ) :=
    ⟨fun q ↦ G.rateMatrix q.1.1.1 q.1.2.1 q.2 i j,
      (hG.continuous_rateMatrix i j).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  let F' : C(Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)), C(U, ℝ)) := F.curry
  have hF'_cont : Continuous (fun t : Icc s r ↦
      F' (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩, ⟨m t.1, hm_simp t.1 t.2⟩)) := by
    have hp : Continuous (fun t : Icc s r ↦
        ((⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩ : Icc (0 : ℝ) G.horizon),
          (⟨m t.1, hm_simp t.1 t.2⟩ : ↥(Convex.probSimplex (Fin d))))) :=
      (continuous_subtype_val.subtype_mk _).prodMk
        ((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _)
    exact F'.continuous.comp hp
  exact continuous_integral_prob_pair.measurable.comp (hF'_cont.measurable.prodMk hν_meas)

private lemma measurable_relaxedRunningPayoff_sub {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) (i : Fin d) :
    Measurable fun t : Icc s r ↦ G.relaxedRunningPayoff t.1 (m t.1) (ν t.1) i := by
  let _ : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have hν_meas : Measurable fun t : Icc s r ↦ ν t.1 i :=
    (isRelaxedStrategyOn_iff_measurable.mp hν) i
  let F : C((Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d))) × U, ℝ) :=
    ⟨fun q ↦ G.runningPayoff q.1.1.1 i q.1.2.1 q.2,
      (hG.continuous_runningPayoff i).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  let F' : C(Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)), C(U, ℝ)) := F.curry
  have hF'_cont : Continuous (fun t : Icc s r ↦
      F' (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩, ⟨m t.1, hm_simp t.1 t.2⟩)) := by
    have hp : Continuous (fun t : Icc s r ↦
        ((⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩ : Icc (0 : ℝ) G.horizon),
          (⟨m t.1, hm_simp t.1 t.2⟩ : ↥(Convex.probSimplex (Fin d))))) :=
      (continuous_subtype_val.subtype_mk _).prodMk
        ((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _)
    exact F'.continuous.comp hp
  exact continuous_integral_prob_pair.measurable.comp (hF'_cont.measurable.prodMk hν_meas)

private lemma abs_relaxedRateMatrix_coord_le {G : MeanFieldGame d U} (hG : G.IsRegular)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.rateMatrix t m u i j| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (ν : Fin d → ProbabilityMeasure U) (i j : Fin d) :
    |G.relaxedRateMatrix t m ν i j| ≤ C := by
  rw [MeanFieldGame.relaxedRateMatrix_apply]
  have hmap : Continuous fun u : U ↦
      ((⟨t, ht⟩ : Icc (0 : ℝ) G.horizon), (⟨m, hm⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun u ↦ G.rateMatrix t m u i j) (ν i : Measure U) :=
    ((hG.continuous_rateMatrix i j).comp hmap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |∫ u, G.rateMatrix t m u i j ∂(ν i : Measure U)|
    _ ≤ ∫ u, |G.rateMatrix t m u i j| ∂(ν i : Measure U) := abs_integral_le_integral_abs
    _ ≤ ∫ _, C ∂(ν i : Measure U) :=
        integral_mono hi.abs (integrable_const C) fun u ↦ hC t ht m hm u i j
    _ = C := by simp

private lemma integrable_generatorOp_joint [NeZero d] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn s r η)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Icc s r → Ω → Fin d) (hX_joint : Measurable (fun p : Icc s r × Ω ↦ X p.1 p.2))
    (ψ : Fin d → ℝ) :
    Integrable
      (fun p : ℝ × Ω ↦
        if h : p.1 ∈ Icc s r then G.generatorOp p.1 (m p.1) (η p.1) ψ (X ⟨p.1, h⟩ p.2) else 0)
      ((volume.restrict (Icc s r)).prod P) := by
  obtain ⟨C, _, hC⟩ := hG.exists_rateMatrix_bound
  let Mψ : ℝ := ∑ j : Fin d, |ψ j|
  refine integrable_joint_state_fun hsr P X hX_joint
    (fun τ i ↦ G.generatorOp τ.1 (m τ.1) (η τ.1) ψ i)
    (C := C * Mψ) (fun i ↦ ?_) fun τ i ↦ ?_
  · simp_rw [MeanFieldGame.generatorOp_apply]
    refine Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.mul ?_ measurable_const
    exact measurable_relaxedRateMatrix_sub hG hs hr hm_cont hm_simp hη i j
  · rw [MeanFieldGame.generatorOp_apply]
    calc |∑ j : Fin d, G.relaxedRateMatrix τ.1 (m τ.1) (η τ.1) i j * ψ j|
      _ ≤ ∑ j : Fin d, |G.relaxedRateMatrix τ.1 (m τ.1) (η τ.1) i j * ψ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, C * |ψ j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_relaxedRateMatrix_coord_le hG hC ⟨hs.trans τ.2.1, τ.2.2.trans hr⟩
              (hm_simp τ.1 τ.2) (η τ.1) i j)
            (abs_nonneg _)
      _ = C * Mψ := by simp_rw [← Finset.mul_sum]; rfl

/-- **Forward Kolmogorov equation for marginal laws** (``): if `X` is a motion of
the representative player on `[s, r]` (`s ≤ r`) with generator `Λ_t[m(t), η(t)]`, then its
marginal distribution curve `t ↦ MeanFieldGame.processLaw P X t` solves
`G.SolvesLinearKolmogorovOn s r m η`. -/
theorem MeanFieldGame.IsRepresentativeMotion.law_solvesLinearKolmogorovOn [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn s r η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Icc s r) mΩ} {P : Measure Ω}
    {X : Icc s r → Ω → Fin d} (hX : G.IsRepresentativeMotion m η mΩ ℱ P X) :
    G.SolvesLinearKolmogorovOn s r m η (MeanFieldGame.processLaw P X) := by
  obtain ⟨hP, hadp, hX_joint, hmart⟩ := hX
  have hX_meas (t : Icc s r) : Measurable (X t) :=
    (hadp t).measurable.mono (ℱ.le t) le_rfl
  have hint_eq : ∀ t ∈ Icc s r, ∀ j : Fin d,
      MeanFieldGame.processLaw P X t j =
        MeanFieldGame.processLaw P X s j +
          ∫ τ in s..t,
            ∑ i : Fin d,
              MeanFieldGame.processLaw P X τ i * G.relaxedRateMatrix τ (m τ) (η τ) i j := by
    intro t ht j
    let ψ : Fin d → ℝ := Pi.single j 1
    have hmart_ψ := hmart ψ
    let s₀ : Icc s r := ⟨s, left_mem_Icc.mpr hsr⟩
    let t₀ : Icc s r := ⟨t, ht⟩
    have hst : s₀ ≤ t₀ := ht.1
    have hset := hmart_ψ.setIntegral_eq hst (MeasurableSet.univ (α := Ω))
    simp only [setIntegral_univ] at hset
    have h_s₀ : ∫ ω, (ψ (X s₀ ω) -
        ∫ τ in s..s₀.1,
          G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)) ∂P =
        MeanFieldGame.processLaw P X s j := by
      have h0 : ∀ ω, (∫ τ in s..s₀.1,
          G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)) = 0 :=
        fun _ ↦ intervalIntegral.integral_same
      simp_rw [h0, sub_zero]
      rw [integral_state_fun_eq_sum_processLaw P X s₀.2 (hX_meas s₀) ψ]
      rw [Finset.sum_eq_single j]
      · simp [ψ, s₀]
      · intro i _ hi; simp [ψ, hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hψ_int : Integrable (fun ω ↦ ψ (X t₀ ω)) P :=
      Integrable.of_bound
        ((measurable_from_top.comp (hX_meas t₀)).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, ψ, Pi.single_apply]; split_ifs <;> norm_num)
    have hgen_prod_sr :=
      integrable_generatorOp_joint hG hs hsr hr hm_cont hm_simp hη P X hX_joint ψ
    have hsub_Icc : Icc s t ⊆ Icc s r := Icc_subset_Icc_right ht.2
    have hgen_prod_st :
        Integrable
          (fun p : ℝ × Ω ↦
            if h : p.1 ∈ Icc s r then G.generatorOp p.1 (m p.1) (η p.1) ψ (X ⟨p.1, h⟩ p.2) else 0)
          ((volume.restrict (Icc s t)).prod P) :=
      hgen_prod_sr.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_Icc le_rfl) le_rfl)
    have hgen_int_ω :
        Integrable (fun ω ↦ ∫ τ in s..t,
          if h : τ ∈ Icc s r then G.generatorOp τ (m τ) (η τ) ψ (X ⟨τ, h⟩ ω) else 0) P := by
      have h1 := hgen_prod_st.integral_prod_right
      simpa only [intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.restrict_Ioc_eq_restrict_Icc] using h1
    have h_t₀ :
        ∫ ω, (ψ (X t₀ ω) -
          ∫ τ in s..t₀.1,
            G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)) ∂P =
          MeanFieldGame.processLaw P X t j -
            ∫ τ in s..t,
              ∑ i : Fin d,
                MeanFieldGame.processLaw P X τ i * G.relaxedRateMatrix τ (m τ) (η τ) i j := by
      have hrewr (ω : Ω) :
          (∫ τ in s..t₀.1,
            G.generatorOp τ (m τ) (η τ) ψ (if h : τ ∈ Icc s r then X ⟨τ, h⟩ ω else 0)) =
          ∫ τ in s..t,
            if h : τ ∈ Icc s r then G.generatorOp τ (m τ) (η τ) ψ (X ⟨τ, h⟩ ω) else 0 := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1] at hτ
        have hτ_sr : τ ∈ Icc s r := hsub_Icc hτ
        simp only [hτ_sr, ↓reduceDIte]
      simp_rw [hrewr]
      rw [integral_sub hψ_int hgen_int_ω]
      have hterm1 : ∫ ω, ψ (X t₀ ω) ∂P = MeanFieldGame.processLaw P X t j := by
        rw [integral_state_fun_eq_sum_processLaw P X ht (hX_meas t₀) ψ]
        rw [Finset.sum_eq_single j]
        · simp [ψ]
        · intro i _ hi; simp [ψ, hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hswap := MeasureTheory.integral_integral_swap
        (f := fun τ ω ↦
          if h : τ ∈ Icc s r then G.generatorOp τ (m τ) (η τ) ψ (X ⟨τ, h⟩ ω) else 0)
        hgen_prod_st
      have hterm2 :
          ∫ ω, (∫ τ in s..t,
            if h : τ ∈ Icc s r then G.generatorOp τ (m τ) (η τ) ψ (X ⟨τ, h⟩ ω) else 0) ∂P =
          ∫ τ in s..t,
            ∑ i : Fin d,
              MeanFieldGame.processLaw P X τ i * G.relaxedRateMatrix τ (m τ) (η τ) i j := by
        have h_lhs :
            (∫ ω, (∫ τ in s..t,
              if h : τ ∈ Icc s r then G.generatorOp τ (m τ) (η τ) ψ (X ⟨τ, h⟩ ω) else 0) ∂P) =
            ∫ ω, (∫ τ in Icc s t,
              if h : τ ∈ Icc s r then G.generatorOp τ (m τ) (η τ) ψ (X ⟨τ, h⟩ ω) else 0) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [intervalIntegral.integral_of_le ht.1,
            MeasureTheory.restrict_Ioc_eq_restrict_Icc]
        rw [h_lhs, ← hswap, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          ← intervalIntegral.integral_of_le ht.1]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1] at hτ
        have hτ_sr : τ ∈ Icc s r := hsub_Icc hτ
        simp only [hτ_sr, ↓reduceDIte]
        rw [integral_state_fun_eq_sum_processLaw P X hτ_sr (hX_meas ⟨τ, hτ_sr⟩)
          (G.generatorOp τ (m τ) (η τ) ψ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [MeanFieldGame.generatorOp_apply, ψ, Pi.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hterm1, hterm2]
    linarith [hset, h_s₀, h_t₀]
  refine MeanFieldGame.solvesLinearKolmogorovOn_iff.mpr ⟨?_, fun t ht ↦ ?_, hint_eq⟩
  · obtain ⟨C, _, hC⟩ := hG.exists_rateMatrix_bound
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun j ↦ ?_)
    have hint_rhs : IntegrableOn
        (fun τ ↦ ∑ i : Fin d,
          MeanFieldGame.processLaw P X τ i * G.relaxedRateMatrix τ (m τ) (η τ) i j)
        (Icc s r) volume := by
      rw [IntegrableOn]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hmeas_i : Measurable (fun τ ↦ MeanFieldGame.processLaw P X τ i) := by
        have heq_proc : (fun τ ↦ MeanFieldGame.processLaw P X τ i) =
            fun τ ↦ if h : τ ∈ Icc s r then P.real {ω | X ⟨τ, h⟩ ω = i} else 0 := rfl
        rw [heq_proc]
        refine measurable_Icc_dite_zero hsr (g := fun q : Icc s r ↦ P.real {ω | X q ω = i}) ?_
        have h1 : Measurable (fun q : Icc s r ↦
            ∫ ω, ({ω' | X q ω' = i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) := by
          refine StronglyMeasurable.measurable ?_
          refine StronglyMeasurable.integral_prod_right ?_
          have hset_meas : MeasurableSet {p : Icc s r × Ω | X p.1 p.2 = i} :=
            hX_joint (measurableSet_singleton i)
          exact stronglyMeasurable_const.indicator hset_meas
        have heq : (fun q : Icc s r ↦ P.real {ω | X q ω = i}) =
            fun q : Icc s r ↦ ∫ ω, ({ω' | X q ω' = i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          ext q
          rw [show ({ω' | X q ω' = i} : Set Ω) = X q ⁻¹' {i} from rfl]
          rw [integral_indicator_const _ ((hX_meas q) (measurableSet_singleton i)), smul_eq_mul,
            mul_one]
        rw [heq]; exact h1
      have hq_meas := measurable_Icc_dite_zero hsr
        (measurable_relaxedRateMatrix_sub hG hs hr hm_cont hm_simp hη i j)
      have hint_dite : Integrable
          (fun τ ↦ MeanFieldGame.processLaw P X τ i *
            (if h : τ ∈ Icc s r then G.relaxedRateMatrix τ (m τ) (η τ) i j else 0))
          (volume.restrict (Icc s r)) := by
        refine Integrable.of_bound (hmeas_i.mul hq_meas).aestronglyMeasurable (max C 0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_mul]
        have hlaw_mem := MeanFieldGame.processLaw_mem_probSimplex P X hτ (hX_meas ⟨τ, hτ⟩)
        have hlaw_le : |MeanFieldGame.processLaw P X τ i| ≤ 1 := by
          have hcomp := Convex.mem_probSimplex_iff.mp hlaw_mem
          rw [abs_of_nonneg (hcomp.1 i)]
          exact (Finset.single_le_sum (fun k _ ↦ hcomp.1 k) (Finset.mem_univ i)).trans_eq hcomp.2
        have hq_le := abs_relaxedRateMatrix_coord_le hG hC
          ⟨hs.trans hτ.1, hτ.2.trans hr⟩ (hm_simp τ hτ) (η τ) i j
        simp only [hτ, ↓reduceDIte]
        calc |MeanFieldGame.processLaw P X τ i| * |G.relaxedRateMatrix τ (m τ) (η τ) i j|
          _ ≤ 1 * C := mul_le_mul hlaw_le hq_le (abs_nonneg _) zero_le_one
          _ ≤ max C 0 := by linarith [le_max_left C 0]
      refine hint_dite.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      simp only [hτ, ↓reduceDIte]
    have hprim := intervalIntegral.continuousOn_primitive_Icc hint_rhs
    refine ((continuousOn_const (c := MeanFieldGame.processLaw P X s j)).add hprim).congr
      fun t ht ↦ ?_
    change MeanFieldGame.processLaw P X t j =
      MeanFieldGame.processLaw P X s j +
        ∫ τ in Icc s t,
          ∑ i : Fin d, MeanFieldGame.processLaw P X τ i * G.relaxedRateMatrix τ (m τ) (η τ) i j
    rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ht.1]
    exact hint_eq t ht j
  · exact MeanFieldGame.processLaw_mem_probSimplex P X ht (hX_meas ⟨t, ht⟩)

/-- **Expected payoff identity in terms of marginal laws** (``):
for any motion `X` of the representative player on `[t₀, G.horizon]` under `(m, η)` with marginal
curve `μ = MeanFieldGame.processLaw P X`, the expected total payoff equals
`μ(T) · σ(m(T)) + ∫_{t₀}^T μ(t) · g(t, m(t), η(t)) dt`. -/
theorem MeanFieldGame.IsRepresentativeMotion.integral_payoff_eq [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn t₀ G.horizon η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Icc t₀ G.horizon) mΩ} {P : Measure Ω}
    {X : Icc t₀ G.horizon → Ω → Fin d} (hX : G.IsRepresentativeMotion m η mΩ ℱ P X) :
    ∫ ω,
        (G.terminalPayoff (X ⟨G.horizon, right_mem_Icc.mpr ht₀.2⟩ ω) (m G.horizon) +
          ∫ t in t₀..G.horizon,
            G.relaxedRunningPayoff t (m t) (η t)
              (if h : t ∈ Icc t₀ G.horizon then X ⟨t, h⟩ ω else 0)) ∂P =
      ∑ i : Fin d, MeanFieldGame.processLaw P X G.horizon i * G.terminalVec (m G.horizon) i +
        ∫ t in t₀..G.horizon,
          ∑ i : Fin d,
            MeanFieldGame.processLaw P X t i * G.relaxedRunningPayoff t (m t) (η t) i := by
  obtain ⟨hP, hadp, hX_joint, _⟩ := hX
  have hX_meas (t : Icc t₀ G.horizon) : Measurable (X t) :=
    (hadp t).measurable.mono (ℱ.le t) le_rfl
  obtain ⟨Cg, _, hCg⟩ := hG.exists_runningPayoff_bound
  have hg_prod :
      Integrable
        (fun p : ℝ × Ω ↦
          if h : p.1 ∈ Icc t₀ G.horizon then
            G.relaxedRunningPayoff p.1 (m p.1) (η p.1) (X ⟨p.1, h⟩ p.2)
          else 0)
        ((volume.restrict (Icc t₀ G.horizon)).prod P) := by
    refine integrable_joint_state_fun ht₀.2 P X hX_joint
      (fun τ i ↦ G.relaxedRunningPayoff τ.1 (m τ.1) (η τ.1) i) (C := Cg) (fun i ↦ ?_)
      fun τ i ↦ ?_
    · exact measurable_relaxedRunningPayoff_sub hG ht₀.1 le_rfl hm_cont hm_simp hη i
    · rw [MeanFieldGame.relaxedRunningPayoff_apply]
      have hmap : Continuous fun u : U ↦
          ((⟨τ.1, ⟨ht₀.1.trans τ.2.1, τ.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
            (⟨m τ.1, hm_simp τ.1 τ.2⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hi : Integrable (fun u ↦ G.runningPayoff τ.1 i (m τ.1) u) (η τ.1 i : Measure U) :=
        ((hG.continuous_runningPayoff i).comp hmap).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc |∫ u, G.runningPayoff τ.1 i (m τ.1) u ∂(η τ.1 i : Measure U)|
        _ ≤ ∫ u, |G.runningPayoff τ.1 i (m τ.1) u| ∂(η τ.1 i : Measure U) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, Cg ∂(η τ.1 i : Measure U) :=
            integral_mono hi.abs (integrable_const Cg) fun u ↦
              hCg τ.1 ⟨ht₀.1.trans τ.2.1, τ.2.2⟩ (m τ.1) (hm_simp τ.1 τ.2) u i
        _ = Cg := by simp
  have hg_int_ω :
      Integrable
        (fun ω ↦ ∫ t in t₀..G.horizon,
          if h : t ∈ Icc t₀ G.horizon then
            G.relaxedRunningPayoff t (m t) (η t) (X ⟨t, h⟩ ω)
          else 0) P := by
    have h1 := hg_prod.integral_prod_right
    simpa only [intervalIntegral.integral_of_le ht₀.2,
      ← MeasureTheory.restrict_Ioc_eq_restrict_Icc] using h1
  let Tpt : Icc t₀ G.horizon := ⟨G.horizon, right_mem_Icc.mpr ht₀.2⟩
  obtain ⟨Cσ, _, hCσ⟩ := hG.exists_terminalPayoff_bound
  have hterm_meas : Measurable (fun ω ↦ G.terminalPayoff (X Tpt ω) (m G.horizon)) :=
    (measurable_from_top (f := fun i : Fin d ↦ G.terminalPayoff i (m G.horizon))).comp (hX_meas Tpt)
  have hterm_int :
      Integrable (fun ω ↦ G.terminalPayoff (X Tpt ω) (m G.horizon)) P :=
    Integrable.of_bound hterm_meas.aestronglyMeasurable (max Cσ 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hCσ (m G.horizon) (hm_simp G.horizon Tpt.2) (X Tpt ω)).trans (le_max_left Cσ 0))
  have hrewr_ω (ω : Ω) :
      (∫ t in t₀..G.horizon,
        G.relaxedRunningPayoff t (m t) (η t)
          (if h : t ∈ Icc t₀ G.horizon then X ⟨t, h⟩ ω else 0)) =
      ∫ t in t₀..G.horizon,
        if h : t ∈ Icc t₀ G.horizon then
          G.relaxedRunningPayoff t (m t) (η t) (X ⟨t, h⟩ ω)
        else 0 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (Set.mem_Icc.mp ht₀).2] at ht
    simp only [ht, ↓reduceDIte]
  simp_rw [hrewr_ω]
  rw [integral_add hterm_int hg_int_ω]
  congr 1
  · simpa only [MeanFieldGame.terminalVec_apply] using
      integral_state_fun_eq_sum_processLaw P X Tpt.2 (hX_meas Tpt)
        (fun i ↦ G.terminalPayoff i (m G.horizon))
  · have hswap := MeasureTheory.integral_integral_swap
      (f := fun t ω ↦
        if h : t ∈ Icc t₀ G.horizon then
          G.relaxedRunningPayoff t (m t) (η t) (X ⟨t, h⟩ ω)
        else 0)
      hg_prod
    have h_lhs :
        (∫ ω, (∫ t in t₀..G.horizon,
          if h : t ∈ Icc t₀ G.horizon then
            G.relaxedRunningPayoff t (m t) (η t) (X ⟨t, h⟩ ω)
          else 0) ∂P) =
        ∫ ω, (∫ t in Icc t₀ G.horizon,
          if h : t ∈ Icc t₀ G.horizon then
            G.relaxedRunningPayoff t (m t) (η t) (X ⟨t, h⟩ ω)
          else 0) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le ht₀.2,
        MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    rw [h_lhs, ← hswap, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le ht₀.2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ht₀.2] at ht
    simp only [ht, ↓reduceDIte]
    exact integral_state_fun_eq_sum_processLaw P X ht (hX_meas ⟨t, ht⟩)
      (fun i ↦ G.relaxedRunningPayoff t (m t) (η t) i)

/-! ### 3. Probabilistic dynamic-programming equivalence (``) -/

/-- Existence of a measurable optimal pure feedback strategy `(t, i) ↦ u t i` attaining the
Hamiltonian supremum `G.hamiltonianCoord t (m t) (φ t) i` everywhere on `[t₀, G.horizon]`. -/
theorem MeanFieldGame.IsRegular.exists_measurable_optimal_pure_strategy [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    (hφ_cont : ContinuousOn φ (Icc t₀ G.horizon)) :
    ∃ u : ℝ → Fin d → U,
      IsPureStrategyOn t₀ G.horizon u ∧
      ∀ t ∈ Icc t₀ G.horizon, ∀ i : Fin d,
        G.hamiltonianPre t (m t) (φ t) i (u t i) = G.hamiltonianCoord t (m t) (φ t) i := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
  have hcoord_ex (i : Fin d) :
      ∃ ui : ℝ → U,
        Measurable (fun t : Icc t₀ G.horizon ↦ ui t.1) ∧
        ∀ t ∈ Icc t₀ G.horizon,
          G.hamiltonianPre t (m t) (φ t) i (ui t) = G.hamiltonianCoord t (m t) (φ t) i := by
    let Φset : Icc t₀ G.horizon → Set U := fun t ↦
      {u : U | G.hamiltonianPre t.1 (m t.1) (φ t.1) i u = G.hamiltonianCoord t.1 (m t.1) (φ t.1) i}
    have hpre_cont (t : Icc t₀ G.horizon) :
        Continuous fun u : U ↦ G.hamiltonianPre t.1 (m t.1) (φ t.1) i u := by
      have hmap : Continuous fun u : U ↦
          ((⟨t.1, ⟨ht₀.1.trans t.2.1, t.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
            (⟨m t.1, hm_simp t.1 t.2⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have heq : (fun u : U ↦ G.hamiltonianPre t.1 (m t.1) (φ t.1) i u) =
          fun u ↦ (∑ j : Fin d, G.rateMatrix t.1 (m t.1) u i j * φ t.1 j) +
            G.runningPayoff t.1 i (m t.1) u := by
        ext u; exact G.hamiltonianPre_def t.1 (m t.1) (φ t.1) i u
      rw [heq]
      exact (continuous_finsetSum _ fun j _ ↦
        ((hG.continuous_rateMatrix i j).comp hmap).mul continuous_const).add
          ((hG.continuous_runningPayoff i).comp hmap)
    have h_ne : ∀ t : Icc t₀ G.horizon, (Φset t).Nonempty := fun t ↦
      hG.exists_mem_argmax_hamiltonianCoord ⟨ht₀.1.trans t.2.1, t.2.2⟩ (hm_simp t.1 t.2) (φ t.1) i
    have h_closed : ∀ t : Icc t₀ G.horizon, IsClosed (Φset t) := fun t ↦
      isClosed_eq (hpre_cont t) continuous_const
    have hjoint_cont :
        Continuous fun p : Icc t₀ G.horizon × U ↦
          G.hamiltonianPre p.1.1 (m p.1.1) (φ p.1.1) i p.2 := by
      have hm_sub : Continuous (fun p : Icc t₀ G.horizon × U ↦ m p.1.1) :=
        (continuousOn_iff_continuous_domRestrict.mp hm_cont).comp continuous_fst
      have hφ_sub : Continuous (fun p : Icc t₀ G.horizon × U ↦ φ p.1.1) :=
        (continuousOn_iff_continuous_domRestrict.mp hφ_cont).comp continuous_fst
      have htriple : Continuous (fun p : Icc t₀ G.horizon × U ↦
          ((⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
            (⟨m p.1.1, hm_simp p.1.1 p.1.2⟩ : ↥(Convex.probSimplex (Fin d))), p.2)) :=
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
          ((hm_sub.subtype_mk _).prodMk continuous_snd)
      have heq :
          (fun p : Icc t₀ G.horizon × U ↦
            G.hamiltonianPre p.1.1 (m p.1.1) (φ p.1.1) i p.2) =
          fun p ↦ (∑ j : Fin d, G.rateMatrix p.1.1 (m p.1.1) p.2 i j * φ p.1.1 j) +
            G.runningPayoff p.1.1 i (m p.1.1) p.2 := by
        ext p; exact G.hamiltonianPre_def p.1.1 (m p.1.1) (φ p.1.1) i p.2
      rw [heq]
      exact (continuous_finsetSum _ fun j _ ↦ ((hG.continuous_rateMatrix i j).comp htriple).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hφ_sub)).add
          ((hG.continuous_runningPayoff i).comp htriple)
    have hval_cont :
        Continuous fun t : Icc t₀ G.horizon ↦ G.hamiltonianCoord t.1 (m t.1) (φ t.1) i := by
      have hm_sub : Continuous (fun t : Icc t₀ G.horizon ↦ m t.1) :=
        continuousOn_iff_continuous_domRestrict.mp hm_cont
      have hφ_sub : Continuous (fun t : Icc t₀ G.horizon ↦ φ t.1) :=
        continuousOn_iff_continuous_domRestrict.mp hφ_cont
      have htriple : Continuous (fun t : Icc t₀ G.horizon ↦
          ((⟨t.1, ⟨ht₀.1.trans t.2.1, t.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
            (⟨m t.1, hm_simp t.1 t.2⟩ : ↥(Convex.probSimplex (Fin d))), φ t.1)) :=
        ((continuous_subtype_val).subtype_mk _).prodMk ((hm_sub.subtype_mk _).prodMk hφ_sub)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hG.continuous_hamiltonian.comp htriple)
    have h_meas : IsEffrosMeasurable Φset := by
      rw [MeasureTheory.isEffrosMeasurable_iff]
      intro W hW
      let Idx := {p : D × ℕ // Metric.closedBall p.1.1 (1 / ((p.2 : ℝ) + 1)) ⊆ W}
      have : Countable D := hD_count.to_subtype
      have hW_eq : W = ⋃ q : Idx, Metric.closedBall q.1.1.1 (1 / ((q.1.2 : ℝ) + 1)) := by
        ext u
        simp only [Set.mem_iUnion]
        refine ⟨fun huW ↦ ?_, fun ⟨q, huq⟩ ↦ q.2 huq⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW u huW
        obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hrad_lt : 1 / ((n : ℝ) + 1) < r / 2 := by
          rw [div_lt_div_iff₀ hn_pos zero_lt_two]
          have : 2 < r * (n : ℝ) := mul_comm (n : ℝ) r ▸ (div_lt_iff₀ hr).mp hn
          linarith
        obtain ⟨x, hxD, hxu⟩ := Metric.mem_closure_iff.mp
          (hD_dense u) (1 / ((n : ℝ) + 1)) (one_div_pos.mpr hn_pos)
        refine ⟨⟨(⟨x, hxD⟩, n), fun y hy ↦ hball ?_⟩, ?_⟩
        · rw [Metric.mem_ball]
          rw [Metric.mem_closedBall] at hy
          rw [dist_comm] at hxu
          dsimp only at hy
          linarith [dist_triangle y x u, dist_comm x y]
        · rw [Metric.mem_closedBall]; exact hxu.le
      have hpre_eq : SetValuedMap.preimage Φset W =
          ⋃ q : Idx,
            {t : Icc t₀ G.horizon |
              ∃ u ∈ Metric.closedBall q.1.1.1 (1 / ((q.1.2 : ℝ) + 1)), u ∈ Φset t} := by
        refine Set.ext fun t ↦ ⟨?_, ?_⟩
        · rintro ⟨u, huΦ, huW⟩
          rw [hW_eq, Set.mem_iUnion] at huW
          obtain ⟨q, huK⟩ := huW
          exact Set.mem_iUnion.mpr ⟨q, u, huK, huΦ⟩
        · intro ht
          obtain ⟨q, u, huK, huΦ⟩ := Set.mem_iUnion.mp ht
          exact ⟨u, huΦ, hW_eq ▸ Set.mem_iUnion.mpr ⟨q, huK⟩⟩
      rw [hpre_eq]
      refine MeasurableSet.iUnion fun q ↦ IsClosed.measurableSet ?_
      let Kq := Metric.closedBall q.1.1.1 (1 / ((q.1.2 : ℝ) + 1))
      have hKq_cpt : IsCompact Kq := Metric.isClosed_closedBall.isCompact
      have : CompactSpace Kq := isCompact_iff_compactSpace.mp hKq_cpt
      let Gset : Set (Icc t₀ G.horizon × Kq) :=
        {p | G.hamiltonianPre p.1.1 (m p.1.1) (φ p.1.1) i p.2.1 =
          G.hamiltonianCoord p.1.1 (m p.1.1) (φ p.1.1) i}
      have hG_closed : IsClosed Gset :=
        isClosed_eq
          (hjoint_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
          (hval_cont.comp continuous_fst)
      have himg : Prod.fst '' Gset = {t : Icc t₀ G.horizon | ∃ u ∈ Kq, u ∈ Φset t} := by
        refine Set.ext fun t ↦ ⟨?_, ?_⟩
        · rintro ⟨⟨_, ⟨u, huK⟩⟩, hmem, rfl⟩
          exact ⟨u, huK, hmem⟩
        · rintro ⟨u, huK, hmem⟩
          exact ⟨⟨t, ⟨u, huK⟩⟩, hmem, rfl⟩
      rw [← himg]
      exact isClosedMap_fst_of_compactSpace _ hG_closed
    let sel := MeasureTheory.measurableSelection h_ne h_closed h_meas
    refine ⟨fun t ↦ if h : t ∈ Icc t₀ G.horizon then sel ⟨t, h⟩ else Classical.arbitrary U,
      ?_, fun t ht ↦ ?_⟩
    · have heq : (fun t : Icc t₀ G.horizon ↦
          if h : t.1 ∈ Icc t₀ G.horizon then sel ⟨t.1, h⟩ else Classical.arbitrary U) = sel := by
        ext t; simp [t.2]
      rw [heq]
      exact MeasureTheory.measurable_measurableSelection h_ne h_closed h_meas
    · simp only [ht, ↓reduceDIte]
      exact MeasureTheory.measurableSelection_mem h_ne h_closed h_meas ⟨t, ht⟩
  choose u hu_meas hu_max using hcoord_ex
  exact ⟨fun t i ↦ u i t, isPureStrategyOn_iff.mpr hu_meas, fun t ht i ↦ hu_max i t ht⟩

/-- Upper bound on expected payoff over all motions of the representative player: along any
solution `(φ, m)` of the Bellman equation with terminal condition `φ(T) = σ(m(T))`, every
relaxed strategy `η` and every representative-player motion `X` starting at `μ₀ ∈ Σ^d` achieves
expected payoff at most `μ₀ · φ(t₀)`, with equality when `η` is optimal along `(m, φ)`. -/
theorem MeanFieldGame.IsRegular.representativeMotion_payoff_le [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    (hφT : φ G.horizon = G.terminalVec (m G.horizon))
    {η : ℝ → Fin d → ProbabilityMeasure U} (hη : IsRelaxedStrategyOn t₀ G.horizon η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Icc t₀ G.horizon) mΩ} {P : Measure Ω}
    {X : Icc t₀ G.horizon → Ω → Fin d} (hX : G.IsRepresentativeMotion m η mΩ ℱ P X) :
    ∫ ω,
        (G.terminalPayoff (X ⟨G.horizon, right_mem_Icc.mpr ht₀.2⟩ ω) (m G.horizon) +
          ∫ t in t₀..G.horizon,
            G.relaxedRunningPayoff t (m t) (η t)
              (if h : t ∈ Icc t₀ G.horizon then X ⟨t, h⟩ ω else 0)) ∂P ≤
      ∑ i : Fin d, MeanFieldGame.processLaw P X t₀ i * φ t₀ i := by
  have hlaw_kol := hX.law_solvesLinearKolmogorovOn hG ht₀.1 ht₀.2 le_rfl hm_cont hm_simp hη
  have hgap :=
    hG.controlObjective_eq_integral_hamiltonian_gap ht₀ hm_cont hm_simp hη hlaw_kol hφ hφT
  have hJ_nonneg : 0 ≤ G.controlObjective t₀ φ m (MeanFieldGame.processLaw P X) η := by
    rw [hgap]
    refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg ((Convex.mem_probSimplex_iff.mp (hlaw_kol.2.1 t ht)).1 i)
      (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord
        ⟨ht₀.1.trans ht.1, ht.2⟩ (hm_simp t ht) (φ t) (η t) i))
  have hpayoff := hX.integral_payoff_eq hG ht₀ hm_cont hm_simp hη
  rw [MeanFieldGame.controlObjective_apply] at hJ_nonneg
  simp only [MeanFieldGame.terminalVec_apply] at hpayoff
  linarith

end ProbabilityIdentities

end RepresentativeMotion

end Papers.arxiv_2103_07493
