module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2107_04370.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differential Privacy Analysis for SD-Push-Pull

Formalizes Section IV (`\label{privacy}`), Definitions 1–2 (`\label{df1}`, `\label{df2}`),
eavesdropper model (Definition 4), Assumption 4 (`\label{asp3}`), the causal noise coupling
bijection (`\label{xi1}`–`\label{yite}`, `(27)`–`(31)`), the cumulative $\ell_1$-sensitivity
bound `(32)`, and Theorem 2 (Section `\label{privacy}`, `(33)`–`(37)`) of Chen, Huang, He, Dey,
and Shi (`arXiv:2107.04370v2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace

namespace Papers.arxiv_2107_04370

private abbrev StepVec (n p : ℕ) := Fin n → EuclideanSpace ℝ (Fin p)

/-! ### 1. Adjacency, Differential Privacy, Observation Model, and Assumption 4 -/

section ProblemDefinitions

/-- Definition 1 (`\label{df1}`): cost-gradient families `(f₁, g₁)` and `(f₂, g₂)` are adjacent
if they agree at every agent `i ≠ i₀` and differ at a single agent `i₀`. -/
def AdjacentCostSets {n p : ℕ} (f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∃ i₀ : Fin n, (∀ i : Fin n, i ≠ i₀ → f₁ i = f₂ i ∧ g₁ i = g₂ i) ∧ (f₁ i₀ ≠ f₂ i₀ ∨ g₁ i₀ ≠ g₂ i₀)
@[simp, grind =]
theorem adjacentCostSets_iff {n p : ℕ} (f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    AdjacentCostSets f₁ f₂ g₁ g₂ ↔
      ∃ i₀ : Fin n, (∀ i : Fin n, i ≠ i₀ → f₁ i = f₂ i ∧ g₁ i = g₂ i) ∧
        (f₁ i₀ ≠ f₂ i₀ ∨ g₁ i₀ ≠ g₂ i₀) := Iff.rfl
theorem AdjacentCostSets.symm {n p : ℕ} {f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : AdjacentCostSets f₁ f₂ g₁ g₂) : AdjacentCostSets f₂ f₁ g₂ g₁ :=
  let ⟨i₀, heq, hne⟩ := h
  ⟨i₀, fun i hi ↦ ⟨(heq i hi).1.symm, (heq i hi).2.symm⟩, hne.imp Ne.symm Ne.symm⟩
/-- Equivalence between `AdjacentCostSets` and `InformationTheory.HammingDistOne`. -/
theorem adjacentCostSets_iff_hammingDistOne {n p : ℕ}
    (f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    AdjacentCostSets f₁ f₂ g₁ g₂ ↔
      InformationTheory.HammingDistOne (fun i ↦ (f₁ i, g₁ i)) (fun i ↦ (f₂ i, g₂ i)) := by
  simp only [adjacentCostSets_iff, InformationTheory.hammingDistOne_iff, ne_eq, Prod.mk.injEq,
    not_and_or]; exact exists_congr fun _ ↦ and_comm
theorem AdjacentCostSets.hammingDistOne {n p : ℕ} {f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : AdjacentCostSets f₁ f₂ g₁ g₂) :
    InformationTheory.HammingDistOne (fun i ↦ (f₁ i, g₁ i)) (fun i ↦ (f₂ i, g₂ i)) :=
  (adjacentCostSets_iff_hammingDistOne f₁ f₂ g₁ g₂).mp h
/-- Adjacent cost-gradient families induce `InformationTheory.AdjacentDatasets`. -/
theorem AdjacentCostSets.adjacentDatasets {n p : ℕ} {f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : AdjacentCostSets f₁ f₂ g₁ g₂) :
    InformationTheory.AdjacentDatasets (fun i ↦ (f₁ i, g₁ i)) (fun i ↦ (f₂ i, g₂ i)) :=
  h.hammingDistOne.adjacentDatasets
/-- Definition 2 (`\label{df2}`): mechanism `𝒜` is `ε`-differentially private if for all adjacent
cost-gradient families `(f₁, g₁)` and `(f₂, g₂)`, `𝒜 f₁ g₁` and `𝒜 f₂ g₂` are `(ε, 0)`-close. -/
def IsCostSetDifferentiallyPrivate {n p : ℕ} {Y : Type*} [MeasurableSpace Y]
    (𝒜 : (Fin n → EuclideanSpace ℝ (Fin p) → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) → Measure Y)
    (ε : ℝ) : Prop :=
  ∀ f₁ f₂ g₁ g₂, AdjacentCostSets f₁ f₂ g₁ g₂ →
    InformationTheory.IsApproxIndistinguishable ε 0 (𝒜 f₁ g₁) (𝒜 f₂ g₂)
@[simp, grind =]
theorem isCostSetDifferentiallyPrivate_iff {n p : ℕ} {Y : Type*} [MeasurableSpace Y]
    (𝒜 : (Fin n → EuclideanSpace ℝ (Fin p) → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) → Measure Y)
    (ε : ℝ) : IsCostSetDifferentiallyPrivate 𝒜 ε ↔
      ∀ f₁ f₂ g₁ g₂, AdjacentCostSets f₁ f₂ g₁ g₂ →
        InformationTheory.IsApproxIndistinguishable ε 0 (𝒜 f₁ g₁) (𝒜 f₂ g₂) := Iff.rfl
theorem IsCostSetDifferentiallyPrivate.measureReal_le {n p : ℕ} {Y : Type*} [MeasurableSpace Y]
    {𝒜 : (Fin n → EuclideanSpace ℝ (Fin p) → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) → Measure Y} {ε : ℝ}
    (hDP : IsCostSetDifferentiallyPrivate 𝒜 ε) {f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hadj : AdjacentCostSets f₁ f₂ g₁ g₂) {O : Set Y} (hO : MeasurableSet O) :
    (𝒜 f₁ g₁).real O ≤ Real.exp ε * (𝒜 f₂ g₂).real O := by
  simpa using ((hDP f₁ f₂ g₁ g₂ hadj).approxIndistinguishableReal hO).1
theorem isCostSetDifferentiallyPrivate_of_isDifferentiallyPrivate {n p : ℕ} {Y : Type*}
    [MeasurableSpace Y] {𝒜 : (Fin n → EuclideanSpace ℝ (Fin p) → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) → Measure Y} {ε : ℝ}
    (hDP : InformationTheory.IsDifferentiallyPrivate (fun S : Fin n →
        (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) ↦
      𝒜 (fun i ↦ (S i).1) (fun i ↦ (S i).2)) ε 0) : IsCostSetDifferentiallyPrivate 𝒜 ε :=
  fun _ _ _ _ hadj ↦
    (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP _ _ hadj.adjacentDatasets
/-- Eavesdropper observation `\mathcal{O}_k` at iteration `k`: pulled state-difference messages
`x_{i,k} - η • (y_{i,k+1}^α - y_{i,k}^α)` and pushed substate messages `C̃_{ji} • y_{i,k}^α`. -/
@[ext]
structure StepObservation (n p : ℕ) where
  /-- Pulled message `x_{i,k} - η • (y_{i,k+1}^α - y_{i,k}^α)` broadcast by agent `i`. -/
  pulledMsg : Fin n → EuclideanSpace ℝ (Fin p)
  /-- Pushed message `C̃_{ji} • y_{i,k}^α` sent from agent `i` to agent `j`. -/
  pushedMsg : Fin n → Fin n → EuclideanSpace ℝ (Fin p)
instance instMeasurableSpaceStepObservation (n p : ℕ) : MeasurableSpace (StepObservation n p) :=
  MeasurableSpace.comap (fun o : StepObservation n p ↦ (o.pulledMsg, o.pushedMsg)) inferInstance
theorem measurable_stepObservation_iff {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {f : Ω → StepObservation n p} :
    Measurable f ↔ Measurable (fun ω ↦ ((f ω).pulledMsg, (f ω).pushedMsg)) :=
  ⟨fun hf ↦ (Measurable.of_comap_le le_rfl).comp hf, fun hf ↦ measurable_iff_comap_le.mpr <| by
    rw [instMeasurableSpaceStepObservation, MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hf⟩
/-- Single-iteration observation `\mathcal{O}_k` generated by `sdPushPullTraj` at step `k`. -/
def stepObservationOf {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) : StepObservation n p where
  pulledMsg i := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 i -
    η • ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).2.1 i -
      (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).2.1 i)
  pushedMsg j i := Ctilde j i • (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).2.1 i
/-- Complete eavesdropper observation sequence `{\mathcal{O}_k}_{k=0}^K` over horizon `K`. -/
def observationSeq {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (K : ℕ) : Fin (K + 1) → StepObservation n p :=
  fun k ↦ stepObservationOf R Ctilde α β g η x₀ y₀α y₀β ξ k.1
@[simp, grind =]
theorem observationSeq_apply {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (K : ℕ) (k : Fin (K + 1)) :
    observationSeq R Ctilde α β g η x₀ y₀α y₀β ξ K k =
      stepObservationOf R Ctilde α β g η x₀ y₀α y₀β ξ k.1 := rfl
/-- Assumption 4 (`\label{asp3}`): up to horizon `K`, all local gradients along `sdPushPullTraj`
remain bounded in Euclidean norm by `C > 0` uniformly over all noise realizations `ξ`. -/
def HasBoundedIterGradients {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p)) (K : ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (k : ℕ), k ≤ K → ∀ (i : Fin n) (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)),
    ‖g i ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 i)‖ ≤ C
@[simp, grind =]
theorem hasBoundedIterGradients_iff {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : ℝ) (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p)) (K : ℕ) (C : ℝ) :
    HasBoundedIterGradients R Ctilde α β g η x₀ y₀α y₀β K C ↔
      0 < C ∧ ∀ (k : ℕ), k ≤ K → ∀ (i : Fin n) (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)),
        ‖g i ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 i)‖ ≤ C := Iff.rfl
/-- Under Assumption 1 (`IsStrongConvexSmoothCost`), every local gradient `g i` is measurable. -/
theorem IsStrongConvexSmoothCost.measurable_grad {n p : ℕ} {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) (i : Fin n) : Measurable (g i) :=
  (h.2.2 i).2.2.continuous.measurable
/-- Single-step product Laplace noise law across agents `i : Fin n` with scale `θ i`. -/
noncomputable def noiseStepMeasure {n p : ℕ} (θ : Fin n → ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun i : Fin n ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ i)
theorem isProbabilityMeasure_noiseStepMeasure {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) : IsProbabilityMeasure (noiseStepMeasure (p := p) θ) := by
  have _ : ∀ i : Fin n, IsProbabilityMeasure (InformationTheory.laplaceEuclideanMeasure
      (0 : EuclideanSpace ℝ (Fin p)) (θ i)) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ i) 0
  unfold noiseStepMeasure; infer_instance
/-- Joint product Laplace probability measure over horizon `Fin (K + 1)`. -/
noncomputable def noiseHorizonMeasure {n p : ℕ} (θ : Fin n → ℝ) (K : ℕ) :
    Measure (Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun _ : Fin (K + 1) ↦ noiseStepMeasure θ
theorem isProbabilityMeasure_noiseHorizonMeasure {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (K : ℕ) :
    IsProbabilityMeasure (noiseHorizonMeasure (p := p) θ K) := by
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  unfold noiseHorizonMeasure; infer_instance

end ProblemDefinitions

/-! ### 2. Noise Coupling Bijection and `ℓ₁`-Sensitivity Bound (`(27)`–`(32)`) -/

section NoiseCoupling

private lemma l1_norm_le_sqrt_mul_norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ∑ r : Fin p, |v r| ≤ Real.sqrt p * ‖v‖ := by
  simpa [EuclideanSpace.norm_eq] using
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p)) (fun _ ↦ (1 : ℝ)) (fun r ↦ |v r|)

variable {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
  (η : ℝ) (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))

private lemma sdPushPullStep_eq
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ξ : Fin n → EuclideanSpace ℝ (Fin p))
    (s : StepVec n p × StepVec n p × StepVec n p) :
    sdPushPullStep R Ctilde α β g η ξ s =
      (fun i ↦ ∑ j : Fin n, R i j • (s.1 j - η •
          (((∑ l : Fin n, Ctilde j l • s.2.1 l) + (1 - β j) • s.2.2 j + ξ j) - s.2.1 j)),
       fun i ↦ (∑ j : Fin n, Ctilde i j • s.2.1 j) + (1 - β i) • s.2.2 i + ξ i,
       fun i ↦ α i • s.2.1 i + β i • s.2.2 i + g i (s.1 i)) := rfl

/-- Causality of `sdPushPullTraj`: state `m` depends only on noise inputs `ξ t` with `t < m`. -/
lemma sdPushPullTraj_congr (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {ξ₁ ξ₂ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)} {m : ℕ} (hξ : ∀ t < m, ξ₁ t = ξ₂ t) :
    sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ m =
      sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₂ m := by
  induction m with | zero => rfl | succ m ih =>
    simp only [sdPushPullTraj_succ]
    rw [hξ m (Nat.lt_succ_self m), ih (fun t ht ↦ hξ t (Nat.lt_succ_of_lt ht))]
/-- Prefix construction for the causal noise coupling map up to horizon `k`. -/
def coupledNoisePrefix (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i₀ : Fin n) (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    (k : ℕ) → Fin (k + 1) → Fin n → EuclideanSpace ℝ (Fin p)
  | 0 => fun _ ↦ ξ 0
  | k + 1 =>
    let pfx := coupledNoisePrefix g₁ g₂ i₀ ξ k
    let ξPrev : ℕ → Fin n → EuclideanSpace ℝ (Fin p) :=
      fun t ↦ if ht : t ≤ k then pfx ⟨t, Nat.lt_succ_of_le ht⟩ else 0
    let y1β := (sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ (k + 1)).2.2 i₀
    let y2β := (sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β ξPrev (k + 1)).2.2 i₀
    Fin.snoc pfx fun i ↦ if i = i₀ then ξ (k + 1) i₀ + (1 - β i₀) • (y1β - y2β) else ξ (k + 1) i
/-- Deterministic causal noise coupling `ξ ↦ ξ'` (`(27)`–`(29)`, `\label{xi1}`–`\label{es}`). -/
def coupledNoise (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i₀ : Fin n) (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin p) :=
  coupledNoisePrefix R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k (Fin.last k)
lemma coupledNoisePrefix_apply_of_le
    (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (i₀ : Fin n)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) {t k : ℕ} (htk : t ≤ k) :
    coupledNoisePrefix R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k ⟨t, Nat.lt_succ_of_le htk⟩ =
      coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ t := by
  induction k with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk; rfl
  | succ k ih =>
    rcases Nat.of_le_succ htk with hle | rfl
    · simp only [coupledNoisePrefix, show (⟨t, Nat.lt_succ_of_le htk⟩ : Fin (k + 2)) =
        Fin.castSucc ⟨t, Nat.lt_succ_of_le hle⟩ from rfl, Fin.snoc_castSucc]; exact ih hle
    · rfl
@[simp]
theorem coupledNoise_zero (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i₀ : Fin n) (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ 0 = ξ 0 := rfl
@[simp]
theorem coupledNoise_of_ne (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i₀ : Fin n) (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) {i : Fin n} (hi : i ≠ i₀) :
    coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k i = ξ k i := by
  cases k with | zero => rfl | succ k => simp [coupledNoise, coupledNoisePrefix, Fin.snoc_last, hi]
theorem coupledNoise_succ_self
    (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (i₀ : Fin n)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ (k + 1) i₀ =
      ξ (k + 1) i₀ + (1 - β i₀) •
        ((sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ (k + 1)).2.2 i₀ -
         (sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β
           (coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ) (k + 1)).2.2 i₀) := by
  simp only [coupledNoise, coupledNoisePrefix, Fin.snoc_last, ↓reduceIte]; congr 2
  refine congrArg (fun q : StepVec n p × StepVec n p × StepVec n p ↦
    (sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ (k + 1)).2.2 i₀ - q.2.2 i₀)
    (sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₂ fun t ht ↦ ?_)
  have hle : t ≤ k := Nat.lt_succ_iff.mp ht; simp only [hle, ↓reduceDIte]
  exact coupledNoisePrefix_apply_of_le R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ hle
/-- Causality of `coupledNoise`: `coupledNoise ... ξ k` depends only on `{ξ t | t ≤ k}`. -/
lemma coupledNoise_congr (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i₀ : Fin n) {ξ₁ ξ₂ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)} {k : ℕ}
    (hξ : ∀ t ≤ k, ξ₁ t = ξ₂ t) :
    coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ₁ k =
      coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ₂ k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    cases k with | zero => simpa using hξ 0 le_rfl | succ k =>
      funext i; by_cases hi : i = i₀
      · subst hi; rw [coupledNoise_succ_self, coupledNoise_succ_self, hξ (k + 1) le_rfl,
          sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₁ (ξ₁ := ξ₁) (ξ₂ := ξ₂)
            (m := k + 1) fun t ht ↦ hξ t (Nat.le_of_lt ht),
          sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₂ (m := k + 1) fun t ht ↦
            ih t ht fun s hs ↦ hξ s (hs.trans (Nat.le_of_lt ht))]
      · simp [coupledNoise_of_ne, hi, hξ (k + 1) le_rfl]
/-- Induction along `k : ℕ`: under `coupledNoise`, primal iterates `x_k`, communicated substates
`y_k^α`, and non-target private substates `y_{k,i}^β` (`i ≠ i₀`) match identically. -/
theorem coupledNoise_traj_eq
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let ξ' := coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ
    let s₁ := sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ k
    let s₂ := sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β ξ' k
    s₁.1 = s₂.1 ∧ s₁.2.1 = s₂.2.1 ∧ ∀ i : Fin n, i ≠ i₀ → s₁.2.2 i = s₂.2.2 i := by
  dsimp only; induction k with
  | zero => exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨hx, hyα, hyβ⟩ := ih
    have hyα_succ : (sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ (k + 1)).2.1 =
        (sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β
          (coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ) (k + 1)).2.1 := by
      funext i; simp only [sdPushPullTraj_succ, sdPushPullStep_eq, hx, hyα]
      by_cases hi : i = i₀
      · subst hi; cases k with | zero => simp [sdPushPullTraj_zero] | succ m =>
          rw [coupledNoise_succ_self]; simp only [smul_sub, add_assoc]; abel
      · rw [hyβ i hi, coupledNoise_of_ne R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k hi]
    refine ⟨?_, hyα_succ, ?_⟩
    · funext i; simp only [sdPushPullTraj_succ, sdPushPullStep_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hx, hyα]
      have hyα_j := congrFun hyα_succ j
      simp only [sdPushPullTraj_succ, sdPushPullStep_eq, hyα] at hyα_j; rw [hyα_j]
    · intro i hi
      simp only [sdPushPullTraj_succ, sdPushPullStep_eq, hx, hyα, hyβ i hi, hg_eq i hi]
/-- Exact observational equivalence between `(g₁, ξ)` and `(g₂, coupledNoise ξ)`. -/
theorem coupledNoise_observationSeq_eq
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (K : ℕ) :
    observationSeq R Ctilde α β g₁ η x₀ y₀α y₀β ξ K =
      observationSeq R Ctilde α β g₂ η x₀ y₀α y₀β
        (coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ) K := by
  ext k i r
  · have h0 := coupledNoise_traj_eq R Ctilde α β η x₀ y₀α y₀β hg_eq ξ k.1
    have h1 := coupledNoise_traj_eq R Ctilde α β η x₀ y₀α y₀β hg_eq ξ (k.1 + 1)
    simp only [observationSeq_apply, stepObservationOf, h0.1, h0.2.1, h1.2.1]
  · simp only [observationSeq_apply, stepObservationOf,
      (coupledNoise_traj_eq R Ctilde α β η x₀ y₀α y₀β hg_eq ξ k.1).2.1]
/-- Inverse property: swapping `(g₁, g₂)` inverts `coupledNoise`. -/
theorem coupledNoise_symm {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {i₀ : Fin n} (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    coupledNoise R Ctilde α β η x₀ y₀α y₀β g₂ g₁ i₀
      (coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ) = ξ := by
  funext k; induction k using Nat.strong_induction_on with | ind k ih =>
    funext i; by_cases hi : i = i₀
    · subst hi; cases k with | zero => simp | succ k =>
      rw [coupledNoise_succ_self, coupledNoise_succ_self,
        sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₁ (ξ₂ := ξ) (m := k + 1) ih]; module
    · rw [coupledNoise_of_ne (hi := hi), coupledNoise_of_ne (hi := hi)]
/-- One-step recurrence `(30)` for `Δy_{i₀, k}^β = y_{i₀, k}^{β,(1)} - y_{i₀, k}^{β,(2)}`. -/
lemma coupledNoise_substateBeta_diff_succ
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let ξ' := coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ
    let s₁ := sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ
    let s₂ := sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β ξ'
    (s₁ (k + 1)).2.2 i₀ - (s₂ (k + 1)).2.2 i₀ =
      β i₀ • ((s₁ k).2.2 i₀ - (s₂ k).2.2 i₀) +
        (g₁ i₀ ((s₁ k).1 i₀) - g₂ i₀ ((s₁ k).1 i₀)) := by
  dsimp only; obtain ⟨hx, hyα, _⟩ := coupledNoise_traj_eq R Ctilde α β η x₀ y₀α y₀β hg_eq ξ k
  simp only [sdPushPullTraj_succ, sdPushPullStep_eq, hx, hyα, smul_sub]; abel
/-- Closed-form geometric expansion `(31)` (`\label{yite}`) for `Δy_{i₀, k+1}^β`. -/
theorem coupledNoise_substateBeta_diff_eq
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let ξ' := coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ
    let s₁ := sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ
    let s₂ := sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β ξ'
    (s₁ (k + 1)).2.2 i₀ - (s₂ (k + 1)).2.2 i₀ =
      ∑ t ∈ Finset.range (k + 1),
        (β i₀) ^ (k - t) • (g₁ i₀ ((s₁ t).1 i₀) - g₂ i₀ ((s₁ t).1 i₀)) := by
  dsimp only; induction k with
  | zero => rw [coupledNoise_substateBeta_diff_succ R Ctilde α β η x₀ y₀α y₀β hg_eq]; simp
  | succ k ih =>
    rw [coupledNoise_substateBeta_diff_succ R Ctilde α β η x₀ y₀α y₀β hg_eq, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Finset.smul_sum]; simp only [Nat.sub_self, pow_zero, one_smul]; congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [smul_smul, ← pow_succ', Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
/-- Per-step `ℓ₁`-shift bound for `coupledNoise` at step `m + 1 ≤ K`. -/
lemma coupledNoise_step_l1_le
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i) (hβ : 0 < β i₀ ∧ β i₀ < 1) {K : ℕ} {C : ℝ}
    (hb₁ : HasBoundedIterGradients R Ctilde α β g₁ η x₀ y₀α y₀β K C)
    (hb₂ : HasBoundedIterGradients R Ctilde α β g₂ η x₀ y₀α y₀β K C)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) {m : ℕ} (hm : m < K) :
    ∑ r : Fin p,
        (|(coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ (m + 1) i₀ - ξ (m + 1) i₀) r|) ≤
      (2 * Real.sqrt p * C) * (1 - (β i₀) ^ (m + 1)) := by
  set ξ' := coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ
  set s₁ := sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ
  set s₂ := sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β ξ'
  set Δg : ℕ → EuclideanSpace ℝ (Fin p) := fun t ↦ g₁ i₀ ((s₁ t).1 i₀) - g₂ i₀ ((s₁ t).1 i₀)
  have h1mb : 0 ≤ 1 - β i₀ := by linarith [hβ.2]
  have hΔg : ∀ t ∈ Finset.range (m + 1), ∑ r : Fin p, (|(Δg t) r|) ≤ 2 * Real.sqrt p * C := by
    intro t ht; have htK : t ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans hm.le
    have hnorm : ‖Δg t‖ ≤ 2 * C := by
      calc ‖Δg t‖ ≤ ‖g₁ i₀ ((s₁ t).1 i₀)‖ + ‖g₂ i₀ ((s₁ t).1 i₀)‖ := norm_sub_le _ _
        _ = ‖g₁ i₀ ((s₁ t).1 i₀)‖ + ‖g₂ i₀ ((s₂ t).1 i₀)‖ := by
            rw [(coupledNoise_traj_eq R Ctilde α β η x₀ y₀α y₀β hg_eq ξ t).1]
        _ ≤ C + C := add_le_add (hb₁.2 t htK i₀ ξ) (hb₂.2 t htK i₀ ξ')
        _ = 2 * C := (two_mul C).symm
    exact (l1_norm_le_sqrt_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hsum_y : ∑ r : Fin p, (|((s₁ (m + 1)).2.2 i₀ - (s₂ (m + 1)).2.2 i₀) r|) ≤
      (2 * Real.sqrt p * C) * ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) := by
    rw [coupledNoise_substateBeta_diff_eq R Ctilde α β η x₀ y₀α y₀β hg_eq]
    calc ∑ r : Fin p, (|(∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) • Δg t) r|)
        ≤ ∑ r : Fin p, ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) * (|(Δg t) r|) :=
          Finset.sum_le_sum fun r _ ↦ by
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hβ.1.le _)])
      _ = ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) * ∑ r : Fin p, (|(Δg t) r|) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) * (2 * Real.sqrt p * C) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hΔg t ht) (pow_nonneg hβ.1.le _)
      _ = (2 * Real.sqrt p * C) * ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) := by
          rw [← Finset.sum_mul, mul_comm]
  have hgeom : (1 - β i₀) * (∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t)) =
      1 - (β i₀) ^ (m + 1) := by
    rw [show ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t) = ∑ t ∈ Finset.range (m + 1), (β i₀) ^ t
      by simpa using Finset.sum_range_reflect (fun t ↦ (β i₀) ^ t) (m + 1), mul_comm,
      geom_sum_mul_neg]
  calc ∑ r : Fin p, (|(ξ' (m + 1) i₀ - ξ (m + 1) i₀) r|)
      = (1 - β i₀) * ∑ r : Fin p, (|((s₁ (m + 1)).2.2 i₀ - (s₂ (m + 1)).2.2 i₀) r|) := by
        simp only [ξ', coupledNoise_succ_self, add_sub_cancel_left, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h1mb, Finset.mul_sum]; rfl
    _ ≤ (1 - β i₀) * ((2 * Real.sqrt p * C) * ∑ t ∈ Finset.range (m + 1), (β i₀) ^ (m - t)) :=
        mul_le_mul_of_nonneg_left hsum_y h1mb
    _ = (2 * Real.sqrt p * C) * (1 - (β i₀) ^ (m + 1)) := by rw [mul_left_comm, hgeom]
private lemma coupledNoise_step_l1_le_const
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i) (hβ : 0 < β i₀ ∧ β i₀ < 1) {K : ℕ} {C : ℝ}
    (hb₁ : HasBoundedIterGradients R Ctilde α β g₁ η x₀ y₀α y₀β K C)
    (hb₂ : HasBoundedIterGradients R Ctilde α β g₂ η x₀ y₀α y₀β K C)
    (ξ : ℕ → StepVec n p) {m : ℕ} (hm : m < K) :
    ∑ r : Fin p, (|(coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ (m + 1) i₀ -
      ξ (m + 1) i₀) r|) ≤ 2 * Real.sqrt p * C :=
  (coupledNoise_step_l1_le R Ctilde α β η x₀ y₀α y₀β hg_eq hβ hb₁ hb₂ ξ hm).trans
    (mul_le_of_le_one_right (by have := hb₁.1; positivity) (by linarith [pow_pos hβ.1 (m + 1)]))
/-- Cumulative `ℓ₁`-sensitivity bound `(32)` over iterations `k = 0, …, K`. -/
theorem coupledNoise_horizon_l1_le
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i) (hβ : 0 < β i₀ ∧ β i₀ < 1) {K : ℕ} {C : ℝ}
    (hb₁ : HasBoundedIterGradients R Ctilde α β g₁ η x₀ y₀α y₀β K C)
    (hb₂ : HasBoundedIterGradients R Ctilde α β g₂ η x₀ y₀α y₀β K C)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    ∑ k : Fin (K + 1), ∑ r : Fin p,
        (|(coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k.1 i₀ - ξ k.1 i₀) r|) ≤
      2 * Real.sqrt p * C * K := by
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, coupledNoise_zero, sub_self, PiLp.zero_apply,
    abs_zero, Finset.sum_const_zero, zero_add, Fin.val_succ]
  exact (Finset.sum_le_sum fun m _ ↦ coupledNoise_step_l1_le_const R Ctilde α β η x₀ y₀α y₀β
    hg_eq hβ hb₁ hb₂ ξ m.2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
/-- Strict `ℓ₁`-sensitivity inequality `(32)` when `1 ≤ K` and `1 ≤ p`. -/
theorem coupledNoise_horizon_l1_lt
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i₀ : Fin n}
    (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i) (hβ : 0 < β i₀ ∧ β i₀ < 1) {K : ℕ} {C : ℝ}
    (hK : 1 ≤ K) (hp : 1 ≤ p)
    (hb₁ : HasBoundedIterGradients R Ctilde α β g₁ η x₀ y₀α y₀β K C)
    (hb₂ : HasBoundedIterGradients R Ctilde α β g₂ η x₀ y₀α y₀β K C)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    ∑ k : Fin (K + 1), ∑ r : Fin p,
        (|(coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k.1 i₀ - ξ k.1 i₀) r|) <
      2 * Real.sqrt p * C * K := by
  have hp_pos : (0 : ℝ) < Real.sqrt p :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hp))
  have hpos : 0 < 2 * Real.sqrt p * C := mul_pos (mul_pos two_pos hp_pos) hb₁.1
  have h0K : 0 < K := Nat.succ_le_iff.mp hK
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, coupledNoise_zero, sub_self, PiLp.zero_apply,
    abs_zero, Finset.sum_const_zero, zero_add, Fin.val_succ]
  have h0_lt : (∑ r : Fin p, (|(coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ
      ((⟨0, h0K⟩ : Fin K).1 + 1) i₀ - ξ ((⟨0, h0K⟩ : Fin K).1 + 1) i₀) r|)) <
      2 * Real.sqrt p * C :=
    (coupledNoise_step_l1_le R Ctilde α β η x₀ y₀α y₀β hg_eq hβ hb₁ hb₂ ξ h0K).trans_lt
      ((mul_lt_mul_of_pos_left (by simp [hβ.1]) hpos).trans_eq (mul_one _))
  exact (Finset.sum_lt_sum (fun (m : Fin K) _ ↦
    coupledNoise_step_l1_le_const R Ctilde α β η x₀ y₀α y₀β hg_eq hβ hb₁ hb₂ ξ m.2)
    ⟨⟨0, h0K⟩, Finset.mem_univ _, h0_lt⟩).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
end NoiseCoupling
/-! ### 3. Triangular Laplace Shift Pushforward and Theorem 2 (`\label{privacy}`) -/
section PrivacyTheorem
private lemma laplaceEuclideanMeasure_map_add_const {p : ℕ}
    (μ y : EuclideanSpace ℝ (Fin p)) (b : ℝ) :
    (InformationTheory.laplaceEuclideanMeasure μ b).map (· + y) =
      InformationTheory.laplaceEuclideanMeasure (μ + y) b := by
  rw [InformationTheory.laplaceEuclideanMeasure_def, InformationTheory.laplaceEuclideanMeasure_def,
    WithLp.ofLp_add, ← InformationTheory.laplacePiMeasure_map_add_const,
    Measure.map_map (WithLp.measurable_toLp 2 (Fin p → ℝ)) (measurable_add_const _),
    Measure.map_map (measurable_add_const y) (WithLp.measurable_toLp 2 (Fin p → ℝ))]; rfl
private lemma measurable_map_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) [SFinite μ] {f : α → β → γ}
    (hf : Measurable (Function.uncurry f)) : Measurable fun a ↦ μ.map (f a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let g : α → β → ℝ≥0∞ :=
    fun a b ↦ (Function.uncurry f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)
  have hg : Measurable (Function.uncurry g) := measurable_const.indicator (hs.preimage hf)
  have hrew : (fun a ↦ μ.map (f a) s) = fun a ↦ ∫⁻ b, g a b ∂μ := by
    ext a; have hfa : Measurable (f a) := hf.of_uncurry_left
    rw [Measure.map_apply hfa hs, ← one_mul (μ _), ← lintegral_indicator_const (hfa hs) (1 : ℝ≥0∞)]
    exact lintegral_congr fun b ↦ by by_cases hb : f a b ∈ s <;> simp [g, hb]
  rw [hrew]; exact hg.lintegral_prod_right
private lemma measure_pi_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) :
    Measure.pi μ = (Measure.pi μ).bind (fun x ↦ (μ i₀).map (Function.update x i₀)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi Set.countable_univ fun i _ ↦ hs i
  rw [Measure.bind_apply hS
    (measurable_map_comp (μ i₀) (measurable_update' (a := i₀))).aemeasurable]
  let S₀ : Set ι := {i : ι | i ≠ i₀}
  have hinner : ∀ x : ∀ i, X i, ((μ i₀).map (Function.update x i₀)) (Set.univ.pi s) =
      (S₀.pi s).indicator (fun _ ↦ μ i₀ (s i₀)) x := fun x ↦ by
    rw [Measure.map_apply (measurable_update x) hS]; by_cases hx : x ∈ S₀.pi s
    · rw [show Function.update x i₀ ⁻¹' Set.univ.pi s = s i₀ by
          ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
          exact ⟨fun h ↦ by simpa using h i₀, fun hy i ↦ if hi : i = i₀ then
            by subst hi; simpa using hy else by rw [Function.update_of_ne hi]; exact hx i hi⟩,
        Set.indicator_of_mem hx]
    · rw [show Function.update x i₀ ⁻¹' Set.univ.pi s = ∅ by
          ext y; simp only [S₀, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall] at hx ⊢
          obtain ⟨i, hi, hxi⟩ := hx; exact ⟨i, by rwa [Function.update_of_ne hi]⟩,
        measure_empty, Set.indicator_of_notMem hx]
  have hS0 : S₀.pi s = Set.univ.pi (Function.update s i₀ Set.univ) := by
    ext x; simp only [S₀, Set.mem_pi, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left]
    exact ⟨fun hx i ↦ if hi : i = i₀ then by subst hi; simp else by simpa [hi] using hx i hi,
      fun hx i hi ↦ by simpa [hi] using hx i⟩
  simp_rw [hinner]
  rw [lintegral_indicator (MeasurableSet.pi (Set.to_countable _) fun i _ ↦ hs i),
    setLIntegral_const, hS0, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (Function.update s i₀ Set.univ i))
      (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (s i)) (Finset.mem_univ i₀)]
  simp only [Function.update_self, measure_univ, one_mul]
  exact congrArg (μ i₀ (s i₀) * ·) (Finset.prod_congr rfl fun i hi ↦
    congrArg (μ i) (Function.update_of_ne (Finset.ne_of_mem_erase hi) Set.univ s))
/-- Partial triangular shift `T_m` modifying coordinates `(k, i₀)` with `k.1 < m` by `δ k ξ`. -/
def partialTriangularShift {n p K : ℕ} (i₀ : Fin n)
    (δ : Fin (K + 1) → (Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin p)) (m : ℕ)
    (ξ : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p))
    (k : Fin (K + 1)) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  if k.1 < m ∧ i = i₀ then ξ k i₀ + δ k ξ else ξ k i
private lemma measurable_horizonCoord {n p K : ℕ} (k : Fin (K + 1)) (i : Fin n) :
    Measurable fun ξ : Fin (K + 1) → StepVec n p ↦ ξ k i :=
  (measurable_pi_apply i).comp (measurable_pi_apply k)
private lemma measurable_partialTriangularShift {n p K : ℕ} (i₀ : Fin n)
    {δ : Fin (K + 1) → (Fin (K + 1) → StepVec n p) → EuclideanSpace ℝ (Fin p)}
    (hδm : ∀ k, Measurable (δ k)) (m : ℕ) : Measurable (partialTriangularShift i₀ δ m) :=
  Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ by
    dsimp only [partialTriangularShift]; split_ifs
    exacts [(measurable_horizonCoord k i₀).add (hδm k), measurable_horizonCoord k i]
private lemma partialTriangularShift_succ_eq_comp {n p K : ℕ} (i₀ : Fin n)
    {δ : Fin (K + 1) → (Fin (K + 1) → StepVec n p) → EuclideanSpace ℝ (Fin p)}
    (hδ_causal : ∀ (k : Fin (K + 1)) ξ₁ ξ₂,
      (∀ t : Fin (K + 1), t.1 < k.1 → ξ₁ t = ξ₂ t) → δ k ξ₁ = δ k ξ₂)
    {m : ℕ} (hm : m < K + 1) (ξ : Fin (K + 1) → StepVec n p) (w : StepVec n p) :
    let km : Fin (K + 1) := ⟨m, hm⟩
    partialTriangularShift i₀ δ (m + 1) (Function.update ξ km w) =
      partialTriangularShift i₀ δ m
        (Function.update ξ km (Function.update w i₀ (w i₀ + δ km ξ))) := by
  dsimp only; set km : Fin (K + 1) := ⟨m, hm⟩; funext k i
  rcases eq_or_ne k km with hkm | hk
  · rw [hkm]; have hδeq : δ km (Function.update ξ km w) = δ km ξ := hδ_causal km _ _ fun t ht ↦
      Function.update_of_ne (fun h ↦ Nat.ne_of_lt ht (congrArg Fin.val h)) w ξ
    by_cases hi : i = i₀ <;> simp [partialTriangularShift, km, hi, hδeq]
  · have hiff : k.1 < m + 1 ↔ k.1 < m :=
      Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left fun h ↦ hk (Fin.ext h))
    simp only [partialTriangularShift, Function.update_of_ne hk, hiff]
    by_cases hcond : k.1 < m ∧ i = i₀
    · have hδeq : δ k (Function.update ξ km w) =
          δ k (Function.update ξ km (Function.update w i₀ (w i₀ + δ km ξ))) :=
        hδ_causal k _ _ fun t ht ↦ by
          have hne : t ≠ km := fun h ↦ by have : t.1 = m := congrArg Fin.val h; omega
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
      simp [hcond, hδeq]
    · simp [hcond]
private lemma isApproxIndistinguishable_noiseStepMeasure_update {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (i₀ : Fin n) (v : EuclideanSpace ℝ (Fin p))
    {bound : ℝ} (hv : ∑ r : Fin p, |v r| ≤ bound) :
    InformationTheory.IsApproxIndistinguishable (bound / θ i₀) 0
      ((noiseStepMeasure (p := p) θ).map fun w ↦ Function.update w i₀ (w i₀ + v))
      (noiseStepMeasure (p := p) θ) := by
  let S := noiseStepMeasure (p := p) θ
  let L₀ := InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ i₀)
  let Lδ := InformationTheory.laplaceEuclideanMeasure v (θ i₀)
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have _ : ∀ i : Fin n, IsProbabilityMeasure (InformationTheory.laplaceEuclideanMeasure
      (0 : EuclideanSpace ℝ (Fin p)) (θ i)) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ i) 0
  let φ : StepVec n p → StepVec n p := fun w ↦ Function.update w i₀ (w i₀ + v)
  have hφ_meas : Measurable φ := (measurable_update' (a := i₀)).comp
    (measurable_id.prodMk ((measurable_pi_apply i₀).add measurable_const))
  have hsplitS : S = S.bind (fun w ↦ L₀.map (Function.update w i₀)) :=
    measure_pi_split_coord (fun i : Fin n ↦ InformationTheory.laplaceEuclideanMeasure 0 (θ i)) i₀
  have hupdS_meas : Measurable (fun w : StepVec n p ↦ L₀.map (Function.update w i₀)) :=
    measurable_map_comp L₀ (measurable_update' (a := i₀))
  have hS_map : S.map φ = S.bind (fun w ↦ Lδ.map (Function.update w i₀)) := by
    conv_lhs => rw [hsplitS]
    rw [Measure.map_bind hupdS_meas.aemeasurable hφ_meas.aemeasurable]
    refine Measure.bind_congr_right (ae_of_all S fun w ↦ ?_); dsimp only
    have hcomp_upd : φ ∘ Function.update w i₀ = Function.update w i₀ ∘ (· + v) := by
      funext z i; by_cases hi : i = i₀ <;> simp [φ, hi]
    rw [Measure.map_map hφ_meas (measurable_update w), hcomp_upd,
      ← Measure.map_map (measurable_update w) (measurable_add_const v),
      laplaceEuclideanMeasure_map_add_const, zero_add]
  change InformationTheory.IsApproxIndistinguishable (bound / θ i₀) 0 (S.map φ) S
  conv_lhs => rw [hS_map]
  conv_rhs => rw [hsplitS]
  refine InformationTheory.IsApproxIndistinguishable.bind_of_isProbabilityMeasure
    (measurable_map_comp Lδ (measurable_update' (a := i₀))).aemeasurable hupdS_meas.aemeasurable
    (ae_of_all S fun w ↦ by
      have _ := InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ i₀) v
      exact (Measure.isProbabilityMeasure_map_iff (measurable_update w).aemeasurable).mpr
        inferInstance)
    (ae_of_all S fun w ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_update w).aemeasurable).mpr inferInstance)
    (ae_of_all S fun w ↦ ?_)
  have hlap := InformationTheory.isApproxIndistinguishable_laplaceEuclideanMeasure (hθ i₀) v 0
  simp only [PiLp.zero_apply, sub_zero] at hlap
  exact (hlap.mono (div_le_div_of_nonneg_right hv (hθ i₀).le) le_rfl).map (measurable_update w)
/-- Inductive composition along `m ≤ K + 1` for causal single-agent triangular Laplace shifts. -/
theorem isApproxIndistinguishable_partialTriangularShift {n p K : ℕ}
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) (i₀ : Fin n)
    {δ : Fin (K + 1) → (Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin p)} (hδm : ∀ k, Measurable (δ k))
    (hδ_causal : ∀ (k : Fin (K + 1)) ξ₁ ξ₂,
      (∀ t : Fin (K + 1), t.1 < k.1 → ξ₁ t = ξ₂ t) → δ k ξ₁ = δ k ξ₂)
    {d : Fin (K + 1) → ℝ} (hd : ∀ (k : Fin (K + 1)) ξ, ∑ r : Fin p, (|(δ k ξ) r|) ≤ d k) :
    ∀ m : ℕ, m ≤ K + 1 → InformationTheory.IsApproxIndistinguishable
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) ↦ k.1 < m), d k) / θ i₀) 0
      ((noiseHorizonMeasure (p := p) θ K).map (partialTriangularShift i₀ δ m))
      (noiseHorizonMeasure (p := p) θ K)
  | 0, _ => by
    have _ := isProbabilityMeasure_noiseHorizonMeasure (p := p) hθ K
    rw [show partialTriangularShift i₀ δ 0 = id by funext ξ k i; simp [partialTriangularShift],
      Measure.map_id, show Finset.univ.filter (fun k : Fin (K + 1) ↦ k.1 < 0) = ∅ by ext k; simp,
      Finset.sum_empty, zero_div]
    exact InformationTheory.isApproxIndistinguishable_zero_zero_refl _
  | m + 1, hm => by
    have hm_lt : m < K + 1 := Nat.lt_of_succ_le hm
    set km : Fin (K + 1) := ⟨m, hm_lt⟩
    let P := noiseHorizonMeasure (p := p) θ K; let S := noiseStepMeasure (p := p) θ
    have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
    have _ := isProbabilityMeasure_noiseHorizonMeasure (p := p) hθ K
    have ih := isApproxIndistinguishable_partialTriangularShift hθ i₀ hδm hδ_causal hd m hm_lt.le
    have hsplitP : P = P.bind (fun ξ ↦ S.map (Function.update ξ km)) :=
      measure_pi_split_coord (fun _ : Fin (K + 1) ↦ S) km
    have hTm := measurable_partialTriangularShift i₀ hδm m
    have hTm1 := measurable_partialTriangularShift i₀ hδm (m + 1)
    have hupd_meas : Measurable (fun ξ : Fin (K + 1) → StepVec n p ↦
        S.map (Function.update ξ km)) := measurable_map_comp S (measurable_update' (a := km))
    have hmap : ∀ r (hTr : Measurable (partialTriangularShift i₀ δ r)),
        P.map (partialTriangularShift i₀ δ r) = P.bind (fun ξ ↦ S.map fun w ↦
          partialTriangularShift i₀ δ r (Function.update ξ km w)) := fun r hTr ↦ by
      conv_lhs => rw [hsplitP]
      rw [Measure.map_bind hupd_meas.aemeasurable hTr.aemeasurable]
      exact Measure.bind_congr_right (ae_of_all P fun ξ ↦ by
        dsimp only; rw [Measure.map_map hTr (measurable_update ξ)]; rfl)
    have hk_meas : ∀ r (hTr : Measurable (partialTriangularShift i₀ δ r)),
        Measurable (fun ξ : Fin (K + 1) → StepVec n p ↦
          S.map fun w ↦ partialTriangularShift i₀ δ r (Function.update ξ km w)) :=
      fun _ hTr ↦ measurable_map_comp S (hTr.comp (measurable_update' (a := km)))
    have hstep : InformationTheory.IsApproxIndistinguishable (d km / θ i₀) 0
        (P.map (partialTriangularShift i₀ δ (m + 1)))
        (P.map (partialTriangularShift i₀ δ m)) := by
      rw [hmap (m + 1) hTm1, hmap m hTm]
      refine InformationTheory.IsApproxIndistinguishable.bind_of_isProbabilityMeasure
        (hk_meas _ hTm1).aemeasurable (hk_meas _ hTm).aemeasurable
        (ae_of_all P fun ξ ↦ (Measure.isProbabilityMeasure_map_iff
          (hTm1.comp (measurable_update ξ)).aemeasurable).mpr inferInstance)
        (ae_of_all P fun ξ ↦ (Measure.isProbabilityMeasure_map_iff
          (hTm.comp (measurable_update ξ)).aemeasurable).mpr inferInstance)
        (ae_of_all P fun ξ ↦ ?_)
      let φ : StepVec n p → StepVec n p := fun w ↦ Function.update w i₀ (w i₀ + δ km ξ)
      have hφ_meas : Measurable φ := (measurable_update' (a := i₀)).comp
        (measurable_id.prodMk ((measurable_pi_apply i₀).add measurable_const))
      rw [show (fun w ↦ partialTriangularShift i₀ δ (m + 1) (Function.update ξ km w)) =
          (partialTriangularShift i₀ δ m ∘ Function.update ξ km) ∘ φ from
          funext fun w ↦ partialTriangularShift_succ_eq_comp i₀ hδ_causal hm_lt ξ w,
        ← Measure.map_map (hTm.comp (measurable_update ξ)) hφ_meas]
      exact (isApproxIndistinguishable_noiseStepMeasure_update hθ i₀ (δ km ξ) (hd km ξ)).map
        (hTm.comp (measurable_update ξ))
    have hfilt_succ : Finset.univ.filter (fun k : Fin (K + 1) ↦ k.1 < m + 1) =
        insert km (Finset.univ.filter (fun k : Fin (K + 1) ↦ k.1 < m)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Nat.lt_succ_iff_lt_or_eq, km, Fin.ext_iff]; tauto
    rw [hfilt_succ, Finset.sum_insert (by simp [km]), add_div]; exact hstep.trans_zero ih
/-- Zero-padded extension of a finite-horizon noise array `Fin (K + 1) → StepVec` to `ℕ`. -/
def extendHorizonNoise {n p K : ℕ} (ξ : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p))
    (k : ℕ) : Fin n → EuclideanSpace ℝ (Fin p) :=
  if hk : k ≤ K then ξ ⟨k, Nat.lt_succ_of_le hk⟩ else 0

theorem extendHorizonNoise_def {n p K : ℕ} (ξ : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p))
    (k : ℕ) :
    extendHorizonNoise ξ k = if hk : k ≤ K then ξ ⟨k, Nat.lt_succ_of_le hk⟩ else 0 := rfl
private lemma measurable_extendHorizonNoise {n p K : ℕ} :
    Measurable (extendHorizonNoise (n := n) (p := p) (K := K)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_; dsimp only [extendHorizonNoise]; split_ifs with hk
  exacts [measurable_pi_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (K + 1)), measurable_const]

variable {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
  (η : ℝ) (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
private lemma measurable_sdPushPullTraj
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ i : Fin n, Measurable (g i)) (k : ℕ) :
    Measurable fun ξ : ℕ → StepVec n p ↦ sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k := by
  let tr := sdPushPullTraj (p := p) R Ctilde α β g η x₀ y₀α y₀β
  induction k with | zero => exact measurable_const | succ k ih =>
    have hx := measurable_fst.comp ih; have hyα := measurable_fst.comp (measurable_snd.comp ih)
    have hyβ := measurable_snd.comp (measurable_snd.comp ih)
    have hyαNext : Measurable fun ξ ↦ (tr ξ (k + 1)).2.1 := Measurable.of_eval fun i ↦ by
      simp only [tr, sdPushPullTraj_succ, sdPushPullStep_eq]
      exact ((Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp hyα).const_smul (Ctilde i j)).add
        (((measurable_pi_apply i).comp hyβ).const_smul (1 - β i))).add
        ((measurable_pi_apply i).comp (measurable_pi_apply k))
    have hyβNext : Measurable fun ξ ↦ (tr ξ (k + 1)).2.2 := Measurable.of_eval fun i ↦ by
      simp only [tr, sdPushPullTraj_succ, sdPushPullStep_eq]
      exact ((((measurable_pi_apply i).comp hyα).const_smul (α i)).add
        (((measurable_pi_apply i).comp hyβ).const_smul (β i))).add
        ((hg i).comp ((measurable_pi_apply i).comp hx))
    have hxNext : Measurable fun ξ ↦ (tr ξ (k + 1)).1 := Measurable.of_eval fun i ↦ by
      simp only [tr, sdPushPullTraj_succ, sdPushPullStep_eq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ (((measurable_pi_apply j).comp hx).sub
        ((((measurable_pi_apply j).comp hyαNext).sub
          ((measurable_pi_apply j).comp hyα)).const_smul η)).const_smul (R i j)
    exact hxNext.prodMk (hyαNext.prodMk hyβNext)
private lemma measurable_observationSeq_extend
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ i : Fin n, Measurable (g i)) (K : ℕ) :
    Measurable fun ξ : Fin (K + 1) → StepVec n p ↦
      observationSeq R Ctilde α β g η x₀ y₀α y₀β (extendHorizonNoise ξ) K := by
  refine Measurable.of_eval fun k ↦ measurable_stepObservation_iff.mpr ?_
  have hext : Measurable (extendHorizonNoise (n := n) (p := p) (K := K)) :=
    measurable_extendHorizonNoise
  have h0 := (measurable_sdPushPullTraj R Ctilde α β η x₀ y₀α y₀β hg k.1).comp hext
  have h1 := (measurable_sdPushPullTraj R Ctilde α β η x₀ y₀α y₀β hg (k.1 + 1)).comp hext
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_)
    (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_)
  · simp only [observationSeq_apply, stepObservationOf]
    exact ((measurable_pi_apply i).comp (measurable_fst.comp h0)).sub
      ((((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp h1))).sub
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp h0)))).const_smul η)
  · simp only [observationSeq_apply, stepObservationOf]
    exact ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp h0))).const_smul (Ctilde j i)
private lemma measurable_coupledNoise
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg₁ : ∀ i : Fin n, Measurable (g₁ i)) (hg₂ : ∀ i : Fin n, Measurable (g₂ i))
    (i₀ : Fin n) (k : ℕ) :
    Measurable fun ξ : ℕ → StepVec n p ↦
      coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ ξ k := by
  let tr := sdPushPullTraj (p := p) R Ctilde α β
  let cn := coupledNoise (p := p) R Ctilde α β η x₀ y₀α y₀β
  induction k using Nat.strong_induction_on with | ind k ih =>
    cases k with | zero => exact measurable_pi_apply 0 | succ k =>
      refine Measurable.of_eval fun i ↦ ?_; by_cases hi : i = i₀
      · subst hi
        have hrew : (fun ξ : ℕ → StepVec n p ↦ cn g₁ g₂ i ξ (k + 1) i) = fun ξ ↦ ξ (k + 1) i +
            (1 - β i) • ((tr g₁ η x₀ y₀α y₀β ξ (k + 1)).2.2 i -
              (tr g₂ η x₀ y₀α y₀β (fun t ↦ if ht : t ≤ k then cn g₁ g₂ i ξ t else 0)
                (k + 1)).2.2 i) := by
          funext ξ; dsimp only [cn, tr]; rw [coupledNoise_succ_self]; congr 2
          exact congrArg (fun q : StepVec n p × StepVec n p × StepVec n p ↦
            (sdPushPullTraj R Ctilde α β g₁ η x₀ y₀α y₀β ξ (k + 1)).2.2 i - q.2.2 i)
            (sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₂ fun t ht ↦ by
              simp [Nat.lt_succ_iff.mp ht])
        have htrunc : Measurable fun ξ : ℕ → StepVec n p ↦ fun t : ℕ ↦
            if ht : t ≤ k then cn g₁ g₂ i ξ t else 0 := by
          refine Measurable.of_eval fun t ↦ ?_
          by_cases htk : t ≤ k
          · simp only [htk, ↓reduceDIte]; exact ih t (Nat.lt_succ_of_le htk)
          · simp only [htk, ↓reduceDIte]; exact measurable_const
        have hy1 := (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp
          (measurable_sdPushPullTraj R Ctilde α β η x₀ y₀α y₀β hg₁ (k + 1))))
        have hy2 := (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp
          ((measurable_sdPushPullTraj R Ctilde α β η x₀ y₀α y₀β hg₂ (k + 1)).comp htrunc)))
        have hxi : Measurable fun ξ : ℕ → StepVec n p ↦ ξ (k + 1) i :=
          (measurable_pi_apply i).comp (measurable_pi_apply (k + 1))
        rw [hrew]; exact hxi.add ((hy1.sub hy2).const_smul (1 - β i))
      · simp_rw [coupledNoise_of_ne R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ _ (k + 1) hi]
        exact (measurable_pi_apply i).comp (measurable_pi_apply (k + 1))

/-- Theorem 2 (Section `\label{privacy}`, agent-specific version): for adjacent cost-gradient
families differing at `i₀`, under Assumption 4 (`C > 0`), `0 < β i₀ < 1`, `0 < θ i`, and
`θ i₀ > 2 * Real.sqrt p * C * K / ε`, the horizon-`K` observation laws are `(ε, 0)`-close. -/
theorem sdPushPull_indistinguishable_of_adjacent_at
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg₁ : ∀ i : Fin n, Measurable (g₁ i)) (hg₂ : ∀ i : Fin n, Measurable (g₂ i))
    {i₀ : Fin n} (hg_eq : ∀ i : Fin n, i ≠ i₀ → g₁ i = g₂ i)
    (hβ : 0 < β i₀ ∧ β i₀ < 1) {K : ℕ} {C : ℝ}
    (hb₁ : HasBoundedIterGradients R Ctilde α β g₁ η x₀ y₀α y₀β K C)
    (hb₂ : HasBoundedIterGradients R Ctilde α β g₂ η x₀ y₀α y₀β K C)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    {ε : ℝ} (hε : 0 < ε) (hθi₀ : θ i₀ > 2 * Real.sqrt p * C * K / ε) :
    InformationTheory.IsApproxIndistinguishable ε 0
      ((noiseHorizonMeasure (p := p) θ K).map
        (fun ξ ↦ observationSeq R Ctilde α β g₁ η x₀ y₀α y₀β (extendHorizonNoise ξ) K))
      ((noiseHorizonMeasure (p := p) θ K).map
        (fun ξ ↦ observationSeq R Ctilde α β g₂ η x₀ y₀α y₀β (extendHorizonNoise ξ) K)) := by
  let cn := coupledNoise (p := p) R Ctilde α β η x₀ y₀α y₀β
  let δ : Fin (K + 1) → (Fin (K + 1) → StepVec n p) → EuclideanSpace ℝ (Fin p) :=
    fun k ξ ↦ cn g₁ g₂ i₀ (extendHorizonNoise ξ) k.1 i₀ - ξ k i₀
  let d : Fin (K + 1) → ℝ := fun k ↦ match k.1 with
    | 0 => 0 | m + 1 => (2 * Real.sqrt p * C) * (1 - (β i₀) ^ (m + 1))
  have hδm : ∀ k : Fin (K + 1), Measurable (δ k) := fun k ↦ (((measurable_pi_apply i₀).comp
    (measurable_coupledNoise R Ctilde α β η x₀ y₀α y₀β hg₁ hg₂ i₀ k.1)).comp
    measurable_extendHorizonNoise).sub (measurable_horizonCoord k i₀)
  have hδ_causal : ∀ (k : Fin (K + 1)) ξ₁ ξ₂,
      (∀ t : Fin (K + 1), t.1 < k.1 → ξ₁ t = ξ₂ t) → δ k ξ₁ = δ k ξ₂ := by
    intro k ξ₁ ξ₂ hpre; obtain ⟨hk_val, hk_lt⟩ := k
    cases hk_val with | zero => simp [δ, cn, extendHorizonNoise, coupledNoise_zero] | succ m =>
      have hmK : m + 1 ≤ K := Nat.lt_succ_iff.mp hk_lt
      have hext : ∀ t ≤ m, extendHorizonNoise ξ₁ t = extendHorizonNoise ξ₂ t := fun t ht ↦ by
        have htK : t ≤ K := ht.trans (Nat.le_of_succ_le hmK); simp only [extendHorizonNoise, htK,
          ↓reduceDIte]; exact hpre ⟨t, Nat.lt_succ_of_le htK⟩ (Nat.lt_succ_of_le ht)
      dsimp only [δ, cn]
      rw [show ξ₁ ⟨m + 1, hk_lt⟩ = extendHorizonNoise ξ₁ (m + 1) by simp [extendHorizonNoise, hmK],
        show ξ₂ ⟨m + 1, hk_lt⟩ = extendHorizonNoise ξ₂ (m + 1) by simp [extendHorizonNoise, hmK],
        coupledNoise_succ_self, coupledNoise_succ_self, add_sub_cancel_left, add_sub_cancel_left,
        sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₁ (ξ₁ := extendHorizonNoise ξ₁)
          (ξ₂ := extendHorizonNoise ξ₂) (m := m + 1) fun t ht ↦ hext t (Nat.lt_succ_iff.mp ht),
        sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₂ (m := m + 1) fun t ht ↦
          coupledNoise_congr R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ fun s hs ↦
            hext s (hs.trans (Nat.lt_succ_iff.mp ht))]
  have hd_bound : ∀ (k : Fin (K + 1)) ξ, ∑ r : Fin p, (|(δ k ξ) r|) ≤ d k := by
    intro k ξ; obtain ⟨hk_val, hk_lt⟩ := k
    cases hk_val with | zero => simp [δ, d, cn, extendHorizonNoise, coupledNoise_zero] | succ m =>
      dsimp only [δ, d, cn]; rw [show ξ ⟨m + 1, hk_lt⟩ = extendHorizonNoise ξ (m + 1) by
        simp [extendHorizonNoise, Nat.lt_succ_iff.mp hk_lt]]
      exact coupledNoise_step_l1_le R Ctilde α β η x₀ y₀α y₀β hg_eq hβ hb₁ hb₂
        (extendHorizonNoise ξ) (Nat.succ_lt_succ_iff.mp hk_lt)
  have hT_eq : ∀ ξ : Fin (K + 1) → StepVec n p, partialTriangularShift i₀ δ (K + 1) ξ =
      fun k : Fin (K + 1) ↦ cn g₁ g₂ i₀ (extendHorizonNoise ξ) k.1 := by
    intro ξ; funext k i; by_cases hi : i = i₀
    · subst hi; simp [partialTriangularShift, k.2, δ]
    · simp [partialTriangularShift, hi, cn, extendHorizonNoise, Nat.lt_succ_iff.mp k.2]
  have hobs_comp : (fun ξ ↦ observationSeq R Ctilde α β g₁ η x₀ y₀α y₀β (extendHorizonNoise ξ) K) =
      (fun ξ ↦ observationSeq R Ctilde α β g₂ η x₀ y₀α y₀β (extendHorizonNoise ξ) K) ∘
        partialTriangularShift i₀ δ (K + 1) := by
    funext ξ; rw [coupledNoise_observationSeq_eq R Ctilde α β η x₀ y₀α y₀β hg_eq]; ext k i r
    all_goals
      have hkK : k.1 ≤ K := Nat.lt_succ_iff.mp k.2
      have hc : ∀ m ≤ K + 1, sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β
            (coupledNoise R Ctilde α β η x₀ y₀α y₀β g₁ g₂ i₀ (extendHorizonNoise ξ)) m =
          sdPushPullTraj R Ctilde α β g₂ η x₀ y₀α y₀β
            (extendHorizonNoise (partialTriangularShift i₀ δ (K + 1) ξ)) m :=
        fun m hm ↦ sdPushPullTraj_congr R Ctilde α β η x₀ y₀α y₀β g₂ fun t ht ↦ by
          rw [hT_eq]; dsimp only [cn]
          simp [extendHorizonNoise, Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le ht hm)]
    · simp only [Function.comp_apply, observationSeq_apply, stepObservationOf,
        hc k.1 (hkK.trans (Nat.le_succ K)), hc (k.1 + 1) (Nat.succ_le_succ hkK)]
    · simp only [Function.comp_apply, observationSeq_apply, stepObservationOf,
        hc k.1 (hkK.trans (Nat.le_succ K))]
  have hobs2_meas := measurable_observationSeq_extend R Ctilde α β η x₀ y₀α y₀β hg₂ K
  have hpost := (isApproxIndistinguishable_partialTriangularShift hθ i₀ hδm hδ_causal hd_bound
    (K + 1) le_rfl).map hobs2_meas
  rw [Measure.map_map hobs2_meas (measurable_partialTriangularShift i₀ hδm (K + 1)),
    ← hobs_comp] at hpost
  have hsum_d : ∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) ↦ k.1 < K + 1), d k ≤
      2 * Real.sqrt p * C * K := by
    rw [Finset.filter_true_of_mem fun k _ ↦ k.2, Fin.sum_univ_succ]
    change 0 + ∑ m : Fin K, d m.succ ≤ _; rw [zero_add]
    exact (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (by have := hb₁.1; positivity)
      (by linarith [pow_pos hβ.1 (m.1 + 1)])).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
  exact hpost.mono ((div_le_div_of_nonneg_right hsum_d (hθ i₀).le).trans
    ((div_le_iff₀ (hθ i₀)).mpr (by linarith [(div_lt_iff₀ hε).mp hθi₀]))) le_rfl

/-- Theorem 2 (Section `\label{privacy}`): under Assumption 4 (`C > 0`), `0 < β i < 1`, `0 < θ i`,
and `θ i > 2 * Real.sqrt p * C * K / ε i` (`ε i > 0`) for every agent `i`, `SD-Push-Pull`
satisfies agent-wise `ε i`-differential privacy over horizon `K`. -/
theorem sdPushPull_differentiallyPrivate
    (hβ : ∀ i : Fin n, 0 < β i ∧ β i < 1)
    {K : ℕ} {C : ℝ} {θ ε : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) (hε : ∀ i : Fin n, 0 < ε i)
    (hθ_bound : ∀ i : Fin n, θ i > 2 * Real.sqrt p * C * K / ε i)
    {f₁ f₂ : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg₁ : ∀ i : Fin n, Measurable (g₁ i)) (hg₂ : ∀ i : Fin n, Measurable (g₂ i))
    (hb₁ : HasBoundedIterGradients R Ctilde α β g₁ η x₀ y₀α y₀β K C)
    (hb₂ : HasBoundedIterGradients R Ctilde α β g₂ η x₀ y₀α y₀β K C)
    (hadj : AdjacentCostSets f₁ f₂ g₁ g₂) :
    ∃ i₀ : Fin n,
      (∀ i : Fin n, i ≠ i₀ → f₁ i = f₂ i ∧ g₁ i = g₂ i) ∧
      (f₁ i₀ ≠ f₂ i₀ ∨ g₁ i₀ ≠ g₂ i₀) ∧
      InformationTheory.IsApproxIndistinguishable (ε i₀) 0
        ((noiseHorizonMeasure (p := p) θ K).map
          (fun ξ ↦ observationSeq R Ctilde α β g₁ η x₀ y₀α y₀β (extendHorizonNoise ξ) K))
        ((noiseHorizonMeasure (p := p) θ K).map
          (fun ξ ↦ observationSeq R Ctilde α β g₂ η x₀ y₀α y₀β (extendHorizonNoise ξ) K)) ∧
      ∀ O : Set (Fin (K + 1) → StepObservation n p), MeasurableSet O →
        ((noiseHorizonMeasure (p := p) θ K).map
          (fun ξ ↦ observationSeq R Ctilde α β g₁ η x₀ y₀α y₀β (extendHorizonNoise ξ) K)).real O ≤
          Real.exp (ε i₀) * ((noiseHorizonMeasure (p := p) θ K).map
            (fun ξ ↦ observationSeq R Ctilde α β g₂ η x₀ y₀α y₀β
              (extendHorizonNoise ξ) K)).real O := by
  obtain ⟨i₀, heq, hne⟩ := hadj
  have hind := sdPushPull_indistinguishable_of_adjacent_at R Ctilde α β η x₀ y₀α y₀β hg₁ hg₂
    (fun i hi ↦ (heq i hi).2) (hβ i₀) hb₁ hb₂ hθ (hε i₀) (hθ_bound i₀)
  exact ⟨i₀, heq, hne, hind, fun O hO ↦ by simpa using (hind.approxIndistinguishableReal hO).1⟩

end PrivacyTheorem
end Papers.arxiv_2107_04370
