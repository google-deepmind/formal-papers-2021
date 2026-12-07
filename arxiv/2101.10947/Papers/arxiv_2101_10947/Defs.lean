module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.Conditional

/-!
# Dynamic Monetary Risk Measures, Utility Functions, and Least Squares Monte Carlo Setup

This module formalizes the mathematical setup and Least Squares Monte Carlo (LSM) approximation
framework from Section 2 (Section 2 and Section 2.1) of Hampus
Engsner, *Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions*
(`arXiv:2101.10947v2`):

1. **Conditional $L^2$-norm and square-integrable adapted processes**: the
   $\mathcal{H}_0$-conditional $L^2$-seminorm `condL2Norm`
   ($\|Z\|_2 := \mathbb{E}[|Z|^2 \mid \mathcal{H}_0]^{1/2}$), square integrability predicate
   `InCondL2`, and basic algebraic/norm bounds.
2. **Dynamic monetary risk measures and utility functions**: `IsDynamicMonetaryRiskMeasure`
   (Definition 1), `IsDynamicMonetaryUtility` (Definition 2), sign-negation
   duality `IsDynamicMonetaryUtility.of_riskMeasure`, conditional law invariance
   `IsCondLawInvariant` (Definition 3), Cost-of-Capital dynamic utility mappings
   `costOfCapitalUtility`, and the backwards-recursive $\phi$-value process `timePhiValue`
   (Definition 4).
3. **LSM approximation spaces, projections, and estimators**: $L^2$-continuity `IsL2Continuous`
   (Definition 5), finite-dimensional basis feature vectors `basisVec`, linear
   approximation subspaces `approxSubspace` ($\mathcal{B}_{t,N}$), population normal-equation
   coefficients `idealBeta` and orthogonal projection `idealProjection` ($P_{\mathcal{B}_{t,N}}$),
   sample design matrices `sampleDesignMatrix` ($\mathbf{\Phi}^{(M)}_{t,N}$), OLS coefficients
   `sampleOlsBeta` ($\widehat{\beta}^{(M)}_{t,N,Z_t}$), empirical projection `sampleProjection`
   ($P^{(M)}_{\mathcal{B}_{t,N}}$), idealized LSM estimator `idealLsmValue`
   ($\widehat{V}_{N,t}(L)$), and sample LSM estimator `lsmValue` ($\widehat{V}^{(M)}_{N,t}(L)$).

## Main declarations

* `Papers.arxiv_2101_10947.InCondL2`, `Papers.arxiv_2101_10947.condL2Norm`
* `Papers.arxiv_2101_10947.IsDynamicMonetaryRiskMeasure`,
  `Papers.arxiv_2101_10947.IsDynamicMonetaryUtility`,
  `Papers.arxiv_2101_10947.IsCondLawInvariant`,
  `Papers.arxiv_2101_10947.costOfCapitalUtility`,
  `Papers.arxiv_2101_10947.timePhiValue`
* `Papers.arxiv_2101_10947.IsL2Continuous`,
  `Papers.arxiv_2101_10947.basisVec`, `Papers.arxiv_2101_10947.approxSubspace`,
  `Papers.arxiv_2101_10947.idealGramMatrix`, `Papers.arxiv_2101_10947.idealBeta`,
  `Papers.arxiv_2101_10947.idealProjection`, `Papers.arxiv_2101_10947.sampleDesignMatrix`,
  `Papers.arxiv_2101_10947.sampleOlsBeta`, `Papers.arxiv_2101_10947.sampleProjection`,
  `Papers.arxiv_2101_10947.idealLsmValue`, `Papers.arxiv_2101_10947.lsmValue`

## Source correspondence

Source file: `HampusEngsner_20210412.tex` (`arXiv:2101.10947v2`):

* Section 2: `InCondL2`, `condL2Norm`, `condL2Norm_nonneg`, `sq_condL2Norm_ae_eq`,
  `integral_sq_condL2Norm_eq`.
* Definition 1: `IsDynamicMonetaryRiskMeasure`, `isDynamicMonetaryRiskMeasure_iff`.
* Definition 2: `IsDynamicMonetaryUtility`, `isDynamicMonetaryUtility_iff`,
  `IsDynamicMonetaryUtility.of_riskMeasure`.
* Definition 3: `IsCondLawInvariant`, `isCondLawInvariant_iff`.
* Definition 4: `timePhiValue`, `timePhiValue_terminal`, `timePhiValue_step`.
* Section 2.1: `basisVec`, `approxSubspace`, `idealGramMatrix`, `idealBeta`,
  `idealProjection`, `sampleDesignMatrix`, `sampleOlsBeta`, `sampleProjection`,
  `idealLsmValue`, `lsmValue`.
* Definition 5: `IsL2Continuous`, `isL2Continuous_iff`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2101_10947

/-! ### Conditional $L^2$-spaces and $\mathcal{H}_0$-conditional $L^2$-norm -/

section CondL2

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Membership in $L^2(\mathcal{G})$ on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$:
almost-everywhere $\mathcal{G}$-strong measurability together with `MemLp Z 2 P`. -/
@[expose] def InCondL2 (P : Measure Ω) (mG : MeasurableSpace Ω) (Z : Ω → ℝ) : Prop :=
  AEStronglyMeasurable[mG] Z P ∧ MemLp Z 2 P

/-- Definitional equality for `InCondL2`. -/
lemma inCondL2_def (P : Measure Ω) (mG : MeasurableSpace Ω) (Z : Ω → ℝ) :
    InCondL2 P mG Z = (AEStronglyMeasurable[mG] Z P ∧ MemLp Z 2 P) := rfl

/-- Equivalence characterization of `InCondL2`. -/
lemma inCondL2_iff {P : Measure Ω} {mG : MeasurableSpace Ω} {Z : Ω → ℝ} :
    InCondL2 P mG Z ↔ AEStronglyMeasurable[mG] Z P ∧ MemLp Z 2 P := Iff.rfl

/-- Zero belongs to $L^2(\mathcal{G})$. -/
lemma inCondL2_zero (P : Measure Ω) (mG : MeasurableSpace Ω) :
    InCondL2 P mG 0 :=
  ⟨aestronglyMeasurable_zero, MemLp.zero⟩

/-- $L^2(\mathcal{G})$ is closed under addition. -/
lemma InCondL2.add {P : Measure Ω} {mG : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : InCondL2 P mG X) (hY : InCondL2 P mG Y) : InCondL2 P mG (X + Y) :=
  ⟨hX.1.add hY.1, hX.2.add hY.2⟩

/-- $L^2(\mathcal{G})$ is closed under negation. -/
lemma InCondL2.neg {P : Measure Ω} {mG : MeasurableSpace Ω} {X : Ω → ℝ}
    (hX : InCondL2 P mG X) : InCondL2 P mG (-X) :=
  ⟨hX.1.neg, hX.2.neg⟩

/-- $L^2(\mathcal{G})$ is closed under subtraction. -/
lemma InCondL2.sub {P : Measure Ω} {mG : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : InCondL2 P mG X) (hY : InCondL2 P mG Y) : InCondL2 P mG (X - Y) :=
  ⟨hX.1.sub hY.1, hX.2.sub hY.2⟩

/-- $L^2(\mathcal{G})$ is closed under constant scalar multiplication. -/
lemma InCondL2.const_smul {P : Measure Ω} {mG : MeasurableSpace Ω} {X : Ω → ℝ}
    (hX : InCondL2 P mG X) (c : ℝ) : InCondL2 P mG (c • X) :=
  ⟨hX.1.const_smul c, hX.2.const_smul c⟩

/-- Monotonicity of $L^2(\mathcal{G})$ under sub-$\sigma$-algebra inclusion. -/
lemma InCondL2.mono_measurableSpace {P : Measure Ω} {m1 m2 : MeasurableSpace Ω}
    (hm : m1 ≤ m2) {X : Ω → ℝ} (hX : InCondL2 P m1 X) : InCondL2 P m2 X :=
  ⟨hX.1.mono hm, hX.2⟩

/-- Conditional $L^2$-norm $\|Z\|_2 := \mathbb{E}[|Z|^2 \mid \mathcal{H}_0]^{1/2}$ relative to a
sub-$\sigma$-algebra `mH0`. -/
@[expose]
noncomputable def condL2Norm (P : Measure Ω) (mH0 : MeasurableSpace Ω) (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (P[fun ω' ↦ (Z ω') ^ 2 | mH0] ω)

/-- Definitional equality for `condL2Norm`. -/
lemma condL2Norm_def (P : Measure Ω) (mH0 : MeasurableSpace Ω) (Z : Ω → ℝ) :
    condL2Norm P mH0 Z = fun ω ↦ Real.sqrt (P[fun ω' ↦ (Z ω') ^ 2 | mH0] ω) := rfl

/-- Pointwise evaluation of `condL2Norm`. -/
lemma condL2Norm_apply (P : Measure Ω) (mH0 : MeasurableSpace Ω) (Z : Ω → ℝ) (ω : Ω) :
    condL2Norm P mH0 Z ω = Real.sqrt (P[fun ω' ↦ (Z ω') ^ 2 | mH0] ω) := rfl

/-- `condL2Norm` is pointwise nonnegative everywhere. -/
lemma condL2Norm_nonneg (P : Measure Ω) (mH0 : MeasurableSpace Ω) (Z : Ω → ℝ) (ω : Ω) :
    0 ≤ condL2Norm P mH0 Z ω :=
  Real.sqrt_nonneg _

/-- `condL2Norm` of the zero random variable vanishes everywhere. -/
@[simp] lemma condL2Norm_zero (P : Measure Ω) (mH0 : MeasurableSpace Ω) :
    condL2Norm P mH0 0 = 0 := by
  ext ω
  simp [condL2Norm_apply]

/-- For a square-integrable random variable `Z`, `(condL2Norm P mH0 Z ω) ^ 2` equals
`P[fun ω' ↦ (Z ω') ^ 2 | mH0] ω` almost everywhere. -/
lemma sq_condL2Norm_ae_eq {P : Measure Ω} {mH0 : MeasurableSpace Ω}
    {Z : Ω → ℝ} :
    (fun ω ↦ (condL2Norm P mH0 Z ω) ^ 2) =ᵐ[P] P[fun ω' ↦ (Z ω') ^ 2 | mH0] := by
  have hnonneg : 0 ≤ᵐ[P] P[fun ω' ↦ (Z ω') ^ 2 | mH0] :=
    condExp_nonneg (ae_of_all P fun ω ↦ sq_nonneg (Z ω))
  filter_upwards [hnonneg] with ω hω
  exact Real.sq_sqrt hω

/-- Tower property for `condL2Norm`: for `Z ∈ L²(P)` and `mH0 ≤ m0`,
`∫ ω, (condL2Norm P mH0 Z ω) ^ 2 ∂P = ∫ ω, (Z ω) ^ 2 ∂P`. -/
lemma integral_sq_condL2Norm_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {mH0 : MeasurableSpace Ω} (hm : mH0 ≤ m0) {Z : Ω → ℝ} :
    ∫ ω, (condL2Norm P mH0 Z ω) ^ 2 ∂P = ∫ ω, (Z ω) ^ 2 ∂P := by
  rw [integral_congr_ae sq_condL2Norm_ae_eq, integral_condExp hm]

/-- `condL2Norm` is `mH0`-strongly measurable. -/
lemma stronglyMeasurable_condL2Norm (P : Measure Ω) (mH0 : MeasurableSpace Ω) (Z : Ω → ℝ) :
    StronglyMeasurable[mH0] (condL2Norm P mH0 Z) :=
  Real.continuous_sqrt.comp_stronglyMeasurable stronglyMeasurable_condExp

end CondL2

/-! ### Dynamic Monetary Risk Measures, Utility Functions, Law Invariance, and $\phi$-Value -/

section DynamicRiskAndUtility

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A **dynamic monetary risk measure** (Definition 1) over horizon `T` relative to a
filtration `(H_t)_{t=0}^T` is a sequence `(ρ_t)_{t=0}^{T-1}` mapping `InCondL2 P (H (t + 1))` to
`InCondL2 P (H t)` that is cash-translation invariant (`ρ_t(Y + λ) = ρ_t(Y) - λ` a.s.),
antitone (`Y ≤ Y' → ρ_t(Y') ≤ ρ_t(Y)` a.s.), and normalized (`ρ_t(0) = 0` a.s.). -/
structure IsDynamicMonetaryRiskMeasure (P : Measure Ω) {T : ℕ}
    (H : Fin (T + 1) → MeasurableSpace Ω) (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) : Prop where
  /-- Image regularity: `ρ_t` maps $L^2(\mathcal{H}_{t+1})$ into $L^2(\mathcal{H}_t)$. -/
  mem_range : ∀ (t : Fin T) {Y : Ω → ℝ},
    InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) (ρ t Y)
  /-- Cash-translation invariance (Eq. (3)). -/
  trans_invariant : ∀ (t : Fin T) {Y lam : Ω → ℝ},
    InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) lam →
      ρ t (Y + lam) =ᵐ[P] ρ t Y - lam
  /-- Antitonicity (Eq. (4)). -/
  antitone : ∀ (t : Fin T) {Y Y' : Ω → ℝ},
    InCondL2 P (H t.succ) Y → InCondL2 P (H t.succ) Y' → Y ≤ᵐ[P] Y' →
      ρ t Y' ≤ᵐ[P] ρ t Y
  /-- Normalization (Eq. (5)). -/
  map_zero : ∀ t : Fin T, ρ t 0 =ᵐ[P] 0

/-- Equivalence characterization of `IsDynamicMonetaryRiskMeasure`. -/
lemma isDynamicMonetaryRiskMeasure_iff (P : Measure Ω) {T : ℕ}
    (H : Fin (T + 1) → MeasurableSpace Ω) (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) :
    IsDynamicMonetaryRiskMeasure P H ρ ↔
      (∀ (t : Fin T) {Y : Ω → ℝ}, InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) (ρ t Y)) ∧
      (∀ (t : Fin T) {Y lam : Ω → ℝ},
        InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) lam →
          ρ t (Y + lam) =ᵐ[P] ρ t Y - lam) ∧
      (∀ (t : Fin T) {Y Y' : Ω → ℝ},
        InCondL2 P (H t.succ) Y → InCondL2 P (H t.succ) Y' → Y ≤ᵐ[P] Y' →
          ρ t Y' ≤ᵐ[P] ρ t Y) ∧
      (∀ t : Fin T, ρ t 0 =ᵐ[P] 0) :=
  ⟨fun h ↦ ⟨h.mem_range, h.trans_invariant, h.antitone, h.map_zero⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A **dynamic monetary utility function** (Definition 2) over horizon `T` relative to a
filtration `(H_t)_{t=0}^T` is a sequence `(φ_t)_{t=0}^{T-1}` mapping `InCondL2 P (H (t + 1))` to
`InCondL2 P (H t)` that is cash-translation equivariant (`φ_t(Y + λ) = φ_t(Y) + λ` a.s.),
monotone (`Y ≤ Y' → φ_t(Y) ≤ φ_t(Y')` a.s.), and normalized (`φ_t(0) = 0` a.s.). -/
structure IsDynamicMonetaryUtility (P : Measure Ω) {T : ℕ}
    (H : Fin (T + 1) → MeasurableSpace Ω) (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) : Prop where
  /-- Image regularity: `φ_t` maps $L^2(\mathcal{H}_{t+1})$ into $L^2(\mathcal{H}_t)$. -/
  mem_range : ∀ (t : Fin T) {Y : Ω → ℝ},
    InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) (φ t Y)
  /-- Cash-translation equivariance (Eq. (6)). -/
  trans_equivariant : ∀ (t : Fin T) {Y lam : Ω → ℝ},
    InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) lam →
      φ t (Y + lam) =ᵐ[P] φ t Y + lam
  /-- Monotonicity (Eq. (7)). -/
  monotone : ∀ (t : Fin T) {Y Y' : Ω → ℝ},
    InCondL2 P (H t.succ) Y → InCondL2 P (H t.succ) Y' → Y ≤ᵐ[P] Y' →
      φ t Y ≤ᵐ[P] φ t Y'
  /-- Normalization (Eq. (8)). -/
  map_zero : ∀ t : Fin T, φ t 0 =ᵐ[P] 0

/-- Equivalence characterization of `IsDynamicMonetaryUtility`. -/
lemma isDynamicMonetaryUtility_iff (P : Measure Ω) {T : ℕ}
    (H : Fin (T + 1) → MeasurableSpace Ω) (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) :
    IsDynamicMonetaryUtility P H φ ↔
      (∀ (t : Fin T) {Y : Ω → ℝ}, InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) (φ t Y)) ∧
      (∀ (t : Fin T) {Y lam : Ω → ℝ},
        InCondL2 P (H t.succ) Y → InCondL2 P (H t.castSucc) lam →
          φ t (Y + lam) =ᵐ[P] φ t Y + lam) ∧
      (∀ (t : Fin T) {Y Y' : Ω → ℝ},
        InCondL2 P (H t.succ) Y → InCondL2 P (H t.succ) Y' → Y ≤ᵐ[P] Y' →
          φ t Y ≤ᵐ[P] φ t Y') ∧
      (∀ t : Fin T, φ t 0 =ᵐ[P] 0) :=
  ⟨fun h ↦ ⟨h.mem_range, h.trans_equivariant, h.monotone, h.map_zero⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- If `(ρ_t)_{t=0}^{T-1}` is a dynamic monetary risk measure, then `Y ↦ ρ_t(-Y)` is a dynamic
monetary utility function. -/
theorem IsDynamicMonetaryUtility.of_riskMeasure {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) :
    IsDynamicMonetaryUtility P H (fun t Y ↦ ρ t (-Y)) where
  mem_range t _ hY := hρ.mem_range t hY.neg
  trans_equivariant t Y lam hY hlam := by
    have hneg : -(Y + lam) = -Y + -lam := neg_add Y lam
    rw [hneg]
    filter_upwards [hρ.trans_invariant t hY.neg hlam.neg] with ω hω
    simpa [sub_neg_eq_add] using hω
  monotone t Y Y' hY hY' hle :=
    hρ.antitone t hY'.neg hY.neg (hle.mono fun _ hω ↦ neg_le_neg hω)
  map_zero t := by
    simpa only [neg_zero] using hρ.map_zero t

/-- Cost-of-Capital dynamic monetary utility mapping (Eq. (9)):
$$\phi_t(Y) := \rho_t(-Y) -
  \frac{1}{1 + \eta_t} \mathbb{E}\big[(\rho_t(-Y) - Y)^+ \mid \mathcal{H}_t\big].$$ -/
@[expose] noncomputable def costOfCapitalUtility (P : Measure Ω) (mHt : MeasurableSpace Ω)
    (ρt : (Ω → ℝ) → (Ω → ℝ)) (ηt : ℝ) (Y : Ω → ℝ) (ω : Ω) : ℝ :=
  ρt (-Y) ω - (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-Y) ω' - Y ω') 0 | mHt] ω

/-- Definitional equality for `costOfCapitalUtility`. -/
lemma costOfCapitalUtility_def (P : Measure Ω) (mHt : MeasurableSpace Ω)
    (ρt : (Ω → ℝ) → (Ω → ℝ)) (ηt : ℝ) (Y : Ω → ℝ) :
    costOfCapitalUtility P mHt ρt ηt Y =
      fun ω ↦ ρt (-Y) ω - (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-Y) ω' - Y ω') 0 | mHt] ω := rfl

/-- Pointwise evaluation of `costOfCapitalUtility`. -/
lemma costOfCapitalUtility_apply (P : Measure Ω) (mHt : MeasurableSpace Ω)
    (ρt : (Ω → ℝ) → (Ω → ℝ)) (ηt : ℝ) (Y : Ω → ℝ) (ω : Ω) :
    costOfCapitalUtility P mHt ρt ηt Y ω =
      ρt (-Y) ω - (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-Y) ω' - Y ω') 0 | mHt] ω := rfl

/-- Conditional law invariance (Definition 3): a mapping `φt` is
$\mathcal{H}_t$-conditionally law invariant if `φt X =ᵐ[P] φt Y` whenever measurable random
variables `X` and `Y` have equal $\mathcal{H}_t$-conditional distributions, i.e., for every
measurable `s : Set ℝ`,
`P[(X ⁻¹' s).indicator 1 | mHt] =ᵐ[P] P[(Y ⁻¹' s).indicator 1 | mHt]`. -/
@[expose] def IsCondLawInvariant (P : Measure Ω) (mHt : MeasurableSpace Ω)
    (φt : (Ω → ℝ) → (Ω → ℝ)) : Prop :=
  ∀ {X Y : Ω → ℝ}, AEMeasurable X P → AEMeasurable Y P →
    (∀ s : Set ℝ, MeasurableSet s →
      P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt]) →
    φt X =ᵐ[P] φt Y

/-- Definitional equality for `IsCondLawInvariant`. -/
lemma isCondLawInvariant_def (P : Measure Ω) (mHt : MeasurableSpace Ω)
    (φt : (Ω → ℝ) → (Ω → ℝ)) :
    IsCondLawInvariant P mHt φt =
      (∀ {X Y : Ω → ℝ}, AEMeasurable X P → AEMeasurable Y P →
        (∀ s : Set ℝ, MeasurableSet s →
          P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
            P[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt]) →
        φt X =ᵐ[P] φt Y) := rfl

/-- Time-$t$ $\phi$-value process (Definition 4, Eq. (10)) of a cash
flow sequence `L : Fin T → Ω → ℝ` under one-step valuation operators
`φ : Fin T → (Ω → ℝ) → (Ω → ℝ)`, defined by backward recursion from `V_T = 0`. -/
noncomputable def timePhiValue {T : ℕ} (φ : Fin T → (Ω → ℝ) → (Ω → ℝ))
    (L : Fin T → Ω → ℝ) : Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 (fun t V_next ↦ φ t (L t + V_next))

/-- Terminal boundary condition `timePhiValue φ L (Fin.last T) = 0`. -/
@[simp] lemma timePhiValue_terminal {T : ℕ} (φ : Fin T → (Ω → ℝ) → (Ω → ℝ))
    (L : Fin T → Ω → ℝ) :
    timePhiValue φ L (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step `timePhiValue φ L t.castSucc = φ t (L t + timePhiValue φ L t.succ)`. -/
@[simp] lemma timePhiValue_step {T : ℕ} (φ : Fin T → (Ω → ℝ) → (Ω → ℝ))
    (L : Fin T → Ω → ℝ) (t : Fin T) :
    timePhiValue φ L t.castSucc = φ t (L t + timePhiValue φ L t.succ) :=
  Fin.reverseInduction_castSucc t

end DynamicRiskAndUtility

/-! ### Approximation Framework, Projections, and LSM Estimators -/

section ApproximationFramework

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- $L^2$-continuity (Definition 5) of `φt : (Ω → ℝ) → (Ω → ℝ)` relative to `mHt1`,
`mH0`, and `P`: convergence in probability of `‖X - X_n‖_2` to `0` implies convergence in
probability of `‖φ_t(X) - φ_t(X_n)‖_2` to `0`. -/
@[expose] def IsL2Continuous (P : Measure Ω) (mHt1 mH0 : MeasurableSpace Ω)
    (φt : (Ω → ℝ) → (Ω → ℝ)) : Prop :=
  ∀ (X : Ω → ℝ) (Xn : ℕ → Ω → ℝ),
    InCondL2 P mHt1 X → (∀ n : ℕ, InCondL2 P mHt1 (Xn n)) →
      TendstoInMeasure P (fun n ↦ condL2Norm P mH0 (X - Xn n)) atTop 0 →
      TendstoInMeasure P (fun n ↦ condL2Norm P mH0 (φt X - φt (Xn n))) atTop 0

/-- Definitional equality for `IsL2Continuous`. -/
lemma isL2Continuous_def (P : Measure Ω) (mHt1 mH0 : MeasurableSpace Ω)
    (φt : (Ω → ℝ) → (Ω → ℝ)) :
    IsL2Continuous P mHt1 mH0 φt =
      (∀ (X : Ω → ℝ) (Xn : ℕ → Ω → ℝ),
        InCondL2 P mHt1 X → (∀ n : ℕ, InCondL2 P mHt1 (Xn n)) →
          TendstoInMeasure P (fun n ↦ condL2Norm P mH0 (X - Xn n)) atTop 0 →
          TendstoInMeasure P (fun n ↦ condL2Norm P mH0 (φt X - φt (Xn n))) atTop 0) := rfl

/-- Basis vector $\mathbf{\Phi}_{t,N}(s) = (1, \Phi_{t,1}(s), \dots, \Phi_{t,N}(s))
\in \mathbb{R}^{N+1}$ indexed by `Fin (N + 1)`, with index `0` equal to the constant `1` and
index `j.succ` equal to `Φ_t j.val s`. -/
@[expose]
def basisVec {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N : ℕ) (s : Fin d → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cases 1 (fun j ↦ Φt j s)

/-- Zero-th entry of `basisVec` is the constant `1`. -/
@[simp] lemma basisVec_zero {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N : ℕ) (s : Fin d → ℝ) :
    basisVec Φt N s 0 = 1 := rfl

/-- Successor entries of `basisVec` evaluate `Φt j s`. -/
@[simp] lemma basisVec_succ {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N : ℕ) (s : Fin d → ℝ)
    (j : Fin N) :
    basisVec Φt N s j.succ = Φt j s := rfl

/-- Linear approximation subspace
$\mathcal{B}_{t,N} = \mathrm{span}\{1, \Phi_{t,1}(S_t), \dots, \Phi_{t,N}(S_t)\}$
inside `Ω → ℝ`. -/
def approxSubspace {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ) :
    Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin (N + 1) ↦ fun ω ↦ basisVec Φt N (St ω) j)

/-- Every linear combination `∑ j, β j * basisVec Φt N (St ω) j` lies in `approxSubspace`. -/
lemma linComb_mem_approxSubspace {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (N : ℕ) (β : Fin (N + 1) → ℝ) :
    (fun ω ↦ ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω) j) ∈ approxSubspace Φt St N := by
  have hfun : (fun ω ↦ ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω) j) =
      ∑ j : Fin (N + 1), β j • (fun ω ↦ basisVec Φt N (St ω) j) := by
    ext ω
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Population Gram matrix
$\mathbb{E}[\mathbf{\Phi}_{t,N}(S_t) \mathbf{\Phi}_{t,N}(S_t)^\mathsf{T}]
\in \mathbb{R}^{(N+1) \times (N+1)}$. -/
@[expose] noncomputable def idealGramMatrix (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦ ∫ ω, basisVec Φt N (St ω) j * basisVec Φt N (St ω) k ∂P

/-- Entrywise evaluation of `idealGramMatrix`. -/
lemma idealGramMatrix_apply (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (j k : Fin (N + 1)) :
    idealGramMatrix P Φt St N j k =
      ∫ ω, basisVec Φt N (St ω) j * basisVec Φt N (St ω) k ∂P := rfl

/-- Population cross-moment vector
$\mathbb{E}[\mathbf{\Phi}_{t,N}(S_t) Z_t] \in \mathbb{R}^{N+1}$. -/
@[expose] noncomputable def idealCrossVec (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) : Fin (N + 1) → ℝ :=
  fun j ↦ ∫ ω, basisVec Φt N (St ω) j * Zt ω ∂P

/-- Entrywise evaluation of `idealCrossVec`. -/
lemma idealCrossVec_apply (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) (j : Fin (N + 1)) :
    idealCrossVec P Φt St N Zt j = ∫ ω, basisVec Φt N (St ω) j * Zt ω ∂P := rfl

/-- Optimal population regression coefficient vector (Eq. (13)):
$$\beta_{t,N,Z_t} := \mathbb{E}[\mathbf{\Phi}_{t,N} \mathbf{\Phi}_{t,N}^\mathsf{T}]^{-1}
  \mathbb{E}[\mathbf{\Phi}_{t,N} Z_t].$$ -/
@[expose] noncomputable def idealBeta (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) : Fin (N + 1) → ℝ :=
  (idealGramMatrix P Φt St N)⁻¹ *ᵥ idealCrossVec P Φt St N Zt

/-- Definitional equality for `idealBeta`. -/
lemma idealBeta_def (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) :
    idealBeta P Φt St N Zt = (idealGramMatrix P Φt St N)⁻¹ *ᵥ idealCrossVec P Φt St N Zt := rfl

/-- Population $L^2$-projection operator $P_{\mathcal{B}_{t,N}} Z_t := \beta_{t,N,Z_t}^\mathsf{T}
\mathbf{\Phi}_{t,N}(S_t)$ (Eq. (12)). -/
@[expose] noncomputable def idealProjection (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin (N + 1), idealBeta P Φt St N Zt j * basisVec Φt N (St ω) j

/-- Pointwise evaluation of `idealProjection`. -/
lemma idealProjection_apply (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) (ω : Ω) :
    idealProjection P Φt St N Zt ω =
      ∑ j : Fin (N + 1), idealBeta P Φt St N Zt j * basisVec Φt N (St ω) j := rfl

/-- `idealProjection` always lands in `approxSubspace Φt St N`. -/
lemma idealProjection_mem_approxSubspace (P : Measure Ω) {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ) :
    idealProjection P Φt St N Zt ∈ approxSubspace Φt St N :=
  linComb_mem_approxSubspace Φt St N (idealBeta P Φt St N Zt)

/-- Sample design matrix $\mathbf{\Phi}^{(M)}_{t,N} \in \mathbb{R}^{M \times (N+1)}$ whose
`(i, j)` entry is `basisVec Φt N (S_sample i) j`. -/
@[expose] def sampleDesignMatrix {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N M : ℕ)
    (S_sample : Fin M → Fin d → ℝ) : Matrix (Fin M) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ basisVec Φt N (S_sample i) j

/-- Entrywise evaluation of `sampleDesignMatrix`. -/
lemma sampleDesignMatrix_apply {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N M : ℕ)
    (S_sample : Fin M → Fin d → ℝ) (i : Fin M) (j : Fin (N + 1)) :
    sampleDesignMatrix Φt N M S_sample i j = basisVec Φt N (S_sample i) j := rfl

/-- Sample OLS regression coefficient estimator (Eq. (14)):
$$\widehat{\beta}^{(M)}_{t,N,Z} := \big((\mathbf{\Phi}^{(M)}_{t,N})^\mathsf{T}
  \mathbf{\Phi}^{(M)}_{t,N}\big)^{-1} (\mathbf{\Phi}^{(M)}_{t,N})^\mathsf{T} Z^{(M)},$$
expressed directly via `ProbabilityTheory.multipleOlsEstimate`. -/
@[expose] noncomputable def sampleOlsBeta {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N M : ℕ)
    (S_sample : Fin M → Fin d → ℝ) (Z_sample : Fin M → ℝ) : Fin (N + 1) → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (sampleDesignMatrix Φt N M S_sample) Z_sample

/-- Definitional equality for `sampleOlsBeta`. -/
lemma sampleOlsBeta_def {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (N M : ℕ)
    (S_sample : Fin M → Fin d → ℝ) (Z_sample : Fin M → ℝ) :
    sampleOlsBeta Φt N M S_sample Z_sample =
      ProbabilityTheory.multipleOlsEstimate (sampleDesignMatrix Φt N M S_sample) Z_sample := rfl

/-- Sample empirical projection operator (Eq. (15)):
$$P^{(M)}_{\mathcal{B}_{t,N}} Z := (\widehat{\beta}^{(M)}_{t,N,Z})^\mathsf{T}
  \mathbf{\Phi}_{t,N}(S_t).$$ -/
@[expose] noncomputable def sampleProjection {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (N M : ℕ) (S_sample : Fin M → Fin d → ℝ) (Z_sample : Fin M → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin (N + 1), sampleOlsBeta Φt N M S_sample Z_sample j * basisVec Φt N (St ω) j

/-- Pointwise evaluation of `sampleProjection`. -/
lemma sampleProjection_apply {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (N M : ℕ) (S_sample : Fin M → Fin d → ℝ) (Z_sample : Fin M → ℝ) (ω : Ω) :
    sampleProjection Φt St N M S_sample Z_sample ω =
      ∑ j : Fin (N + 1), sampleOlsBeta Φt N M S_sample Z_sample j * basisVec Φt N (St ω) j := rfl

/-- Idealized Least Squares Monte Carlo (LSM) value sequence (Eq. (17)):
$$\widehat{V}_{N,t}(L) := P_{\mathcal{B}_{t,N}} \phi_t\big(L_{t+1} + \widehat{V}_{N,t+1}(L)\big),
  \qquad \widehat{V}_{N,T}(L) := 0.$$ -/
@[expose]
noncomputable def idealLsmValue (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 fun t V_next ↦
    idealProjection P (Φ t) (S t.castSucc) N (φ t (L t + V_next))

/-- Terminal boundary condition `idealLsmValue P Φ S φ L N (Fin.last T) = 0`. -/
@[simp] lemma idealLsmValue_terminal (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    idealLsmValue P Φ S φ L N (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step for `idealLsmValue`. -/
@[simp] lemma idealLsmValue_step (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) (t : Fin T) :
    idealLsmValue P Φ S φ L N t.castSucc =
      idealProjection P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) :=
  Fin.reverseInduction_castSucc t

/-- Sample Least Squares Monte Carlo (LSM) value sequence (Eq. (16)), where at
each step `t` the response `Z_{t,M} = φ_t(L_{t+1} + \widehat{V}^{(M)}_{N,t+1}(L))` is evaluated
on the `M` simulated paths `i : Fin M` via a sample evaluation operator `evalSample t ω i Z`. -/
@[expose]
noncomputable def lsmValue {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 fun t V_next ↦ fun ω ↦
    let Z_next := φ t (L t + V_next)
    sampleProjection (Φ t) (S t.castSucc) N M (D_sample t ω)
      (fun i ↦ evalSample t ω i Z_next) ω

/-- Terminal boundary condition `lsmValue Φ S D_sample evalSample φ L N (Fin.last T) = 0`. -/
@[simp] lemma lsmValue_terminal {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    lsmValue Φ S D_sample evalSample φ L N (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step for `lsmValue`. -/
@[simp] lemma lsmValue_step {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) (t : Fin T) (ω : Ω) :
    lsmValue Φ S D_sample evalSample φ L N t.castSucc ω =
      sampleProjection (Φ t) (S t.castSucc) N M (D_sample t ω)
        (fun i ↦
          evalSample t ω i (φ t (L t + lsmValue Φ S D_sample evalSample φ L N t.succ))) ω := by
  simp [lsmValue]

/-- Sample Least Squares Monte Carlo (LSM) value sequence for the constant-initial-state setting
($\mathcal{F}_0 = \{\emptyset, \Omega\}$), projecting onto the constant span
$\mathcal{B}_{0,0} = \mathrm{span}\{1\}$ at `t = 0` and onto $\mathcal{B}_{t,N}$ (`N` basis
functions) for `1 ≤ t`. -/
@[expose]
noncomputable def lsmValueConstInit {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 fun t V_next ↦ fun ω ↦
    let Z_next := φ t (L t + V_next)
    sampleProjection (Φ t) (S t.castSucc) (if t.val = 0 then 0 else N) M (D_sample t ω)
      (fun i ↦ evalSample t ω i Z_next) ω

/-- Terminal boundary condition `lsmValueConstInit ... (Fin.last T) = 0`. -/
@[simp] lemma lsmValueConstInit_terminal {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    lsmValueConstInit Φ S D_sample evalSample φ L N (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step for `lsmValueConstInit`. -/
@[simp] lemma lsmValueConstInit_step {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) (t : Fin T) (ω : Ω) :
    lsmValueConstInit Φ S D_sample evalSample φ L N t.castSucc ω =
      sampleProjection (Φ t) (S t.castSucc) (if t.val = 0 then 0 else N) M (D_sample t ω)
        (fun i ↦
          evalSample t ω i
            (φ t (L t + lsmValueConstInit Φ S D_sample evalSample φ L N t.succ))) ω := by
  simp [lsmValueConstInit]

/-- Idealized LSM value sequence parameterized by a step-dependent basis count
`N_step : Fin T → ℕ`. -/
@[expose]
noncomputable def idealLsmValueByStep (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ) :
    Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 fun t V_next ↦
    idealProjection P (Φ t) (S t.castSucc) (N_step t) (φ t (L t + V_next))

/-- Terminal boundary condition for `idealLsmValueByStep`. -/
@[simp] lemma idealLsmValueByStep_terminal (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ) :
    idealLsmValueByStep P Φ S φ L N_step (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step for `idealLsmValueByStep`. -/
@[simp] lemma idealLsmValueByStep_step (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ) (t : Fin T) :
    idealLsmValueByStep P Φ S φ L N_step t.castSucc =
      idealProjection P (Φ t) (S t.castSucc) (N_step t)
        (φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ)) :=
  Fin.reverseInduction_castSucc t

/-- Sample LSM value sequence parameterized by a step-dependent basis count `N_step : Fin T → ℕ`. -/
@[expose]
noncomputable def lsmValueByStep {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ) :
    Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 fun t V_next ↦ fun ω ↦
    let Z_next := φ t (L t + V_next)
    sampleProjection (Φ t) (S t.castSucc) (N_step t) M (D_sample t ω)
      (fun i ↦ evalSample t ω i Z_next) ω

/-- Terminal boundary condition for `lsmValueByStep`. -/
@[simp] lemma lsmValueByStep_terminal {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ) :
    lsmValueByStep Φ S D_sample evalSample φ L N_step (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step for `lsmValueByStep`. -/
@[simp] lemma lsmValueByStep_step {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ)
    (N_step : Fin T → ℕ) (t : Fin T) (ω : Ω) :
    lsmValueByStep Φ S D_sample evalSample φ L N_step t.castSucc ω =
      sampleProjection (Φ t) (S t.castSucc) (N_step t) M (D_sample t ω)
        (fun i ↦
          evalSample t ω i
            (φ t (L t + lsmValueByStep Φ S D_sample evalSample φ L N_step t.succ))) ω := by
  simp [lsmValueByStep]

end ApproximationFramework

end Papers.arxiv_2101_10947
