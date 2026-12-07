module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Petrakova, Olga Krivorotko,
   "Mean field game for modeling of COVID-19 spread", arXiv:2112.12313 (v1),
   https://arxiv.org/abs/2112.12313, DOI: https://doi.org/10.1016/j.jmaa.2022.126271. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Continuous SIRC Epidemic Dynamics, Mean Field Game Costs, and Benchmark Initial Densities

Lean 4 formalization (under standard Lean axioms) of the continuous analytical core of Petrakova
and Krivorotko, *Mean Field Game for modeling of COVID-19 spread*
(`ArticleMFG_COVID.tex`, Sections 2.1–2.2, Section 3, and
Section 4.4).

## Main declarations

- **Compartments (`SIRCCompartment`)**:
  - `SIRCCompartment`, `instFintypeSIRCCompartment`, `card_sircCompartment`, `sum_sircCompartment`.
- **Macroscopic SIRC reaction vector field and ODE (Eqs. (1), (40))**:
  - `sircReaction`, `sum_sircReaction`.
  - `IsSIRCODESolution`, `IsSIRCODESolution.sum_eq_initial` (conservation of total population mass),
    `IsSIRCODESolution.nonneg` (forward invariance of the nonnegative orthant on $[0, T]$), and
    `IsSIRCODESolution.sirs_reduction_of_eps_eq_one` (absence-of-cross-immunity reduction to a
    three-group SIRS ODE at $\varepsilon = 1$).
- **Mean Field Game running strategy cost and unique optimality inversion (Eqs. (12)–(13), (25))**:
  - `strategyCost`, `strategyCostField`, `strategyCostDeriv`.
  - `hasDerivAt_strategyCost`, `deriv_strategyCost`, `differentiable_strategyCost`,
    `continuous_strategyCost`, `continuous_strategyCostDeriv`, `strictMono_strategyCostDeriv`,
    `bijective_strategyCostDeriv`, `existsUnique_strategyCostDeriv_eq`.
  - `invStrategyCostDeriv`, `strategyCostDeriv_invStrategyCostDeriv`,
    `invStrategyCostDeriv_strategyCostDeriv`, `invStrategyCostDeriv_zero`,
    `strictMono_invStrategyCostDeriv`, `continuous_invStrategyCostDeriv`.
- **State payment and external corrective control (Eqs. (14), (26)–(27), (29))**:
  - `statePayment`, `statePaymentDerivM`, `hasDerivAt_statePayment`,
    `hasDerivAt_statePayment_of_nonneg`.
  - `correctiveControl`, `totalControlWithExternal`,
    `totalControlWithExternal_correctiveControl_eq_zero_of_eq_zero`,
    `totalControlWithExternal_correctiveControl_boundary`,
    `hasDerivAt_correctiveControl_of_neg`, `hasDerivAt_correctiveControl_of_pos`.
- **Benchmark initial spatial distribution and Novosibirsk dataset (Eqs. (65)–(66),
  Tables 1–3)**:
  - `initCoeffA`, `initCoeffB`, `initBracket`, `initNormFactor`, `initDensity`.
  - `initBracket_pos`, `initNormFactor_pos`, `initDensity_nonneg`, `integral_initDensity`,
    `contDiff_initDensity`, `deriv_initDensity_zero`, `deriv_initDensity_one`.
  - Concrete Novosibirsk regional constants (`novosibirskBetaPeriod1`, `novosibirskGammaPeriod1`,
    `novosibirskDeltaPeriod1`, `novosibirskMuPeriod1`, `novosibirskEpsPeriod1`,
    `novosibirskHorizonT`, `novosibirskSigma`, `novosibirskC1`, `novosibirskC2`, `novosibirskC3`,
    `novosibirskInitCenter`, `novosibirskInitSpread`, `novosibirskInitPropPeriod1`,
    `novosibirskInitDensityPeriod1`) and their joint mass-normalization and homogeneous Neumann
    boundary properties.

## Source correspondence

- Section 2.1 (Eq. (1)), Section 2.2 (Eqs. (12)–(14)), Section 2.3 (Eqs. (20), (25)),
  Section 3 (Eqs. (26)–(29)), Section 4.1 (Eq. (40)), and Section 4.4 (Eqs. (65)–(66),
  Tables 1–3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12313

/-! ### 1. SIRC Compartments -/

/-- The four epidemiological compartments of the SIRC population partition: susceptible (`S`),
infected (`I`), recovered with total immunity (`R`), and cross-immune with partial immunity
(`C`). -/
inductive SIRCCompartment : Type
  /-- Susceptible individuals without specific immune defenses against the infection. -/
  | S
  /-- Infected individuals capable of transmitting the infection. -/
  | I
  /-- Recovered individuals possessing temporary total immunity. -/
  | R
  /-- Cross-immune individuals possessing partial immunity from prior exposure. -/
  | C
  deriving DecidableEq, Repr

/-- Canonical finite enumeration of the four SIRC compartments `{S, I, R, C}`. -/
instance instFintypeSIRCCompartment : Fintype SIRCCompartment where
  elems := {SIRCCompartment.S, .I, .R, .C}
  complete x := by cases x <;> simp

/-- There are exactly four epidemiological compartments in `SIRCCompartment`. -/
@[simp]
theorem card_sircCompartment : Fintype.card SIRCCompartment = 4 := by decide

/-- Summation over `SIRCCompartment` expands into the four-term sum `f .S + f .I + f .R + f .C`. -/
@[simp]
theorem sum_sircCompartment {M : Type*} [AddCommMonoid M] (f : SIRCCompartment → M) :
    ∑ i : SIRCCompartment, f i = f .S + f .I + f .R + f .C := by
  change ∑ i ∈ ({SIRCCompartment.S, .I, .R, .C} : Finset SIRCCompartment), f i = _
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-! ### 2. SIRC Reaction Vector Field -/

/-- The nonlinear SIRC mass-balance reaction vector field on compartment proportions `u`, with
transmission rate `β`, susceptibility return rate `μ`, cross-immune reinfection probability `ε`,
recovery rate `γ`, and immunity waning rate `δ`. -/
def sircReaction (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) : SIRCCompartment → ℝ
  | .S => -β * u .S * u .I + μ * u .C
  | .I => β * u .S * u .I + ε * β * u .C * u .I - γ * u .I
  | .R => (1 - ε) * β * u .C * u .I + γ * u .I - δ * u .R
  | .C => δ * u .R - β * u .C * u .I - μ * u .C

theorem sircReaction_def (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) (i : SIRCCompartment) :
    sircReaction β μ ε γ δ u i =
      match i with
      | .S => -β * u .S * u .I + μ * u .C
      | .I => β * u .S * u .I + ε * β * u .C * u .I - γ * u .I
      | .R => (1 - ε) * β * u .C * u .I + γ * u .I - δ * u .R
      | .C => δ * u .R - β * u .C * u .I - μ * u .C := by rfl

@[simp, grind =]
theorem sircReaction_S (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) :
    sircReaction β μ ε γ δ u .S = -β * u .S * u .I + μ * u .C := by rfl

@[simp, grind =]
theorem sircReaction_I (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) :
    sircReaction β μ ε γ δ u .I = β * u .S * u .I + ε * β * u .C * u .I - γ * u .I := by rfl

@[simp, grind =]
theorem sircReaction_R (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) :
    sircReaction β μ ε γ δ u .R = (1 - ε) * β * u .C * u .I + γ * u .I - δ * u .R := by rfl

@[simp, grind =]
theorem sircReaction_C (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) :
    sircReaction β μ ε γ δ u .C = δ * u .R - β * u .C * u .I - μ * u .C := by rfl

/-- Pointwise mass balance: the sum of the four SIRC reaction rates vanishes identically for all
parameter values and compartment states. -/
theorem sum_sircReaction (β μ ε γ δ : ℝ) (u : SIRCCompartment → ℝ) :
    ∑ i : SIRCCompartment, sircReaction β μ ε γ δ u i = 0 := by
  rw [sum_sircCompartment, sircReaction_S, sircReaction_I, sircReaction_R, sircReaction_C]
  ring

/-! ### 3. Continuous SIRC ODE System -/

/-- `IsSIRCODESolution β μ ε γ δ u₀ u T` states that `u : ℝ → SIRCCompartment → ℝ` satisfies the
initial condition `u 0 = u₀` and solves the four-compartment SIRC ordinary differential equation
on the closed horizon `[0, T]`. -/
def IsSIRCODESolution (β μ ε γ δ : ℝ) (u₀ : SIRCCompartment → ℝ)
    (u : ℝ → SIRCCompartment → ℝ) (T : ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : SIRCCompartment,
    HasDerivAt (fun s ↦ u s i) (sircReaction β μ ε γ δ (u t) i) t

theorem isSIRCODESolution_def (β μ ε γ δ : ℝ) (u₀ : SIRCCompartment → ℝ)
    (u : ℝ → SIRCCompartment → ℝ) (T : ℝ) :
    IsSIRCODESolution β μ ε γ δ u₀ u T =
      (u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : SIRCCompartment,
        HasDerivAt (fun s ↦ u s i) (sircReaction β μ ε γ δ (u t) i) t) := by rfl

@[simp, grind =]
theorem isSIRCODESolution_iff {β μ ε γ δ : ℝ} {u₀ : SIRCCompartment → ℝ}
    {u : ℝ → SIRCCompartment → ℝ} {T : ℝ} :
    IsSIRCODESolution β μ ε γ δ u₀ u T ↔
      u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : SIRCCompartment,
        HasDerivAt (fun s ↦ u s i) (sircReaction β μ ε γ δ (u t) i) t := Iff.rfl

/-- Every component of a SIRC ODE solution on `[0, T]` is continuous on `[0, T]`. -/
theorem IsSIRCODESolution.continuousOn {β μ ε γ δ : ℝ} {u₀ : SIRCCompartment → ℝ}
    {u : ℝ → SIRCCompartment → ℝ} {T : ℝ} (hu : IsSIRCODESolution β μ ε γ δ u₀ u T)
    (i : SIRCCompartment) : ContinuousOn (fun s ↦ u s i) (Set.Icc 0 T) :=
  fun t ht ↦ (hu.2 t ht i).continuousAt.continuousWithinAt

private lemma eq_initial_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ s ∈ Set.Icc 0 T, HasDerivAt f 0 s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t = f 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rfl
  · have hdiff : DifferentiableOn ℝ f (Set.Icc 0 T) :=
      fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt
    have hzero : ∀ s ∈ Set.Icc 0 T, fderivWithin ℝ f (Set.Icc 0 T) s = 0 := by
      intro s hs
      have hfd := (hf s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 T)
      simpa using hfd.fderivWithin (uniqueDiffOn_Icc hT_pos s hs)
    exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hdiff hzero ht ⟨le_rfl, hT⟩

/-- Total population conservation for the SIRC ODE system: for `0 ≤ T` and every `t ∈ [0, T]`,
the sum of all four compartments equals its initial value `∑ i, u₀ i`. -/
theorem IsSIRCODESolution.sum_eq_initial {β μ ε γ δ : ℝ} {u₀ : SIRCCompartment → ℝ}
    {u : ℝ → SIRCCompartment → ℝ} {T t : ℝ} (hu : IsSIRCODESolution β μ ε γ δ u₀ u T)
    (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    ∑ i : SIRCCompartment, u t i = ∑ i : SIRCCompartment, u₀ i := by
  have hsum_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ ∑ i : SIRCCompartment, u τ i) 0 s := by
    intro s hs
    have hd := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hu.2 s hs i
    simpa only [Finset.sum_fn, sum_sircReaction] using hd
  have heq := eq_initial_of_hasDerivAt_zero_on_Icc hT hsum_deriv ht
  simpa only [hu.1] using heq

private lemma nonpos_of_hasDerivAt_of_isMinOn_Icc {f : ℝ → ℝ} {f' t₀ T : ℝ}
    (ht₀ : 0 < t₀) (htT : t₀ ≤ T) (hf : HasDerivAt f f' t₀)
    (hmin : ∀ s ∈ Set.Icc 0 T, f t₀ ≤ f s) : f' ≤ 0 := by
  apply le_of_tendsto hf.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht₀)] with d hd
  have hs : t₀ + d ∈ Set.Icc 0 T := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  simpa only [smul_eq_mul] using
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hd.2.le) (sub_nonneg.mpr (hmin _ hs))

private lemma infected_nonneg_of_isSIRCODESolution {β μ ε γ δ : ℝ} {u₀ : SIRCCompartment → ℝ}
    {u : ℝ → SIRCCompartment → ℝ} {T : ℝ} (hu : IsSIRCODESolution β μ ε γ δ u₀ u T)
    (hT : 0 ≤ T) (hu₀I : 0 ≤ u₀ .I) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ u t .I := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs ↦ by
    simp only [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let aOn : ℝ → ℝ := fun s ↦ β * u s .S + ε * β * u s .C - γ
  have haOn_cont : ContinuousOn aOn (Set.Icc 0 T) :=
    ((continuousOn_const.mul (hu.continuousOn .S)).add
      (continuousOn_const.mul (hu.continuousOn .C))).sub continuousOn_const
  let aExt : ℝ → ℝ := fun s ↦ aOn (clamp s)
  have haExt_cont : Continuous aExt := haOn_cont.comp_continuous hclamp_cont hclamp_mem
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, aExt τ
  have hderiv_prod : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ u τ .I * Real.exp (-A τ)) 0 s := by
    intro s hs
    have hA : HasDerivAt A (aOn s) s := by
      have h1 := (haExt_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
      simpa only [aExt, hclamp_eq s hs] using h1
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-A τ)) (Real.exp (-A s) * (-aOn s)) s :=
      hA.neg.exp
    have huI : HasDerivAt (fun τ ↦ u τ .I) (aOn s * u s .I) s := by
      have h2 := hu.2 s hs .I
      have hrw : sircReaction β μ ε γ δ (u s) .I = aOn s * u s .I := by
        rw [sircReaction_I]
        ring
      rwa [hrw] at h2
    have hmul := huI.mul hexp
    convert hmul using 1
    ring
  intro t ht
  have hconst := eq_initial_of_hasDerivAt_zero_on_Icc hT hderiv_prod ht
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  rw [hu.1, hA0, neg_zero, Real.exp_zero, mul_one] at hconst
  have hut : u t .I = u₀ .I * Real.exp (A t) := by
    calc u t .I
      _ = u t .I * Real.exp (-A t) * Real.exp (A t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = u₀ .I * Real.exp (A t) := by rw [hconst]
  rw [hut]
  exact mul_nonneg hu₀I (Real.exp_nonneg _)

/-- Forward invariance of the nonnegative orthant for the continuous SIRC ODE system on `[0, T]`
under nonnegative epidemiological rates `β, μ, γ, δ ≥ 0`, reinfection probability `ε ∈ [0, 1]`,
and nonnegative initial data `u₀ ≥ 0`. -/
theorem IsSIRCODESolution.nonneg {β μ ε γ δ : ℝ} {u₀ : SIRCCompartment → ℝ}
    {u : ℝ → SIRCCompartment → ℝ} {T : ℝ} (hu : IsSIRCODESolution β μ ε γ δ u₀ u T)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hε : ε ∈ Set.Icc 0 1) (hu₀ : ∀ i : SIRCCompartment, 0 ≤ u₀ i) :
    ∀ t ∈ Set.Icc 0 T, ∀ i : SIRCCompartment, 0 ≤ u t i := by
  have hI_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t .I :=
    infected_nonneg_of_isSIRCODESolution hu hT (hu₀ .I)
  obtain ⟨tMax, _, htMax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ (hu.continuousOn .I)
  let M : ℝ := u tMax .I
  have hI_le_M : ∀ t ∈ Set.Icc 0 T, u t .I ≤ M := fun t ht ↦ htMax ht
  let K : ℝ := μ + δ + β * M + 1
  have hbarrier : ∀ η : ℝ, 0 < η → ∀ t ∈ Set.Icc 0 T,
      0 ≤ Real.exp (-K * t) * u t .S + η ∧
      0 ≤ Real.exp (-K * t) * u t .R + η ∧
      0 ≤ Real.exp (-K * t) * u t .C + η := by
    intro η hη
    let v : SIRCCompartment → ℝ → ℝ := fun j s ↦ Real.exp (-K * s) * u s j + η
    let w : ℝ → ℝ := fun s ↦ min (v .S s) (min (v .R s) (v .C s))
    have hv_cont : ∀ j : SIRCCompartment, ContinuousOn (v j) (Set.Icc 0 T) := fun j ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hu.continuousOn j)).add continuousOn_const
    have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
      (hv_cont .S).inf ((hv_cont .R).inf (hv_cont .C))
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ hw_cont
    have hw_nonneg : 0 ≤ w t₀ := by
      by_contra hw_neg
      push Not at hw_neg
      have ht₀_pos : 0 < t₀ := by
        have hw0 : 0 < w 0 := by
          have hv0 : ∀ j : SIRCCompartment, 0 < v j 0 := fun j ↦ by
            simp only [v, mul_zero, Real.exp_zero, one_mul, hu.1]
            linarith [hu₀ j]
          exact lt_min (hv0 .S) (lt_min (hv0 .R) (hv0 .C))
        rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
        · exact absurd (h0 ▸ hw_neg) (not_lt_of_gt hw0)
        · exact hpos
      have hv_deriv : ∀ j : SIRCCompartment,
          HasDerivAt (v j)
            (Real.exp (-K * t₀) * (-K) * u t₀ j +
              Real.exp (-K * t₀) * sircReaction β μ ε γ δ (u t₀) j) t₀ := by
        intro j
        have hlin : HasDerivAt (fun s : ℝ ↦ -K * s) (-K * 1) t₀ :=
          (hasDerivAt_id' t₀).const_mul (-K)
        rw [mul_one] at hlin
        exact (hlin.exp.fun_mul (hu.2 t₀ ht₀_mem j)).add_const η
      let E : ℝ := Real.exp (-K * t₀)
      have hE_pos : 0 < E := Real.exp_pos _
      have hI₀_nonneg : 0 ≤ u t₀ .I := hI_nonneg t₀ ht₀_mem
      have hI₀_le : u t₀ .I ≤ M := hI_le_M t₀ ht₀_mem
      have hM_nonneg : 0 ≤ M := hI₀_nonneg.trans hI₀_le
      have hw_le_S : w t₀ ≤ v .S t₀ := min_le_left _ _
      have hw_le_R : w t₀ ≤ v .R t₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hw_le_C : w t₀ ≤ v .C t₀ := (min_le_right _ _).trans (min_le_right _ _)
      rcases min_choice (v .S t₀) (min (v .R t₀) (v .C t₀)) with hS_eq | hRC_eq
      · have hmin_S : ∀ s ∈ Set.Icc 0 T, v .S t₀ ≤ v .S s := fun s hs ↦
          hS_eq.symm.trans_le ((ht₀_min hs).trans (min_le_left _ _))
        have hd_nonpos := nonpos_of_hasDerivAt_of_isMinOn_Icc ht₀_pos ht₀_mem.2
          (hv_deriv .S) hmin_S
        have hES : E * u t₀ .S = w t₀ - η := by simp only [E, v] at hS_eq ⊢; linarith
        have hEC : w t₀ - η ≤ E * u t₀ .C := by simp only [E, v] at hw_le_C ⊢; linarith
        have hd_pos : 0 < E * (-K) * u t₀ .S + E * sircReaction β μ ε γ δ (u t₀) .S := by
          rw [sircReaction_S]
          have h1 : E * (-K) * u t₀ .S + E * (-β * u t₀ .S * u t₀ .I + μ * u t₀ .C) =
              (-K - β * u t₀ .I) * (E * u t₀ .S) + μ * (E * u t₀ .C) := by ring
          rw [h1, hES]
          have hμ_term : μ * (w t₀ - η) ≤ μ * (E * u t₀ .C) :=
            mul_le_mul_of_nonneg_left hEC hμ
          have hcoef : 1 ≤ K + β * u t₀ .I - μ := by
            dsimp only [K]
            nlinarith
          nlinarith
        exact absurd hd_pos (not_lt_of_ge hd_nonpos)
      · rcases min_choice (v .R t₀) (v .C t₀) with hR_sub | hC_sub
        · have hR_eq : w t₀ = v .R t₀ := hRC_eq.trans hR_sub
          have hmin_R : ∀ s ∈ Set.Icc 0 T, v .R t₀ ≤ v .R s := fun s hs ↦
            hR_eq.symm.trans_le ((ht₀_min hs).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hd_nonpos := nonpos_of_hasDerivAt_of_isMinOn_Icc ht₀_pos ht₀_mem.2
            (hv_deriv .R) hmin_R
          have hER : E * u t₀ .R = w t₀ - η := by simp only [E, v] at hR_eq ⊢; linarith
          have hEC : w t₀ - η ≤ E * u t₀ .C := by simp only [E, v] at hw_le_C ⊢; linarith
          have hd_pos : 0 < E * (-K) * u t₀ .R + E * sircReaction β μ ε γ δ (u t₀) .R := by
            rw [sircReaction_R]
            have h1 : E * (-K) * u t₀ .R +
                E * ((1 - ε) * β * u t₀ .C * u t₀ .I + γ * u t₀ .I - δ * u t₀ .R) =
                (-K - δ) * (E * u t₀ .R) + ((1 - ε) * β * u t₀ .I) * (E * u t₀ .C) +
                  E * γ * u t₀ .I := by ring
            rw [h1, hER]
            have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
            have hrate_nonneg : 0 ≤ (1 - ε) * β * u t₀ .I :=
              mul_nonneg (mul_nonneg h1ε hβ) hI₀_nonneg
            have hC_term : ((1 - ε) * β * u t₀ .I) * (w t₀ - η) ≤
                ((1 - ε) * β * u t₀ .I) * (E * u t₀ .C) :=
              mul_le_mul_of_nonneg_left hEC hrate_nonneg
            have hsrc_nonneg : 0 ≤ E * γ * u t₀ .I :=
              mul_nonneg (mul_nonneg hE_pos.le hγ) hI₀_nonneg
            have hrate_le : (1 - ε) * β * u t₀ .I ≤ β * M := by
              have hle1 : 1 - ε ≤ 1 := by linarith [hε.1]
              calc (1 - ε) * β * u t₀ .I
                _ ≤ 1 * β * u t₀ .I :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 hβ) hI₀_nonneg
                _ = β * u t₀ .I := by ring
                _ ≤ β * M := mul_le_mul_of_nonneg_left hI₀_le hβ
            have hcoef : 1 ≤ K + δ - (1 - ε) * β * u t₀ .I := by
              dsimp only [K]
              linarith
            nlinarith
          exact absurd hd_pos (not_lt_of_ge hd_nonpos)
        · have hC_eq : w t₀ = v .C t₀ := hRC_eq.trans hC_sub
          have hmin_C : ∀ s ∈ Set.Icc 0 T, v .C t₀ ≤ v .C s := fun s hs ↦
            hC_eq.symm.trans_le ((ht₀_min hs).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hd_nonpos := nonpos_of_hasDerivAt_of_isMinOn_Icc ht₀_pos ht₀_mem.2
            (hv_deriv .C) hmin_C
          have hEC : E * u t₀ .C = w t₀ - η := by simp only [E, v] at hC_eq ⊢; linarith
          have hER : w t₀ - η ≤ E * u t₀ .R := by simp only [E, v] at hw_le_R ⊢; linarith
          have hd_pos : 0 < E * (-K) * u t₀ .C + E * sircReaction β μ ε γ δ (u t₀) .C := by
            rw [sircReaction_C]
            have h1 : E * (-K) * u t₀ .C + E * (δ * u t₀ .R - β * u t₀ .C * u t₀ .I - μ * u t₀ .C) =
                (-K - β * u t₀ .I - μ) * (E * u t₀ .C) + δ * (E * u t₀ .R) := by ring
            rw [h1, hEC]
            have hδ_term : δ * (w t₀ - η) ≤ δ * (E * u t₀ .R) :=
              mul_le_mul_of_nonneg_left hER hδ
            have hcoef : 1 ≤ K + β * u t₀ .I + μ - δ := by
              dsimp only [K]
              nlinarith
            nlinarith
          exact absurd hd_pos (not_lt_of_ge hd_nonpos)
    intro t ht
    have hwt : 0 ≤ w t := hw_nonneg.trans (ht₀_min ht)
    exact ⟨hwt.trans (min_le_left _ _),
      hwt.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hwt.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hnonneg_of_exp : ∀ {x c : ℝ}, 0 < c → (∀ η : ℝ, 0 < η → 0 ≤ c * x + η) → 0 ≤ x := by
    intro x c hc hall
    by_contra hx
    push Not at hx
    have hcx : c * x < 0 := mul_neg_of_pos_of_neg hc hx
    have hspec := hall (-(c * x) / 2) (by linarith)
    linarith
  intro t ht i
  have hE : 0 < Real.exp (-K * t) := Real.exp_pos _
  cases i with
  | S => exact hnonneg_of_exp hE fun η hη ↦ (hbarrier η hη t ht).1
  | I => exact hI_nonneg t ht
  | R => exact hnonneg_of_exp hE fun η hη ↦ (hbarrier η hη t ht).2.1
  | C => exact hnonneg_of_exp hE fun η hη ↦ (hbarrier η hη t ht).2.2

/-- Absence-of-cross-immunity reduction: when `ε = 1` (`1 - ε = 0`), the combined susceptible
plus cross-immune fraction `S + C` together with `I` and `R` satisfies the closed three-compartment
SIRS ordinary differential system, independent of `μ`. -/
theorem IsSIRCODESolution.sirs_reduction_of_eps_eq_one {β μ ε γ δ : ℝ}
    {u₀ : SIRCCompartment → ℝ} {u : ℝ → SIRCCompartment → ℝ} {T t : ℝ}
    (hu : IsSIRCODESolution β μ ε γ δ u₀ u T) (hε : ε = 1) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun s ↦ u s .S + u s .C) (-β * (u t .S + u t .C) * u t .I + δ * u t .R) t ∧
    HasDerivAt (fun s ↦ u s .I) (β * (u t .S + u t .C) * u t .I - γ * u t .I) t ∧
    HasDerivAt (fun s ↦ u s .R) (γ * u t .I - δ * u t .R) t := by
  subst hε
  refine ⟨?_, ?_, ?_⟩
  · convert (hu.2 t ht .S).add (hu.2 t ht .C) using 1
    rw [sircReaction_S, sircReaction_C]
    ring
  · convert hu.2 t ht .I using 1
    rw [sircReaction_I]
    ring
  · convert hu.2 t ht .R using 1
    rw [sircReaction_R]
    ring

/-! ### 4. Mean Field Game Running Strategy Cost -/

/-- Asymmetric piecewise quartic running cost of strategy implementation `α`, penalizing
transitions toward stricter isolation (`α ≤ 0`) more heavily than increased contact (`α > 0`). -/
noncomputable def strategyCost (α : ℝ) : ℝ :=
  if α ≤ 0 then α ^ 2 * (100 + α ^ 2) / 2 else α ^ 2 * (20 + α ^ 2) / 2

/-- Compartment-indexed spacetime running strategy cost field `(i, α, t, x) ↦ strategyCost α`. -/
noncomputable def strategyCostField (_i : SIRCCompartment) (α _t _x : ℝ) : ℝ :=
  strategyCost α

/-- Derivative of `strategyCost` with respect to the control variable `α`. -/
noncomputable def strategyCostDeriv (α : ℝ) : ℝ :=
  if α ≤ 0 then α * (100 + 2 * α ^ 2) else α * (20 + 2 * α ^ 2)

theorem strategyCost_def (α : ℝ) :
    strategyCost α = if α ≤ 0 then α ^ 2 * (100 + α ^ 2) / 2 else α ^ 2 * (20 + α ^ 2) / 2 := by rfl

theorem strategyCost_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    strategyCost α = α ^ 2 * (100 + α ^ 2) / 2 := by
  simp only [strategyCost_def, hα, ↓reduceIte]

theorem strategyCost_of_pos {α : ℝ} (hα : 0 < α) :
    strategyCost α = α ^ 2 * (20 + α ^ 2) / 2 := by
  simp only [strategyCost_def, hα.not_ge, ↓reduceIte]

theorem strategyCostField_def (i : SIRCCompartment) (α t x : ℝ) :
    strategyCostField i α t x = strategyCost α := by rfl

@[simp, grind =]
theorem strategyCostField_apply (i : SIRCCompartment) (α t x : ℝ) :
    strategyCostField i α t x = strategyCost α := by rfl

theorem strategyCostDeriv_def (α : ℝ) :
    strategyCostDeriv α =
      if α ≤ 0 then α * (100 + 2 * α ^ 2) else α * (20 + 2 * α ^ 2) := by rfl

theorem strategyCostDeriv_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    strategyCostDeriv α = α * (100 + 2 * α ^ 2) := by
  simp only [strategyCostDeriv_def, hα, ↓reduceIte]

theorem strategyCostDeriv_of_pos {α : ℝ} (hα : 0 < α) :
    strategyCostDeriv α = α * (20 + 2 * α ^ 2) := by
  simp only [strategyCostDeriv_def, hα.not_ge, ↓reduceIte]

/-- The running strategy cost is nonnegative for every control value `α : ℝ`. -/
theorem strategyCost_nonneg (α : ℝ) : 0 ≤ strategyCost α := by
  rw [strategyCost_def]
  split_ifs <;> positivity

@[simp, grind =]
theorem strategyCost_zero : strategyCost 0 = 0 := by
  rw [strategyCost_def]
  norm_num

@[simp, grind =]
theorem strategyCostDeriv_zero : strategyCostDeriv 0 = 0 := by
  rw [strategyCostDeriv_def]
  norm_num

@[simp, grind =]
theorem strategyCostDeriv_eq_zero_iff {α : ℝ} : strategyCostDeriv α = 0 ↔ α = 0 := by
  rw [strategyCostDeriv_def]
  split_ifs with hα
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · exact h1
      · exfalso
        nlinarith [sq_nonneg α]
    · rintro rfl
      ring
  · push Not at hα
    constructor
    · intro h
      exfalso
      have hpos : 0 < α * (20 + 2 * α ^ 2) := by positivity
      linarith
    · rintro rfl
      exact absurd rfl hα.ne'

private lemma hasDerivAt_quarticPiece (c α : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 * (c + y ^ 2) / 2) (α * (c + 2 * α ^ 2)) α := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * α ^ (2 - 1) * 1) α :=
    (hasDerivAt_id' α).fun_pow 2
  have hinner : HasDerivAt (fun y : ℝ ↦ c + y ^ 2) (2 * α ^ (2 - 1) * 1) α :=
    hsq.const_add c
  have hprod := (hsq.fun_mul hinner).div_const 2
  have hd : ((2 * α ^ (2 - 1) * 1) * (c + α ^ 2) + α ^ 2 * (2 * α ^ (2 - 1) * 1)) / 2 =
      α * (c + 2 * α ^ 2) := by ring
  rwa [hd] at hprod

/-- `strategyCost` is everywhere differentiable on `ℝ` with derivative `strategyCostDeriv`. -/
theorem hasDerivAt_strategyCost (α : ℝ) :
    HasDerivAt strategyCost (strategyCostDeriv α) α := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [strategyCostDeriv_of_nonpos hneg.le]
    refine (hasDerivAt_quarticPiece 100 α).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy
    exact strategyCost_of_nonpos (le_of_lt hy)
  · rw [strategyCostDeriv_zero, hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hleft : HasDerivWithinAt strategyCost 0 (Set.Iio 0) 0 := by
        have hp : HasDerivWithinAt (fun y : ℝ ↦ y ^ 2 * (100 + y ^ 2) / 2) 0 (Set.Iio 0) 0 := by
          simpa using (hasDerivAt_quarticPiece 100 0).hasDerivWithinAt
        have hz : strategyCost 0 = 0 ^ 2 * (100 + 0 ^ 2) / 2 := by
          rw [strategyCost_zero]; norm_num
        exact hp.congr (fun y hy ↦ strategyCost_of_nonpos (le_of_lt hy)) hz
      exact (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hleft
    · have hright : HasDerivWithinAt strategyCost 0 (Set.Ioi 0) 0 := by
        have hp : HasDerivWithinAt (fun y : ℝ ↦ y ^ 2 * (20 + y ^ 2) / 2) 0 (Set.Ioi 0) 0 := by
          simpa using (hasDerivAt_quarticPiece 20 0).hasDerivWithinAt
        have hz : strategyCost 0 = 0 ^ 2 * (20 + 0 ^ 2) / 2 := by
          rw [strategyCost_zero]; norm_num
        exact hp.congr (fun y hy ↦ strategyCost_of_pos hy) hz
      exact (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hright
  · rw [strategyCostDeriv_of_pos hpos]
    refine (hasDerivAt_quarticPiece 20 α).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy
    exact strategyCost_of_pos hy

@[simp]
theorem deriv_strategyCost : deriv strategyCost = strategyCostDeriv :=
  funext fun α ↦ (hasDerivAt_strategyCost α).deriv

/-- `strategyCost` is differentiable on `ℝ`. -/
theorem differentiable_strategyCost : Differentiable ℝ strategyCost :=
  fun α ↦ (hasDerivAt_strategyCost α).differentiableAt

/-- `strategyCost` is continuous on `ℝ`. -/
theorem continuous_strategyCost : Continuous strategyCost :=
  differentiable_strategyCost.continuous

/-- `strategyCostDeriv` is continuous across `ℝ`, including at the piecewise junction `α = 0`. -/
theorem continuous_strategyCostDeriv : Continuous strategyCostDeriv := by
  have h1 : Continuous fun α : ℝ ↦ α * (100 + 2 * α ^ 2) := by fun_prop
  have h2 : Continuous fun α : ℝ ↦ α * (20 + 2 * α ^ 2) := by fun_prop
  exact continuous_if_le continuous_id continuous_const h1.continuousOn h2.continuousOn
    (by intro α hα; subst hα; ring)

/-- `strategyCostDeriv` is strictly increasing on `(-∞, +∞)`. -/
theorem strictMono_strategyCostDeriv : StrictMono strategyCostDeriv := by
  intro a b hab
  by_cases hb : b ≤ 0
  · have ha : a ≤ 0 := hab.le.trans hb
    rw [strategyCostDeriv_of_nonpos ha, strategyCostDeriv_of_nonpos hb]
    have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg (a + b)
    nlinarith [sq_nonneg a, sq_nonneg b]
  · push Not at hb
    by_cases ha : a ≤ 0
    · rw [strategyCostDeriv_of_nonpos ha, strategyCostDeriv_of_pos hb]
      have hleft : a * (100 + 2 * a ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha (by positivity)
      have hright : 0 < b * (20 + 2 * b ^ 2) := by positivity
      exact hleft.trans_lt hright
    · push Not at ha
      rw [strategyCostDeriv_of_pos ha, strategyCostDeriv_of_pos hb]
      have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg (a + b)
      nlinarith [sq_nonneg a, sq_nonneg b]

/-- `strategyCostDeriv` is a bijection from `ℝ` onto `ℝ`. -/
theorem bijective_strategyCostDeriv : Function.Bijective strategyCostDeriv := by
  refine ⟨strictMono_strategyCostDeriv.injective, fun z ↦ ?_⟩
  let L : ℝ := min 0 z - 1
  let R : ℝ := max 0 z + 1
  have hL_neg : L < 0 := by dsimp only [L]; linarith [min_le_left 0 z]
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_left 0 z]
  have hLR : L ≤ R := hL_neg.le.trans hR_pos.le
  have hL_val : strategyCostDeriv L ≤ z := by
    rw [strategyCostDeriv_of_nonpos hL_neg.le]
    have hL_le_z : L ≤ z := by dsimp only [L]; linarith [min_le_right 0 z]
    nlinarith [sq_nonneg L]
  have hR_val : z ≤ strategyCostDeriv R := by
    rw [strategyCostDeriv_of_pos hR_pos]
    have hz_le_R : z ≤ R := by dsimp only [R]; linarith [le_max_right 0 z]
    nlinarith [sq_nonneg R]
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc hLR continuous_strategyCostDeriv.continuousOn
    ⟨hL_val, hR_val⟩
  exact ⟨α, hα⟩

/-- Unique solvability of the scalar optimality equation `strategyCostDeriv α = z` for any
`z : ℝ`. -/
theorem existsUnique_strategyCostDeriv_eq (z : ℝ) : ∃! α : ℝ, strategyCostDeriv α = z :=
  bijective_strategyCostDeriv.existsUnique z

/-- The inverse map of `strategyCostDeriv`, sending `z` to the unique `α : ℝ` satisfying
`strategyCostDeriv α = z`. -/
noncomputable def invStrategyCostDeriv (z : ℝ) : ℝ :=
  Classical.choose (existsUnique_strategyCostDeriv_eq z).exists

theorem invStrategyCostDeriv_def (z : ℝ) :
    invStrategyCostDeriv z = Classical.choose (existsUnique_strategyCostDeriv_eq z).exists := by rfl

@[simp, grind =]
theorem strategyCostDeriv_invStrategyCostDeriv (z : ℝ) :
    strategyCostDeriv (invStrategyCostDeriv z) = z :=
  Classical.choose_spec (existsUnique_strategyCostDeriv_eq z).exists

@[simp, grind =]
theorem invStrategyCostDeriv_strategyCostDeriv (α : ℝ) :
    invStrategyCostDeriv (strategyCostDeriv α) = α :=
  strictMono_strategyCostDeriv.injective (strategyCostDeriv_invStrategyCostDeriv _)

@[simp, grind =]
theorem invStrategyCostDeriv_zero : invStrategyCostDeriv 0 = 0 := by
  simpa only [strategyCostDeriv_zero] using invStrategyCostDeriv_strategyCostDeriv 0

private noncomputable def strategyCostDerivOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective strategyCostDeriv strictMono_strategyCostDeriv
    bijective_strategyCostDeriv.surjective

private lemma invStrategyCostDeriv_eq_orderIso_symm :
    invStrategyCostDeriv = strategyCostDerivOrderIso.symm := by
  funext z
  apply strictMono_strategyCostDeriv.injective
  rw [strategyCostDeriv_invStrategyCostDeriv]
  exact (strategyCostDerivOrderIso.apply_symm_apply z).symm

/-- `invStrategyCostDeriv` is strictly increasing on `ℝ`. -/
theorem strictMono_invStrategyCostDeriv : StrictMono invStrategyCostDeriv := by
  rw [invStrategyCostDeriv_eq_orderIso_symm]
  exact strategyCostDerivOrderIso.symm.strictMono

/-- `invStrategyCostDeriv` is continuous on `ℝ`. -/
theorem continuous_invStrategyCostDeriv : Continuous invStrategyCostDeriv := by
  rw [invStrategyCostDeriv_eq_orderIso_symm]
  exact strategyCostDerivOrderIso.symm.continuous

/-! ### 5. State Payment and External Corrective Control -/

/-- Compartment-dependent current-state payment `g_i(t, x, m)`, capturing economies-of-scale
saturation `c₁ i * (1 - x) * m / (1 + c₂ i * m)` for non-infected groups `{S, R, C}` and linear
isolation incentive `c₁ .I * m * x` for infected agents `I`. -/
noncomputable def statePayment (c₁ c₂ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    (_t x m : ℝ) : ℝ :=
  match i with
  | .I => c₁ .I * m * x
  | _ => c₁ i * (1 - x) * m / (1 + c₂ i * m)

/-- Partial derivative `∂g_i / ∂m_i` of `statePayment` with respect to the compartment density
argument `m`. -/
noncomputable def statePaymentDerivM (c₁ c₂ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    (_t x m : ℝ) : ℝ :=
  match i with
  | .I => c₁ .I * x
  | _ => c₁ i * (1 - x) / (1 + c₂ i * m) ^ 2

theorem statePayment_def (c₁ c₂ : SIRCCompartment → ℝ) (i : SIRCCompartment) (t x m : ℝ) :
    statePayment c₁ c₂ i t x m =
      match i with
      | .I => c₁ .I * m * x
      | _ => c₁ i * (1 - x) * m / (1 + c₂ i * m) := by rfl

@[simp, grind =]
theorem statePayment_S (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePayment c₁ c₂ .S t x m = c₁ .S * (1 - x) * m / (1 + c₂ .S * m) := by rfl

@[simp, grind =]
theorem statePayment_I (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePayment c₁ c₂ .I t x m = c₁ .I * m * x := by rfl

@[simp, grind =]
theorem statePayment_R (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePayment c₁ c₂ .R t x m = c₁ .R * (1 - x) * m / (1 + c₂ .R * m) := by rfl

@[simp, grind =]
theorem statePayment_C (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePayment c₁ c₂ .C t x m = c₁ .C * (1 - x) * m / (1 + c₂ .C * m) := by rfl

theorem statePaymentDerivM_def (c₁ c₂ : SIRCCompartment → ℝ) (i : SIRCCompartment) (t x m : ℝ) :
    statePaymentDerivM c₁ c₂ i t x m =
      match i with
      | .I => c₁ .I * x
      | _ => c₁ i * (1 - x) / (1 + c₂ i * m) ^ 2 := by rfl

@[simp, grind =]
theorem statePaymentDerivM_S (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePaymentDerivM c₁ c₂ .S t x m = c₁ .S * (1 - x) / (1 + c₂ .S * m) ^ 2 := by rfl

@[simp, grind =]
theorem statePaymentDerivM_I (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePaymentDerivM c₁ c₂ .I t x m = c₁ .I * x := by rfl

@[simp, grind =]
theorem statePaymentDerivM_R (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePaymentDerivM c₁ c₂ .R t x m = c₁ .R * (1 - x) / (1 + c₂ .R * m) ^ 2 := by rfl

@[simp, grind =]
theorem statePaymentDerivM_C (c₁ c₂ : SIRCCompartment → ℝ) (t x m : ℝ) :
    statePaymentDerivM c₁ c₂ .C t x m = c₁ .C * (1 - x) / (1 + c₂ .C * m) ^ 2 := by rfl

private lemma hasDerivAt_rational_payment (a b m : ℝ) (hden : 1 + b * m ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ a * y / (1 + b * y)) (a / (1 + b * m) ^ 2) m := by
  have hnum : HasDerivAt (fun y : ℝ ↦ a * y) (a * 1) m := (hasDerivAt_id' m).const_mul a
  have hden_d : HasDerivAt (fun y : ℝ ↦ 1 + b * y) (b * 1) m :=
    ((hasDerivAt_id' m).const_mul b).const_add 1
  have hq := hnum.fun_div hden_d hden
  have hd : (a * 1 * (1 + b * m) - a * m * (b * 1)) / (1 + b * m) ^ 2 =
      a / (1 + b * m) ^ 2 := by ring
  rwa [hd] at hq

/-- Derivative of `m ↦ statePayment c₁ c₂ i t x m` with respect to density `m` whenever the
denominator `1 + c₂ i * m` is nonzero. -/
theorem hasDerivAt_statePayment (c₁ c₂ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    (t x m : ℝ) (hden : 1 + c₂ i * m ≠ 0) :
    HasDerivAt (fun y ↦ statePayment c₁ c₂ i t x y) (statePaymentDerivM c₁ c₂ i t x m) m := by
  cases i with
  | S => exact hasDerivAt_rational_payment (c₁ .S * (1 - x)) (c₂ .S) m hden
  | I =>
    rw [statePaymentDerivM_I]
    have hlin : HasDerivAt (fun y : ℝ ↦ c₁ .I * x * y) (c₁ .I * x * 1) m :=
      (hasDerivAt_id' m).const_mul (c₁ .I * x)
    rw [mul_one] at hlin
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [statePayment_I]
    ring
  | R => exact hasDerivAt_rational_payment (c₁ .R * (1 - x)) (c₂ .R) m hden
  | C => exact hasDerivAt_rational_payment (c₁ .C * (1 - x)) (c₂ .C) m hden

/-- Specialization of `hasDerivAt_statePayment` to nonnegative parameter `0 ≤ c₂ i` and
nonnegative density `0 ≤ m`, where `1 + c₂ i * m ≥ 1 > 0` holds automatically. -/
theorem hasDerivAt_statePayment_of_nonneg (c₁ c₂ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    (t x m : ℝ) (hc₂ : 0 ≤ c₂ i) (hm : 0 ≤ m) :
    HasDerivAt (fun y ↦ statePayment c₁ c₂ i t x y) (statePaymentDerivM c₁ c₂ i t x m) m :=
  hasDerivAt_statePayment c₁ c₂ i t x m (by positivity)

/-- External government corrective control `ρ_i(αHat, t, x)` leaving compliant strategies
(`αHat ≤ 0`) unchanged and penalizing non-compliant strategies (`αHat > 0`) by `-c₃ i * αHat`. -/
noncomputable def correctiveControl (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    (αHat _t _x : ℝ) : ℝ :=
  if αHat ≤ 0 then 0 else -c₃ i * αHat

/-- Total effective strategy `α_i(t, x) = αHat_i(t, x) + ρ_i(αHat_i(t, x), t, x)` combining the
representative agent's strategy `αHat` with an external corrective control `ρ`. -/
noncomputable def totalControlWithExternal (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  αHat i t x + ρ i (αHat i t x) t x

theorem correctiveControl_def (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment) (αHat t x : ℝ) :
    correctiveControl c₃ i αHat t x = if αHat ≤ 0 then 0 else -c₃ i * αHat := by rfl

@[simp, grind =]
theorem correctiveControl_of_nonpos (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    {αHat : ℝ} (t x : ℝ) (hα : αHat ≤ 0) :
    correctiveControl c₃ i αHat t x = 0 := by
  simp only [correctiveControl_def, hα, ↓reduceIte]

@[simp, grind =]
theorem correctiveControl_of_pos (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    {αHat : ℝ} (t x : ℝ) (hα : 0 < αHat) :
    correctiveControl c₃ i αHat t x = -c₃ i * αHat := by
  simp only [correctiveControl_def, hα.not_ge, ↓reduceIte]

/-- At zero personal strategy `αHat = 0`, the piecewise corrective control vanishes. -/
@[grind =]
theorem correctiveControl_zero (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    correctiveControl c₃ i 0 t x = 0 := by
  simp only [correctiveControl_def, le_rfl, ↓reduceIte]

theorem totalControlWithExternal_def (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    totalControlWithExternal ρ αHat i t x = αHat i t x + ρ i (αHat i t x) t x := by rfl

@[simp, grind =]
theorem totalControlWithExternal_apply (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    totalControlWithExternal ρ αHat i t x = αHat i t x + ρ i (αHat i t x) t x := by rfl

/-- Zero-preservation of `correctiveControl`: wherever `αHat i t x = 0`, the total control
`totalControlWithExternal (correctiveControl c₃) αHat i t x` also vanishes. -/
theorem totalControlWithExternal_correctiveControl_eq_zero_of_eq_zero
    (c₃ : SIRCCompartment → ℝ) {αHat : SIRCCompartment → ℝ → ℝ → ℝ}
    {i : SIRCCompartment} {t x : ℝ} (h0 : αHat i t x = 0) :
    totalControlWithExternal (correctiveControl c₃) αHat i t x = 0 := by
  simp [h0]

/-- Boundary condition preservation: if `αHat` satisfies the homogeneous Dirichlet boundary
conditions at `x = 0` and `x = 1` across `[0, T]`, then the total control under
`correctiveControl c₃` satisfies the same homogeneous boundary conditions. -/
theorem totalControlWithExternal_correctiveControl_boundary
    (c₃ : SIRCCompartment → ℝ) {αHat : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ}
    (hbc : ∀ t ∈ Set.Icc 0 T, ∀ i : SIRCCompartment, αHat i t 0 = 0 ∧ αHat i t 1 = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ i : SIRCCompartment,
      totalControlWithExternal (correctiveControl c₃) αHat i t 0 = 0 ∧
      totalControlWithExternal (correctiveControl c₃) αHat i t 1 = 0 := by
  intro t ht i
  obtain ⟨h0, h1⟩ := hbc t ht i
  exact ⟨totalControlWithExternal_correctiveControl_eq_zero_of_eq_zero c₃ h0,
    totalControlWithExternal_correctiveControl_eq_zero_of_eq_zero c₃ h1⟩

/-- For strictly negative strategies `αHat < 0`, `correctiveControl c₃` has derivative `0` with
respect to `αHat`. -/
theorem hasDerivAt_correctiveControl_of_neg (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    {αHat : ℝ} (t x : ℝ) (hα : αHat < 0) :
    HasDerivAt (fun a ↦ correctiveControl c₃ i a t x) 0 αHat := by
  refine (hasDerivAt_const αHat (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hα] with a ha
  exact correctiveControl_of_nonpos c₃ i t x (le_of_lt ha)

/-- For strictly positive strategies `0 < αHat`, `correctiveControl c₃` has derivative `-c₃ i`
with respect to `αHat`. -/
theorem hasDerivAt_correctiveControl_of_pos (c₃ : SIRCCompartment → ℝ) (i : SIRCCompartment)
    {αHat : ℝ} (t x : ℝ) (hα : 0 < αHat) :
    HasDerivAt (fun a ↦ correctiveControl c₃ i a t x) (-c₃ i) αHat := by
  have hlin : HasDerivAt (fun a : ℝ ↦ -c₃ i * a) (-c₃ i * 1) αHat :=
    (hasDerivAt_id' αHat).const_mul (-c₃ i)
  rw [mul_one] at hlin
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with a ha
  exact correctiveControl_of_pos c₃ i t x ha

/-! ### 6. Benchmark Initial Spatial Distribution and Novosibirsk Dataset -/

/-- Right-boundary quadratic correction coefficient `a_i` ensuring zero spatial derivative at
`x = 1` for the Gaussian-plus-quadratic initial profile. -/
noncomputable def initCoeffA (xc σc : ℝ) : ℝ :=
  Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) / (2 * σc ^ 3 * Real.sqrt (2 * Real.pi))

/-- Left-boundary quadratic correction coefficient `b_i` ensuring zero spatial derivative at
`x = 0` for the Gaussian-plus-quadratic initial profile. -/
noncomputable def initCoeffB (xc σc : ℝ) : ℝ :=
  Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 3 * Real.sqrt (2 * Real.pi))

/-- Unnormalized Gaussian-plus-quadratic spatial profile on `[0, 1]` with center `xc` and spread
`σc`. -/
noncomputable def initBracket (xc σc x : ℝ) : ℝ :=
  Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) / (σc * Real.sqrt (2 * Real.pi)) +
    initCoeffA xc σc * x ^ 2 + initCoeffB xc σc * (1 - x) ^ 2

/-- Normalization constant `B_i = ∫ x in 0..1, initBracket xc σc x` of the benchmark initial
spatial profile. -/
noncomputable def initNormFactor (xc σc : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, initBracket xc σc x

/-- Normalized initial spatial density `m_{0i}(x) = (A / B) * initBracket xc σc x` with prescribed
compartment mass `A` over `[0, 1]`. -/
noncomputable def initDensity (A xc σc x : ℝ) : ℝ :=
  (A / initNormFactor xc σc) * initBracket xc σc x

theorem initCoeffA_def (xc σc : ℝ) :
    initCoeffA xc σc =
      Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) /
        (2 * σc ^ 3 * Real.sqrt (2 * Real.pi)) := by rfl

theorem initCoeffB_def (xc σc : ℝ) :
    initCoeffB xc σc =
      Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc /
        (2 * σc ^ 3 * Real.sqrt (2 * Real.pi)) := by rfl

theorem initBracket_def (xc σc x : ℝ) :
    initBracket xc σc x =
      Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) / (σc * Real.sqrt (2 * Real.pi)) +
        initCoeffA xc σc * x ^ 2 + initCoeffB xc σc * (1 - x) ^ 2 := by rfl

theorem initNormFactor_def (xc σc : ℝ) :
    initNormFactor xc σc = ∫ x in (0 : ℝ)..1, initBracket xc σc x := by rfl

theorem initDensity_def (A xc σc x : ℝ) :
    initDensity A xc σc x = (A / initNormFactor xc σc) * initBracket xc σc x := by rfl

private lemma initCoeffA_nonneg {xc σc : ℝ} (hσ : 0 < σc) (hxc : xc ≤ 1) :
    0 ≤ initCoeffA xc σc := by
  rw [initCoeffA_def]
  have h1 : 0 ≤ 1 - xc := sub_nonneg.mpr hxc
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma initCoeffB_nonneg {xc σc : ℝ} (hσ : 0 < σc) (hxc : 0 ≤ xc) :
    0 ≤ initCoeffB xc σc := by
  rw [initCoeffB_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma initBracket_pos_all {xc σc : ℝ} (hσ : 0 < σc) (hxc : xc ∈ Set.Icc 0 1) (x : ℝ) :
    0 < initBracket xc σc x := by
  rw [initBracket_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgauss : 0 < Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) / (σc * Real.sqrt (2 * Real.pi)) := by
    positivity
  have hA : 0 ≤ initCoeffA xc σc * x ^ 2 :=
    mul_nonneg (initCoeffA_nonneg hσ hxc.2) (sq_nonneg x)
  have hB : 0 ≤ initCoeffB xc σc * (1 - x) ^ 2 :=
    mul_nonneg (initCoeffB_nonneg hσ hxc.1) (sq_nonneg (1 - x))
  linarith

private lemma contDiff_initBracket (xc σc : ℝ) : ContDiff ℝ ⊤ (initBracket xc σc) := by
  unfold initBracket
  fun_prop

/-- For `0 < σc` and `xc ∈ [0, 1]`, the unnormalized profile `initBracket xc σc x` is strictly
positive for every `x ∈ [0, 1]`. -/
theorem initBracket_pos {xc σc : ℝ} (hσ : 0 < σc) (hxc : xc ∈ Set.Icc 0 1) :
    ∀ x ∈ Set.Icc 0 1, 0 < initBracket xc σc x := by
  intro x hx
  rw [initBracket_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgauss : 0 < Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) / (σc * Real.sqrt (2 * Real.pi)) := by
    positivity
  have hA : 0 ≤ initCoeffA xc σc * x ^ 2 :=
    mul_nonneg (initCoeffA_nonneg hσ hxc.2) (pow_nonneg hx.1 2)
  have hB : 0 ≤ initCoeffB xc σc * (1 - x) ^ 2 :=
    mul_nonneg (initCoeffB_nonneg hσ hxc.1) (pow_nonneg (sub_nonneg.mpr hx.2) 2)
  linarith

/-- For `0 < σc` and `xc ∈ [0, 1]`, the normalization integral `initNormFactor xc σc` is strictly
positive. -/
theorem initNormFactor_pos {xc σc : ℝ} (hσ : 0 < σc) (hxc : xc ∈ Set.Icc 0 1) :
    0 < initNormFactor xc σc := by
  rw [initNormFactor_def]
  refine intervalIntegral.integral_pos zero_lt_one
    (contDiff_initBracket xc σc).continuous.continuousOn
    (fun x hx ↦ (initBracket_pos hσ hxc x ⟨hx.1.le, hx.2⟩).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, initBracket_pos hσ hxc 0 ⟨le_rfl, zero_le_one⟩⟩

/-- For `0 ≤ A`, `0 < σc`, and `xc ∈ [0, 1]`, the normalized initial spatial density
`initDensity A xc σc` is nonnegative across all `x : ℝ`. -/
theorem initDensity_nonneg {A xc σc : ℝ} (hA : 0 ≤ A) (hσ : 0 < σc) (hxc : xc ∈ Set.Icc 0 1) :
    ∀ x : ℝ, 0 ≤ initDensity A xc σc x := by
  intro x
  rw [initDensity_def]
  exact mul_nonneg (div_nonneg hA (initNormFactor_pos hσ hxc).le)
    (initBracket_pos_all hσ hxc x).le

/-- Exact mass normalization: for `0 < σc` and `xc ∈ [0, 1]`, the integral of
`initDensity A xc σc` over `[0, 1]` equals `A`. -/
theorem integral_initDensity (A : ℝ) {xc σc : ℝ} (hσ : 0 < σc) (hxc : xc ∈ Set.Icc 0 1) :
    ∫ x in (0 : ℝ)..1, initDensity A xc σc x = A := by
  simp only [initDensity_def, intervalIntegral.integral_const_mul, ← initNormFactor_def]
  exact div_mul_cancel₀ A (initNormFactor_pos hσ hxc).ne'

/-- The initial spatial density `initDensity A xc σc` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_initDensity (A xc σc : ℝ) : ContDiff ℝ ⊤ (initDensity A xc σc) := by
  have h : initDensity A xc σc = fun x ↦ (A / initNormFactor xc σc) * initBracket xc σc x := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_initBracket xc σc)

private lemma hasDerivAt_initBracket (xc σc x : ℝ) :
    HasDerivAt (initBracket xc σc)
      (-(Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) * (x - xc)) /
          (σc ^ 3 * Real.sqrt (2 * Real.pi)) +
        initCoeffA xc σc * (2 * x) - initCoeffB xc σc * (2 * (1 - x))) x := by
  have hshift : HasDerivAt (fun y : ℝ ↦ y - xc) 1 x := (hasDerivAt_id' x).sub_const xc
  have hsq : HasDerivAt (fun y : ℝ ↦ (y - xc) ^ 2) (2 * (x - xc) ^ (2 - 1) * 1) x :=
    hshift.fun_pow 2
  have harg0 := hsq.fun_neg.div_const (2 * σc ^ 2)
  have harg_eq : -(2 * (x - xc) ^ (2 - 1) * 1) / (2 * σc ^ 2) = -(x - xc) / σc ^ 2 := by
    calc -(2 * (x - xc) ^ (2 - 1) * 1) / (2 * σc ^ 2)
      _ = 2 * -(x - xc) / (2 * σc ^ 2) := by ring
      _ = -(x - xc) / σc ^ 2 := mul_div_mul_left (-(x - xc)) (σc ^ 2) two_ne_zero
  rw [harg_eq] at harg0
  have hgauss0 := harg0.exp.div_const (σc * Real.sqrt (2 * Real.pi))
  have hgauss_eq :
      Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) * (-(x - xc) / σc ^ 2) /
          (σc * Real.sqrt (2 * Real.pi)) =
        -(Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) * (x - xc)) /
          (σc ^ 3 * Real.sqrt (2 * Real.pi)) := by
    rw [mul_div_assoc, div_div]
    ring
  rw [hgauss_eq] at hgauss0
  have hquadA0 : HasDerivAt (fun y : ℝ ↦ initCoeffA xc σc * y ^ 2)
      (initCoeffA xc σc * (2 * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id' x).fun_pow 2).const_mul (initCoeffA xc σc)
  have h1m : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have hquadB0 : HasDerivAt (fun y : ℝ ↦ initCoeffB xc σc * (1 - y) ^ 2)
      (initCoeffB xc σc * (2 * (1 - x) ^ (2 - 1) * (0 - 1))) x :=
    (h1m.fun_pow 2).const_mul (initCoeffB xc σc)
  have hsum := (hgauss0.fun_add hquadA0).fun_add hquadB0
  have hsum_eq :
      -(Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) * (x - xc)) /
          (σc ^ 3 * Real.sqrt (2 * Real.pi)) +
        initCoeffA xc σc * (2 * x ^ (2 - 1) * 1) +
        initCoeffB xc σc * (2 * (1 - x) ^ (2 - 1) * (0 - 1)) =
      -(Real.exp (-(x - xc) ^ 2 / (2 * σc ^ 2)) * (x - xc)) /
          (σc ^ 3 * Real.sqrt (2 * Real.pi)) +
        initCoeffA xc σc * (2 * x) - initCoeffB xc σc * (2 * (1 - x)) := by ring
  rw [hsum_eq] at hsum
  exact hsum

/-- Homogeneous Neumann boundary condition at `x = 0`: the spatial derivative of
`initDensity A xc σc` vanishes at `x = 0`. -/
theorem deriv_initDensity_zero (A xc σc : ℝ) :
    deriv (initDensity A xc σc) 0 = 0 := by
  have hb := (hasDerivAt_initBracket xc σc 0).const_mul (A / initNormFactor xc σc)
  have hd0 : A / initNormFactor xc σc *
      (-(Real.exp (-(0 - xc) ^ 2 / (2 * σc ^ 2)) * (0 - xc)) /
          (σc ^ 3 * Real.sqrt (2 * Real.pi)) +
        initCoeffA xc σc * (2 * 0) - initCoeffB xc σc * (2 * (1 - 0))) = 0 := by
    rw [initCoeffB_def]
    have hcancel :
        Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 3 * Real.sqrt (2 * Real.pi)) *
            (2 * (1 - 0)) =
          Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (σc ^ 3 * Real.sqrt (2 * Real.pi)) := by
      calc Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 3 * Real.sqrt (2 * Real.pi)) *
            (2 * (1 - 0))
        _ = 2 * (Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc) /
              (2 * (σc ^ 3 * Real.sqrt (2 * Real.pi))) := by ring
        _ = Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (σc ^ 3 * Real.sqrt (2 * Real.pi)) :=
          mul_div_mul_left _ _ two_ne_zero
    rw [hcancel]
    have hexp : -(0 - xc) ^ 2 = -xc ^ 2 := by ring
    rw [hexp]
    ring
  rw [hd0] at hb
  exact hb.deriv

/-- Homogeneous Neumann boundary condition at `x = 1`: the spatial derivative of
`initDensity A xc σc` vanishes at `x = 1`. -/
theorem deriv_initDensity_one (A xc σc : ℝ) :
    deriv (initDensity A xc σc) 1 = 0 := by
  have hb := (hasDerivAt_initBracket xc σc 1).const_mul (A / initNormFactor xc σc)
  have hd1 : A / initNormFactor xc σc *
      (-(Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc)) /
          (σc ^ 3 * Real.sqrt (2 * Real.pi)) +
        initCoeffA xc σc * (2 * 1) - initCoeffB xc σc * (2 * (1 - 1))) = 0 := by
    rw [initCoeffA_def]
    have hcancel :
        Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) /
            (2 * σc ^ 3 * Real.sqrt (2 * Real.pi)) * (2 * 1) =
          Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) /
            (σc ^ 3 * Real.sqrt (2 * Real.pi)) := by
      calc Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) /
            (2 * σc ^ 3 * Real.sqrt (2 * Real.pi)) * (2 * 1)
        _ = 2 * (Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc)) /
              (2 * (σc ^ 3 * Real.sqrt (2 * Real.pi))) := by ring
        _ = Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) /
              (σc ^ 3 * Real.sqrt (2 * Real.pi)) :=
          mul_div_mul_left _ _ two_ne_zero
    rw [hcancel]
    ring
  rw [hd1] at hb
  exact hb.deriv

/-! ### Novosibirsk Regional Benchmark Constants -/

/-- Novosibirsk Period 1 (`05/01/20–06/30/20`) transmission rate `β = 0.2821`. -/
noncomputable def novosibirskBetaPeriod1 : ℝ := (2821 : ℝ) / 10000

/-- Novosibirsk Period 1 (`05/01/20–06/30/20`) recovery rate `γ = 0.2530`. -/
noncomputable def novosibirskGammaPeriod1 : ℝ := (2530 : ℝ) / 10000

/-- Novosibirsk Period 1 (`05/01/20–06/30/20`) immunity waning rate `δ = 0.3657`. -/
noncomputable def novosibirskDeltaPeriod1 : ℝ := (3657 : ℝ) / 10000

/-- Novosibirsk Period 1 (`05/01/20–06/30/20`) cross-immunity loss rate `μ = 0.0060`. -/
noncomputable def novosibirskMuPeriod1 : ℝ := (60 : ℝ) / 10000

/-- Novosibirsk Period 1 (`05/01/20–06/30/20`) cross-immune reinfection probability `ε = 0.0361`. -/
noncomputable def novosibirskEpsPeriod1 : ℝ := (361 : ℝ) / 10000

/-- Benchmark simulation time horizon `T = 100` days. -/
noncomputable def novosibirskHorizonT : ℝ := (100 : ℝ)

/-- Benchmark stochastic diffusion parameter `σ_i = √0.2` (`σ_i^2 = 0.2`). -/
noncomputable def novosibirskSigma : ℝ := Real.sqrt ((2 : ℝ) / 10)

/-- Benchmark individual non-compliance cost growth coefficient `c_{1i}` (`2` for `I`, `6` for
`S, R, C`). -/
noncomputable def novosibirskC1 (i : SIRCCompartment) : ℝ :=
  match i with
  | .I => 2
  | _ => 6

/-- Benchmark crowd-influence coefficient `c_{2i} = 0.9` across all compartments. -/
noncomputable def novosibirskC2 (_i : SIRCCompartment) : ℝ := (9 : ℝ) / 10

/-- Benchmark external quarantine penalty coefficient `c_{3i} = 0.7` across all compartments. -/
noncomputable def novosibirskC3 (_i : SIRCCompartment) : ℝ := (7 : ℝ) / 10

/-- Benchmark initial Gaussian center `x_i^c` for each compartment (`0.8, 0.2, 0.7, 0.3` for
`S, I, R, C`). -/
noncomputable def novosibirskInitCenter (i : SIRCCompartment) : ℝ :=
  match i with
  | .S => (8 : ℝ) / 10
  | .I => (2 : ℝ) / 10
  | .R => (7 : ℝ) / 10
  | .C => (3 : ℝ) / 10

/-- Benchmark initial Gaussian spread `σ_i^c` for each compartment (`0.1, 0.1, 0.2, 0.2` for
`S, I, R, C`). -/
noncomputable def novosibirskInitSpread (i : SIRCCompartment) : ℝ :=
  match i with
  | .S => (1 : ℝ) / 10
  | .I => (1 : ℝ) / 10
  | .R => (2 : ℝ) / 10
  | .C => (2 : ℝ) / 10

/-- Novosibirsk Period 1 (`05/01/20–06/30/20`) initial compartment proportions `A_i`. -/
noncomputable def novosibirskInitPropPeriod1 (i : SIRCCompartment) : ℝ :=
  match i with
  | .S => (999757 : ℝ) / 1000000
  | .I => (204 : ℝ) / 1000000
  | .R => (39 : ℝ) / 1000000
  | .C => 0

/-- Novosibirsk Period 1 initial spatial density `m_{0i}(x)` for compartment `i`. -/
noncomputable def novosibirskInitDensityPeriod1 (i : SIRCCompartment) (x : ℝ) : ℝ :=
  initDensity (novosibirskInitPropPeriod1 i) (novosibirskInitCenter i) (novosibirskInitSpread i) x

theorem novosibirskBetaPeriod1_def : novosibirskBetaPeriod1 = (2821 : ℝ) / 10000 := by rfl
theorem novosibirskGammaPeriod1_def : novosibirskGammaPeriod1 = (2530 : ℝ) / 10000 := by rfl
theorem novosibirskDeltaPeriod1_def : novosibirskDeltaPeriod1 = (3657 : ℝ) / 10000 := by rfl
theorem novosibirskMuPeriod1_def : novosibirskMuPeriod1 = (60 : ℝ) / 10000 := by rfl
theorem novosibirskEpsPeriod1_def : novosibirskEpsPeriod1 = (361 : ℝ) / 10000 := by rfl
theorem novosibirskHorizonT_def : novosibirskHorizonT = (100 : ℝ) := by rfl
theorem novosibirskSigma_def : novosibirskSigma = Real.sqrt ((2 : ℝ) / 10) := by rfl

theorem novosibirskC1_def (i : SIRCCompartment) :
    novosibirskC1 i = match i with | .I => 2 | _ => 6 := by rfl

@[simp, grind =] theorem novosibirskC1_S : novosibirskC1 .S = 6 := by rfl
@[simp, grind =] theorem novosibirskC1_I : novosibirskC1 .I = 2 := by rfl
@[simp, grind =] theorem novosibirskC1_R : novosibirskC1 .R = 6 := by rfl
@[simp, grind =] theorem novosibirskC1_C : novosibirskC1 .C = 6 := by rfl

theorem novosibirskC2_def (i : SIRCCompartment) : novosibirskC2 i = (9 : ℝ) / 10 := by rfl

@[simp, grind =]
theorem novosibirskC2_apply (i : SIRCCompartment) : novosibirskC2 i = (9 : ℝ) / 10 := by rfl

theorem novosibirskC3_def (i : SIRCCompartment) : novosibirskC3 i = (7 : ℝ) / 10 := by rfl

@[simp, grind =]
theorem novosibirskC3_apply (i : SIRCCompartment) : novosibirskC3 i = (7 : ℝ) / 10 := by rfl

theorem novosibirskInitCenter_def (i : SIRCCompartment) :
    novosibirskInitCenter i =
      match i with
      | .S => (8 : ℝ) / 10
      | .I => (2 : ℝ) / 10
      | .R => (7 : ℝ) / 10
      | .C => (3 : ℝ) / 10 := by rfl

@[simp, grind =] theorem novosibirskInitCenter_S : novosibirskInitCenter .S = (8 : ℝ) / 10 := by rfl
@[simp, grind =] theorem novosibirskInitCenter_I : novosibirskInitCenter .I = (2 : ℝ) / 10 := by rfl
@[simp, grind =] theorem novosibirskInitCenter_R : novosibirskInitCenter .R = (7 : ℝ) / 10 := by rfl
@[simp, grind =] theorem novosibirskInitCenter_C : novosibirskInitCenter .C = (3 : ℝ) / 10 := by rfl

theorem novosibirskInitSpread_def (i : SIRCCompartment) :
    novosibirskInitSpread i =
      match i with
      | .S => (1 : ℝ) / 10
      | .I => (1 : ℝ) / 10
      | .R => (2 : ℝ) / 10
      | .C => (2 : ℝ) / 10 := by rfl

@[simp, grind =] theorem novosibirskInitSpread_S : novosibirskInitSpread .S = (1 : ℝ) / 10 := by rfl
@[simp, grind =] theorem novosibirskInitSpread_I : novosibirskInitSpread .I = (1 : ℝ) / 10 := by rfl
@[simp, grind =] theorem novosibirskInitSpread_R : novosibirskInitSpread .R = (2 : ℝ) / 10 := by rfl
@[simp, grind =] theorem novosibirskInitSpread_C : novosibirskInitSpread .C = (2 : ℝ) / 10 := by rfl

theorem novosibirskInitPropPeriod1_def (i : SIRCCompartment) :
    novosibirskInitPropPeriod1 i =
      match i with
      | .S => (999757 : ℝ) / 1000000
      | .I => (204 : ℝ) / 1000000
      | .R => (39 : ℝ) / 1000000
      | .C => 0 := by rfl

@[simp, grind =]
theorem novosibirskInitPropPeriod1_S : novosibirskInitPropPeriod1 .S = (999757 : ℝ) / 1000000 :=
  by rfl

@[simp, grind =]
theorem novosibirskInitPropPeriod1_I : novosibirskInitPropPeriod1 .I = (204 : ℝ) / 1000000 := by rfl

@[simp, grind =]
theorem novosibirskInitPropPeriod1_R : novosibirskInitPropPeriod1 .R = (39 : ℝ) / 1000000 := by rfl

@[simp, grind =]
theorem novosibirskInitPropPeriod1_C : novosibirskInitPropPeriod1 .C = 0 := by rfl

theorem novosibirskInitDensityPeriod1_def (i : SIRCCompartment) (x : ℝ) :
    novosibirskInitDensityPeriod1 i x =
      initDensity (novosibirskInitPropPeriod1 i) (novosibirskInitCenter i)
        (novosibirskInitSpread i) x := by rfl

@[simp]
theorem novosibirskSigma_sq : novosibirskSigma ^ 2 = (2 : ℝ) / 10 := by
  rw [novosibirskSigma_def]
  exact Real.sq_sqrt (by positivity)

/-- The Novosibirsk Period 1 initial compartment proportions sum to `1`. -/
theorem sum_novosibirskInitPropPeriod1 :
    ∑ i : SIRCCompartment, novosibirskInitPropPeriod1 i = 1 := by
  rw [sum_sircCompartment]
  norm_num

/-- Every Novosibirsk initial spread `novosibirskInitSpread i` is strictly positive. -/
theorem novosibirskInitSpread_pos (i : SIRCCompartment) : 0 < novosibirskInitSpread i := by
  cases i <;> norm_num

/-- Every Novosibirsk initial center `novosibirskInitCenter i` belongs to `[0, 1]`. -/
theorem novosibirskInitCenter_mem_Icc (i : SIRCCompartment) :
    novosibirskInitCenter i ∈ Set.Icc 0 1 := by
  cases i <;> constructor <;> norm_num

/-- Every Novosibirsk Period 1 initial compartment proportion is nonnegative. -/
theorem novosibirskInitPropPeriod1_nonneg (i : SIRCCompartment) :
    0 ≤ novosibirskInitPropPeriod1 i := by
  cases i <;> norm_num

/-- Joint benchmark verification for the Novosibirsk Period 1 initial spatial densities: each
compartment density is smooth, nonnegative on `ℝ`, satisfies homogeneous Neumann boundary
conditions at `x = 0` and `x = 1`, integrates to `novosibirskInitPropPeriod1 i` on `[0, 1]`, and
the total initial mass across all four compartments equals `1`. -/
theorem novosibirskInitDensityPeriod1_benchmark (i : SIRCCompartment) :
    ContDiff ℝ ⊤ (novosibirskInitDensityPeriod1 i) ∧
    (∀ x : ℝ, 0 ≤ novosibirskInitDensityPeriod1 i x) ∧
    deriv (novosibirskInitDensityPeriod1 i) 0 = 0 ∧
    deriv (novosibirskInitDensityPeriod1 i) 1 = 0 ∧
    (∫ x in (0 : ℝ)..1, novosibirskInitDensityPeriod1 i x = novosibirskInitPropPeriod1 i) ∧
    (∑ j : SIRCCompartment, ∫ x in (0 : ℝ)..1, novosibirskInitDensityPeriod1 j x) = 1 := by
  refine ⟨contDiff_initDensity _ _ _,
    initDensity_nonneg (novosibirskInitPropPeriod1_nonneg i) (novosibirskInitSpread_pos i)
      (novosibirskInitCenter_mem_Icc i),
    deriv_initDensity_zero _ _ _,
    deriv_initDensity_one _ _ _,
    integral_initDensity _ (novosibirskInitSpread_pos i) (novosibirskInitCenter_mem_Icc i), ?_⟩
  have hint : ∀ j : SIRCCompartment,
      ∫ x in (0 : ℝ)..1, novosibirskInitDensityPeriod1 j x = novosibirskInitPropPeriod1 j :=
    fun j ↦ integral_initDensity _ (novosibirskInitSpread_pos j) (novosibirskInitCenter_mem_Icc j)
  simp only [hint, sum_novosibirskInitPropPeriod1]

end Papers.arxiv_2112_12313
