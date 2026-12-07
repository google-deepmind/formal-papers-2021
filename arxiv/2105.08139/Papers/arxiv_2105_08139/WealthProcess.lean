module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Optimal Portfolio with
   Power Utility of Absolute and Relative Wealth", arXiv:2105.08139 (v2),
   https://arxiv.org/abs/2105.08139. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08139.MarketModel
public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Predictable.Basic

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Formula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Portfolios, Asset Processes, and Wealth Dynamics

This module formalizes predictable and bounded portfolios, the risk-free bond process, risky-asset
geometric Brownian motion processes, portfolio wealth processes, and Itô's formula / pathwise
uniqueness for asset and wealth SDEs on an arbitrary filtered probability space
`(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` carrying an `M`-dimensional
independent filtered continuous Brownian motion `W`, from `arXiv:2105.08139v2` (Andrey Sarantsev,
"Optimal Portfolio with Power Utility of Absolute and Relative Wealth"), Section 2.1 and
Section 3.1, in standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.IsPortfolio`, `Papers.arxiv_2105_08139.IsBoundedPortfolio`,
  `Papers.arxiv_2105_08139.IsDeterministicBoundedPortfolio`: predictable and bounded portfolios.
* `Papers.arxiv_2105_08139.bondProcess`, `Papers.arxiv_2105_08139.assetLogExponent`,
  `Papers.arxiv_2105_08139.assetProcess`, `Papers.arxiv_2105_08139.portfolioDriftRate`,
  `Papers.arxiv_2105_08139.portfolioDiffRate`, `Papers.arxiv_2105_08139.wealthLogProcess`,
  `Papers.arxiv_2105_08139.wealthProcess`: risk-free bond, risky assets, and portfolio wealth.
* `Papers.arxiv_2105_08139.IsAssetProcess`, `Papers.arxiv_2105_08139.IsWealthProcess`,
  `Papers.arxiv_2105_08139.isMultiLocalItoProcess_bondProcess`,
  `Papers.arxiv_2105_08139.isMultiLocalItoProcess_wealthLogProcess`,
  `Papers.arxiv_2105_08139.isWealthProcess_wealthProcess`,
  `Papers.arxiv_2105_08139.isMultiLocalItoProcess_log_of_isWealthProcess`,
  `Papers.arxiv_2105_08139.isWealthProcess_unique`,
  `Papers.arxiv_2105_08139.isAssetProcess_assetProcess`,
  `Papers.arxiv_2105_08139.isAssetProcess_unique`: localized Itô SDE characterizations, Itô's
  logarithmic formula, and pathwise uniqueness for risky assets and portfolio wealth processes.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 2.1 and Section 3.1 (Eq. (14) and surrounding SDEs).

## Formalization Notes

Admissible portfolios are formalized as strongly predictable processes (`IsPortfolio`), which
includes every adapted left-continuous (in particular, adapted continuous) process via
`isPortfolio_of_isLeftContinuous`. Benchmark portfolios $\rho_1, \dots, \rho_k$ are deterministic
bounded measurable functions of time (`IsDeterministicBoundedPortfolio`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

/-! ### 1. Predictable, Bounded, and Deterministic Portfolios -/

section Portfolios

/-- An `N`-asset portfolio relative to a filtration `ℱ` is a strongly predictable weight process
$\pi : \mathbb{R}_{\ge 0} \times \Omega \to \mathbb{R}^N$. -/
def IsPortfolio {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (N : ℕ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) : Prop :=
  ∀ i : Fin N, IsStronglyPredictable ℱ (fun t ω ↦ π t ω i)

/-- A bounded portfolio is a portfolio whose weights are uniformly bounded in `(t, ω, i)`. -/
def IsBoundedPortfolio {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (N : ℕ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) : Prop :=
  IsPortfolio ℱ N π ∧
    ∃ C : ℝ, ∀ (t : ℝ≥0) (ω : Ω) (i : Fin N), |π t ω i| ≤ C

/-- A deterministic bounded benchmark portfolio is a measurable bounded function
$\rho : \mathbb{R}_{\ge 0} \to \mathbb{R}^N$. -/
def IsDeterministicBoundedPortfolio (N : ℕ) (ρ : ℝ≥0 → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, Measurable (fun t ↦ ρ t i)) ∧
    ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |ρ t i| ≤ C

/-- Unfolding equivalence for `IsPortfolio`. -/
@[simp, grind =]
theorem isPortfolio_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (N : ℕ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    IsPortfolio ℱ N π ↔
      ∀ i : Fin N, IsStronglyPredictable ℱ (fun t ω ↦ π t ω i) :=
  Iff.rfl

/-- Unfolding equivalence for `IsBoundedPortfolio`. -/
@[grind =]
theorem isBoundedPortfolio_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (N : ℕ) (π : ℝ≥0 → Ω → Fin N → ℝ) :
    IsBoundedPortfolio ℱ N π ↔
      IsPortfolio ℱ N π ∧
        ∃ C : ℝ, ∀ (t : ℝ≥0) (ω : Ω) (i : Fin N), |π t ω i| ≤ C :=
  Iff.rfl

/-- Unfolding equivalence for `IsDeterministicBoundedPortfolio`. -/
@[grind =]
theorem isDeterministicBoundedPortfolio_iff (N : ℕ) (ρ : ℝ≥0 → Fin N → ℝ) :
    IsDeterministicBoundedPortfolio N ρ ↔
      (∀ i : Fin N, Measurable (fun t ↦ ρ t i)) ∧
        ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |ρ t i| ≤ C :=
  Iff.rfl

/-- Every bounded portfolio is a portfolio. -/
theorem IsBoundedPortfolio.isPortfolio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : ℕ} {π : ℝ≥0 → Ω → Fin N → ℝ}
    (hπ : IsBoundedPortfolio ℱ N π) : IsPortfolio ℱ N π :=
  hπ.1

/-- Extract the uniform weight bound from `IsBoundedPortfolio`. -/
theorem IsBoundedPortfolio.exists_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : ℕ} {π : ℝ≥0 → Ω → Fin N → ℝ}
    (hπ : IsBoundedPortfolio ℱ N π) :
    ∃ C : ℝ, ∀ (t : ℝ≥0) (ω : Ω) (i : Fin N), |π t ω i| ≤ C :=
  hπ.2

/-- A deterministic bounded portfolio defines a bounded portfolio relative to any filtration `ℱ`. -/
theorem IsDeterministicBoundedPortfolio.isBoundedPortfolio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {N : ℕ} {ρ : ℝ≥0 → Fin N → ℝ}
    (hρ : IsDeterministicBoundedPortfolio N ρ) :
    IsBoundedPortfolio ℱ N (fun t (_ : Ω) ↦ ρ t) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact ((hρ.1 i).comp ℱ.measurable_fst_predictable).stronglyMeasurable
  · obtain ⟨C, hC⟩ := hρ.2
    exact ⟨C, fun t _ i ↦ hC t i⟩

/-- Any adapted process with left-continuous sample paths in every coordinate is a portfolio. -/
theorem isPortfolio_of_isLeftContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : ℕ} {π : ℝ≥0 → Ω → Fin N → ℝ}
    (hAdapt : ∀ i : Fin N, StronglyAdapted ℱ (fun t ω ↦ π t ω i))
    (hLeft : ∀ (ω : Ω) (i : Fin N), IsLeftContinuous (fun t ↦ π t ω i)) :
    IsPortfolio ℱ N π :=
  fun i ↦ (hAdapt i).isStronglyPredictable_of_isLeftContinuous (fun ω ↦ hLeft ω i)

end Portfolios

/-! ### 2. Bond, Risky Assets, Wealth Processes, and Itô SDEs -/

section WealthDynamics

private lemma multiLocalItoIntegral_zero_time {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (b : Fin M → ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, multiLocalItoIntegral hW b 0 ω = 0 := by
  classical
  have hcoord (k : Fin M) :
      (hW.coord_isFilteredPreBrownianReal k).localItoIntegral (b k) 0 =ᵐ[P] 0 := by
    by_cases hk : LocallyBrownianIntegrable ℱ P (b k)
    · exact (hW.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_time_ae_eq (hcW k) hk
    · have h0 : (hW.coord_isFilteredPreBrownianReal k).localItoIntegral (b k) = 0 := by
        rw [IsFilteredPreBrownianReal.localItoIntegral_def]
        exact dite_eq_right (fun h ↦ hk h.2)
      rw [h0]
      exact .of_forall fun _ ↦ rfl
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_eq_zero fun k _ ↦ hω k

/-- Risk-free bond wealth process $B(t) = \exp(\int_0^t r(s)\,ds)$. -/
def bondProcess {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) : ℝ :=
  Real.exp (∫ s in Set.Ioc 0 t, mkt.rate s ∂nnvolume)

/-- Definitional formula for `bondProcess`. -/
theorem bondProcess_def {N M : ℕ} (mkt : ContinuousMarket N M) :
    bondProcess mkt = fun t ↦ Real.exp (∫ s in Set.Ioc 0 t, mkt.rate s ∂nnvolume) := by rfl

/-- Pointwise evaluation of `bondProcess`. -/
@[simp, grind =]
theorem bondProcess_apply {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) :
    bondProcess mkt t = Real.exp (∫ s in Set.Ioc 0 t, mkt.rate s ∂nnvolume) := by rfl

/-- The risk-free bond wealth process is strictly positive at all times. -/
theorem bondProcess_pos {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) :
    0 < bondProcess mkt t := by
  rw [bondProcess_apply mkt]
  exact Real.exp_pos _

/-- The risk-free bond starts at unit wealth $B(0) = 1$. -/
theorem bondProcess_zero {N M : ℕ} (mkt : ContinuousMarket N M) :
    bondProcess mkt 0 = 1 := by
  rw [bondProcess_apply mkt]; simp

/-- Log-price exponent $\ln S_i(t)$ of the $i$-th risky asset. -/
def assetLogExponent {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ s in Set.Ioc 0 t,
    (mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2) ∂nnvolume) +
  multiLocalItoIntegral hW (fun k s _ ↦ mkt.vol s i k) t ω

/-- Definitional formula for `assetLogExponent`. -/
theorem assetLogExponent_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N) :
    assetLogExponent hW mkt i = fun t ω ↦
      (∫ s in Set.Ioc 0 t,
        (mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2) ∂nnvolume) +
      multiLocalItoIntegral hW (fun k s _ ↦ mkt.vol s i k) t ω := by rfl

/-- Pointwise evaluation of `assetLogExponent`. -/
@[simp, grind =]
theorem assetLogExponent_apply {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) :
    assetLogExponent hW mkt i t ω =
      (∫ s in Set.Ioc 0 t,
        (mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2) ∂nnvolume) +
      multiLocalItoIntegral hW (fun k s _ ↦ mkt.vol s i k) t ω := by rfl

/-- Wealth process $S_i(t) = \exp(\ln S_i(t))$ of the $i$-th risky asset. -/
def assetProcess {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (assetLogExponent hW mkt i t ω)

/-- Definitional formula for `assetProcess`. -/
theorem assetProcess_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N) :
    assetProcess hW mkt i = fun t ω ↦ Real.exp (assetLogExponent hW mkt i t ω) := by rfl

/-- Pointwise evaluation of `assetProcess`. -/
@[simp, grind =]
theorem assetProcess_apply {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) :
    assetProcess hW mkt i t ω = Real.exp (assetLogExponent hW mkt i t ω) := by rfl

/-- Every risky asset wealth process is strictly positive everywhere. -/
theorem assetProcess_pos {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) :
    0 < assetProcess hW mkt i t ω := by
  rw [assetProcess_apply hW mkt]
  exact Real.exp_pos _

/-- Each risky asset starts at unit wealth $S_i(0) = 1$ almost surely. -/
theorem assetProcess_zero {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) (i : Fin N) :
    assetProcess hW mkt i 0 =ᵐ[P] 1 := by
  filter_upwards [multiLocalItoIntegral_zero_time hW hcW
    (fun k s (_ : Ω) ↦ mkt.vol s i k)] with ω hω
  rw [Pi.one_apply, assetProcess_apply, assetLogExponent_apply, hω]
  simp

/-- Instantaneous drift rate of $\ln V(t)$ for portfolio $\pi$. -/
def portfolioDriftRate {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin N, π t ω i * mkt.drift t i +
    (1 - ∑ i : Fin N, π t ω i) * mkt.rate t -
    (1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2

/-- Definitional formula for `portfolioDriftRate`. -/
theorem portfolioDriftRate_def {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    portfolioDriftRate mkt π = fun t ω ↦
      ∑ i : Fin N, π t ω i * mkt.drift t i +
        (1 - ∑ i : Fin N, π t ω i) * mkt.rate t -
        (1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2 := by rfl

/-- Pointwise evaluation of `portfolioDriftRate`. -/
@[simp, grind =]
theorem portfolioDriftRate_apply {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    portfolioDriftRate mkt π t ω =
      ∑ i : Fin N, π t ω i * mkt.drift t i +
        (1 - ∑ i : Fin N, π t ω i) * mkt.rate t -
        (1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2 := by rfl

/-- Instantaneous $k$-th Brownian diffusion coefficient of $\ln V(t)$ for portfolio $\pi$. -/
def portfolioDiffRate {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (k : Fin M) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin N, π t ω i * mkt.vol t i k

/-- Definitional formula for `portfolioDiffRate`. -/
theorem portfolioDiffRate_def {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (k : Fin M) :
    portfolioDiffRate mkt π k = fun t ω ↦ ∑ i : Fin N, π t ω i * mkt.vol t i k := by rfl

/-- Pointwise evaluation of `portfolioDiffRate`. -/
@[simp, grind =]
theorem portfolioDiffRate_apply {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (k : Fin M) (t : ℝ≥0) (ω : Ω) :
    portfolioDiffRate mkt π k t ω = ∑ i : Fin N, π t ω i * mkt.vol t i k := by rfl

/-- Log-wealth process $\ln V(t)$ corresponding to portfolio $\pi$. -/
def wealthLogProcess {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ s in Set.Ioc 0 t, portfolioDriftRate mkt π s ω ∂nnvolume) +
    multiLocalItoIntegral hW (portfolioDiffRate mkt π) t ω

/-- Definitional formula for `wealthLogProcess`. -/
theorem wealthLogProcess_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    wealthLogProcess hW mkt π = fun t ω ↦
      (∫ s in Set.Ioc 0 t, portfolioDriftRate mkt π s ω ∂nnvolume) +
        multiLocalItoIntegral hW (portfolioDiffRate mkt π) t ω := by rfl

/-- Pointwise evaluation of `wealthLogProcess`. -/
@[simp, grind =]
theorem wealthLogProcess_apply {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    wealthLogProcess hW mkt π t ω =
      (∫ s in Set.Ioc 0 t, portfolioDriftRate mkt π s ω ∂nnvolume) +
        multiLocalItoIntegral hW (portfolioDiffRate mkt π) t ω := by rfl

/-- Wealth process $V(t) = \exp(\ln V(t))$ corresponding to portfolio $\pi$. -/
def wealthProcess {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (wealthLogProcess hW mkt π t ω)

/-- Definitional formula for `wealthProcess`. -/
theorem wealthProcess_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    wealthProcess hW mkt π = fun t ω ↦ Real.exp (wealthLogProcess hW mkt π t ω) := by rfl

/-- Pointwise evaluation of `wealthProcess`. -/
@[simp, grind =]
theorem wealthProcess_apply {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    wealthProcess hW mkt π t ω = Real.exp (wealthLogProcess hW mkt π t ω) := by rfl

/-- The wealth process is strictly positive everywhere. -/
theorem wealthProcess_pos {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < wealthProcess hW mkt π t ω := by
  rw [wealthProcess_apply hW mkt]
  exact Real.exp_pos _

/-- The wealth process starts at unit wealth $V(0) = 1$ almost surely. -/
theorem wealthProcess_zero {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) (π : ℝ≥0 → Ω → Fin N → ℝ) :
    wealthProcess hW mkt π 0 =ᵐ[P] 1 := by
  filter_upwards [multiLocalItoIntegral_zero_time hW hcW (portfolioDiffRate mkt π)] with ω hω
  rw [Pi.one_apply, wealthProcess_apply, wealthLogProcess_apply, hω]
  simp

/-- Predicate characterizing a positive risky-asset wealth process solving
$\mathrm{d}S_i(t) = S_i(t)(g_i(t)\,\mathrm{d}t + \sum_k \Sigma_{ik}(t)\,\mathrm{d}W_k(t))$
with $S_i(0) = 1$. -/
def IsAssetProcess {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (mkt : ContinuousMarket N M) (i : Fin N) (S : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
    IsFilteredMultiItoProcess ℱ W P S (fun _ ↦ 1)
      (fun t ω ↦ S t ω * mkt.drift t i)
      (fun k t ω ↦ S t ω * mkt.vol t i k)

/-- Unfolding equivalence for `IsAssetProcess`. -/
theorem isAssetProcess_iff {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (mkt : ContinuousMarket N M) (i : Fin N) (S : ℝ≥0 → Ω → ℝ) :
    IsAssetProcess ℱ W P mkt i S ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
        IsFilteredMultiItoProcess ℱ W P S (fun _ ↦ 1)
          (fun t ω ↦ S t ω * mkt.drift t i)
          (fun k t ω ↦ S t ω * mkt.vol t i k) :=
  ⟨fun ⟨hpos, hito⟩ ↦ ⟨hpos, hito⟩, fun ⟨hpos, hito⟩ ↦ ⟨hpos, hito⟩⟩

/-- Predicate characterizing a positive portfolio wealth process solving
$\mathrm{d}V(t) = V(t)\bigl[\sum_i \pi_i(t) g_i(t) + (1 - \sum_i \pi_i(t)) r(t)\bigr]\,\mathrm{d}t
+ V(t)\sum_{i,k} \pi_i(t)\Sigma_{ik}(t)\,\mathrm{d}W_k(t)$ with $V(0) = 1$. -/
def IsWealthProcess {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (mkt : ContinuousMarket N M) (π : ℝ≥0 → Ω → Fin N → ℝ)
    (V : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < V t ω) ∧
    IsFilteredMultiItoProcess ℱ W P V (fun _ ↦ 1)
      (fun t ω ↦ V t ω * (∑ i : Fin N, π t ω i * mkt.drift t i +
        (1 - ∑ i : Fin N, π t ω i) * mkt.rate t))
      (fun k t ω ↦ V t ω * ∑ i : Fin N, π t ω i * mkt.vol t i k)

/-- Unfolding equivalence for `IsWealthProcess`. -/
theorem isWealthProcess_iff {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (mkt : ContinuousMarket N M) (π : ℝ≥0 → Ω → Fin N → ℝ)
    (V : ℝ≥0 → Ω → ℝ) :
    IsWealthProcess ℱ W P mkt π V ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < V t ω) ∧
        IsFilteredMultiItoProcess ℱ W P V (fun _ ↦ 1)
          (fun t ω ↦ V t ω * (∑ i : Fin N, π t ω i * mkt.drift t i +
            (1 - ∑ i : Fin N, π t ω i) * mkt.rate t))
          (fun k t ω ↦ V t ω * ∑ i : Fin N, π t ω i * mkt.vol t i k) :=
  ⟨fun ⟨hpos, hito⟩ ↦ ⟨hpos, hito⟩, fun ⟨hpos, hito⟩ ↦ ⟨hpos, hito⟩⟩

private lemma isStronglyPredictable_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → ℝ) (hf : Measurable f) :
    IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ f t) :=
  (hf.comp ℱ.measurable_fst_predictable).stronglyMeasurable

private lemma isStronglyPredictable_finsetSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ≥0 → Ω → ℝ)
    (hf : ∀ i ∈ s, IsStronglyPredictable ℱ (f i)) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun t ω ↦ ∑ i ∈ s, f i t ω) =
      ∑ i ∈ s, Function.uncurry (f i) by ext ⟨t, ω⟩; simp]
  exact Finset.stronglyMeasurable_sum s hf

private lemma abs_finsetSum_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {Ca Cb : ℝ} (hCa : 0 ≤ Ca) (ha : ∀ i ∈ s, |a i| ≤ Ca) (hb : ∀ i ∈ s, |b i| ≤ Cb) :
    |∑ i ∈ s, a i * b i| ≤ (s.card : ℝ) * (Ca * Cb) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |a i * b i|
      ≤ ∑ _i ∈ s, Ca * Cb := Finset.sum_le_sum fun i hi ↦ by
        rw [abs_mul]; exact mul_le_mul (ha i hi) (hb i hi) (abs_nonneg _) hCa
    _ = (s.card : ℝ) * (Ca * Cb) := by simp

private lemma integrableOn_of_isStronglyPredictable_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ} (ha_pred : IsStronglyPredictable ℱ a)
    {C : ℝ} (ha_bdd : ∀ t ω, |a t ω| ≤ C) (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 T) nnvolume := by
  have hmeas : Measurable (fun s ↦ a s ω) :=
    ((ha_pred.mono ℱ.predictable_le_prod).measurable).comp
      (measurable_id.prodMk measurable_const)
  refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    hmeas.aestronglyMeasurable C (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  exact ha_bdd s ω

private lemma isStronglyPredictable_portfolioDriftRate {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (mkt : ContinuousMarket N M) {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsPortfolio ℱ N π) :
    IsStronglyPredictable ℱ (portfolioDriftRate mkt π) := by
  have hg (i : Fin N) : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mkt.drift t i) :=
    isStronglyPredictable_det ℱ _ ((measurable_pi_apply i).comp mkt.measurable_drift)
  have hr : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mkt.rate t) :=
    isStronglyPredictable_det ℱ _ mkt.measurable_rate
  have hvol (i : Fin N) (k : Fin M) : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mkt.vol t i k) :=
    isStronglyPredictable_det ℱ _
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mkt.measurable_vol))
  have hsum1 := isStronglyPredictable_finsetSum ℱ Finset.univ
    (fun i t ω ↦ π t ω i * mkt.drift t i) fun i _ ↦ (hπ i).mul (hg i)
  have hsum_pi := isStronglyPredictable_finsetSum ℱ Finset.univ
    (fun i t ω ↦ π t ω i) fun i _ ↦ hπ i
  have hsum2 := isStronglyPredictable_finsetSum ℱ Finset.univ
    (fun k t ω ↦ (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2) fun k _ ↦
      show IsStronglyPredictable ℱ
          (fun t ω ↦ (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2) from
        (isStronglyPredictable_finsetSum ℱ Finset.univ
          (fun i t ω ↦ π t ω i * mkt.vol t i k) fun i _ ↦ (hπ i).mul (hvol i k)).pow 2
  have hsub : IsStronglyPredictable ℱ (fun t ω ↦ 1 - ∑ i : Fin N, π t ω i) :=
    stronglyMeasurable_const.sub hsum_pi
  have hsub_r : IsStronglyPredictable ℱ (fun t ω ↦ (1 - ∑ i : Fin N, π t ω i) * mkt.rate t) :=
    hsub.mul hr
  exact (hsum1.add hsub_r).sub (hsum2.const_mul (1 / 2 : ℝ))

private lemma isStronglyPredictable_portfolioDiffRate {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (mkt : ContinuousMarket N M) {π : ℝ≥0 → Ω → Fin N → ℝ}
    (hπ : IsPortfolio ℱ N π) (k : Fin M) :
    IsStronglyPredictable ℱ (portfolioDiffRate mkt π k) :=
  isStronglyPredictable_finsetSum ℱ Finset.univ (fun i t ω ↦ π t ω i * mkt.vol t i k)
    fun i _ ↦ (hπ i).mul (isStronglyPredictable_det ℱ _
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mkt.measurable_vol)))

/-- The risk-free bond process satisfies $\mathrm{d}B(t) = r(t) B(t)\,\mathrm{d}t$, $B(0) = 1$,
as a filtered multi-Brownian Itô process. -/
theorem isMultiLocalItoProcess_bondProcess {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) :
    IsFilteredMultiItoProcess ℱ W P (fun t (_ : Ω) ↦ bondProcess mkt t)
      (fun _ ↦ 1) (fun t _ ↦ mkt.rate t * bondProcess mkt t) (fun _ _ _ ↦ 0) := by
  obtain ⟨Cr, hCr⟩ := mkt.bounded_rate
  have hr_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mkt.rate t) :=
    isStronglyPredictable_det ℱ _ mkt.measurable_rate
  have hR_int (T : ℝ≥0) : IntegrableOn mkt.rate (Set.Ioc 0 T) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      mkt.measurable_rate.aestronglyMeasurable Cr (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact hCr s)
  have hzero := hW.multiLocalItoIntegral_zero_indist hcW
  have hR : IsFilteredMultiItoProcess ℱ W P
      (fun t (_ : Ω) ↦ ∫ s in Set.Ioc 0 t, mkt.rate s ∂nnvolume)
      (fun _ ↦ 0) (fun t _ ↦ mkt.rate t) (fun _ _ _ ↦ 0) := by
    refine ⟨hW, hcW, isStronglyPredictable_integral_Ioc hr_pred,
      .of_forall (fun _ ↦ continuous_integral_Ioc_of_forall_integrable hR_int),
      hr_pred, .of_forall (fun _ T ↦ hR_int T),
      fun _ ↦ locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hzero] with ω hω t
    have h0 : multiLocalItoIntegral hW (fun (_ : Fin M) _ _ ↦ (0 : ℝ)) t ω = 0 := hω t
    rw [h0]
    simp
  have hexp := hR.comp_contDiff (Real.contDiff_exp (n := 2))
  refine hexp.congr_ae hexp.isStronglyPredictable_X (hr_pred.mul hexp.isStronglyPredictable_X)
    (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ by
      simp [Real.deriv_exp, bondProcess_apply, mul_comm])
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)

/-- For any bounded portfolio $\pi$, `wealthLogProcess hW mkt π` is an `IsFilteredMultiItoProcess`
with initial value `0`, drift `portfolioDriftRate mkt π`, and diffusions
`portfolioDiffRate mkt π`. -/
theorem isMultiLocalItoProcess_wealthLogProcess {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M)
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    IsFilteredMultiItoProcess ℱ W P (wealthLogProcess hW mkt π) (fun _ ↦ 0)
      (portfolioDriftRate mkt π) (portfolioDiffRate mkt π) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨Cπ, hCπ⟩ := hπ.exists_bound
  obtain ⟨Cg, hCg⟩ := mkt.bounded_drift
  obtain ⟨Cr, hCr⟩ := mkt.bounded_rate
  obtain ⟨Cσ, hCσ⟩ := mkt.bounded_vol
  let Cπ' := max 0 Cπ
  let Cg' := max 0 Cg
  let Cr' := max 0 Cr
  let Cσ' := max 0 Cσ
  have ha_pred := isStronglyPredictable_portfolioDriftRate mkt hπ.isPortfolio
  have hb_pred := isStronglyPredictable_portfolioDiffRate mkt hπ.isPortfolio
  have hb_bdd (k : Fin M) (t : ℝ≥0) (ω : Ω) :
      |portfolioDiffRate mkt π k t ω| ≤ (N : ℝ) * (Cπ' * Cσ') := by
    simpa [portfolioDiffRate_apply] using abs_finsetSum_mul_le Finset.univ
      (fun i ↦ π t ω i) (fun i ↦ mkt.vol t i k) (le_max_left 0 Cπ)
      (fun i _ ↦ (hCπ t ω i).trans (le_max_right 0 Cπ))
      (fun i _ ↦ (hCσ t i k).trans (le_max_right 0 Cσ))
  let Ca : ℝ :=
    (N : ℝ) * (Cπ' * Cg') + (1 + (N : ℝ) * Cπ') * Cr' +
      (1 / 2 : ℝ) * (M : ℝ) * ((N : ℝ) * (Cπ' * Cσ')) ^ 2
  have ha_bdd (t : ℝ≥0) (ω : Ω) : |portfolioDriftRate mkt π t ω| ≤ Ca := by
    rw [portfolioDriftRate_apply]
    have h1 : |∑ i : Fin N, π t ω i * mkt.drift t i| ≤ (N : ℝ) * (Cπ' * Cg') := by
      simpa using abs_finsetSum_mul_le Finset.univ (fun i ↦ π t ω i) (fun i ↦ mkt.drift t i)
        (le_max_left 0 Cπ) (fun i _ ↦ (hCπ t ω i).trans (le_max_right 0 Cπ))
        (fun i _ ↦ (hCg t i).trans (le_max_right 0 Cg))
    have h2 : |(1 - ∑ i : Fin N, π t ω i) * mkt.rate t| ≤ (1 + (N : ℝ) * Cπ') * Cr' := by
      rw [abs_mul]
      have h1pi : |1 - ∑ i : Fin N, π t ω i| ≤ 1 + (N : ℝ) * Cπ' := by
        calc |1 - ∑ i : Fin N, π t ω i|
            ≤ |1| + |∑ i : Fin N, π t ω i| := abs_sub _ _
          _ ≤ 1 + ∑ i : Fin N, |π t ω i| := by
              rw [abs_one]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ 1 + ∑ _i : Fin N, Cπ' := by
              gcongr with i _; exact (hCπ t ω i).trans (le_max_right 0 Cπ)
          _ = 1 + (N : ℝ) * Cπ' := by simp
      exact mul_le_mul h1pi ((hCr t).trans (le_max_right 0 Cr)) (abs_nonneg _) (by positivity)
    have h3 : |(1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2| ≤
        (1 / 2 : ℝ) * (M : ℝ) * ((N : ℝ) * (Cπ' * Cσ')) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hsum : |∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2| ≤
          (M : ℝ) * ((N : ℝ) * (Cπ' * Cσ')) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k : Fin M, |(∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2|
            ≤ ∑ _k : Fin M, ((N : ℝ) * (Cπ' * Cσ')) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_bdd k t ω) 2
          _ = (M : ℝ) * ((N : ℝ) * (Cπ' * Cσ')) ^ 2 := by simp
      linarith
    calc |∑ i : Fin N, π t ω i * mkt.drift t i + (1 - ∑ i : Fin N, π t ω i) * mkt.rate t -
          (1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2|
        ≤ |∑ i : Fin N, π t ω i * mkt.drift t i + (1 - ∑ i : Fin N, π t ω i) * mkt.rate t| +
          |(1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2| :=
          abs_sub _ _
      _ ≤ (|∑ i : Fin N, π t ω i * mkt.drift t i| + |(1 - ∑ i : Fin N, π t ω i) * mkt.rate t|) +
          |(1 / 2 : ℝ) * ∑ k : Fin M, (∑ i : Fin N, π t ω i * mkt.vol t i k) ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ Ca := by dsimp only [Ca]; linarith
  have hint_on (ω : Ω) (T : ℝ≥0) :
      IntegrableOn (fun s ↦ portfolioDriftRate mkt π s ω) (Set.Ioc 0 T) nnvolume :=
    integrableOn_of_isStronglyPredictable_bdd ha_pred ha_bdd T ω
  have hb_loc (k : Fin M) : LocallyBrownianIntegrable ℱ P (portfolioDiffRate mkt π k) :=
    (brownianIntegrable_of_bound (hb_pred k) (hb_bdd k)).locallyBrownianIntegrable
  refine ⟨hW, hcW,
    (isStronglyPredictable_integral_Ioc ha_pred).add
      (hW.isStronglyPredictable_multiLocalItoIntegral (portfolioDiffRate mkt π)),
    ?_, ha_pred, .of_forall hint_on, hb_loc, .of_forall fun ω t ↦ ?_⟩
  · filter_upwards [hW.ae_continuous_multiLocalItoIntegral hcW hb_loc] with ω hcI
    exact (continuous_integral_Ioc_of_forall_integrable (hint_on ω)).add hcI
  · simp [wealthLogProcess_apply]

/-- For any bounded portfolio $\pi$, `wealthProcess hW mkt π` satisfies
`IsWealthProcess ℱ W P mkt π`. -/
theorem isWealthProcess_wealthProcess {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M)
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    IsWealthProcess ℱ W P mkt π (wealthProcess hW mkt π) := by
  refine ⟨.of_forall fun ω t ↦ wealthProcess_pos hW mkt π t ω, ?_⟩
  have hexp := (isMultiLocalItoProcess_wealthLogProcess hW hcW mkt hπ).comp_contDiff
    (Real.contDiff_exp (n := 2))
  have hV_pred := hexp.isStronglyPredictable_X
  have hg (i : Fin N) : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mkt.drift t i) :=
    isStronglyPredictable_det ℱ _ ((measurable_pi_apply i).comp mkt.measurable_drift)
  have hr : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mkt.rate t) :=
    isStronglyPredictable_det ℱ _ mkt.measurable_rate
  have hsum1 := isStronglyPredictable_finsetSum ℱ Finset.univ
    (fun i t ω ↦ π t ω i * mkt.drift t i) fun i _ ↦ (hπ.isPortfolio i).mul (hg i)
  have hsum_pi := isStronglyPredictable_finsetSum ℱ Finset.univ
    (fun i t ω ↦ π t ω i) fun i _ ↦ hπ.isPortfolio i
  have hsub : IsStronglyPredictable ℱ (fun t ω ↦ 1 - ∑ i : Fin N, π t ω i) :=
    stronglyMeasurable_const.sub hsum_pi
  have hsub_r : IsStronglyPredictable ℱ (fun t ω ↦ (1 - ∑ i : Fin N, π t ω i) * mkt.rate t) :=
    hsub.mul hr
  refine hexp.congr_ae hV_pred (hV_pred.mul (hsum1.add hsub_r))
    (fun k ↦ hV_pred.mul (isStronglyPredictable_portfolioDiffRate mkt hπ.isPortfolio k))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ ?_)
    (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ ?_)
  · simp [Real.deriv_exp, wealthProcess_apply, portfolioDriftRate_apply, portfolioDiffRate_apply]
    ring
  · simp [Real.deriv_exp, wealthProcess_apply]

private lemma deriv_deriv_log_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
  have hev : deriv Real.log =ᶠ[𝓝 x] fun y : ℝ ↦ y⁻¹ :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦
      (Real.hasDerivAt_log (ne_of_gt hy)).deriv
  rw [hev.deriv_eq, (hasDerivAt_inv hx.ne').deriv]

/-- If `V` satisfies `IsWealthProcess ℱ W P mkt π V` for a portfolio `π`, then
`fun t ω ↦ Real.log (V t ω)` is an `IsFilteredMultiItoProcess` with initial value `0`, drift
`portfolioDriftRate mkt π`, and diffusions `portfolioDiffRate mkt π`. -/
theorem isMultiLocalItoProcess_log_of_isWealthProcess {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {mkt : ContinuousMarket N M} {π : ℝ≥0 → Ω → Fin N → ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hπ : IsPortfolio ℱ N π) (hV : IsWealthProcess ℱ W P mkt π V) :
    IsFilteredMultiItoProcess ℱ W P (fun t ω ↦ Real.log (V t ω)) (fun _ ↦ 0)
      (portfolioDriftRate mkt π) (portfolioDiffRate mkt π) := by
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
    (Real.contDiffOn_log (n := 2)).mono fun _ hx ↦ ne_of_gt hx
  have hcomp := hV.2.comp_contDiffOn isOpen_Ioi hlog_cd Real.measurable_log hV.1
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (isStronglyPredictable_portfolioDriftRate mkt hπ)
    (isStronglyPredictable_portfolioDiffRate mkt hπ)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ Real.log_one)
    (fun T ↦ ?_) (fun k T ↦ ?_)
  · filter_upwards [hV.1] with ω hω
    refine .of_forall fun s ↦ ?_
    have hs : 0 < V s ω := hω s
    rw [(Real.hasDerivAt_log hs.ne').deriv, deriv_deriv_log_of_pos hs]
    simp only [portfolioDriftRate_apply]
    have hne : V s ω ≠ 0 := hs.ne'
    field_simp
    simp_rw [← Finset.mul_sum]
    ring
  · filter_upwards [hV.1] with ω hω
    refine .of_forall fun s ↦ ?_
    have hs : 0 < V s ω := hω s
    rw [(Real.hasDerivAt_log hs.ne').deriv]
    simp only [portfolioDiffRate_apply]
    have hne : V s ω ≠ 0 := hs.ne'
    field_simp

/-- Pathwise uniqueness (up to indistinguishability) for `IsWealthProcess`. -/
theorem isWealthProcess_unique {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {mkt : ContinuousMarket N M} {π : ℝ≥0 → Ω → Fin N → ℝ} {V₁ V₂ : ℝ≥0 → Ω → ℝ}
    (hπ : IsPortfolio ℱ N π)
    (h₁ : IsWealthProcess ℱ W P mkt π V₁) (h₂ : IsWealthProcess ℱ W P mkt π V₂) :
    V₁ ≡ᵐ[P] V₂ := by
  have hlog₁ := isMultiLocalItoProcess_log_of_isWealthProcess hπ h₁
  have hlog₂ := isMultiLocalItoProcess_log_of_isWealthProcess hπ h₂
  filter_upwards [h₁.1, h₂.1, hlog₁.eq_indist, hlog₂.eq_indist] with ω hp₁ hp₂ heq₁ heq₂ t
  exact Real.log_injOn_pos (hp₁ t) (hp₂ t) ((heq₁ t).trans (heq₂ t).symm)

/-- Every risky asset process `assetProcess hW mkt i` satisfies `IsAssetProcess ℱ W P mkt i`. -/
theorem isAssetProcess_assetProcess {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) (i : Fin N) :
    IsAssetProcess ℱ W P mkt i (assetProcess hW mkt i) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  refine ⟨.of_forall fun ω t ↦ assetProcess_pos hW mkt i t ω, ?_⟩
  obtain ⟨Cg, hCg⟩ := mkt.bounded_drift
  obtain ⟨Cσ, hCσ⟩ := mkt.bounded_vol
  let Cg' := max 0 Cg
  let Cσ' := max 0 Cσ
  let a : ℝ≥0 → Ω → ℝ := fun s _ ↦
    mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2
  let b : Fin M → ℝ≥0 → Ω → ℝ := fun k s _ ↦ mkt.vol s i k
  have hb_pred (k : Fin M) : IsStronglyPredictable ℱ (b k) :=
    isStronglyPredictable_det ℱ _
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mkt.measurable_vol))
  have ha_pred : IsStronglyPredictable ℱ a :=
    (isStronglyPredictable_det ℱ _ ((measurable_pi_apply i).comp mkt.measurable_drift)).sub
      ((isStronglyPredictable_finsetSum ℱ Finset.univ (fun k s ω ↦ (b k s ω) ^ 2)
        fun k _ ↦ show IsStronglyPredictable ℱ (fun s ω ↦ (b k s ω) ^ 2) from
          (hb_pred k).pow 2).const_mul (1 / 2 : ℝ))
  have hb_bdd (k : Fin M) (s : ℝ≥0) (ω : Ω) : |b k s ω| ≤ Cσ' :=
    (hCσ s i k).trans (le_max_right 0 Cσ)
  have ha_bdd (s : ℝ≥0) (ω : Ω) : |a s ω| ≤ Cg' + (1 / 2 : ℝ) * (M : ℝ) * Cσ' ^ 2 := by
    have hsum : |∑ k : Fin M, (mkt.vol s i k) ^ 2| ≤ (M : ℝ) * Cσ' ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin M, |(mkt.vol s i k) ^ 2|
          ≤ ∑ _k : Fin M, Cσ' ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_bdd k s ω) 2
        _ = (M : ℝ) * Cσ' ^ 2 := by simp
    calc |mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2|
        ≤ |mkt.drift s i| + |(1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2| := abs_sub _ _
      _ ≤ Cg' + (1 / 2 : ℝ) * |∑ k : Fin M, (mkt.vol s i k) ^ 2| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          gcongr; exact (hCg s i).trans (le_max_right 0 Cg)
      _ ≤ _ := by linarith
  have hint_on (ω : Ω) (T : ℝ≥0) : IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 T) nnvolume :=
    integrableOn_of_isStronglyPredictable_bdd ha_pred ha_bdd T ω
  have hb_loc (k : Fin M) : LocallyBrownianIntegrable ℱ P (b k) :=
    (brownianIntegrable_of_bound (hb_pred k) (hb_bdd k)).locallyBrownianIntegrable
  have hlog : IsFilteredMultiItoProcess ℱ W P (assetLogExponent hW mkt i) (fun _ ↦ 0) a b := by
    refine ⟨hW, hcW,
      (isStronglyPredictable_integral_Ioc ha_pred).add
        (hW.isStronglyPredictable_multiLocalItoIntegral b),
      ?_, ha_pred, .of_forall hint_on, hb_loc, .of_forall fun ω t ↦ ?_⟩
    · filter_upwards [hW.ae_continuous_multiLocalItoIntegral hcW hb_loc] with ω hcI
      exact (continuous_integral_Ioc_of_forall_integrable (hint_on ω)).add hcI
    · simp [assetLogExponent_apply, a, b]
  have hexp := hlog.comp_contDiff (Real.contDiff_exp (n := 2))
  have hS_pred := hexp.isStronglyPredictable_X
  refine hexp.congr_ae hS_pred
    (hS_pred.mul
      (isStronglyPredictable_det ℱ _ ((measurable_pi_apply i).comp mkt.measurable_drift)))
    (fun k ↦ hS_pred.mul (hb_pred k))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ ?_)
    (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ ?_)
  · simp [Real.deriv_exp, assetProcess_apply, a, b]; ring
  · simp [Real.deriv_exp, assetProcess_apply, b]

/-- Pathwise uniqueness (up to indistinguishability) for `IsAssetProcess`. -/
theorem isAssetProcess_unique {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {mkt : ContinuousMarket N M} {i : Fin N} {S₁ S₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsAssetProcess ℱ W P mkt i S₁) (h₂ : IsAssetProcess ℱ W P mkt i S₂) :
    S₁ ≡ᵐ[P] S₂ := by
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
    (Real.contDiffOn_log (n := 2)).mono fun _ hx ↦ ne_of_gt hx
  have hvol_pred (k : Fin M) :
      IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ mkt.vol s i k) :=
    isStronglyPredictable_det ℱ _
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mkt.measurable_vol))
  have ha_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦
      mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2) :=
    (isStronglyPredictable_det ℱ _ ((measurable_pi_apply i).comp mkt.measurable_drift)).sub
      ((isStronglyPredictable_finsetSum ℱ Finset.univ
        (fun k s (_ : Ω) ↦ (mkt.vol s i k) ^ 2)
        fun k _ ↦ show IsStronglyPredictable ℱ (fun s (_ : Ω) ↦
          (mkt.vol s i k) ^ 2) from (hvol_pred k).pow 2).const_mul (1 / 2 : ℝ))
  have hlog_fn : ∀ {S : ℝ≥0 → Ω → ℝ}, IsAssetProcess ℱ W P mkt i S →
      IsFilteredMultiItoProcess ℱ W P (fun t ω ↦ Real.log (S t ω)) (fun _ ↦ 0)
        (fun s _ ↦ mkt.drift s i - (1 / 2 : ℝ) * ∑ k : Fin M, (mkt.vol s i k) ^ 2)
        (fun k s _ ↦ mkt.vol s i k) := by
    intro S hS
    have hcomp := hS.2.comp_contDiffOn isOpen_Ioi hlog_cd Real.measurable_log hS.1
    refine hcomp.congr_ae hcomp.isStronglyPredictable_X ha_pred hvol_pred
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ Real.log_one)
      (fun T ↦ ?_) (fun k T ↦ ?_)
    · filter_upwards [hS.1] with ω hω
      refine .of_forall fun s ↦ ?_
      have hs : 0 < S s ω := hω s
      rw [(Real.hasDerivAt_log hs.ne').deriv, deriv_deriv_log_of_pos hs]
      have hne : S s ω ≠ 0 := hs.ne'
      field_simp
      simp_rw [← Finset.mul_sum]
      ring
    · filter_upwards [hS.1] with ω hω
      refine .of_forall fun s ↦ ?_
      have hs : 0 < S s ω := hω s
      rw [(Real.hasDerivAt_log hs.ne').deriv]
      have hne : S s ω ≠ 0 := hs.ne'
      field_simp
  filter_upwards [h₁.1, h₂.1, (hlog_fn h₁).eq_indist, (hlog_fn h₂).eq_indist] with
    ω hp₁ hp₂ heq₁ heq₂ t
  exact Real.log_injOn_pos (hp₁ t) (hp₂ t) ((heq₁ t).trans (heq₂ t).symm)

end WealthDynamics

end Papers.arxiv_2105_08139

end
