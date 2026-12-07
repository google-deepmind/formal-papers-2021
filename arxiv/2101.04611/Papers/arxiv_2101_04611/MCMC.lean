module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.Estimation
public import Papers.arxiv_2101_04611.RealData

import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metropolis–Hastings MCMC Algorithm and Posterior Stationarity

This module formalizes Section 4.2 (three-scenario Metropolis–Hastings MCMC algorithm, random-walk
proposal symmetry, detailed balance, and stationary posterior distribution) and the five-scenario
real-data Section 6 extension (`HRNParams5`) of Wang and Zhang (`arXiv:2101.04611v2`) under
standard Lean axioms, bridging to `PaperLib.Probability.MonteCarlo.MetropolisHastings`.

## Main declarations

* `Papers.«arxiv-2101.04611».mhAcceptanceRatio`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatioSym`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatio_eq_sym`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatio_randomWalk_eq_sym`,
  `Papers.«arxiv-2101.04611».mh_detailed_balance`,
  `Papers.«arxiv-2101.04611».mh_detailed_balance_likelihood`,
  `Papers.«arxiv-2101.04611».mh_detailed_balance_posterior`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatio_posterior_eq_sym`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatio_posterior_randomWalk_eq_sym`:
  Metropolis–Hastings acceptance ratios, symmetric and random-walk reductions, and pointwise
  detailed balance for three-scenario likelihood and posterior targets.
* `Papers.«arxiv-2101.04611».instMeasurableSpaceHRNParams`,
  `Papers.«arxiv-2101.04611».measurable_alpha`, `Papers.«arxiv-2101.04611».measurable_beta`,
  `Papers.«arxiv-2101.04611».measurable_gamma`, `Papers.«arxiv-2101.04611».measurable_p`,
  `Papers.«arxiv-2101.04611».measurable_deltaIn`, `Papers.«arxiv-2101.04611».measurable_deltaOut`,
  `Papers.«arxiv-2101.04611».measurable_hrnLikelihood`:
  canonical induced measurable structure on `HRNParams` and measurability of coordinate
  projections and the $n$-step path likelihood.
* `Papers.«arxiv-2101.04611».mhAcceptanceRatio_eq_mhAcceptProb_toReal`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatioSym_eq_targetRatioAcceptProb_toReal`,
  `Papers.«arxiv-2101.04611».hrnPosteriorMHKernel`,
  `Papers.«arxiv-2101.04611».isMarkovKernel_hrnPosteriorMHKernel`,
  `Papers.«arxiv-2101.04611».hrnPosteriorMHKernel_eq_acceptRejectKernel_of_symm`,
  `Papers.«arxiv-2101.04611».hrnPosteriorMHKernel_eq_acceptRejectKernel_randomWalk`,
  `Papers.«arxiv-2101.04611».isReversible_hrnPosteriorMHKernel`,
  `Papers.«arxiv-2101.04611».invariant_hrnPosteriorMHKernel`,
  `Papers.«arxiv-2101.04611».isReversible_hrnPosteriorMHKernel_normalizedDensityMeasure`,
  `Papers.«arxiv-2101.04611».invariant_hrnPosteriorMHKernel_normalizedDensityMeasure`,
  `Papers.«arxiv-2101.04611».map_acceptRejectStep_hrnPosteriorMHKernel`,
  `Papers.«arxiv-2101.04611».mcmc_posterior_nondegenerate_witness`:
  canonical bridge to `ProbabilityTheory.mhKernel`, posterior reversibility and stationarity,
  uniform auxiliary sampling representation, and non-degenerate two-point witness.
* `Papers.«arxiv-2101.04611».mhAcceptanceRatio5`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatioSym5`,
  `Papers.«arxiv-2101.04611».mh_detailed_balance5`,
  `Papers.«arxiv-2101.04611».mh_detailed_balance_likelihood5`,
  `Papers.«arxiv-2101.04611».mh_detailed_balance_posterior5`,
  `Papers.«arxiv-2101.04611».instMeasurableSpaceHRNParams5`,
  `Papers.«arxiv-2101.04611».instMeasurableSingletonClassHRNParams5`,
  `Papers.«arxiv-2101.04611».measurable_alpha5`, `Papers.«arxiv-2101.04611».measurable_beta5`,
  `Papers.«arxiv-2101.04611».measurable_gamma5`, `Papers.«arxiv-2101.04611».measurable_xi5`,
  `Papers.«arxiv-2101.04611».measurable_eta5`, `Papers.«arxiv-2101.04611».measurable_p5`,
  `Papers.«arxiv-2101.04611».measurable_deltaIn5`,
  `Papers.«arxiv-2101.04611».measurable_deltaOut5`,
  `Papers.«arxiv-2101.04611».measurable_hrnParams5_iff`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatio5_eq_mhAcceptProb_toReal`,
  `Papers.«arxiv-2101.04611».mhAcceptanceRatioSym5_eq_targetRatioAcceptProb_toReal`,
  `Papers.«arxiv-2101.04611».hrnPosteriorMHKernel5`,
  `Papers.«arxiv-2101.04611».mcmcWitnessTraj5`,
  `Papers.«arxiv-2101.04611».isHRNTraj5_mcmcWitnessTraj5`,
  `Papers.«arxiv-2101.04611».stepScenario5_mcmcWitnessTraj5`:
  five-scenario (`HRNParams5`) acceptance ratios, pointwise likelihood and posterior detailed
  balance, measurable parameter space, posterior M-H transition kernel, and explicit five-scenario
  witness trajectory.

## Source correspondence

* Section 4.2 (Metropolis–Hastings MCMC algorithm, symmetric random-walk proposals, auxiliary
  uniform sampling, and stationary posterior distribution, lines 794–863) and Section 6
  (five-scenario real-data HRN extension, lines 1149–1304) in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

* In `HRN-arxiv.tex` (`arXiv:2101.04611v2`), Section 4.2 (lines 808–809 and 824–828) states that
  the likelihood $L(\bm{\theta} \mid \mathbf{E})$ is the posterior distribution and writes the
  general Metropolis–Hastings acceptance rate with an inverted proposal ratio
  $Q(\bm{\theta}^{\mathrm{prop}} \mid \bm{\theta}^{(t)}) /
  Q(\bm{\theta}^{(t)} \mid \bm{\theta}^{\mathrm{prop}})$. Both formulas coincide with the
  standard algorithm when the prior $\pi(\bm{\theta})$ is flat over the parameter domain and the
  proposal $Q$ is symmetric. In this module, `mhAcceptanceRatio`, `mhAcceptanceRatio5`,
  `hrnPosteriorMHKernel`, and `hrnPosteriorMHKernel5` implement the standard Hastings ratio
  $\pi(\bm{\theta}') L(\bm{\theta}' \mid \mathbf{E}) Q(\bm{\theta} \mid \bm{\theta}') /
  (\pi(\bm{\theta}) L(\bm{\theta} \mid \mathbf{E}) Q(\bm{\theta}' \mid \bm{\theta}))$ with an
  explicit `prior` argument, and `mhAcceptanceRatio_posterior_eq_sym` /
  `mhAcceptanceRatio_posterior_randomWalk_eq_sym` prove the reduction under explicit flat-prior
  and symmetric-proposal hypotheses.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Metropolis–Hastings Acceptance Ratio and Detailed Balance -/

/-- General Metropolis–Hastings acceptance probability $a(\bm{\theta}' \mid \bm{\theta}) =
\min\left\{\frac{\pi(\bm{\theta}') Q(\bm{\theta} \mid \bm{\theta}')}
{\pi(\bm{\theta}) Q(\bm{\theta}' \mid \bm{\theta})}, 1\right\}$ for target density `target`
and proposal transition density `Q`. -/
def mhAcceptanceRatio (target : HRNParams → ℝ) (Q : HRNParams → HRNParams → ℝ)
    (θ θ' : HRNParams) : ℝ :=
  if 0 < target θ * Q θ θ' then
    min ((target θ' * Q θ' θ) / (target θ * Q θ θ')) 1
  else 0

theorem mhAcceptanceRatio_def (target : HRNParams → ℝ) (Q : HRNParams → HRNParams → ℝ)
    (θ θ' : HRNParams) :
    mhAcceptanceRatio target Q θ θ' =
      if 0 < target θ * Q θ θ' then
        min ((target θ' * Q θ' θ) / (target θ * Q θ θ')) 1
      else 0 := by rfl

/-- Simplified Metropolis–Hastings acceptance probability $\min\{\pi(\bm{\theta}') /
\pi(\bm{\theta}), 1\}$ under symmetric proposals $Q(\bm{\theta}' \mid \bm{\theta}) =
Q(\bm{\theta} \mid \bm{\theta}')$. -/
def mhAcceptanceRatioSym (target : HRNParams → ℝ) (θ θ' : HRNParams) : ℝ :=
  if 0 < target θ then min (target θ' / target θ) 1 else 0

theorem mhAcceptanceRatioSym_def (target : HRNParams → ℝ) (θ θ' : HRNParams) :
    mhAcceptanceRatioSym target θ θ' =
      if 0 < target θ then min (target θ' / target θ) 1 else 0 := by rfl

theorem mhAcceptanceRatio_nonneg {target : HRNParams → ℝ} {Q : HRNParams → HRNParams → ℝ}
    {θ θ' : HRNParams} (ht : 0 ≤ target θ') (hq : 0 ≤ Q θ' θ) :
    0 ≤ mhAcceptanceRatio target Q θ θ' := by
  unfold mhAcceptanceRatio
  split_ifs with hpos
  · exact le_min (div_nonneg (mul_nonneg ht hq) hpos.le) zero_le_one
  · exact le_rfl

theorem mhAcceptanceRatio_le_one (target : HRNParams → ℝ) (Q : HRNParams → HRNParams → ℝ)
    (θ θ' : HRNParams) :
    mhAcceptanceRatio target Q θ θ' ≤ 1 := by
  unfold mhAcceptanceRatio
  split_ifs
  · exact min_le_right _ _
  · exact zero_le_one

/-- Under symmetric proposal densities $Q(\bm{\theta}', \bm{\theta}) = Q(\bm{\theta}, \bm{\theta}')
> 0$, the proposal factors cancel and `mhAcceptanceRatio` reduces to `mhAcceptanceRatioSym`. -/
theorem mhAcceptanceRatio_eq_sym {target : HRNParams → ℝ} {Q : HRNParams → HRNParams → ℝ}
    {θ θ' : HRNParams} (hq_pos : 0 < Q θ θ') (hsym : Q θ' θ = Q θ θ') :
    mhAcceptanceRatio target Q θ θ' = mhAcceptanceRatioSym target θ θ' := by
  unfold mhAcceptanceRatio mhAcceptanceRatioSym
  by_cases ht : 0 < target θ
  · simp only [ht, mul_pos_iff_of_pos_right hq_pos, ↓reduceIte, hsym,
      mul_div_mul_right _ _ hq_pos.ne']
  · simp only [ht, mul_pos_iff_of_pos_right hq_pos, ↓reduceIte]

/-- For a random-walk proposal $Q(\bm{\theta}' \mid \bm{\theta}) = g(\varphi(\bm{\theta}') -
\varphi(\bm{\theta}))$ driven by a symmetric step-size density $g(-\bm{\varepsilon}) =
g(\bm{\varepsilon})$ with $g(\varphi(\bm{\theta}') - \varphi(\bm{\theta})) > 0$
(`HRN-arxiv.tex`, lines 843–850), `mhAcceptanceRatio` reduces to `mhAcceptanceRatioSym`. -/
theorem mhAcceptanceRatio_randomWalk_eq_sym {V : Type*} [AddCommGroup V]
    {target : HRNParams → ℝ} (φ : HRNParams → V) {g : V → ℝ}
    (hg_sym : ∀ ε : V, g (-ε) = g ε) {θ θ' : HRNParams}
    (hg_pos : 0 < g (φ θ' - φ θ)) :
    mhAcceptanceRatio target (fun ϑ ϑ' => g (φ ϑ' - φ ϑ)) θ θ' =
      mhAcceptanceRatioSym target θ θ' := by
  have hsym : g (φ θ - φ θ') = g (φ θ' - φ θ) := by
    rw [← neg_sub, hg_sym]
  exact mhAcceptanceRatio_eq_sym hg_pos hsym

/-- Exact Metropolis–Hastings detailed balance for any nonnegative target density `target` and
nonnegative proposal density `Q`. -/
theorem mh_detailed_balance {target : HRNParams → ℝ} (ht : ∀ θ, 0 ≤ target θ)
    {Q : HRNParams → HRNParams → ℝ} (hq : ∀ θ θ', 0 ≤ Q θ θ') (θ θ' : HRNParams) :
    target θ * (Q θ θ' * mhAcceptanceRatio target Q θ θ') =
      target θ' * (Q θ' θ * mhAcceptanceRatio target Q θ' θ) := by
  let A : ℝ := target θ * Q θ θ'
  let B : ℝ := target θ' * Q θ' θ
  have hA_nn : 0 ≤ A := mul_nonneg (ht θ) (hq θ θ')
  have hB_nn : 0 ≤ B := mul_nonneg (ht θ') (hq θ' θ)
  have hterm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x * (if 0 < x then min (y / x) 1 else 0) = min y x := by
    intro x y hx hy
    split_ifs with hpos
    · rw [mul_min_of_nonneg _ _ hpos.le, mul_div_cancel₀ _ hpos.ne', mul_one]
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hpos) hx
      subst hx0
      simp [min_eq_right hy]
  rw [mhAcceptanceRatio, mhAcceptanceRatio, ← mul_assoc, ← mul_assoc]
  exact (hterm (target θ * Q θ θ') (target θ' * Q θ' θ) hA_nn hB_nn).trans
    ((hterm (target θ' * Q θ' θ) (target θ * Q θ θ') hB_nn hA_nn).symm ▸ min_comm B A)

/-- Metropolis–Hastings detailed balance for the exact HRN path likelihood target
$L(\bm{\theta} \mid \mathbf{E})$. -/
theorem mh_detailed_balance_likelihood (ω : ℕ → HRNState) (n : ℕ)
    {Q : HRNParams → HRNParams → ℝ} (hq : ∀ θ θ', 0 ≤ Q θ θ') (θ θ' : HRNParams) :
    hrnLikelihood θ ω n *
        (Q θ θ' * mhAcceptanceRatio (fun ϑ => hrnLikelihood ϑ ω n) Q θ θ') =
      hrnLikelihood θ' ω n *
        (Q θ' θ * mhAcceptanceRatio (fun ϑ => hrnLikelihood ϑ ω n) Q θ' θ) :=
  mh_detailed_balance (fun ϑ => hrnLikelihood_nonneg ϑ ω n) hq θ θ'

/-- Metropolis–Hastings detailed balance for a prior-weighted posterior target
$\pi(\bm{\theta}) L(\bm{\theta} \mid \mathbf{E})$. -/
theorem mh_detailed_balance_posterior {prior : HRNParams → ℝ} (hprior : ∀ θ, 0 ≤ prior θ)
    (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams → HRNParams → ℝ} (hq : ∀ θ θ', 0 ≤ Q θ θ')
    (θ θ' : HRNParams) :
    (prior θ * hrnLikelihood θ ω n) *
        (Q θ θ' * mhAcceptanceRatio (fun ϑ => prior ϑ * hrnLikelihood ϑ ω n) Q θ θ') =
      (prior θ' * hrnLikelihood θ' ω n) *
        (Q θ' θ * mhAcceptanceRatio (fun ϑ => prior ϑ * hrnLikelihood ϑ ω n) Q θ' θ) :=
  mh_detailed_balance (fun ϑ => mul_nonneg (hprior ϑ) (hrnLikelihood_nonneg ϑ ω n)) hq θ θ'

/-- Under a flat prior ($\pi(\bm{\theta}') = \pi(\bm{\theta}) > 0$) and symmetric proposal
($Q(\bm{\theta}', \bm{\theta}) = Q(\bm{\theta}, \bm{\theta}') > 0$), the posterior M-H acceptance
ratio equals `mhAcceptanceRatioSym (fun ϑ => hrnLikelihood ϑ ω n) θ θ'`. -/
theorem mhAcceptanceRatio_posterior_eq_sym {prior : HRNParams → ℝ}
    {Q : HRNParams → HRNParams → ℝ} {θ θ' : HRNParams}
    (hp_pos : 0 < prior θ) (hp_flat : prior θ' = prior θ)
    (hq_pos : 0 < Q θ θ') (hsym : Q θ' θ = Q θ θ') (ω : ℕ → HRNState) (n : ℕ) :
    mhAcceptanceRatio (fun ϑ => prior ϑ * hrnLikelihood ϑ ω n) Q θ θ' =
      mhAcceptanceRatioSym (fun ϑ => hrnLikelihood ϑ ω n) θ θ' := by
  rw [mhAcceptanceRatio_eq_sym hq_pos hsym]
  unfold mhAcceptanceRatioSym
  by_cases hl : 0 < hrnLikelihood θ ω n
  · simp only [hl, mul_pos_iff_of_pos_left hp_pos, ↓reduceIte, hp_flat,
      mul_div_mul_left _ _ hp_pos.ne']
  · simp only [hl, mul_pos_iff_of_pos_left hp_pos, ↓reduceIte]

/-- Under a flat prior ($\pi(\bm{\theta}') = \pi(\bm{\theta}) > 0$) and a symmetric random-walk
proposal $Q(\bm{\theta}' \mid \bm{\theta}) = g(\varphi(\bm{\theta}') - \varphi(\bm{\theta}))$
with $g(-\bm{\varepsilon}) = g(\bm{\varepsilon})$, the posterior M-H acceptance ratio reduces to
`mhAcceptanceRatioSym (fun ϑ => hrnLikelihood ϑ ω n) θ θ'`. -/
theorem mhAcceptanceRatio_posterior_randomWalk_eq_sym {V : Type*} [AddCommGroup V]
    {prior : HRNParams → ℝ} (φ : HRNParams → V) {g : V → ℝ}
    (hg_sym : ∀ ε : V, g (-ε) = g ε) {θ θ' : HRNParams}
    (hp_pos : 0 < prior θ) (hp_flat : prior θ' = prior θ)
    (hg_pos : 0 < g (φ θ' - φ θ)) (ω : ℕ → HRNState) (n : ℕ) :
    mhAcceptanceRatio (fun ϑ => prior ϑ * hrnLikelihood ϑ ω n)
        (fun ϑ ϑ' => g (φ ϑ' - φ ϑ)) θ θ' =
      mhAcceptanceRatioSym (fun ϑ => hrnLikelihood ϑ ω n) θ θ' := by
  have hsym : g (φ θ - φ θ') = g (φ θ' - φ θ) := by
    rw [← neg_sub, hg_sym]
  exact mhAcceptanceRatio_posterior_eq_sym hp_pos hp_flat hg_pos hsym ω n

/-! ### Measurable Structure on `HRNParams` and Likelihood Measurability -/

/-- Measurable space on `HRNParams` pulled back from its six real parameter coordinates
$(\alpha, \beta, \gamma, p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}}) \in \mathbb{R}^6$. -/
instance instMeasurableSpaceHRNParams : MeasurableSpace HRNParams :=
  MeasurableSpace.comap
    (fun θ : HRNParams => (θ.alpha, θ.beta, θ.gamma, θ.p, θ.deltaIn, θ.deltaOut))
    inferInstance

theorem instMeasurableSpaceHRNParams_def :
    instMeasurableSpaceHRNParams =
      MeasurableSpace.comap
        (fun θ : HRNParams => (θ.alpha, θ.beta, θ.gamma, θ.p, θ.deltaIn, θ.deltaOut))
        inferInstance := by rfl

private lemma measurable_hrnParamsCoords :
    Measurable (fun θ : HRNParams => (θ.alpha, θ.beta, θ.gamma, θ.p, θ.deltaIn, θ.deltaOut)) :=
  measurable_iff_comap_le.mpr le_rfl

/-- Every singleton subset of `HRNParams` is measurable under `instMeasurableSpaceHRNParams`. -/
instance instMeasurableSingletonClassHRNParams : MeasurableSingletonClass HRNParams where
  measurableSet_singleton θ := by
    let f : HRNParams → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
      fun ϑ => (ϑ.alpha, ϑ.beta, ϑ.gamma, ϑ.p, ϑ.deltaIn, ϑ.deltaOut)
    have hinj : Function.Injective f := by
      intro a b h
      simp only [f, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      exact HRNParams.ext h1 h2 h3 h4 h5 h6
    have hpre : ({θ} : Set HRNParams) = f ⁻¹' {f θ} := by
      ext ϑ
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => congrArg f h, fun h => hinj h⟩
    rw [hpre]
    exact measurable_hrnParamsCoords (measurableSet_singleton (f θ))

/-- Measurability of the Scenario 1 probability projection `θ ↦ θ.alpha`. -/
@[fun_prop]
theorem measurable_alpha : Measurable (fun θ : HRNParams => θ.alpha) :=
  measurable_fst.comp measurable_hrnParamsCoords

/-- Measurability of the Scenario 2 probability projection `θ ↦ θ.beta`. -/
@[fun_prop]
theorem measurable_beta : Measurable (fun θ : HRNParams => θ.beta) :=
  (measurable_fst.comp measurable_snd).comp measurable_hrnParamsCoords

/-- Measurability of the Scenario 3 probability projection `θ ↦ θ.gamma`. -/
@[fun_prop]
theorem measurable_gamma : Measurable (fun θ : HRNParams => θ.gamma) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_hrnParamsCoords

/-- Measurability of the PA/UA mixture parameter projection `θ ↦ θ.p`. -/
@[fun_prop]
theorem measurable_p : Measurable (fun θ : HRNParams => θ.p) :=
  (measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_hrnParamsCoords

/-- Measurability of the in-degree offset projection `θ ↦ θ.deltaIn`. -/
@[fun_prop]
theorem measurable_deltaIn : Measurable (fun θ : HRNParams => θ.deltaIn) :=
  (measurable_fst.comp
    (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp measurable_hrnParamsCoords

/-- Measurability of the out-degree offset projection `θ ↦ θ.deltaOut`. -/
@[fun_prop]
theorem measurable_deltaOut : Measurable (fun θ : HRNParams => θ.deltaOut) :=
  (measurable_snd.comp
    (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp measurable_hrnParamsCoords

/-- Coordinatewise characterization of measurability into `HRNParams`. -/
theorem measurable_hrnParams_iff {α : Type*} [MeasurableSpace α] {f : α → HRNParams} :
    Measurable f ↔
      Measurable (fun x => (f x).alpha) ∧
      Measurable (fun x => (f x).beta) ∧
      Measurable (fun x => (f x).gamma) ∧
      Measurable (fun x => (f x).p) ∧
      Measurable (fun x => (f x).deltaIn) ∧
      Measurable (fun x => (f x).deltaOut) := by
  refine ⟨fun hf => ⟨measurable_alpha.comp hf, measurable_beta.comp hf,
    measurable_gamma.comp hf, measurable_p.comp hf,
    measurable_deltaIn.comp hf, measurable_deltaOut.comp hf⟩, ?_⟩
  rintro ⟨hα, hβ, hγ, hp, hdin, hdout⟩
  rw [measurable_iff_comap_le, instMeasurableSpaceHRNParams_def, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (hα.prodMk (hβ.prodMk (hγ.prodMk (hp.prodMk (hdin.prodMk hdout)))))

private theorem measurable_inAttachProb (s : HRNState) (i : ℕ) :
    Measurable (fun θ : HRNParams => inAttachProb θ s i) := by
  have hfun : (fun θ : HRNParams => inAttachProb θ s i) = fun θ : HRNParams =>
      θ.p * (((s.inDegree i : ℝ) + θ.deltaIn) /
        ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ))) +
      (1 - θ.p) * (1 / (s.vertexCount : ℝ)) := by
    funext θ
    exact inAttachProb_eq θ s i
  rw [hfun]
  fun_prop

private theorem measurable_outAttachProb (s : HRNState) (j : ℕ) :
    Measurable (fun θ : HRNParams => outAttachProb θ s j) := by
  have hfun : (fun θ : HRNParams => outAttachProb θ s j) = fun θ : HRNParams =>
      θ.p * (((s.outDegree j : ℝ) + θ.deltaOut) /
        ((s.edges.length : ℝ) + θ.deltaOut * (s.vertexCount : ℝ))) +
      (1 - θ.p) * (1 / (s.vertexCount : ℝ)) := by
    funext θ
    exact outAttachProb_eq θ s j
  rw [hfun]
  fun_prop

private theorem measurable_stepLikelihood (s s' : HRNState) :
    Measurable (fun θ : HRNParams => stepLikelihood θ s s') := by
  simp_rw [stepLikelihood_def]
  split_ifs
  · exact measurable_alpha.mul (measurable_inAttachProb s (addedEdge s').2)
  · exact measurable_beta.mul
      ((measurable_outAttachProb s (addedEdge s').1).mul
        (measurable_inAttachProb s (addedEdge s').2))
  · exact measurable_gamma.mul (measurable_outAttachProb s (addedEdge s').1)
  · exact measurable_const

/-- For any fixed HRN state sequence `ω` and horizon `n`, the $n$-step path likelihood
`θ ↦ hrnLikelihood θ ω n` is measurable on `HRNParams`. -/
@[fun_prop]
theorem measurable_hrnLikelihood (ω : ℕ → HRNState) (n : ℕ) :
    Measurable (fun θ : HRNParams => hrnLikelihood θ ω n) := by
  simp_rw [hrnLikelihood_def]
  exact Finset.measurable_prod (Finset.range n) fun k _ =>
    measurable_stepLikelihood (ω k) (ω (k + 1))

/-! ### Canonical Bridge to `ProbabilityTheory.mhKernel` and Posterior Stationarity -/

/-- Compatibility of `mhAcceptanceRatio` with the real part of
`ProbabilityTheory.mhAcceptProb` applied to `ENNReal.ofReal`-lifted target and proposal
densities whenever the forward flux is positive and factors are nonnegative. -/
theorem mhAcceptanceRatio_eq_mhAcceptProb_toReal {target : HRNParams → ℝ}
    {Q : HRNParams → HRNParams → ℝ} {θ θ' : HRNParams}
    (ht : 0 ≤ target θ) (ht' : 0 ≤ target θ') (hq : 0 ≤ Q θ θ') (hq' : 0 ≤ Q θ' θ)
    (hpos : 0 < target θ * Q θ θ') :
    mhAcceptanceRatio target Q θ θ' =
      (ProbabilityTheory.mhAcceptProb (fun x => ENNReal.ofReal (target x))
        (fun x y => ENNReal.ofReal (Q x y)) θ θ').toReal := by
  rw [ProbabilityTheory.mhAcceptProb_ofReal_toReal ht ht' hq hq', mhAcceptanceRatio_def]
  simp only [hpos.ne', ↓reduceIte, hpos, min_comm]

/-- Compatibility of `mhAcceptanceRatioSym` with the real part of
`ProbabilityTheory.targetRatioAcceptProb` applied to an `ENNReal.ofReal`-lifted target density
when `0 < target θ` and `0 ≤ target θ'`. -/
theorem mhAcceptanceRatioSym_eq_targetRatioAcceptProb_toReal {target : HRNParams → ℝ}
    {θ θ' : HRNParams} (ht : 0 < target θ) (ht' : 0 ≤ target θ') :
    mhAcceptanceRatioSym target θ θ' =
      (ProbabilityTheory.targetRatioAcceptProb
        (fun x => ENNReal.ofReal (target x)) θ θ').toReal := by
  have hne : ENNReal.ofReal (target θ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  rw [mhAcceptanceRatioSym_def,
    ProbabilityTheory.targetRatioAcceptProb_of_ne_zero
      (π := fun x => ENNReal.ofReal (target x)) hne,
    ← ENNReal.ofReal_div_of_pos ht, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg ht' ht.le))]
  simp only [ht, ↓reduceIte, min_comm]

/-- Canonical Metropolis–Hastings Markov transition kernel on `HRNParams` targeting the
unnormalized posterior density $\pi(\bm{\theta}) L(\bm{\theta} \mid \mathbf{E})$ with reference
measure `ν` and proposal transition density `Q`. -/
def hrnPosteriorMHKernel (ν : Measure HRNParams) [SFinite ν] (prior : HRNParams → ℝ)
    (ω : ℕ → HRNState) (n : ℕ) (Q : HRNParams → HRNParams → ℝ) :
    Kernel HRNParams HRNParams :=
  ProbabilityTheory.mhKernel ν (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))
    (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ'))

theorem hrnPosteriorMHKernel_def (ν : Measure HRNParams) [SFinite ν] (prior : HRNParams → ℝ)
    (ω : ℕ → HRNState) (n : ℕ) (Q : HRNParams → HRNParams → ℝ) :
    hrnPosteriorMHKernel ν prior ω n Q =
      ProbabilityTheory.mhKernel ν (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))
        (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ')) := by rfl

private lemma measurable_posteriorENNReal {prior : HRNParams → ℝ} (hprior : Measurable prior)
    (ω : ℕ → HRNState) (n : ℕ) :
    Measurable (fun ϑ : HRNParams => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n)) :=
  ENNReal.measurable_ofReal.comp (hprior.mul (measurable_hrnLikelihood ω n))

private lemma measurable_proposalENNReal {Q : HRNParams → HRNParams → ℝ}
    (hQ : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry fun ϑ ϑ' : HRNParams => ENNReal.ofReal (Q ϑ ϑ')) :=
  ENNReal.measurable_ofReal.comp hQ

/-- `hrnPosteriorMHKernel` is a Markov kernel whenever `prior` is measurable and `Q` is a jointly
measurable normalized transition density with respect to `ν`. -/
theorem isMarkovKernel_hrnPosteriorMHKernel (ν : Measure HRNParams) [SFinite ν]
    {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams → HRNParams → ℝ}
    (hprior : Measurable prior) (hQ : Measurable (Function.uncurry Q))
    (hprob : ∀ ϑ, ∫⁻ ϑ', ENNReal.ofReal (Q ϑ ϑ') ∂ν = 1) :
    IsMarkovKernel (hrnPosteriorMHKernel ν prior ω n Q) :=
  ProbabilityTheory.isMarkovKernel_mhKernel ν (measurable_posteriorENNReal hprior ω n)
    (measurable_proposalENNReal hQ) hprob

/-- Kernel-level reduction for symmetric proposals: when $Q(\bm{\vartheta}, \bm{\vartheta}') =
Q(\bm{\vartheta}', \bm{\vartheta})$, `hrnPosteriorMHKernel` coincides with the accept–reject
kernel driven by `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem hrnPosteriorMHKernel_eq_acceptRejectKernel_of_symm (ν : Measure HRNParams) [SFinite ν]
    {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams → HRNParams → ℝ}
    (hprior : Measurable prior) (hQ : Measurable (Function.uncurry Q))
    (hsymm : ∀ ϑ ϑ', Q ϑ ϑ' = Q ϑ' ϑ) :
    hrnPosteriorMHKernel ν prior ω n Q =
      ProbabilityTheory.acceptRejectKernel
        (ProbabilityTheory.proposalDensityKernel ν (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ')))
        (ProbabilityTheory.targetRatioAcceptProb
          (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))) :=
  ProbabilityTheory.mhKernel_eq_acceptRejectKernel_of_symm ν
    (measurable_posteriorENNReal hprior ω n) (measurable_proposalENNReal hQ)
    (fun ϑ ϑ' => congrArg ENNReal.ofReal (hsymm ϑ ϑ')) (fun _ _ => ENNReal.ofReal_ne_top)

/-- Kernel-level random-walk reduction (`HRN-arxiv.tex`, lines 843–850): for any random-walk
proposal $Q(\bm{\vartheta}' \mid \bm{\vartheta}) = g(\varphi(\bm{\vartheta}') -
\varphi(\bm{\vartheta}))$ with symmetric step-size density $g(-\bm{\varepsilon}) =
g(\bm{\varepsilon})$, `hrnPosteriorMHKernel` equals the accept–reject kernel driven by
`ProbabilityTheory.targetRatioAcceptProb`. -/
theorem hrnPosteriorMHKernel_eq_acceptRejectKernel_randomWalk {V : Type*} [AddCommGroup V]
    [MeasurableSpace V] [MeasurableSub₂ V] (ν : Measure HRNParams) [SFinite ν]
    {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ) (φ : HRNParams → V) {g : V → ℝ}
    (hprior : Measurable prior) (hφ : Measurable φ) (hg : Measurable g)
    (hg_sym : ∀ ε : V, g (-ε) = g ε) :
    hrnPosteriorMHKernel ν prior ω n (fun ϑ ϑ' => g (φ ϑ' - φ ϑ)) =
      ProbabilityTheory.acceptRejectKernel
        (ProbabilityTheory.proposalDensityKernel ν
          (fun ϑ ϑ' => ENNReal.ofReal (g (φ ϑ' - φ ϑ))))
        (ProbabilityTheory.targetRatioAcceptProb
          (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))) :=
  hrnPosteriorMHKernel_eq_acceptRejectKernel_of_symm ν ω n hprior
    (hg.comp ((hφ.comp measurable_snd).sub (hφ.comp measurable_fst)))
    (fun ϑ ϑ' => by rw [← neg_sub, hg_sym])

/-- Detailed balance (reversibility) of `hrnPosteriorMHKernel` with respect to the unnormalized
posterior measure $\nu.\mathrm{withDensity}(\pi(\cdot) L(\cdot \mid \mathbf{E}))$. -/
theorem isReversible_hrnPosteriorMHKernel (ν : Measure HRNParams) [SigmaFinite ν]
    {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams → HRNParams → ℝ}
    (hprior : Measurable prior) (hQ : Measurable (Function.uncurry Q)) :
    (hrnPosteriorMHKernel ν prior ω n Q).IsReversible
      (ν.withDensity (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))) :=
  ProbabilityTheory.isReversible_mhKernel ν (measurable_posteriorENNReal hprior ω n)
    (measurable_proposalENNReal hQ) (fun _ => ENNReal.ofReal_ne_top)
    (fun _ _ => ENNReal.ofReal_ne_top)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the unnormalized posterior measure
under `hrnPosteriorMHKernel`. -/
theorem invariant_hrnPosteriorMHKernel (ν : Measure HRNParams) [SigmaFinite ν]
    {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams → HRNParams → ℝ}
    (hprior : Measurable prior) (hQ : Measurable (Function.uncurry Q))
    (hprob : ∀ ϑ, ∫⁻ ϑ', ENNReal.ofReal (Q ϑ ϑ') ∂ν = 1) :
    (hrnPosteriorMHKernel ν prior ω n Q).Invariant
      (ν.withDensity (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))) :=
  ProbabilityTheory.invariant_mhKernel ν (measurable_posteriorENNReal hprior ω n)
    (measurable_proposalENNReal hQ) (fun _ => ENNReal.ofReal_ne_top)
    (fun _ _ => ENNReal.ofReal_ne_top) hprob

/-- Detailed balance (reversibility) of `hrnPosteriorMHKernel` with respect to the normalized
posterior distribution `ProbabilityTheory.normalizedDensityMeasure`. -/
theorem isReversible_hrnPosteriorMHKernel_normalizedDensityMeasure (ν : Measure HRNParams)
    [SigmaFinite ν] {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ)
    {Q : HRNParams → HRNParams → ℝ} (hprior : Measurable prior)
    (hQ : Measurable (Function.uncurry Q)) :
    (hrnPosteriorMHKernel ν prior ω n Q).IsReversible
      (ProbabilityTheory.normalizedDensityMeasure ν
        (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))) :=
  ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure ν
    (measurable_posteriorENNReal hprior ω n) (measurable_proposalENNReal hQ)
    (fun _ => ENNReal.ofReal_ne_top) (fun _ _ => ENNReal.ofReal_ne_top)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the normalized posterior distribution
under `hrnPosteriorMHKernel`. -/
theorem invariant_hrnPosteriorMHKernel_normalizedDensityMeasure (ν : Measure HRNParams)
    [SigmaFinite ν] {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ)
    {Q : HRNParams → HRNParams → ℝ} (hprior : Measurable prior)
    (hQ : Measurable (Function.uncurry Q))
    (hprob : ∀ ϑ, ∫⁻ ϑ', ENNReal.ofReal (Q ϑ ϑ') ∂ν = 1) :
    (hrnPosteriorMHKernel ν prior ω n Q).Invariant
      (ProbabilityTheory.normalizedDensityMeasure ν
        (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))) :=
  ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure ν
    (measurable_posteriorENNReal hprior ω n) (measurable_proposalENNReal hQ)
    (fun _ => ENNReal.ofReal_ne_top) (fun _ _ => ENNReal.ofReal_ne_top) hprob

/-- Uniform auxiliary sampling representation (`HRN-arxiv.tex`, lines 834–837): drawing a
candidate $\bm{\vartheta}'$ from `ν.withDensity (fun ϑ' => ENNReal.ofReal (Q θ ϑ'))` and an
independent uniform random variable $U \sim \mathrm{Unif}(0, 1)$, and applying
`ProbabilityTheory.acceptRejectStep`, yields the one-step transition distribution
`hrnPosteriorMHKernel ν prior ω n Q θ`. -/
theorem map_acceptRejectStep_hrnPosteriorMHKernel (ν : Measure HRNParams) [SFinite ν]
    {prior : HRNParams → ℝ} (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams → HRNParams → ℝ}
    (hprior : Measurable prior) (hQ : Measurable (Function.uncurry Q))
    (hprob : ∀ ϑ, ∫⁻ ϑ', ENNReal.ofReal (Q ϑ ϑ') ∂ν = 1) (θ : HRNParams) :
    Measure.map
        (ProbabilityTheory.acceptRejectStep
          (ProbabilityTheory.mhAcceptProb
            (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ ω n))
            (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ'))) θ)
        ((ν.withDensity (fun ϑ' => ENNReal.ofReal (Q θ ϑ'))).prod
          (TauCeti.Probability.uniformMeasure 0 1)) =
      hrnPosteriorMHKernel ν prior ω n Q θ := by
  have hπ := measurable_posteriorENNReal hprior ω n
  have hq := measurable_proposalENNReal hQ
  have : IsMarkovKernel
      (ProbabilityTheory.proposalDensityKernel ν (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ'))) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel ν hq hprob
  rw [← ProbabilityTheory.proposalDensityKernel_apply ν hq θ]
  exact ProbabilityTheory.map_acceptRejectStep_prod_eq_acceptRejectKernel
    (ProbabilityTheory.proposalDensityKernel ν (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ')))
    (ProbabilityTheory.measurable_uncurry_mhAcceptProb hπ hq)
    (ProbabilityTheory.mhAcceptProb_le_one _ _) θ

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Secondary valid HRN parameter configuration distinct from `benchmarkParams`, used in the
non-degenerate posterior MCMC witness. -/
def mcmcWitnessAltParams : HRNParams where
  alpha := 1 / 5
  beta := 7 / 10
  gamma := 1 / 10
  p := 3 / 5
  deltaIn := 11 / 10
  deltaOut := 9 / 10
  alpha_nonneg := by norm_num
  beta_nonneg := by norm_num
  gamma_nonneg := by norm_num
  sum_scenarios := by norm_num
  p_nonneg := by norm_num
  p_le_one := by norm_num
  deltaIn_pos := by norm_num
  deltaOut_pos := by norm_num

/-- Concrete one-step Scenario 1 HRN trajectory starting at `hrnInitialState`. -/
def mcmcWitnessTraj : ℕ → HRNState
  | 0 => hrnInitialState
  | n + 1 => applyStep (mcmcWitnessTraj n) (.sc1 ⟨1, (mcmcWitnessTraj n).one_mem_vertexSet⟩)

/-- `mcmcWitnessTraj` is a valid HRN trajectory. -/
theorem isHRNTraj_mcmcWitnessTraj : IsHRNTraj mcmcWitnessTraj where
  zero := rfl
  step n := ⟨.sc1 ⟨1, (mcmcWitnessTraj n).one_mem_vertexSet⟩, rfl⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 4.2 MCMC posterior
sampling: on the two-point reference measure `ν = δ_{benchmarkParams} + δ_{mcmcWitnessAltParams}`,
with flat unit prior, symmetric proposal `Q = 1 / 2`, and the one-step trajectory
`mcmcWitnessTraj`, the posterior acceptance ratio strictly lies in `(0, 1)` on the downward move,
the normalized posterior is a genuine probability measure, and `hrnPosteriorMHKernel` is a
reversible invariant Markov kernel matching uniform auxiliary-variable sampling. -/
theorem mcmc_posterior_nondegenerate_witness :
    let ν : Measure HRNParams := Measure.dirac benchmarkParams + Measure.dirac mcmcWitnessAltParams
    let prior : HRNParams → ℝ := fun _ => 1
    let Q : HRNParams → HRNParams → ℝ := fun _ _ => 1 / 2
    let πPost : Measure HRNParams :=
      ProbabilityTheory.normalizedDensityMeasure ν
        (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1))
    benchmarkParams ≠ mcmcWitnessAltParams ∧
    IsHRNTraj mcmcWitnessTraj ∧
    hrnLikelihood benchmarkParams mcmcWitnessTraj 1 = 1 / 10 ∧
    hrnLikelihood mcmcWitnessAltParams mcmcWitnessTraj 1 = 1 / 5 ∧
    mhAcceptanceRatio (fun ϑ => prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1)
      Q mcmcWitnessAltParams benchmarkParams = 1 / 2 ∧
    IsProbabilityMeasure πPost ∧
    IsMarkovKernel (hrnPosteriorMHKernel ν prior mcmcWitnessTraj 1 Q) ∧
    (hrnPosteriorMHKernel ν prior mcmcWitnessTraj 1 Q).IsReversible πPost ∧
    (hrnPosteriorMHKernel ν prior mcmcWitnessTraj 1 Q).Invariant πPost ∧
    Measure.map
        (ProbabilityTheory.acceptRejectStep
          (ProbabilityTheory.mhAcceptProb
            (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1))
            (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ'))) mcmcWitnessAltParams)
        ((ν.withDensity (fun ϑ' => ENNReal.ofReal (Q mcmcWitnessAltParams ϑ'))).prod
          (TauCeti.Probability.uniformMeasure 0 1)) =
      hrnPosteriorMHKernel ν prior mcmcWitnessTraj 1 Q mcmcWitnessAltParams := by
  intro ν prior Q πPost
  have hne : benchmarkParams ≠ mcmcWitnessAltParams := by
    intro h
    have ha := congrArg HRNParams.alpha h
    simp only [benchmarkParams_alpha, mcmcWitnessAltParams] at ha
    norm_num at ha
  have hlik_eq : ∀ θ : HRNParams, hrnLikelihood θ mcmcWitnessTraj 1 = θ.alpha := by
    intro θ
    have h1 : mcmcWitnessTraj 1 =
        applyStep hrnInitialState (.sc1 ⟨1, hrnInitialState.one_mem_vertexSet⟩) := rfl
    rw [hrnLikelihood_succ, hrnLikelihood_zero, one_mul, show mcmcWitnessTraj 0 =
      hrnInitialState from rfl, h1, stepLikelihood_applyStep, coe_stepWeight_sc1]
    have hin : inAttachProb θ hrnInitialState 1 = 1 := by
      have hsum := sum_inAttachProb θ hrnInitialState
      have hvs : hrnInitialState.vertexSet = {1} := by
        ext i
        simp [HRNState.mem_vertexSet_iff, vertexCount_hrnInitialState]
        omega
      simpa [hvs] using hsum
    rw [hin, mul_one]
  have hlik0 : hrnLikelihood benchmarkParams mcmcWitnessTraj 1 = 1 / 10 := by
    rw [hlik_eq]; exact benchmarkParams_alpha
  have hlik1 : hrnLikelihood mcmcWitnessAltParams mcmcWitnessTraj 1 = 1 / 5 := by
    rw [hlik_eq]; rfl
  have hratio : mhAcceptanceRatio (fun ϑ => prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1)
      Q mcmcWitnessAltParams benchmarkParams = 1 / 2 := by
    rw [mhAcceptanceRatio_posterior_eq_sym (by norm_num : (0 : ℝ) < prior mcmcWitnessAltParams)
      rfl (by norm_num : (0 : ℝ) < Q mcmcWitnessAltParams benchmarkParams) rfl]
    rw [mhAcceptanceRatioSym_def, hlik0, hlik1]
    norm_num
  have hprob : ∀ ϑ, ∫⁻ ϑ', ENNReal.ofReal (Q ϑ ϑ') ∂ν = 1 := by
    intro ϑ
    simp only [ν, Q, lintegral_add_measure, lintegral_dirac]
    norm_num [← ENNReal.ofReal_add]
  have hZ_eq : ∫⁻ ϑ, ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1) ∂ν =
      ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 5) := by
    simp only [ν, prior, one_mul, lintegral_add_measure, lintegral_dirac, hlik0, hlik1]
  have hZ_pos : 0 < ∫⁻ ϑ, ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1) ∂ν := by
    rw [hZ_eq]
    positivity
  have hZ_top : ∫⁻ ϑ, ENNReal.ofReal (prior ϑ * hrnLikelihood ϑ mcmcWitnessTraj 1) ∂ν ≠ ⊤ := by
    rw [hZ_eq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨hne, isHRNTraj_mcmcWitnessTraj, hlik0, hlik1, hratio, ?_, ?_, ?_, ?_, ?_⟩
  · exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hZ_pos hZ_top
  · exact isMarkovKernel_hrnPosteriorMHKernel ν mcmcWitnessTraj 1
      measurable_const measurable_const hprob
  · exact isReversible_hrnPosteriorMHKernel_normalizedDensityMeasure ν mcmcWitnessTraj 1
      measurable_const measurable_const
  · exact invariant_hrnPosteriorMHKernel_normalizedDensityMeasure ν mcmcWitnessTraj 1
      measurable_const measurable_const hprob
  · exact map_acceptRejectStep_hrnPosteriorMHKernel ν mcmcWitnessTraj 1
      measurable_const measurable_const hprob mcmcWitnessAltParams

/-! ### Five-Scenario Real-Data Model MCMC Extension (Section 6) -/

/-- Five-scenario Metropolis–Hastings acceptance probability
$a(\bm{\theta}' \mid \bm{\theta}) =
\min\left\{\frac{\pi(\bm{\theta}') Q(\bm{\theta} \mid \bm{\theta}')}
{\pi(\bm{\theta}) Q(\bm{\theta}' \mid \bm{\theta})}, 1\right\}$ on `HRNParams5`. -/
def mhAcceptanceRatio5 (target : HRNParams5 → ℝ) (Q : HRNParams5 → HRNParams5 → ℝ)
    (θ θ' : HRNParams5) : ℝ :=
  if 0 < target θ * Q θ θ' then
    min ((target θ' * Q θ' θ) / (target θ * Q θ θ')) 1
  else 0

theorem mhAcceptanceRatio5_def (target : HRNParams5 → ℝ) (Q : HRNParams5 → HRNParams5 → ℝ)
    (θ θ' : HRNParams5) :
    mhAcceptanceRatio5 target Q θ θ' =
      if 0 < target θ * Q θ θ' then
        min ((target θ' * Q θ' θ) / (target θ * Q θ θ')) 1
      else 0 := by rfl

/-- Simplified five-scenario Metropolis–Hastings acceptance probability
$\min\{\pi(\bm{\theta}') / \pi(\bm{\theta}), 1\}$ under symmetric proposals. -/
def mhAcceptanceRatioSym5 (target : HRNParams5 → ℝ) (θ θ' : HRNParams5) : ℝ :=
  if 0 < target θ then min (target θ' / target θ) 1 else 0

theorem mhAcceptanceRatioSym5_def (target : HRNParams5 → ℝ) (θ θ' : HRNParams5) :
    mhAcceptanceRatioSym5 target θ θ' =
      if 0 < target θ then min (target θ' / target θ) 1 else 0 := by rfl

theorem mhAcceptanceRatio5_nonneg {target : HRNParams5 → ℝ} {Q : HRNParams5 → HRNParams5 → ℝ}
    {θ θ' : HRNParams5} (ht : 0 ≤ target θ') (hq : 0 ≤ Q θ' θ) :
    0 ≤ mhAcceptanceRatio5 target Q θ θ' := by
  rw [mhAcceptanceRatio5_def]
  split_ifs with hpos
  · exact le_min (div_nonneg (mul_nonneg ht hq) hpos.le) zero_le_one
  · exact le_rfl

theorem mhAcceptanceRatio5_le_one (target : HRNParams5 → ℝ) (Q : HRNParams5 → HRNParams5 → ℝ)
    (θ θ' : HRNParams5) :
    mhAcceptanceRatio5 target Q θ θ' ≤ 1 := by
  rw [mhAcceptanceRatio5_def]
  split_ifs
  · exact min_le_right _ _
  · exact zero_le_one

/-- Under symmetric proposal densities $Q(\bm{\theta}', \bm{\theta}) = Q(\bm{\theta}, \bm{\theta}')
> 0$, `mhAcceptanceRatio5` reduces to `mhAcceptanceRatioSym5`. -/
theorem mhAcceptanceRatio5_eq_sym {target : HRNParams5 → ℝ} {Q : HRNParams5 → HRNParams5 → ℝ}
    {θ θ' : HRNParams5} (hq_pos : 0 < Q θ θ') (hsym : Q θ' θ = Q θ θ') :
    mhAcceptanceRatio5 target Q θ θ' = mhAcceptanceRatioSym5 target θ θ' := by
  rw [mhAcceptanceRatio5_def, mhAcceptanceRatioSym5_def]
  by_cases ht : 0 < target θ
  · simp only [ht, mul_pos_iff_of_pos_right hq_pos, ↓reduceIte, hsym,
      mul_div_mul_right _ _ hq_pos.ne']
  · simp only [ht, mul_pos_iff_of_pos_right hq_pos, ↓reduceIte]

/-- For a symmetric random-walk proposal $Q(\bm{\theta}' \mid \bm{\theta}) =
g(\varphi(\bm{\theta}') - \varphi(\bm{\theta}))$ on `HRNParams5`, `mhAcceptanceRatio5` reduces
to `mhAcceptanceRatioSym5`. -/
theorem mhAcceptanceRatio5_randomWalk_eq_sym {V : Type*} [AddCommGroup V]
    {target : HRNParams5 → ℝ} (φ : HRNParams5 → V) {g : V → ℝ}
    (hg_sym : ∀ ε : V, g (-ε) = g ε) {θ θ' : HRNParams5}
    (hg_pos : 0 < g (φ θ' - φ θ)) :
    mhAcceptanceRatio5 target (fun ϑ ϑ' => g (φ ϑ' - φ ϑ)) θ θ' =
      mhAcceptanceRatioSym5 target θ θ' := by
  have hsym : g (φ θ - φ θ') = g (φ θ' - φ θ) := by
    rw [← neg_sub, hg_sym]
  exact mhAcceptanceRatio5_eq_sym hg_pos hsym

/-- Exact Metropolis–Hastings detailed balance on `HRNParams5` for any nonnegative target density
`target` and nonnegative proposal density `Q`. -/
theorem mh_detailed_balance5 {target : HRNParams5 → ℝ} (ht : ∀ θ, 0 ≤ target θ)
    {Q : HRNParams5 → HRNParams5 → ℝ} (hq : ∀ θ θ', 0 ≤ Q θ θ') (θ θ' : HRNParams5) :
    target θ * (Q θ θ' * mhAcceptanceRatio5 target Q θ θ') =
      target θ' * (Q θ' θ * mhAcceptanceRatio5 target Q θ' θ) := by
  let A : ℝ := target θ * Q θ θ'
  let B : ℝ := target θ' * Q θ' θ
  have hA_nn : 0 ≤ A := mul_nonneg (ht θ) (hq θ θ')
  have hB_nn : 0 ≤ B := mul_nonneg (ht θ') (hq θ' θ)
  have hterm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x * (if 0 < x then min (y / x) 1 else 0) = min y x := by
    intro x y hx hy
    split_ifs with hpos
    · rw [mul_min_of_nonneg _ _ hpos.le, mul_div_cancel₀ _ hpos.ne', mul_one]
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hpos) hx
      subst hx0
      simp [min_eq_right hy]
  rw [mhAcceptanceRatio5_def, mhAcceptanceRatio5_def, ← mul_assoc, ← mul_assoc]
  exact (hterm (target θ * Q θ θ') (target θ' * Q θ' θ) hA_nn hB_nn).trans
    ((hterm (target θ' * Q θ' θ) (target θ * Q θ θ') hB_nn hA_nn).symm ▸ min_comm B A)

/-- Metropolis–Hastings detailed balance for the five-scenario HRN path likelihood target
$L_5(\bm{\theta} \mid \mathbf{E})$. -/
theorem mh_detailed_balance_likelihood5 (ω : ℕ → HRNState) (n : ℕ)
    {Q : HRNParams5 → HRNParams5 → ℝ} (hq : ∀ θ θ', 0 ≤ Q θ θ') (θ θ' : HRNParams5) :
    hrnLikelihood5 θ ω n *
        (Q θ θ' * mhAcceptanceRatio5 (fun ϑ => hrnLikelihood5 ϑ ω n) Q θ θ') =
      hrnLikelihood5 θ' ω n *
        (Q θ' θ * mhAcceptanceRatio5 (fun ϑ => hrnLikelihood5 ϑ ω n) Q θ' θ) :=
  mh_detailed_balance5 (fun ϑ => hrnLikelihood5_nonneg ϑ ω n) hq θ θ'

/-- Metropolis–Hastings detailed balance for a five-scenario prior-weighted posterior target
$\pi(\bm{\theta}) L_5(\bm{\theta} \mid \mathbf{E})$. -/
theorem mh_detailed_balance_posterior5 {prior : HRNParams5 → ℝ} (hprior : ∀ θ, 0 ≤ prior θ)
    (ω : ℕ → HRNState) (n : ℕ) {Q : HRNParams5 → HRNParams5 → ℝ} (hq : ∀ θ θ', 0 ≤ Q θ θ')
    (θ θ' : HRNParams5) :
    (prior θ * hrnLikelihood5 θ ω n) *
        (Q θ θ' * mhAcceptanceRatio5 (fun ϑ => prior ϑ * hrnLikelihood5 ϑ ω n) Q θ θ') =
      (prior θ' * hrnLikelihood5 θ' ω n) *
        (Q θ' θ * mhAcceptanceRatio5 (fun ϑ => prior ϑ * hrnLikelihood5 ϑ ω n) Q θ' θ) :=
  mh_detailed_balance5 (fun ϑ => mul_nonneg (hprior ϑ) (hrnLikelihood5_nonneg ϑ ω n)) hq θ θ'

/-- Under a flat prior and symmetric proposal, the five-scenario posterior M-H acceptance ratio
reduces to `mhAcceptanceRatioSym5 (fun ϑ => hrnLikelihood5 ϑ ω n) θ θ'`. -/
theorem mhAcceptanceRatio5_posterior_eq_sym {prior : HRNParams5 → ℝ}
    {Q : HRNParams5 → HRNParams5 → ℝ} {θ θ' : HRNParams5}
    (hp_pos : 0 < prior θ) (hp_flat : prior θ' = prior θ)
    (hq_pos : 0 < Q θ θ') (hsym : Q θ' θ = Q θ θ') (ω : ℕ → HRNState) (n : ℕ) :
    mhAcceptanceRatio5 (fun ϑ => prior ϑ * hrnLikelihood5 ϑ ω n) Q θ θ' =
      mhAcceptanceRatioSym5 (fun ϑ => hrnLikelihood5 ϑ ω n) θ θ' := by
  rw [mhAcceptanceRatio5_eq_sym hq_pos hsym, mhAcceptanceRatioSym5_def, mhAcceptanceRatioSym5_def]
  by_cases hl : 0 < hrnLikelihood5 θ ω n
  · simp only [hl, mul_pos_iff_of_pos_left hp_pos, ↓reduceIte, hp_flat,
      mul_div_mul_left _ _ hp_pos.ne']
  · simp only [hl, mul_pos_iff_of_pos_left hp_pos, ↓reduceIte]

/-- Under a flat prior and symmetric random-walk proposal on `HRNParams5`, the five-scenario
posterior M-H acceptance ratio reduces to `mhAcceptanceRatioSym5`. -/
theorem mhAcceptanceRatio5_posterior_randomWalk_eq_sym {V : Type*} [AddCommGroup V]
    {prior : HRNParams5 → ℝ} (φ : HRNParams5 → V) {g : V → ℝ}
    (hg_sym : ∀ ε : V, g (-ε) = g ε) {θ θ' : HRNParams5}
    (hp_pos : 0 < prior θ) (hp_flat : prior θ' = prior θ)
    (hg_pos : 0 < g (φ θ' - φ θ)) (ω : ℕ → HRNState) (n : ℕ) :
    mhAcceptanceRatio5 (fun ϑ => prior ϑ * hrnLikelihood5 ϑ ω n)
        (fun ϑ ϑ' => g (φ ϑ' - φ ϑ)) θ θ' =
      mhAcceptanceRatioSym5 (fun ϑ => hrnLikelihood5 ϑ ω n) θ θ' := by
  have hsym : g (φ θ - φ θ') = g (φ θ' - φ θ) := by
    rw [← neg_sub, hg_sym]
  exact mhAcceptanceRatio5_posterior_eq_sym hp_pos hp_flat hg_pos hsym ω n

/-- Measurable space on `HRNParams5` pulled back from its eight real parameter coordinates
$(\alpha, \beta, \gamma, \xi, \eta, p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}}) \in
\mathbb{R}^8$. -/
instance instMeasurableSpaceHRNParams5 : MeasurableSpace HRNParams5 :=
  MeasurableSpace.comap
    (fun θ : HRNParams5 =>
      (θ.alpha, θ.beta, θ.gamma, θ.xi, θ.eta, θ.p, θ.deltaIn, θ.deltaOut))
    inferInstance

theorem instMeasurableSpaceHRNParams5_def :
    instMeasurableSpaceHRNParams5 =
      MeasurableSpace.comap
        (fun θ : HRNParams5 =>
          (θ.alpha, θ.beta, θ.gamma, θ.xi, θ.eta, θ.p, θ.deltaIn, θ.deltaOut))
        inferInstance := by rfl

private lemma measurable_hrnParams5Coords :
    Measurable (fun θ : HRNParams5 =>
      (θ.alpha, θ.beta, θ.gamma, θ.xi, θ.eta, θ.p, θ.deltaIn, θ.deltaOut)) :=
  measurable_iff_comap_le.mpr le_rfl

/-- Every singleton subset of `HRNParams5` is measurable under `instMeasurableSpaceHRNParams5`. -/
instance instMeasurableSingletonClassHRNParams5 : MeasurableSingletonClass HRNParams5 where
  measurableSet_singleton θ := by
    let f : HRNParams5 → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
      fun ϑ => (ϑ.alpha, ϑ.beta, ϑ.gamma, ϑ.xi, ϑ.eta, ϑ.p, ϑ.deltaIn, ϑ.deltaOut)
    have hinj : Function.Injective f := by
      intro a b h
      simp only [f, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      cases a
      cases b
      simp only at h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8
      rfl
    have hpre : ({θ} : Set HRNParams5) = f ⁻¹' {f θ} := by
      ext ϑ
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => congrArg f h, fun h => hinj h⟩
    rw [hpre]
    exact measurable_hrnParams5Coords (measurableSet_singleton (f θ))

/-- Measurability of the five-scenario Scenario 1 probability projection `θ ↦ θ.alpha`. -/
@[fun_prop]
theorem measurable_alpha5 : Measurable (fun θ : HRNParams5 => θ.alpha) :=
  measurable_fst.comp measurable_hrnParams5Coords

/-- Measurability of the five-scenario Scenario 2 probability projection `θ ↦ θ.beta`. -/
@[fun_prop]
theorem measurable_beta5 : Measurable (fun θ : HRNParams5 => θ.beta) :=
  (measurable_fst.comp measurable_snd).comp measurable_hrnParams5Coords

/-- Measurability of the five-scenario Scenario 3 probability projection `θ ↦ θ.gamma`. -/
@[fun_prop]
theorem measurable_gamma5 : Measurable (fun θ : HRNParams5 => θ.gamma) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_hrnParams5Coords

/-- Measurability of the five-scenario Scenario 4 probability projection `θ ↦ θ.xi`. -/
@[fun_prop]
theorem measurable_xi5 : Measurable (fun θ : HRNParams5 => θ.xi) :=
  (measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_hrnParams5Coords

/-- Measurability of the five-scenario Scenario 5 probability projection `θ ↦ θ.eta`. -/
@[fun_prop]
theorem measurable_eta5 : Measurable (fun θ : HRNParams5 => θ.eta) :=
  (measurable_fst.comp
    (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp measurable_hrnParams5Coords

/-- Measurability of the five-scenario PA/UA mixture parameter projection `θ ↦ θ.p`. -/
@[fun_prop]
theorem measurable_p5 : Measurable (fun θ : HRNParams5 => θ.p) :=
  (measurable_fst.comp
    (measurable_snd.comp
      (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
    measurable_hrnParams5Coords

/-- Measurability of the five-scenario in-degree offset projection `θ ↦ θ.deltaIn`. -/
@[fun_prop]
theorem measurable_deltaIn5 : Measurable (fun θ : HRNParams5 => θ.deltaIn) :=
  (measurable_fst.comp
    (measurable_snd.comp
      (measurable_snd.comp
        (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).comp
    measurable_hrnParams5Coords

/-- Measurability of the five-scenario out-degree offset projection `θ ↦ θ.deltaOut`. -/
@[fun_prop]
theorem measurable_deltaOut5 : Measurable (fun θ : HRNParams5 => θ.deltaOut) :=
  (measurable_snd.comp
    (measurable_snd.comp
      (measurable_snd.comp
        (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).comp
    measurable_hrnParams5Coords

/-- Coordinatewise characterization of measurability into `HRNParams5`. -/
theorem measurable_hrnParams5_iff {α : Type*} [MeasurableSpace α] {f : α → HRNParams5} :
    Measurable f ↔
      Measurable (fun x => (f x).alpha) ∧
      Measurable (fun x => (f x).beta) ∧
      Measurable (fun x => (f x).gamma) ∧
      Measurable (fun x => (f x).xi) ∧
      Measurable (fun x => (f x).eta) ∧
      Measurable (fun x => (f x).p) ∧
      Measurable (fun x => (f x).deltaIn) ∧
      Measurable (fun x => (f x).deltaOut) := by
  refine ⟨fun hf => ⟨measurable_alpha5.comp hf, measurable_beta5.comp hf,
    measurable_gamma5.comp hf, measurable_xi5.comp hf, measurable_eta5.comp hf,
    measurable_p5.comp hf, measurable_deltaIn5.comp hf, measurable_deltaOut5.comp hf⟩, ?_⟩
  rintro ⟨hα, hβ, hγ, hξ, hη, hp, hdin, hdout⟩
  rw [measurable_iff_comap_le, instMeasurableSpaceHRNParams5_def, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (hα.prodMk (hβ.prodMk (hγ.prodMk (hξ.prodMk (hη.prodMk (hp.prodMk (hdin.prodMk hdout)))))))

/-- Compatibility of `mhAcceptanceRatio5` with the real part of
`ProbabilityTheory.mhAcceptProb` applied to `ENNReal.ofReal`-lifted target and proposal
densities whenever the forward flux is positive and factors are nonnegative. -/
theorem mhAcceptanceRatio5_eq_mhAcceptProb_toReal {target : HRNParams5 → ℝ}
    {Q : HRNParams5 → HRNParams5 → ℝ} {θ θ' : HRNParams5}
    (ht : 0 ≤ target θ) (ht' : 0 ≤ target θ') (hq : 0 ≤ Q θ θ') (hq' : 0 ≤ Q θ' θ)
    (hpos : 0 < target θ * Q θ θ') :
    mhAcceptanceRatio5 target Q θ θ' =
      (ProbabilityTheory.mhAcceptProb (fun x => ENNReal.ofReal (target x))
        (fun x y => ENNReal.ofReal (Q x y)) θ θ').toReal := by
  rw [ProbabilityTheory.mhAcceptProb_ofReal_toReal ht ht' hq hq', mhAcceptanceRatio5_def]
  simp only [hpos.ne', ↓reduceIte, hpos, min_comm]

/-- Compatibility of `mhAcceptanceRatioSym5` with the real part of
`ProbabilityTheory.targetRatioAcceptProb` applied to an `ENNReal.ofReal`-lifted target density
when `0 < target θ` and `0 ≤ target θ'`. -/
theorem mhAcceptanceRatioSym5_eq_targetRatioAcceptProb_toReal {target : HRNParams5 → ℝ}
    {θ θ' : HRNParams5} (ht : 0 < target θ) (ht' : 0 ≤ target θ') :
    mhAcceptanceRatioSym5 target θ θ' =
      (ProbabilityTheory.targetRatioAcceptProb
        (fun x => ENNReal.ofReal (target x)) θ θ').toReal := by
  have hne : ENNReal.ofReal (target θ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  rw [mhAcceptanceRatioSym5_def,
    ProbabilityTheory.targetRatioAcceptProb_of_ne_zero
      (π := fun x => ENNReal.ofReal (target x)) hne,
    ← ENNReal.ofReal_div_of_pos ht, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg ht' ht.le))]
  simp only [ht, ↓reduceIte, min_comm]

/-- Canonical Metropolis–Hastings Markov transition kernel on `HRNParams5` targeting the
unnormalized five-scenario posterior density $\pi(\bm{\theta}) L_5(\bm{\theta} \mid \mathbf{E})$
with reference measure `ν` and proposal transition density `Q`. -/
def hrnPosteriorMHKernel5 (ν : Measure HRNParams5) [SFinite ν] (prior : HRNParams5 → ℝ)
    (ω : ℕ → HRNState) (n : ℕ) (Q : HRNParams5 → HRNParams5 → ℝ) :
    Kernel HRNParams5 HRNParams5 :=
  ProbabilityTheory.mhKernel ν (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood5 ϑ ω n))
    (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ'))

theorem hrnPosteriorMHKernel5_def (ν : Measure HRNParams5) [SFinite ν] (prior : HRNParams5 → ℝ)
    (ω : ℕ → HRNState) (n : ℕ) (Q : HRNParams5 → HRNParams5 → ℝ) :
    hrnPosteriorMHKernel5 ν prior ω n Q =
      ProbabilityTheory.mhKernel ν (fun ϑ => ENNReal.ofReal (prior ϑ * hrnLikelihood5 ϑ ω n))
        (fun ϑ ϑ' => ENNReal.ofReal (Q ϑ ϑ')) := by rfl

/-- Explicit five-scenario HRN trajectory starting at `hrnInitialState` and exercising all five
transition scenarios `.sc1`, `.sc2`, `.sc3`, `.sc4`, `.sc5` in its first five steps. -/
def mcmcWitnessTraj5 : ℕ → HRNState
  | 0 => hrnInitialState
  | 1 => applyStep5 hrnInitialState (.sc1 ⟨1, hrnInitialState.one_mem_vertexSet⟩)
  | 2 => applyStep5 (mcmcWitnessTraj5 1)
      (.sc2 ⟨1, (mcmcWitnessTraj5 1).one_mem_vertexSet⟩
        ⟨1, (mcmcWitnessTraj5 1).one_mem_vertexSet⟩)
  | 3 => applyStep5 (mcmcWitnessTraj5 2) (.sc3 ⟨1, (mcmcWitnessTraj5 2).one_mem_vertexSet⟩)
  | 4 => applyStep5 (mcmcWitnessTraj5 3) .sc4
  | n + 5 => applyStep5 (mcmcWitnessTraj5 (n + 4)) .sc5

/-- `mcmcWitnessTraj5` is a valid five-scenario HRN trajectory. -/
theorem isHRNTraj5_mcmcWitnessTraj5 : IsHRNTraj5 mcmcWitnessTraj5 where
  zero := rfl
  step
    | 0 => ⟨.sc1 ⟨1, hrnInitialState.one_mem_vertexSet⟩, rfl⟩
    | 1 => ⟨.sc2 ⟨1, (mcmcWitnessTraj5 1).one_mem_vertexSet⟩
        ⟨1, (mcmcWitnessTraj5 1).one_mem_vertexSet⟩, rfl⟩
    | 2 => ⟨.sc3 ⟨1, (mcmcWitnessTraj5 2).one_mem_vertexSet⟩, rfl⟩
    | 3 => ⟨.sc4, rfl⟩
    | _ + 4 => ⟨.sc5, rfl⟩

/-- The first five transitions of `mcmcWitnessTraj5` realize Scenarios 1, 2, 3, 4, and 5. -/
theorem stepScenario5_mcmcWitnessTraj5 :
    stepScenario5 (mcmcWitnessTraj5 0) (mcmcWitnessTraj5 1) = 1 ∧
    stepScenario5 (mcmcWitnessTraj5 1) (mcmcWitnessTraj5 2) = 2 ∧
    stepScenario5 (mcmcWitnessTraj5 2) (mcmcWitnessTraj5 3) = 3 ∧
    stepScenario5 (mcmcWitnessTraj5 3) (mcmcWitnessTraj5 4) = 4 ∧
    stepScenario5 (mcmcWitnessTraj5 4) (mcmcWitnessTraj5 5) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact stepScenario5_applyStep5_sc1 hrnInitialState ⟨1, hrnInitialState.one_mem_vertexSet⟩
  · exact stepScenario5_applyStep5_sc2 (mcmcWitnessTraj5 1)
      ⟨1, (mcmcWitnessTraj5 1).one_mem_vertexSet⟩ ⟨1, (mcmcWitnessTraj5 1).one_mem_vertexSet⟩
  · exact stepScenario5_applyStep5_sc3 (mcmcWitnessTraj5 2)
      ⟨1, (mcmcWitnessTraj5 2).one_mem_vertexSet⟩
  · exact stepScenario5_applyStep5_sc4 (mcmcWitnessTraj5 3)
  · exact stepScenario5_applyStep5_sc5 (mcmcWitnessTraj5 4)

end

end Papers.arxiv_2101_04611
