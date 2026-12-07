module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.PartsFormula

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Cameron--Storvick Theorem for the Generalized Analytic Feynman Integral

This module formalizes Section 4 (`main.tex`, lines 674--980) of Jae Gil Choi, *Cameron--Storvick
theorem associated with Gaussian paths on function space* (`arXiv:2104.06542v2`):

* The open right half-plane `ℂ_+`, punctured closed right half-plane `\widetilde{ℂ}_+`
  (`neg_I_mul_mem_slitPlane`), and scale-invariant measurability on `C_{a,b}[0, T]`.
* Definition 4.1 (`\label{def:Faynman}`, `\eqref{eq:Feynman-add400}`): the analytic
  `\mathcal{Z}_k`-function space integral `E_x^{an_\lambda}[F(\mathcal{Z}_k(x, ·))]` and the
  generalized analytic `\mathcal{Z}_k`-Feynman integral `E_x^{anf_q}[F(\mathcal{Z}_k(x, ·))]`,
  with scaled functionals, analytic-continuation uniqueness, and algebraic closure.
* Lemma 4.2 (`\label{byparts-step2}`, `\eqref{eq:byparts-step2-show}`): scaled integration by
  parts formula for functionals in Gaussian paths.
* Theorem 4.3 (`\label{thm:CS-real}`), Corollary 4.4 (`\eqref{eq:byparts-step3-show-ex}`),
  Remark 4.5 (`\label{remark-old}`), Corollary 4.6 (`\cite{CCS03}`), and the unnumbered closing
  paragraph of Section 4 (`main.tex` lines 974--979; `wienerUnitParams`), proved under standard
  Lean axioms.
* `cameronStorvick_erratum_counterexample`: explicit counterexample on classical Wiener space
  (`wienerUnitParams`) showing `(1) & (2) ⇒ (3)` fails when
  `(\theta \odot k_2, a)_{C'_{a,b}} = 0`, paired with `cameronStorvick_of_one_two` under
  `(\theta \odot k_2, a)_{C'_{a,b}} \ne 0`.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 4 (lines 674--980).
* Note on Theorem 4.3, Corollary 4.4, and Corollary 4.6 (`main.tex` lines 836--971): the
  preprint omits the hypothesis `(\theta \odot k_2, a)_{C'_{a,b}} \ne 0` in the `(1) & (2) ⇒ (3)`
  direction. On classical Wiener space `wienerUnitParams`, `(\theta \odot k_2, a)_{C'_{a,b}} = 0`,
  so `(1)` and `(2)` can exist without `(3)` existing (`cameronStorvick_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. Complex half-planes and scale-invariant measurability -/

/-- Open right half-plane `ℂ_+ = {z ∈ ℂ | 0 < z.re}` (`main.tex` line 685). -/
def openComplexHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

theorem openComplexHalfPlane_def : openComplexHalfPlane = {z : ℂ | 0 < z.re} := by rfl

@[simp, grind =]
theorem mem_openComplexHalfPlane_iff {z : ℂ} : z ∈ openComplexHalfPlane ↔ 0 < z.re := by rfl

/-- Punctured closed right half-plane `\widetilde{ℂ}_+ = {z ∈ ℂ | 0 ≤ z.re ∧ z ≠ 0}`
(`main.tex` lines 685--687). -/
def closedNonzeroHalfPlane : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z ≠ 0}

theorem closedNonzeroHalfPlane_def :
    closedNonzeroHalfPlane = {z : ℂ | 0 ≤ z.re ∧ z ≠ 0} := by rfl

@[simp, grind =]
theorem mem_closedNonzeroHalfPlane_iff {z : ℂ} :
    z ∈ closedNonzeroHalfPlane ↔ 0 ≤ z.re ∧ z ≠ 0 := by rfl

theorem openComplexHalfPlane_subset_slitPlane : openComplexHalfPlane ⊆ Complex.slitPlane :=
  fun _ hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hz)

theorem openComplexHalfPlane_subset_closedNonzeroHalfPlane :
    openComplexHalfPlane ⊆ closedNonzeroHalfPlane := fun _ hz ↦
  ⟨hz.le, Complex.slitPlane_ne_zero (openComplexHalfPlane_subset_slitPlane hz)⟩

theorem neg_I_mul_mem_closedNonzeroHalfPlane {q : ℝ} (hq : q ≠ 0) :
    -Complex.I * (q : ℂ) ∈ closedNonzeroHalfPlane :=
  ⟨by simp, mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)⟩

theorem neg_I_mul_mem_slitPlane {q : ℝ} (hq : q ≠ 0) :
    -Complex.I * (q : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr <| by simp [hq])

private lemma neg_I_mul_ne_zero {q : ℝ} (hq : q ≠ 0) : -Complex.I * (q : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (neg_I_mul_mem_slitPlane hq)

theorem isPreconnected_openComplexHalfPlane : IsPreconnected openComplexHalfPlane :=
  (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected

theorem isOpen_openComplexHalfPlane : IsOpen openComplexHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem one_mem_openComplexHalfPlane : (1 : ℂ) ∈ openComplexHalfPlane := by simp

private lemma tendsto_ofReal_inv_nat_sub_I_mul (q : ℝ) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - Complex.I * (q : ℂ))
      atTop (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ))) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [sub_eq_add_neg] using h0.sub (tendsto_const_nhds (x := Complex.I * (q : ℂ))))
    (Filter.Eventually.of_forall fun n ↦ by simp only [mem_openComplexHalfPlane_iff,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, sub_self]; positivity)

theorem nhdsWithin_openComplexHalfPlane_neBot (q : ℝ) :
    (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ))).NeBot :=
  tendsto_ofReal_inv_nat_sub_I_mul q |>.neBot

theorem neg_I_mul_mem_closure_openComplexHalfPlane (q : ℝ) :
    -Complex.I * (q : ℂ) ∈ closure openComplexHalfPlane :=
  mem_closure_iff_nhdsWithin_neBot.mpr (nhdsWithin_openComplexHalfPlane_neBot q)

/-- Scale-invariant measurability on `(C_{a,b}[0, T], \mathcal{W}(C_{a,b}[0, T]), \mu)`:
`x ↦ F(ρ • x)` is `\mu`-null-measurable for every `ρ > 0` (`main.tex` lines 298 and 702). -/
def ScaleInvariantMeasurable {E : Type*} [MeasurableSpace E] (F : PathSpace P → E) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → NullMeasurable (fun x : PathSpace P ↦ F (ρ • x)) P.gbmpMeasure

theorem scaleInvariantMeasurable_def {E : Type*} [MeasurableSpace E] (F : PathSpace P → E) :
    P.ScaleInvariantMeasurable F =
      ∀ ρ : ℝ, 0 < ρ → NullMeasurable (fun x : PathSpace P ↦ F (ρ • x)) P.gbmpMeasure := by rfl

@[simp, grind =]
theorem scaleInvariantMeasurable_iff {E : Type*} [MeasurableSpace E] (F : PathSpace P → E) :
    P.ScaleInvariantMeasurable F ↔
      ∀ ρ : ℝ, 0 < ρ → NullMeasurable (fun x : PathSpace P ↦ F (ρ • x)) P.gbmpMeasure := by rfl

theorem scaleInvariantMeasurable_of_forall_integrable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : PathSpace P → E}
    (h : ∀ r : ℝ, 0 < r → Integrable (fun x ↦ F (r • x)) P.gbmpMeasure) :
    P.ScaleInvariantMeasurable F := fun ρ hρ ↦
  (P.nullMeasurable_iff_aestronglyMeasurable _).mpr (h ρ hρ).aestronglyMeasurable

/-! ### 2. Analytic path and generalized analytic Feynman integrals (Definition 4.1) -/

private lemma rpow_neg_half_pos {r : ℝ} (hr : 0 < r) : 0 < r ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_pos_of_pos hr _

private lemma ofReal_rpow_neg_half_inv {r : ℝ} (hr : 0 < r) :
    ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)⁻¹ = (r : ℂ) ^ ((1 : ℂ) / 2) := by
  have hreal : (r ^ (-(1 / 2 : ℝ)))⁻¹ = r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg hr.le]; norm_num
  rw [← Complex.ofReal_inv, hreal, Complex.ofReal_cpow hr.le]; norm_num

/-- Analytic scaled path integral `E_x^{an_λ}[G(x)] = val` for `λ ∈ ℂ_+` (Definition 4.1,
`\label{def:Faynman}`, `main.tex` lines 699--726). -/
def HasAnalyticScaledPathIntegral (G : PathSpace P → ℂ) (lam val : ℂ) : Prop :=
  lam ∈ openComplexHalfPlane ∧ (∀ r : ℝ, 0 < r → Integrable (fun x ↦ G (r • x)) P.gbmpMeasure) ∧
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J openComplexHalfPlane ∧
      (∀ r : ℝ, 0 < r → J (r : ℂ) = ∫ x, G ((r ^ (-(1 / 2 : ℝ))) • x) ∂P.gbmpMeasure) ∧
      J lam = val

theorem hasAnalyticScaledPathIntegral_def (G : PathSpace P → ℂ) (lam val : ℂ) :
    P.HasAnalyticScaledPathIntegral G lam val = (lam ∈ openComplexHalfPlane ∧
      (∀ r : ℝ, 0 < r → Integrable (fun x ↦ G (r • x)) P.gbmpMeasure) ∧
      ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J openComplexHalfPlane ∧
        (∀ r : ℝ, 0 < r → J (r : ℂ) = ∫ x, G ((r ^ (-(1 / 2 : ℝ))) • x) ∂P.gbmpMeasure) ∧
        J lam = val) := by rfl

@[simp, grind =]
theorem hasAnalyticScaledPathIntegral_iff (G : PathSpace P → ℂ) (lam val : ℂ) :
    P.HasAnalyticScaledPathIntegral G lam val ↔ lam ∈ openComplexHalfPlane ∧
      (∀ r : ℝ, 0 < r → Integrable (fun x ↦ G (r • x)) P.gbmpMeasure) ∧
      ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J openComplexHalfPlane ∧
        (∀ r : ℝ, 0 < r → J (r : ℂ) = ∫ x, G ((r ^ (-(1 / 2 : ℝ))) • x) ∂P.gbmpMeasure) ∧
        J lam = val := by rfl

/-- Existence of the analytic scaled path integral `E_x^{an_λ}[G(x)]`. -/
def ExistsAnalyticScaledPathIntegral (G : PathSpace P → ℂ) (lam : ℂ) : Prop :=
  ∃ val, P.HasAnalyticScaledPathIntegral G lam val

theorem existsAnalyticScaledPathIntegral_def (G : PathSpace P → ℂ) (lam : ℂ) :
    P.ExistsAnalyticScaledPathIntegral G lam =
      ∃ val, P.HasAnalyticScaledPathIntegral G lam val := by rfl

@[simp, grind =]
theorem existsAnalyticScaledPathIntegral_iff (G : PathSpace P → ℂ) (lam : ℂ) :
    P.ExistsAnalyticScaledPathIntegral G lam ↔
      ∃ val, P.HasAnalyticScaledPathIntegral G lam val := by rfl

/-- Totalized value of `E_x^{an_λ}[G(x)]` (`0` when it does not exist). -/
noncomputable def analyticScaledPathIntegral (G : PathSpace P → ℂ) (lam : ℂ) : ℂ :=
  let := Classical.propDecidable (P.ExistsAnalyticScaledPathIntegral G lam)
  if h : P.ExistsAnalyticScaledPathIntegral G lam then
    ((P.existsAnalyticScaledPathIntegral_iff G lam).mp h).choose
  else 0

theorem analyticScaledPathIntegral_def (G : PathSpace P → ℂ) (lam : ℂ) :
    P.analyticScaledPathIntegral G lam =
      let := Classical.propDecidable (P.ExistsAnalyticScaledPathIntegral G lam)
      if h : P.ExistsAnalyticScaledPathIntegral G lam then
        ((P.existsAnalyticScaledPathIntegral_iff G lam).mp h).choose
      else 0 := by rfl

private lemma frequently_eq_one_of_eq_pos {J₁ J₂ : ℂ → ℂ}
    (h : ∀ r : ℝ, 0 < r → J₁ (r : ℂ) = J₂ (r : ℂ)) : ∃ᶠ z in 𝓝[≠] (1 : ℂ), J₁ z = J₂ z := by
  let u : ℕ → ℂ := fun n ↦ (((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℝ) : ℂ)
  have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hu_tend : Tendsto u atTop (𝓝 (1 : ℂ)) := by
    simpa only [u, Complex.ofReal_one, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hu_ne (n : ℕ) : u n ≠ (1 : ℂ) := fun heq ↦ by
    have hre := congrArg Complex.re heq; simp only [u, Complex.ofReal_re, Complex.one_re] at hre
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
    (Filter.Eventually.of_forall hu_ne)).frequently
    (Filter.Eventually.of_forall fun n ↦ h _ (by positivity)).frequently

private lemma eqOn_openComplexHalfPlane_of_eq_pos {J₁ J₂ : ℂ → ℂ}
    (hJ₁ : AnalyticOnNhd ℂ J₁ openComplexHalfPlane)
    (hJ₂ : AnalyticOnNhd ℂ J₂ openComplexHalfPlane)
    (h : ∀ r : ℝ, 0 < r → J₁ (r : ℂ) = J₂ (r : ℂ)) : EqOn J₁ J₂ openComplexHalfPlane :=
  hJ₁.eqOn_of_preconnected_of_frequently_eq hJ₂ isPreconnected_openComplexHalfPlane
    one_mem_openComplexHalfPlane (frequently_eq_one_of_eq_pos h)

/-- Uniqueness of the analytic scaled path integral via analytic continuation on `ℂ_+`. -/
theorem hasAnalyticScaledPathIntegral_unique {G : PathSpace P → ℂ} {lam val₁ val₂ : ℂ}
    (h₁ : P.HasAnalyticScaledPathIntegral G lam val₁)
    (h₂ : P.HasAnalyticScaledPathIntegral G lam val₂) : val₁ = val₂ := by
  rcases h₁ with ⟨hlam, _, J₁, hJ₁_an, hJ₁_pos, rfl⟩
  rcases h₂ with ⟨_, _, J₂, hJ₂_an, hJ₂_pos, rfl⟩
  exact eqOn_openComplexHalfPlane_of_eq_pos hJ₁_an hJ₂_an
    (fun r hr ↦ (hJ₁_pos r hr).trans (hJ₂_pos r hr).symm) hlam

theorem analyticScaledPathIntegral_eq_of_has {G : PathSpace P → ℂ} {lam val : ℂ}
    (h : P.HasAnalyticScaledPathIntegral G lam val) :
    P.analyticScaledPathIntegral G lam = val := by
  have hex : P.ExistsAnalyticScaledPathIntegral G lam := ⟨val, h⟩
  rw [analyticScaledPathIntegral_def]; simp only [hex, ↓reduceDIte]
  exact P.hasAnalyticScaledPathIntegral_unique hex.choose_spec h

theorem hasAnalyticScaledPathIntegral_of_exists {G : PathSpace P → ℂ} {lam : ℂ}
    (h : P.ExistsAnalyticScaledPathIntegral G lam) :
    P.HasAnalyticScaledPathIntegral G lam (P.analyticScaledPathIntegral G lam) := by
  rw [analyticScaledPathIntegral_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

theorem analyticScaledPathIntegral_eq_zero_of_not_exists {G : PathSpace P → ℂ} {lam : ℂ}
    (h : ¬ P.ExistsAnalyticScaledPathIntegral G lam) :
    P.analyticScaledPathIntegral G lam = 0 := by
  rw [analyticScaledPathIntegral_def]; simp only [h, ↓reduceDIte]

/-- Generalized analytic Feynman integral `E_x^{anf_q}[G(x)] = val` (Definition 4.1,
`\eqref{eq:Feynman-add400}`, `main.tex` lines 729--744). -/
def HasAnalyticScaledFeynmanIntegral (G : PathSpace P → ℂ) (q : ℝ) (val : ℂ) : Prop :=
  (∀ lam ∈ openComplexHalfPlane, P.ExistsAnalyticScaledPathIntegral G lam) ∧
    Tendsto (fun lam ↦ P.analyticScaledPathIntegral G lam)
      (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ))) (𝓝 val)

theorem hasAnalyticScaledFeynmanIntegral_def (G : PathSpace P → ℂ) (q : ℝ) (val : ℂ) :
    P.HasAnalyticScaledFeynmanIntegral G q val =
      ((∀ lam ∈ openComplexHalfPlane, P.ExistsAnalyticScaledPathIntegral G lam) ∧
        Tendsto (fun lam ↦ P.analyticScaledPathIntegral G lam)
          (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ))) (𝓝 val)) := by rfl

@[simp, grind =]
theorem hasAnalyticScaledFeynmanIntegral_iff (G : PathSpace P → ℂ) (q : ℝ) (val : ℂ) :
    P.HasAnalyticScaledFeynmanIntegral G q val ↔
      (∀ lam ∈ openComplexHalfPlane, P.ExistsAnalyticScaledPathIntegral G lam) ∧
        Tendsto (fun lam ↦ P.analyticScaledPathIntegral G lam)
          (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ))) (𝓝 val) := by rfl

/-- Existence of the generalized analytic Feynman integral `E_x^{anf_q}[G(x)]`. -/
def ExistsAnalyticScaledFeynmanIntegral (G : PathSpace P → ℂ) (q : ℝ) : Prop :=
  ∃ val, P.HasAnalyticScaledFeynmanIntegral G q val

theorem existsAnalyticScaledFeynmanIntegral_def (G : PathSpace P → ℂ) (q : ℝ) :
    P.ExistsAnalyticScaledFeynmanIntegral G q =
      ∃ val, P.HasAnalyticScaledFeynmanIntegral G q val := by rfl

@[simp, grind =]
theorem existsAnalyticScaledFeynmanIntegral_iff (G : PathSpace P → ℂ) (q : ℝ) :
    P.ExistsAnalyticScaledFeynmanIntegral G q ↔
      ∃ val, P.HasAnalyticScaledFeynmanIntegral G q val := by rfl

/-- Totalized value of `E_x^{anf_q}[G(x)]` (`0` when it does not exist). -/
noncomputable def analyticScaledFeynmanIntegral (G : PathSpace P → ℂ) (q : ℝ) : ℂ :=
  let := Classical.propDecidable (P.ExistsAnalyticScaledFeynmanIntegral G q)
  if h : P.ExistsAnalyticScaledFeynmanIntegral G q then
    ((P.existsAnalyticScaledFeynmanIntegral_iff G q).mp h).choose
  else 0

theorem analyticScaledFeynmanIntegral_def (G : PathSpace P → ℂ) (q : ℝ) :
    P.analyticScaledFeynmanIntegral G q =
      let := Classical.propDecidable (P.ExistsAnalyticScaledFeynmanIntegral G q)
      if h : P.ExistsAnalyticScaledFeynmanIntegral G q then
        ((P.existsAnalyticScaledFeynmanIntegral_iff G q).mp h).choose
      else 0 := by rfl

/-- Uniqueness of the generalized analytic Feynman integral. -/
theorem hasAnalyticScaledFeynmanIntegral_unique {G : PathSpace P → ℂ} {q : ℝ} {val₁ val₂ : ℂ}
    (h₁ : P.HasAnalyticScaledFeynmanIntegral G q val₁)
    (h₂ : P.HasAnalyticScaledFeynmanIntegral G q val₂) : val₁ = val₂ := by
  have := nhdsWithin_openComplexHalfPlane_neBot q; exact tendsto_nhds_unique h₁.2 h₂.2

theorem analyticScaledFeynmanIntegral_eq_of_has {G : PathSpace P → ℂ} {q : ℝ} {val : ℂ}
    (h : P.HasAnalyticScaledFeynmanIntegral G q val) :
    P.analyticScaledFeynmanIntegral G q = val := by
  have hex : P.ExistsAnalyticScaledFeynmanIntegral G q := ⟨val, h⟩
  rw [analyticScaledFeynmanIntegral_def]; simp only [hex, ↓reduceDIte]
  exact P.hasAnalyticScaledFeynmanIntegral_unique hex.choose_spec h

theorem hasAnalyticScaledFeynmanIntegral_of_exists {G : PathSpace P → ℂ} {q : ℝ}
    (h : P.ExistsAnalyticScaledFeynmanIntegral G q) :
    P.HasAnalyticScaledFeynmanIntegral G q (P.analyticScaledFeynmanIntegral G q) := by
  rw [analyticScaledFeynmanIntegral_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

theorem analyticScaledFeynmanIntegral_eq_zero_of_not_exists {G : PathSpace P → ℂ} {q : ℝ}
    (h : ¬ P.ExistsAnalyticScaledFeynmanIntegral G q) :
    P.analyticScaledFeynmanIntegral G q = 0 := by
  rw [analyticScaledFeynmanIntegral_def]; simp only [h, ↓reduceDIte]

/-- Global analytic extension `J` on `ℂ_+` agreeing with `analyticScaledPathIntegral G`. -/
theorem exists_analyticOnNhd_eq_analyticScaledPathIntegral {G : PathSpace P → ℂ}
    (h : ∀ lam ∈ openComplexHalfPlane, P.ExistsAnalyticScaledPathIntegral G lam) :
    (∀ r : ℝ, 0 < r → Integrable (fun x ↦ G (r • x)) P.gbmpMeasure) ∧
      ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J openComplexHalfPlane ∧
        (∀ r : ℝ, 0 < r → J (r : ℂ) = ∫ x, G ((r ^ (-(1 / 2 : ℝ))) • x) ∂P.gbmpMeasure) ∧
        EqOn (P.analyticScaledPathIntegral G) J openComplexHalfPlane := by
  obtain ⟨_, _, hInt, J, hJ_an, hJ_pos, _⟩ := h 1 one_mem_openComplexHalfPlane
  exact ⟨hInt, J, hJ_an, hJ_pos, fun lam hlam ↦ P.analyticScaledPathIntegral_eq_of_has
    ((hasAnalyticScaledPathIntegral_iff P G lam _).mpr ⟨hlam, hInt, J, hJ_an, hJ_pos, rfl⟩)⟩

/-- Single-function `AnalyticOnNhd` characterization of `HasAnalyticScaledFeynmanIntegral`. -/
theorem hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd
    (G : PathSpace P → ℂ) (q : ℝ) (val : ℂ) :
    P.HasAnalyticScaledFeynmanIntegral G q val ↔
      (∀ r : ℝ, 0 < r → Integrable (fun x ↦ G (r • x)) P.gbmpMeasure) ∧
        ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J openComplexHalfPlane ∧
          (∀ r : ℝ, 0 < r → J (r : ℂ) = ∫ x, G ((r ^ (-(1 / 2 : ℝ))) • x) ∂P.gbmpMeasure) ∧
          Tendsto J (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ))) (𝓝 val) := by
  refine ⟨fun ⟨hex, htend⟩ ↦ ?_, fun ⟨hInt, J, hJ_an, hJ_pos, htend⟩ ↦ ?_⟩
  · obtain ⟨hInt, J, hJ_an, hJ_pos, hEq⟩ :=
      P.exists_analyticOnNhd_eq_analyticScaledPathIntegral hex
    exact ⟨hInt, J, hJ_an, hJ_pos, htend.congr' (eventually_nhdsWithin_of_forall hEq)⟩
  · refine ⟨fun lam hlam ↦ ⟨J lam, hlam, hInt, J, hJ_an, hJ_pos, rfl⟩,
      htend.congr' (eventually_nhdsWithin_of_forall fun lam hlam ↦
        (P.analyticScaledPathIntegral_eq_of_has ⟨hlam, hInt, J, hJ_an, hJ_pos, rfl⟩).symm)⟩

/-! ### 3. Congruence, algebraic closure, and Gaussian-path wrappers -/

theorem hasAnalyticScaledPathIntegral_congr_ae {G₁ G₂ : PathSpace P → ℂ} {lam val : ℂ}
    (h_ae : ∀ r : ℝ, 0 < r → (fun x ↦ G₁ (r • x)) =ᵐ[P.gbmpMeasure] fun x ↦ G₂ (r • x))
    (h₁ : P.HasAnalyticScaledPathIntegral G₁ lam val) :
    P.HasAnalyticScaledPathIntegral G₂ lam val := by
  rcases h₁ with ⟨hlam, hInt, J, hJ_an, hJ_pos, hval⟩
  exact ⟨hlam, fun r hr ↦ (hInt r hr).congr (h_ae r hr), J, hJ_an, fun r hr ↦ by
    rw [hJ_pos r hr]; exact integral_congr_ae (h_ae _ (rpow_neg_half_pos hr)), hval⟩

theorem hasAnalyticScaledFeynmanIntegral_congr_ae {G₁ G₂ : PathSpace P → ℂ} {q : ℝ} {val : ℂ}
    (h_ae : ∀ r : ℝ, 0 < r → (fun x ↦ G₁ (r • x)) =ᵐ[P.gbmpMeasure] fun x ↦ G₂ (r • x))
    (h₁ : P.HasAnalyticScaledFeynmanIntegral G₁ q val) :
    P.HasAnalyticScaledFeynmanIntegral G₂ q val := by
  obtain ⟨hInt, J, hJ_an, hJ_pos, htend⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd G₁ q val).mp h₁
  exact (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd G₂ q val).mpr
    ⟨fun r hr ↦ (hInt r hr).congr (h_ae r hr), J, hJ_an, fun r hr ↦ by
      rw [hJ_pos r hr]; exact integral_congr_ae (h_ae _ (rpow_neg_half_pos hr)), htend⟩

theorem existsAnalyticScaledFeynmanIntegral_congr_ae {G₁ G₂ : PathSpace P → ℂ} {q : ℝ}
    (h_ae : ∀ r : ℝ, 0 < r → (fun x ↦ G₁ (r • x)) =ᵐ[P.gbmpMeasure] fun x ↦ G₂ (r • x)) :
    P.ExistsAnalyticScaledFeynmanIntegral G₁ q ↔ P.ExistsAnalyticScaledFeynmanIntegral G₂ q :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, P.hasAnalyticScaledFeynmanIntegral_congr_ae h_ae hv⟩, fun ⟨v, hv⟩ ↦
    ⟨v, P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r hr ↦ (h_ae r hr).symm) hv⟩⟩

theorem analyticScaledFeynmanIntegral_congr_ae {G₁ G₂ : PathSpace P → ℂ} {q : ℝ}
    (h_ae : ∀ r : ℝ, 0 < r → (fun x ↦ G₁ (r • x)) =ᵐ[P.gbmpMeasure] fun x ↦ G₂ (r • x)) :
    P.analyticScaledFeynmanIntegral G₁ q = P.analyticScaledFeynmanIntegral G₂ q := by
  by_cases h : P.ExistsAnalyticScaledFeynmanIntegral G₁ q
  · exact (P.analyticScaledFeynmanIntegral_eq_of_has (P.hasAnalyticScaledFeynmanIntegral_congr_ae
      h_ae (P.hasAnalyticScaledFeynmanIntegral_of_exists h))).symm
  · rw [P.analyticScaledFeynmanIntegral_eq_zero_of_not_exists h,
      P.analyticScaledFeynmanIntegral_eq_zero_of_not_exists fun h2 ↦
        h ((P.existsAnalyticScaledFeynmanIntegral_congr_ae h_ae).mpr h2)]

theorem hasAnalyticScaledFeynmanIntegral_const (c : ℂ) (q : ℝ) :
    P.HasAnalyticScaledFeynmanIntegral (fun _ ↦ c) q c :=
  (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q c).mpr
    ⟨fun _ _ ↦ integrable_const c, fun _ ↦ c, analyticOnNhd_const,
      fun _ _ ↦ by simp, tendsto_const_nhds⟩

theorem hasAnalyticScaledFeynmanIntegral_const_mul (c : ℂ) {G : PathSpace P → ℂ} {q : ℝ}
    {val : ℂ} (h : P.HasAnalyticScaledFeynmanIntegral G q val) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ c * G x) q (c * val) := by
  obtain ⟨hInt, J, hJ_an, hJ_pos, htend⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd G q val).mp h
  exact (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mpr ⟨fun r hr ↦
    (hInt r hr).const_mul c, fun z ↦ c * J z, analyticOnNhd_const.mul hJ_an, fun r hr ↦ by
      dsimp only; rw [hJ_pos r hr, integral_const_mul], tendsto_const_nhds.mul htend⟩

theorem existsAnalyticScaledFeynmanIntegral_const_mul (c : ℂ) {G : PathSpace P → ℂ} {q : ℝ}
    (h : P.ExistsAnalyticScaledFeynmanIntegral G q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ c * G x) q :=
  let ⟨val, hval⟩ := h; ⟨c * val, P.hasAnalyticScaledFeynmanIntegral_const_mul c hval⟩

theorem hasAnalyticScaledFeynmanIntegral_smul_real (c : ℝ) {G : PathSpace P → ℂ} {q : ℝ}
    {val : ℂ} (h : P.HasAnalyticScaledFeynmanIntegral G q val) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ (c : ℂ) * G x) q ((c : ℂ) * val) :=
  P.hasAnalyticScaledFeynmanIntegral_const_mul (c : ℂ) h

theorem existsAnalyticScaledFeynmanIntegral_smul_real (c : ℝ) {G : PathSpace P → ℂ} {q : ℝ}
    (h : P.ExistsAnalyticScaledFeynmanIntegral G q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ (c : ℂ) * G x) q :=
  P.existsAnalyticScaledFeynmanIntegral_const_mul (c : ℂ) h

theorem hasAnalyticScaledFeynmanIntegral_add {G₁ G₂ : PathSpace P → ℂ} {q : ℝ} {val₁ val₂ : ℂ}
    (h₁ : P.HasAnalyticScaledFeynmanIntegral G₁ q val₁)
    (h₂ : P.HasAnalyticScaledFeynmanIntegral G₂ q val₂) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ G₁ x + G₂ x) q (val₁ + val₂) := by
  obtain ⟨hInt₁, J₁, hJ₁_an, hJ₁_pos, htend₁⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd G₁ q val₁).mp h₁
  obtain ⟨hInt₂, J₂, hJ₂_an, hJ₂_pos, htend₂⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd G₂ q val₂).mp h₂
  exact (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mpr ⟨fun r hr ↦
    (hInt₁ r hr).add (hInt₂ r hr), fun z ↦ J₁ z + J₂ z, hJ₁_an.add hJ₂_an, fun r hr ↦ by
      dsimp only; rw [hJ₁_pos r hr, hJ₂_pos r hr, integral_add (hInt₁ _ (rpow_neg_half_pos hr))
        (hInt₂ _ (rpow_neg_half_pos hr))], htend₁.add htend₂⟩

theorem hasAnalyticScaledFeynmanIntegral_linear (c₁ c₂ : ℂ) {G₁ G₂ : PathSpace P → ℂ} {q : ℝ}
    {val₁ val₂ : ℂ} (h₁ : P.HasAnalyticScaledFeynmanIntegral G₁ q val₁)
    (h₂ : P.HasAnalyticScaledFeynmanIntegral G₂ q val₂) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ c₁ * G₁ x + c₂ * G₂ x) q
      (c₁ * val₁ + c₂ * val₂) :=
  P.hasAnalyticScaledFeynmanIntegral_add (P.hasAnalyticScaledFeynmanIntegral_const_mul c₁ h₁)
    (P.hasAnalyticScaledFeynmanIntegral_const_mul c₂ h₂)

theorem hasAnalyticScaledFeynmanIntegral_sub {G₁ G₂ : PathSpace P → ℂ} {q : ℝ} {val₁ val₂ : ℂ}
    (h₁ : P.HasAnalyticScaledFeynmanIntegral G₁ q val₁)
    (h₂ : P.HasAnalyticScaledFeynmanIntegral G₂ q val₂) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ G₁ x - G₂ x) q (val₁ - val₂) := by
  simpa [sub_eq_add_neg] using P.hasAnalyticScaledFeynmanIntegral_linear 1 (-1) h₁ h₂

theorem hasAnalyticScaledFeynmanIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (G : ι → PathSpace P → ℂ) {q : ℝ} (val : ι → ℂ)
    (h : ∀ i ∈ s, P.HasAnalyticScaledFeynmanIntegral (G i) q (val i)) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ ∑ i ∈ s, G i x) q (∑ i ∈ s, val i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.hasAnalyticScaledFeynmanIntegral_const 0 q
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact P.hasAnalyticScaledFeynmanIntegral_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Analytic `\mathcal{Z}_k`-function space integral
`E_x^{an_\lambda}[F(\mathcal{Z}_k(x, ·))] = val` (`main.tex` lines 712--725). -/
def HasAnalyticPathIntegral (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (lam val : ℂ) : Prop :=
  P.HasAnalyticScaledPathIntegral (fun x ↦ F (P.gaussianPath k x)) lam val

theorem hasAnalyticPathIntegral_def (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (lam val : ℂ) : P.HasAnalyticPathIntegral k F lam val =
      P.HasAnalyticScaledPathIntegral (fun x ↦ F (P.gaussianPath k x)) lam val := by rfl

@[simp, grind =]
theorem hasAnalyticPathIntegral_iff (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (lam val : ℂ) : P.HasAnalyticPathIntegral k F lam val ↔
      P.HasAnalyticScaledPathIntegral (fun x ↦ F (P.gaussianPath k x)) lam val := by rfl

/-- Existence of the analytic `\mathcal{Z}_k`-function space integral. -/
def ExistsAnalyticPathIntegral (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (lam : ℂ) : Prop :=
  ∃ val, P.HasAnalyticPathIntegral k F lam val

theorem existsAnalyticPathIntegral_def (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (lam : ℂ) :
    P.ExistsAnalyticPathIntegral k F lam = ∃ val, P.HasAnalyticPathIntegral k F lam val := by rfl

@[simp, grind =]
theorem existsAnalyticPathIntegral_iff (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (lam : ℂ) :
    P.ExistsAnalyticPathIntegral k F lam ↔
      P.ExistsAnalyticScaledPathIntegral (fun x ↦ F (P.gaussianPath k x)) lam := by rfl

/-- Analytic `\mathcal{Z}_k`-function space integral (`0` when it does not exist). -/
noncomputable def analyticPathIntegral (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (lam : ℂ) : ℂ := P.analyticScaledPathIntegral (fun x ↦ F (P.gaussianPath k x)) lam

theorem analyticPathIntegral_def (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (lam : ℂ) :
    P.analyticPathIntegral k F lam =
      P.analyticScaledPathIntegral (fun x ↦ F (P.gaussianPath k x)) lam := by rfl

/-- Generalized analytic `\mathcal{Z}_k`-Feynman integral
`E_x^{anf_q}[F(\mathcal{Z}_k(x, ·))] = val` (Definition 4.1, `\eqref{eq:Feynman-add400}`). -/
def HasAnalyticFeynmanIntegral (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (q : ℝ) (val : ℂ) : Prop :=
  P.HasAnalyticScaledFeynmanIntegral (fun x ↦ F (P.gaussianPath k x)) q val

theorem hasAnalyticFeynmanIntegral_def (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (q : ℝ) (val : ℂ) : P.HasAnalyticFeynmanIntegral k F q val =
      P.HasAnalyticScaledFeynmanIntegral (fun x ↦ F (P.gaussianPath k x)) q val := by rfl

@[simp, grind =]
theorem hasAnalyticFeynmanIntegral_iff (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (q : ℝ) (val : ℂ) : P.HasAnalyticFeynmanIntegral k F q val ↔
      P.HasAnalyticScaledFeynmanIntegral (fun x ↦ F (P.gaussianPath k x)) q val := by rfl

/-- Existence of the generalized analytic `\mathcal{Z}_k`-Feynman integral. -/
def ExistsAnalyticFeynmanIntegral (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (q : ℝ) : Prop :=
  ∃ val, P.HasAnalyticFeynmanIntegral k F q val

theorem existsAnalyticFeynmanIntegral_def (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (q : ℝ) :
    P.ExistsAnalyticFeynmanIntegral k F q = ∃ val, P.HasAnalyticFeynmanIntegral k F q val := by rfl

@[simp, grind =]
theorem existsAnalyticFeynmanIntegral_iff (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (q : ℝ) :
    P.ExistsAnalyticFeynmanIntegral k F q ↔
      P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ F (P.gaussianPath k x)) q := by rfl

/-- Generalized analytic `\mathcal{Z}_k`-Feynman integral (`0` when it does not exist). -/
noncomputable def analyticFeynmanIntegral (k : P.CameronMartinStar) (F : PathSpace P → ℂ)
    (q : ℝ) : ℂ := P.analyticScaledFeynmanIntegral (fun x ↦ F (P.gaussianPath k x)) q

theorem analyticFeynmanIntegral_def (k : P.CameronMartinStar) (F : PathSpace P → ℂ) (q : ℝ) :
    P.analyticFeynmanIntegral k F q =
      P.analyticScaledFeynmanIntegral (fun x ↦ F (P.gaussianPath k x)) q := by rfl

theorem hasAnalyticFeynmanIntegral_unique {k : P.CameronMartinStar} {F : PathSpace P → ℂ}
    {q : ℝ} {val₁ val₂ : ℂ} (h₁ : P.HasAnalyticFeynmanIntegral k F q val₁)
    (h₂ : P.HasAnalyticFeynmanIntegral k F q val₂) : val₁ = val₂ :=
  P.hasAnalyticScaledFeynmanIntegral_unique h₁ h₂

theorem analyticFeynmanIntegral_eq_of_has {k : P.CameronMartinStar} {F : PathSpace P → ℂ}
    {q : ℝ} {val : ℂ} (h : P.HasAnalyticFeynmanIntegral k F q val) :
    P.analyticFeynmanIntegral k F q = val := P.analyticScaledFeynmanIntegral_eq_of_has h

theorem hasAnalyticFeynmanIntegral_of_exists {k : P.CameronMartinStar} {F : PathSpace P → ℂ}
    {q : ℝ} (h : P.ExistsAnalyticFeynmanIntegral k F q) :
    P.HasAnalyticFeynmanIntegral k F q (P.analyticFeynmanIntegral k F q) :=
  P.hasAnalyticScaledFeynmanIntegral_of_exists h

/-- Remark 4.5 (`\label{remark-old}`, `main.tex` lines 933--940): for `k = b`,
`E_x^{an_\lambda}[F(\mathcal{Z}_b(x, ·))]` agrees with `E_x^{an_\lambda}[F(x)]`. -/
theorem hasAnalyticPathIntegral_varStar (F : PathSpace P → ℂ) (lam val : ℂ) :
    P.HasAnalyticPathIntegral (CameronMartinStar.varStar P) F lam val ↔
      P.HasAnalyticScaledPathIntegral F lam val := by simp [hasAnalyticPathIntegral_iff]

/-- Remark 4.5 (`\label{remark-old}`, `main.tex` lines 933--940): for `k = b`,
`E_x^{anf_q}[F(\mathcal{Z}_b(x, ·))]` agrees with `E_x^{anf_q}[F(x)]`. -/
theorem hasAnalyticFeynmanIntegral_varStar (F : PathSpace P → ℂ) (q : ℝ) (val : ℂ) :
    P.HasAnalyticFeynmanIntegral (CameronMartinStar.varStar P) F q val ↔
      P.HasAnalyticScaledFeynmanIntegral F q val := by simp [hasAnalyticFeynmanIntegral_iff]

theorem existsAnalyticFeynmanIntegral_varStar (F : PathSpace P → ℂ) (q : ℝ) :
    P.ExistsAnalyticFeynmanIntegral (CameronMartinStar.varStar P) F q ↔
      P.ExistsAnalyticScaledFeynmanIntegral F q := by simp [existsAnalyticFeynmanIntegral_iff]

theorem analyticFeynmanIntegral_varStar (F : PathSpace P → ℂ) (q : ℝ) :
    P.analyticFeynmanIntegral (CameronMartinStar.varStar P) F q =
      P.analyticScaledFeynmanIntegral F q := by simp [analyticFeynmanIntegral_def]

/-! ### 4. Scaled integration by parts (Lemma 4.2) -/

theorem firstVariation_smul_dir (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (x : PathSpace P) (ρ : ℝ) :
    P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar (ρ • x)
        ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath) =
      P.directionalFirstVariation F (ρ • P.gaussianPath k₁.toCameronMartinStar x)
        (ρ • P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath) := by
  rw [firstVariation_def, P.gaussianPath_smul_path, CameronMartinSpace.toPath_smul,
    P.gaussianPath_smul_path]

theorem directionalFirstVariation_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PathSpace P → E} {y v : PathSpace P}
    (hdiff : DifferentiableAt ℝ (fun α : ℝ ↦ F (y + α • v)) 0) (ρ : ℝ) :
    P.directionalFirstVariation F y (ρ • v) = ρ • P.directionalFirstVariation F y v := by
  rw [directionalFirstVariation_def, directionalFirstVariation_def, show (fun α : ℝ ↦
    F (y + α • (ρ • v))) = fun α : ℝ ↦ F (y + (ρ * α) • v) from by ext α; rw [smul_smul, mul_comm]]
  exact ((by simpa only [mul_zero] using hdiff.hasDerivAt : HasDerivAt (fun α : ℝ ↦ F (y + α • v))
    _ (ρ * 0)).scomp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ρ)).deriv

section ScaledByParts

variable (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)

private lemma byparts_step2_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : PathSpace P → E)
    (hF_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
    (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
    (hvar_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
        (ρ • x) ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x ↦ P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
        F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure ∧
      ∫ x, P.directionalFirstVariation F (ρ • P.gaussianPath k₁.toCameronMartinStar x)
          (ρ • P.gaussianPath k₂.toCameronMartinStar
            (P.hadamardProd θ k₁.toCameronMartinStar).toPath) ∂P.gbmpMeasure =
        ∫ x, P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
            F (ρ • P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure -
          P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) •
            ∫ x, F (ρ • P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure := by
  let w := (P.hadamardProd θ k₁.toCameronMartinStar).toPath
  let G : PathSpace P → E := fun y ↦ F (ρ • y)
  have hG_diff (x : PathSpace P) : DifferentiableAt ℝ (fun α : ℝ ↦
      G (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar w))
      0 := by
    rw [show (fun α : ℝ ↦ G (P.gaussianPath k₁.toCameronMartinStar x +
          α • P.gaussianPath k₂.toCameronMartinStar w)) = (fun β : ℝ ↦
        F (P.gaussianPath k₁.toCameronMartinStar (ρ • x) +
          β • P.gaussianPath k₂.toCameronMartinStar w)) ∘ (ρ * ·) from by
      ext α; simp only [G, Function.comp_apply, smul_add, P.gaussianPath_smul_path, smul_smul]]
    exact (by simpa only [mul_zero] using hdiff (ρ • x) : DifferentiableAt ℝ (fun β : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar (ρ • x) +
        β • P.gaussianPath k₂.toCameronMartinStar w)) (ρ * 0)).comp 0
      (differentiableAt_id.const_mul ρ)
  have hvar_eq (x : PathSpace P) : P.firstVariation G k₁.toCameronMartinStar k₂.toCameronMartinStar
      x w = P.directionalFirstVariation F (ρ • P.gaussianPath k₁.toCameronMartinStar x)
        (ρ • P.gaussianPath k₂.toCameronMartinStar w) := by
    rw [firstVariation_def, directionalFirstVariation_def, directionalFirstVariation_def]
    congr 1; ext α; dsimp only [G]; rw [smul_add, smul_smul, mul_comm ρ α, ← smul_smul]
  dsimp only [w] at hvar_eq
  have hG_var_int : Integrable (fun x ↦ P.firstVariation G k₁.toCameronMartinStar
      k₂.toCameronMartinStar x w) P.gbmpMeasure := (hvar_int ρ hρ).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [P.firstVariation_smul_dir, hvar_eq])
  have hbp := P.byparts_step1 k₁ k₂ θ G (hF_int ρ hρ) hG_diff hG_var_int; simp_rw [hvar_eq] at hbp
  exact ⟨P.integrable_pwz_smul_of_byparts k₁ k₂ θ G (hF_int ρ hρ) hG_diff hG_var_int, hbp⟩

/-- Lemma 4.2 (`\label{byparts-step2}`, `\eqref{eq:byparts-step2-show}`, `main.tex` lines
762--786): scaled integration by parts formula for functionals in Gaussian paths. -/
theorem byparts_step2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : PathSpace P → E)
    (hF_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
    (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
    (hvar_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
        (ρ • x) ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x, P.directionalFirstVariation F (ρ • P.gaussianPath k₁.toCameronMartinStar x)
        (ρ • P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath) ∂P.gbmpMeasure =
      ∫ x, P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
          F (ρ • P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure -
        P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
            (CameronMartinSpace.driftElem P) •
          ∫ x, F (ρ • P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure :=
  (P.byparts_step2_core k₁ k₂ θ F hF_int hdiff hvar_int hρ).2

private lemma byparts_step2_scaled (F : PathSpace P → ℂ)
    (hF_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
    (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
    (hvar_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
        (ρ • x) ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure) :
    (∀ r : ℝ, 0 < r → Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar (r • x) (P.hadamardProd θ k₁.toCameronMartinStar).toPath)
      P.gbmpMeasure) ∧
    (∀ r : ℝ, 0 < r → Integrable (fun x ↦ (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar
      (r • x)) : ℂ) * F (P.gaussianPath k₁.toCameronMartinStar (r • x))) P.gbmpMeasure) ∧
    (∀ r : ℝ, 0 < r → Integrable (fun x ↦
      F (P.gaussianPath k₁.toCameronMartinStar (r • x))) P.gbmpMeasure) ∧
    (∀ r : ℝ, 0 < r →
      ∫ x, P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
          ((r ^ (-(1 / 2 : ℝ))) • x) (P.hadamardProd θ k₁.toCameronMartinStar).toPath
          ∂P.gbmpMeasure =
        (r : ℂ) * ∫ x, (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar
            ((r ^ (-(1 / 2 : ℝ))) • x)) : ℂ) * F (P.gaussianPath k₁.toCameronMartinStar
            ((r ^ (-(1 / 2 : ℝ))) • x)) ∂P.gbmpMeasure -
          (r : ℂ) ^ ((1 : ℂ) / 2) * (P.cameronMartinInner
              (P.hadamardProd θ k₂.toCameronMartinStar) (CameronMartinSpace.driftElem P) : ℂ) *
            ∫ x, F (P.gaussianPath k₁.toCameronMartinStar
              ((r ^ (-(1 / 2 : ℝ))) • x)) ∂P.gbmpMeasure) := by
  let w := P.hadamardProd θ k₁.toCameronMartinStar
  have hvar_scaled_eq (ρ : ℝ) (x : PathSpace P) :
      P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar (ρ • x) ((ρ • w).toPath) =
        ρ • P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
          (ρ • x) w.toPath := by
    rw [P.firstVariation_smul_dir, ← P.gaussianPath_smul_path, firstVariation_def,
      P.gaussianPath_smul_path]
    exact P.directionalFirstVariation_smul_eq
      (by rw [← P.gaussianPath_smul_path]; exact hdiff _) ρ
  refine ⟨fun r hr ↦ ((hvar_int r hr).smul r⁻¹).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; change r⁻¹ • P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
        (r • x) ((r • w).toPath) = _
      rw [hvar_scaled_eq r x, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]),
    fun r hr ↦ ((P.byparts_step2_core k₁ k₂ θ F hF_int hdiff hvar_int hr).1.const_mul
      (r : ℂ)).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [P.gaussianPath_smul_path, P.gaussianPath_smul_path,
          P.pwzIntegral_smul_path, Complex.real_smul, Complex.ofReal_mul]; ring),
    fun r hr ↦ by simpa only [P.gaussianPath_smul_path] using hF_int r hr, fun r hr ↦ ?_⟩
  let ρ : ℝ := r ^ (-(1 / 2 : ℝ)); have hρ : 0 < ρ := rpow_neg_half_pos hr
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hbp := P.byparts_step2 k₁ k₂ θ F hF_int hdiff hvar_int hρ
  rw [show (fun x ↦ P.directionalFirstVariation F (ρ • P.gaussianPath k₁.toCameronMartinStar x)
        (ρ • P.gaussianPath k₂.toCameronMartinStar w.toPath)) = fun x ↦ (ρ : ℂ) *
        P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar (ρ • x) w.toPath from by
        ext x; rw [← P.firstVariation_smul_dir, hvar_scaled_eq ρ x, Complex.real_smul],
    show (fun x ↦ P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
        F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) = fun x ↦ (ρ : ℂ)⁻¹ *
        ((P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar (ρ • x)) : ℂ) *
          F (P.gaussianPath k₁.toCameronMartinStar (ρ • x))) from by
        ext x; rw [P.gaussianPath_smul_path, P.gaussianPath_smul_path, P.pwzIntegral_smul_path,
          Complex.real_smul, Complex.ofReal_mul]; field_simp [hρc],
    integral_const_mul, integral_const_mul, Complex.real_smul] at hbp
  simp_rw [← P.gaussianPath_smul_path k₁.toCameronMartinStar ρ] at hbp
  have hmul := congrArg (fun z : ℂ ↦ (ρ : ℂ)⁻¹ * z) hbp
  rw [← mul_assoc, inv_mul_cancel₀ hρc, one_mul, mul_sub, ← mul_assoc, ← mul_assoc,
    show (ρ : ℂ)⁻¹ * (ρ : ℂ)⁻¹ = (r : ℂ) from by rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      show ρ⁻¹ * ρ⁻¹ = r from by dsimp only [ρ]; rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
                                 norm_num],
    ofReal_rpow_neg_half_inv hr] at hmul; dsimp only [w, ρ] at hmul; simpa [mul_assoc] using hmul

end ScaledByParts

/-! ### 5. Cameron--Storvick theorem and corollaries (Theorem 4.3, Corollaries 4.4 and 4.6) -/

theorem analyticOnNhd_cpow_halfPlane (p : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ p) openComplexHalfPlane :=
  analyticOnNhd_id.cpow analyticOnNhd_const fun _ hz ↦ openComplexHalfPlane_subset_slitPlane hz

theorem analyticOnNhd_inv_halfPlane :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z⁻¹) openComplexHalfPlane :=
  analyticOnNhd_id.inv fun _ hz ↦
    Complex.slitPlane_ne_zero (openComplexHalfPlane_subset_slitPlane hz)

theorem tendsto_cpow_neg_I_mul {q : ℝ} (hq : q ≠ 0) (p : ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ p) (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ)))
      (𝓝 ((-Complex.I * (q : ℂ)) ^ p)) :=
  tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_cpow_const (neg_I_mul_mem_slitPlane hq)).tendsto

theorem tendsto_id_neg_I_mul (q : ℝ) :
    Tendsto (fun z : ℂ ↦ z) (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ)))
      (𝓝 (-Complex.I * (q : ℂ))) :=
  tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto

theorem tendsto_inv_neg_I_mul {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[openComplexHalfPlane] (-Complex.I * (q : ℂ)))
      (𝓝 (-Complex.I * (q : ℂ))⁻¹) :=
  tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_inv₀ (neg_I_mul_ne_zero hq)).tendsto

private lemma cameronStorvick_corr_eq_of_eq {v₁ v₂ v₃ : ℂ} {q c : ℝ} (hq : q ≠ 0)
    (h : v₁ = (-Complex.I * (q : ℂ)) * v₂ -
      (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) * (c : ℂ) * v₃) :
    v₂ = (Complex.I / (q : ℂ)) * v₁ +
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * (c : ℂ) * v₃ := by
  let z : ℂ := -Complex.I * (q : ℂ); have hz := neg_I_mul_ne_zero hq
  have hv := congrArg (z⁻¹ * ·) h
  change z⁻¹ * v₁ = z⁻¹ * (z * v₂ - z ^ ((1 : ℂ) / 2) * (c : ℂ) * v₃) at hv
  rw [mul_sub, inv_mul_cancel_left₀ hz, ← mul_assoc, ← mul_assoc,
    show z⁻¹ * z ^ ((1 : ℂ) / 2) = z ^ (-(1 : ℂ) / 2) from by
      rw [← Complex.cpow_neg_one z, ← Complex.cpow_add (-1) ((1 : ℂ) / 2) hz]; congr 1; ring,
    show z⁻¹ = Complex.I / (q : ℂ) from inv_eq_of_mul_eq_one_right <| by
      dsimp only [z]; field_simp [Complex.ofReal_ne_zero.mpr hq]; simp] at hv
  linear_combination -hv

section CameronStorvickGeneral

variable (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace) (F : PathSpace P → ℂ)
  (hF_int : ∀ ρ : ℝ, 0 < ρ →
    Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
  (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
    F (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar
      (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
  (hvar_int : ∀ ρ : ℝ, 0 < ρ →
    Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
      (ρ • x) ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure)
include hF_int hdiff hvar_int

/-- Theorem 4.3 (`\label{thm:CS-real}`, `main.tex` lines 836--853), `(2) & (3) ⇒ (1)`. -/
theorem cameronStorvick_of_two_three {q : ℝ} (hq : q ≠ 0)
    (h2 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q)
    (h3 : P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
          k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q =
        (-Complex.I * (q : ℂ)) * P.analyticScaledFeynmanIntegral (fun x ↦
            (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
              F (P.gaussianPath k₁.toCameronMartinStar x)) q -
          (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) *
            (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticFeynmanIntegral k₁.toCameronMartinStar F q := by
  let I₁ : PathSpace P → ℂ := fun x ↦ P.firstVariation F k₁.toCameronMartinStar
    k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath
  let c : ℂ := (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
    (CameronMartinSpace.driftElem P) : ℂ)
  obtain ⟨hI1_int, _, _, hbp_eq⟩ := P.byparts_step2_scaled k₁ k₂ θ F hF_int hdiff hvar_int
  obtain ⟨_, J₂, hJ₂_an, hJ₂_pos, htend₂⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mp
      (P.hasAnalyticScaledFeynmanIntegral_of_exists h2)
  obtain ⟨_, J₃, hJ₃_an, hJ₃_pos, htend₃⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mp
      ((P.hasAnalyticFeynmanIntegral_iff _ _ _ _).mp (P.hasAnalyticFeynmanIntegral_of_exists h3))
  have h1_has := (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₁ q _).mpr
    ⟨hI1_int, fun z ↦ z * J₂ z - z ^ ((1 : ℂ) / 2) * c * J₃ z, (analyticOnNhd_id.mul hJ₂_an).sub
      (((analyticOnNhd_cpow_halfPlane ((1 : ℂ) / 2)).mul analyticOnNhd_const).mul hJ₃_an),
      fun r hr ↦ by dsimp only [I₁, c]; rw [hJ₂_pos r hr, hJ₃_pos r hr, ← hbp_eq r hr],
      ((tendsto_id_neg_I_mul q).mul htend₂).sub
        (((tendsto_cpow_neg_I_mul hq ((1 : ℂ) / 2)).mul tendsto_const_nhds).mul htend₃)⟩
  exact ⟨⟨_, h1_has⟩, P.analyticScaledFeynmanIntegral_eq_of_has h1_has⟩

/-- Theorem 4.3 (`\label{thm:CS-real}`, `main.tex` lines 836--853), `(1) & (3) ⇒ (2)`. -/
theorem cameronStorvick_of_one_three {q : ℝ} (hq : q ≠ 0)
    (h1 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q)
    (h3 : P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
          k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q =
        (-Complex.I * (q : ℂ)) * P.analyticScaledFeynmanIntegral (fun x ↦
            (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
              F (P.gaussianPath k₁.toCameronMartinStar x)) q -
          (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) *
            (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticFeynmanIntegral k₁.toCameronMartinStar F q := by
  let I₂ : PathSpace P → ℂ := fun x ↦ (P.pwzIntegral θ
    (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) * F (P.gaussianPath k₁.toCameronMartinStar x)
  let c : ℂ := (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
    (CameronMartinSpace.driftElem P) : ℂ)
  obtain ⟨_, hI2_int, _, hbp_eq⟩ := P.byparts_step2_scaled k₁ k₂ θ F hF_int hdiff hvar_int
  obtain ⟨_, J₁, hJ₁_an, hJ₁_pos, htend₁⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mp
      (P.hasAnalyticScaledFeynmanIntegral_of_exists h1)
  obtain ⟨_, J₃, hJ₃_an, hJ₃_pos, htend₃⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mp
      ((P.hasAnalyticFeynmanIntegral_iff _ _ _ _).mp (P.hasAnalyticFeynmanIntegral_of_exists h3))
  have h2_has := (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₂ q _).mpr
    ⟨hI2_int, fun z ↦ z⁻¹ * (J₁ z + z ^ ((1 : ℂ) / 2) * c * J₃ z),
      analyticOnNhd_inv_halfPlane.mul (hJ₁_an.add
        (((analyticOnNhd_cpow_halfPlane ((1 : ℂ) / 2)).mul analyticOnNhd_const).mul hJ₃_an)),
      fun r hr ↦ by
        dsimp only [I₂, c]; rw [hJ₁_pos r hr, hJ₃_pos r hr, hbp_eq r hr, sub_add_cancel,
          ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul],
      (tendsto_inv_neg_I_mul hq).mul (htend₁.add
        (((tendsto_cpow_neg_I_mul hq ((1 : ℂ) / 2)).mul tendsto_const_nhds).mul htend₃))⟩
  refine ⟨⟨_, h2_has⟩, ?_⟩; rw [P.analyticScaledFeynmanIntegral_eq_of_has h2_has, ← mul_assoc,
    mul_inv_cancel₀ (neg_I_mul_ne_zero hq), one_mul, add_sub_cancel_right]

/-- Repaired Theorem 4.3 (`\label{thm:CS-real}`, `main.tex` lines 836--853), `(1) & (2) ⇒ (3)`
under `(\theta \odot k_2, a)_{C'_{a,b}} \ne 0`. -/
theorem cameronStorvick_of_one_two {q : ℝ} (hq : q ≠ 0)
    (hc : P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
      (CameronMartinSpace.driftElem P) ≠ 0)
    (h1 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q)
    (h2 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q) :
    P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
          k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q =
        (-Complex.I * (q : ℂ)) * P.analyticScaledFeynmanIntegral (fun x ↦
            (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
              F (P.gaussianPath k₁.toCameronMartinStar x)) q -
          (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) *
            (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticFeynmanIntegral k₁.toCameronMartinStar F q := by
  let I₁ : PathSpace P → ℂ := fun x ↦ P.firstVariation F k₁.toCameronMartinStar
    k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath
  let I₂ : PathSpace P → ℂ := fun x ↦ (P.pwzIntegral θ
    (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) * F (P.gaussianPath k₁.toCameronMartinStar x)
  let c : ℂ := (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
    (CameronMartinSpace.driftElem P) : ℂ)
  let zq : ℂ := -Complex.I * (q : ℂ); have hcc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  obtain ⟨_, _, hI3_int, hbp_eq⟩ := P.byparts_step2_scaled k₁ k₂ θ F hF_int hdiff hvar_int
  obtain ⟨_, J₁, hJ₁_an, hJ₁_pos, htend₁⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₁ q _).mp
      (P.hasAnalyticScaledFeynmanIntegral_of_exists h1)
  obtain ⟨_, J₂, hJ₂_an, hJ₂_pos, htend₂⟩ :=
    (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₂ q _).mp
      (P.hasAnalyticScaledFeynmanIntegral_of_exists h2)
  have hpow_mul {z : ℂ} (hz : z ≠ 0) : z ^ ((1 : ℂ) / 2) * z ^ (-(1 : ℂ) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hz]; norm_num
  let val₃ : ℂ := (c⁻¹ * zq ^ (-(1 : ℂ) / 2)) *
    (zq * P.analyticScaledFeynmanIntegral I₂ q - P.analyticScaledFeynmanIntegral I₁ q)
  have h3_has : P.HasAnalyticFeynmanIntegral k₁.toCameronMartinStar F q val₃ :=
    (P.hasAnalyticFeynmanIntegral_iff _ _ _ _).mpr
      ((P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q val₃).mpr
        ⟨hI3_int, fun z ↦ (c⁻¹ * z ^ (-(1 : ℂ) / 2)) * (z * J₂ z - J₁ z),
          (analyticOnNhd_const.mul (analyticOnNhd_cpow_halfPlane (-(1 : ℂ) / 2))).mul
            ((analyticOnNhd_id.mul hJ₂_an).sub hJ₁_an),
          fun r hr ↦ by
            dsimp only [c]; rw [hJ₁_pos r hr, hJ₂_pos r hr, hbp_eq r hr, sub_sub_cancel,
              ← mul_assoc, mul_comm ((r : ℂ) ^ ((1 : ℂ) / 2)) c, mul_mul_mul_comm,
              inv_mul_cancel₀ hcc, mul_comm ((r : ℂ) ^ (-(1 : ℂ) / 2)),
              hpow_mul (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul, one_mul],
          (tendsto_const_nhds.mul (tendsto_cpow_neg_I_mul hq (-(1 : ℂ) / 2))).mul
            (((tendsto_id_neg_I_mul q).mul htend₂).sub htend₁)⟩)
  refine ⟨⟨val₃, h3_has⟩, ?_⟩
  rw [P.analyticFeynmanIntegral_eq_of_has h3_has]; dsimp only [val₃, c, zq]
  rw [← mul_assoc ((-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) * _), mul_comm _ c, mul_mul_mul_comm,
    mul_inv_cancel₀ hcc, hpow_mul (neg_I_mul_ne_zero hq), one_mul, one_mul]; ring

/-- Corollary 4.4 (`\eqref{eq:byparts-step3-show-ex}`, `main.tex` lines 903--922),
`(2) & (3) ⇒ (1)`. -/
theorem cameronStorvick_corr_of_two_three {q : ℝ} (hq : q ≠ 0)
    (h2 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q)
    (h3 : P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦
        (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
          F (P.gaussianPath k₁.toCameronMartinStar x)) q =
        (Complex.I / (q : ℂ)) * P.analyticScaledFeynmanIntegral (fun x ↦
            P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
              (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q +
          (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
            (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticFeynmanIntegral k₁.toCameronMartinStar F q :=
  let ⟨hex, heq⟩ := P.cameronStorvick_of_two_three k₁ k₂ θ F hF_int hdiff hvar_int hq h2 h3
  ⟨hex, cameronStorvick_corr_eq_of_eq hq heq⟩

/-- Corollary 4.4 (`\eqref{eq:byparts-step3-show-ex}`, `main.tex` lines 903--922),
`(1) & (3) ⇒ (2)`. -/
theorem cameronStorvick_corr_of_one_three {q : ℝ} (hq : q ≠ 0)
    (h1 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q)
    (h3 : P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦
        (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
          F (P.gaussianPath k₁.toCameronMartinStar x)) q =
        (Complex.I / (q : ℂ)) * P.analyticScaledFeynmanIntegral (fun x ↦
            P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
              (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q +
          (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
            (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticFeynmanIntegral k₁.toCameronMartinStar F q :=
  let ⟨hex, heq⟩ := P.cameronStorvick_of_one_three k₁ k₂ θ F hF_int hdiff hvar_int hq h1 h3
  ⟨hex, cameronStorvick_corr_eq_of_eq hq heq⟩

/-- Repaired Corollary 4.4 (`\eqref{eq:byparts-step3-show-ex}`, `main.tex` lines 903--922),
`(1) & (2) ⇒ (3)` under `(\theta \odot k_2, a)_{C'_{a,b}} \ne 0`. -/
theorem cameronStorvick_corr_of_one_two {q : ℝ} (hq : q ≠ 0)
    (hc : P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
      (CameronMartinSpace.driftElem P) ≠ 0)
    (h1 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q)
    (h2 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q) :
    P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦
        (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
          F (P.gaussianPath k₁.toCameronMartinStar x)) q =
        (Complex.I / (q : ℂ)) * P.analyticScaledFeynmanIntegral (fun x ↦
            P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
              (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q +
          (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
            (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticFeynmanIntegral k₁.toCameronMartinStar F q :=
  let ⟨hex, heq⟩ := P.cameronStorvick_of_one_two k₁ k₂ θ F hF_int hdiff hvar_int hq hc h1 h2
  ⟨hex, cameronStorvick_corr_eq_of_eq hq heq⟩

end CameronStorvickGeneral

section CameronStorvickVarSupp

variable (θ : P.CameronMartinSpace) (F : PathSpace P → ℂ)
  (hF_int : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x ↦ F (ρ • x)) P.gbmpMeasure)
  (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦ F (x + α • θ.toPath)) 0)
  (hvar_int : ∀ ρ : ℝ, 0 < ρ →
    Integrable (fun x ↦ P.directionalFirstVariation F (ρ • x) (ρ • θ.toPath)) P.gbmpMeasure)
include hF_int hdiff hvar_int

private lemma varSupp_prep :
    (∀ ρ : ℝ, 0 < ρ → Integrable
      (fun x ↦ F (ρ • P.gaussianPath (SuppStar.varSupp P).toCameronMartinStar x)) P.gbmpMeasure) ∧
    (∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath (SuppStar.varSupp P).toCameronMartinStar x +
        α • P.gaussianPath (SuppStar.varSupp P).toCameronMartinStar
          (P.hadamardProd θ (SuppStar.varSupp P).toCameronMartinStar).toPath)) 0) ∧
    (∀ ρ : ℝ, 0 < ρ → Integrable (fun x ↦ P.firstVariation F
      (SuppStar.varSupp P).toCameronMartinStar (SuppStar.varSupp P).toCameronMartinStar
      (ρ • x) ((ρ • P.hadamardProd θ (SuppStar.varSupp P).toCameronMartinStar).toPath))
      P.gbmpMeasure) :=
  ⟨by simpa [SuppStar.toStar_varSupp, P.gaussianPath_varStar] using hF_int,
   by simpa [SuppStar.toStar_varSupp, P.gaussianPath_varStar, P.hadamardProd_varStar] using hdiff,
   fun ρ hρ ↦ by simpa [SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
     P.hadamardProd_varStar, CameronMartinSpace.toPath_smul] using hvar_int ρ hρ⟩

/-- Corollary 4.6 (`\cite{CCS03}`, `main.tex` lines 950--971), `(2) & (3) ⇒ (1)`:
specialization of Theorem 4.3 to `k₁ = k₂ = b` (`SuppStar.varSupp P`). -/
theorem cameronStorvick_varSupp_of_two_three {q : ℝ} (hq : q ≠ 0)
    (h2 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral θ x : ℂ) * F x) q)
    (h3 : P.ExistsAnalyticScaledFeynmanIntegral F q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ P.directionalFirstVariation F x θ.toPath) q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦ P.directionalFirstVariation F x θ.toPath) q =
        (-Complex.I * (q : ℂ)) *
            P.analyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral θ x : ℂ) * F x) q -
          (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) *
            (P.cameronMartinInner θ (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticScaledFeynmanIntegral F q := by
  obtain ⟨hF', hd', hv'⟩ := P.varSupp_prep θ F hF_int hdiff hvar_int
  simpa [SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
    P.hadamardProd_varStar, P.analyticFeynmanIntegral_varStar] using
    P.cameronStorvick_of_two_three _ _ θ F hF' hd' hv' hq
      (by simpa [SuppStar.toStar_varSupp, P.gaussianPath_varStar] using h2)
      (by simpa [SuppStar.toStar_varSupp, P.existsAnalyticFeynmanIntegral_varStar] using h3)

/-- Corollary 4.6 (`\cite{CCS03}`, `main.tex` lines 950--971), `(1) & (3) ⇒ (2)`. -/
theorem cameronStorvick_varSupp_of_one_three {q : ℝ} (hq : q ≠ 0)
    (h1 : P.ExistsAnalyticScaledFeynmanIntegral
      (fun x ↦ P.directionalFirstVariation F x θ.toPath) q)
    (h3 : P.ExistsAnalyticScaledFeynmanIntegral F q) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral θ x : ℂ) * F x) q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦ P.directionalFirstVariation F x θ.toPath) q =
        (-Complex.I * (q : ℂ)) *
            P.analyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral θ x : ℂ) * F x) q -
          (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) *
            (P.cameronMartinInner θ (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticScaledFeynmanIntegral F q := by
  obtain ⟨hF', hd', hv'⟩ := P.varSupp_prep θ F hF_int hdiff hvar_int
  simpa [SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
    P.hadamardProd_varStar, P.analyticFeynmanIntegral_varStar] using
    P.cameronStorvick_of_one_three _ _ θ F hF' hd' hv' hq
      (by simpa [SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
        P.hadamardProd_varStar] using h1)
      (by simpa [SuppStar.toStar_varSupp, P.existsAnalyticFeynmanIntegral_varStar] using h3)

/-- Repaired Corollary 4.6 (`\cite{CCS03}`, `main.tex` lines 950--971), `(1) & (2) ⇒ (3)` under
`(\theta, a)_{C'_{a,b}} \ne 0`. -/
theorem cameronStorvick_varSupp_of_one_two {q : ℝ} (hq : q ≠ 0)
    (hc : P.cameronMartinInner θ (CameronMartinSpace.driftElem P) ≠ 0)
    (h1 : P.ExistsAnalyticScaledFeynmanIntegral
      (fun x ↦ P.directionalFirstVariation F x θ.toPath) q)
    (h2 : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral θ x : ℂ) * F x) q) :
    P.ExistsAnalyticScaledFeynmanIntegral F q ∧
      P.analyticScaledFeynmanIntegral (fun x ↦ P.directionalFirstVariation F x θ.toPath) q =
        (-Complex.I * (q : ℂ)) *
            P.analyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral θ x : ℂ) * F x) q -
          (-Complex.I * (q : ℂ)) ^ ((1 : ℂ) / 2) *
            (P.cameronMartinInner θ (CameronMartinSpace.driftElem P) : ℂ) *
            P.analyticScaledFeynmanIntegral F q := by
  obtain ⟨hF', hd', hv'⟩ := P.varSupp_prep θ F hF_int hdiff hvar_int
  simpa [SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
    P.hadamardProd_varStar, P.existsAnalyticFeynmanIntegral_varStar,
    P.analyticFeynmanIntegral_varStar] using
    P.cameronStorvick_of_one_two _ _ θ F hF' hd' hv' hq
      (by simpa [SuppStar.toStar_varSupp, P.hadamardProd_varStar] using hc)
      (by simpa [SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
        P.hadamardProd_varStar] using h1)
      (by simpa [SuppStar.toStar_varSupp, P.gaussianPath_varStar] using h2)

end CameronStorvickVarSupp

end GBMPParams

/-! ### 6. Classical Wiener specialization (Section 4 closing paragraph) and Erratum 2
counterexample -/

theorem wienerUnitParams_driftInner_eq_zero (w : wienerUnitParams.CameronMartinSpace) :
    wienerUnitParams.cameronMartinInner w
      (GBMPParams.CameronMartinSpace.driftElem wienerUnitParams) = 0 := by
  rw [wienerUnitParams.cameronMartinInner_comm, wienerUnitParams_driftElem,
    wienerUnitParams.cameronMartinInner_zero_left]

section WienerUnit

variable (k₁ k₂ : wienerUnitParams.SuppStar) (θ : wienerUnitParams.CameronMartinSpace)
  (F : PathSpace wienerUnitParams → ℂ)
  (hF_int : ∀ ρ : ℝ, 0 < ρ →
    Integrable (fun x ↦ F (ρ • wienerUnitParams.gaussianPath k₁.toCameronMartinStar x))
      wienerUnitParams.gbmpMeasure)
  (hdiff : ∀ x : PathSpace wienerUnitParams, DifferentiableAt ℝ (fun α : ℝ ↦
    F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x +
      α • wienerUnitParams.gaussianPath k₂.toCameronMartinStar
        (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
  (hvar_int : ∀ ρ : ℝ, 0 < ρ →
    Integrable (fun x ↦ wienerUnitParams.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar (ρ • x)
      ((ρ • wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath))
      wienerUnitParams.gbmpMeasure)
include hF_int hdiff hvar_int

/-- Unnumbered closing paragraph of Section 4 (`main.tex` lines 974--979), `(2) ⇒ (1)` on
classical Wiener space `wienerUnitParams` (`a = 0, b(t) = t`): since
`(\theta \odot k_2, a)_{C'_{a,b}} = 0`, the third term vanishes and `(2)` unconditionally implies
`(1)` with `I₁ = -i q I₂`. -/
theorem cameronStorvick_wienerUnit_of_two (q : ℝ)
    (h2 : wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (wienerUnitParams.pwzIntegral θ
        (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)) q) :
    wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      wienerUnitParams.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q ∧
      wienerUnitParams.analyticScaledFeynmanIntegral (fun x ↦ wienerUnitParams.firstVariation F
          k₁.toCameronMartinStar k₂.toCameronMartinStar x
          (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q =
        (-Complex.I * (q : ℂ)) * wienerUnitParams.analyticScaledFeynmanIntegral (fun x ↦
            (wienerUnitParams.pwzIntegral θ
              (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
              F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)) q := by
  let I₁ : PathSpace wienerUnitParams → ℂ := fun x ↦ wienerUnitParams.firstVariation F
    k₁.toCameronMartinStar k₂.toCameronMartinStar x
    (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath
  obtain ⟨hI1_int, _, _, hbp_eq⟩ :=
    wienerUnitParams.byparts_step2_scaled k₁ k₂ θ F hF_int hdiff hvar_int
  obtain ⟨_, J₂, hJ₂_an, hJ₂_pos, htend₂⟩ :=
    (wienerUnitParams.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q _).mp
      (wienerUnitParams.hasAnalyticScaledFeynmanIntegral_of_exists h2)
  have h1_has := (wienerUnitParams.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₁ q
    _).mpr ⟨hI1_int, fun z ↦ z * J₂ z, analyticOnNhd_id.mul hJ₂_an, fun r hr ↦ by
      dsimp only [I₁]; have hbp := hbp_eq r hr
      simp only [wienerUnitParams_driftInner_eq_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        sub_zero] at hbp
      rw [hJ₂_pos r hr, ← hbp], (GBMPParams.tendsto_id_neg_I_mul q).mul htend₂⟩
  exact ⟨⟨_, h1_has⟩, wienerUnitParams.analyticScaledFeynmanIntegral_eq_of_has h1_has⟩

/-- Unnumbered closing paragraph of Section 4 (`main.tex` lines 974--979), `(1) ⇒ (2)` on
classical Wiener space `wienerUnitParams` (`a = 0, b(t) = t`): when `q ≠ 0`, `(1)` unconditionally
implies `(2)` with `I₁ = -i q I₂`. -/
theorem cameronStorvick_wienerUnit_of_one {q : ℝ} (hq : q ≠ 0)
    (h1 : wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      wienerUnitParams.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q) :
    wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      (wienerUnitParams.pwzIntegral θ
        (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)) q ∧
      wienerUnitParams.analyticScaledFeynmanIntegral (fun x ↦ wienerUnitParams.firstVariation F
          k₁.toCameronMartinStar k₂.toCameronMartinStar x
          (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q =
        (-Complex.I * (q : ℂ)) * wienerUnitParams.analyticScaledFeynmanIntegral (fun x ↦
            (wienerUnitParams.pwzIntegral θ
              (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
              F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)) q := by
  let I₁ : PathSpace wienerUnitParams → ℂ := fun x ↦ wienerUnitParams.firstVariation F
    k₁.toCameronMartinStar k₂.toCameronMartinStar x
    (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath
  let I₂ : PathSpace wienerUnitParams → ℂ := fun x ↦ (wienerUnitParams.pwzIntegral θ
    (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
    F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)
  obtain ⟨_, hI2_int, _, hbp_eq⟩ :=
    wienerUnitParams.byparts_step2_scaled k₁ k₂ θ F hF_int hdiff hvar_int
  obtain ⟨_, J₁, hJ₁_an, hJ₁_pos, htend₁⟩ :=
    (wienerUnitParams.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₁ q _).mp
      (wienerUnitParams.hasAnalyticScaledFeynmanIntegral_of_exists h1)
  have h2_has := (wienerUnitParams.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd I₂ q
    ((-Complex.I * (q : ℂ))⁻¹ * wienerUnitParams.analyticScaledFeynmanIntegral I₁ q)).mpr
    ⟨hI2_int, fun z ↦ z⁻¹ * J₁ z, GBMPParams.analyticOnNhd_inv_halfPlane.mul hJ₁_an,
      fun r hr ↦ by
        dsimp only [I₂]; have hbp := hbp_eq r hr
        simp only [wienerUnitParams_driftInner_eq_zero, Complex.ofReal_zero, mul_zero, zero_mul,
          sub_zero] at hbp
        rw [hJ₁_pos r hr, hbp, ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul],
      (GBMPParams.tendsto_inv_neg_I_mul hq).mul htend₁⟩
  refine ⟨⟨_, h2_has⟩, ?_⟩
  rw [wienerUnitParams.analyticScaledFeynmanIntegral_eq_of_has h2_has, ← mul_assoc,
    mul_inv_cancel₀ (GBMPParams.neg_I_mul_ne_zero hq), one_mul]

/-- Combined classical Wiener space specialization (unnumbered closing paragraph of Section 4,
`main.tex` lines 974--979) on `wienerUnitParams`: for `q ≠ 0`, `(1)` and `(2)` are equivalent and
satisfy `I₁ = -i q I₂`. -/
theorem cameronStorvick_wienerUnit {q : ℝ} (hq : q ≠ 0) :
    (wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
      wienerUnitParams.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q ↔
      wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
        (wienerUnitParams.pwzIntegral θ
          (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
          F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)) q) ∧
      (wienerUnitParams.ExistsAnalyticScaledFeynmanIntegral (fun x ↦
        wienerUnitParams.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
          (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q →
        wienerUnitParams.analyticScaledFeynmanIntegral (fun x ↦ wienerUnitParams.firstVariation F
            k₁.toCameronMartinStar k₂.toCameronMartinStar x
            (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar).toPath) q =
          (-Complex.I * (q : ℂ)) * wienerUnitParams.analyticScaledFeynmanIntegral (fun x ↦
            (wienerUnitParams.pwzIntegral θ
              (wienerUnitParams.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
              F (wienerUnitParams.gaussianPath k₁.toCameronMartinStar x)) q) :=
  ⟨⟨fun h1 ↦ (cameronStorvick_wienerUnit_of_one k₁ k₂ θ F hF_int hdiff hvar_int hq h1).1,
    fun h2 ↦ (cameronStorvick_wienerUnit_of_two k₁ k₂ θ F hF_int hdiff hvar_int q h2).1⟩,
   fun h1 ↦ (cameronStorvick_wienerUnit_of_one k₁ k₂ θ F hF_int hdiff hvar_int hq h1).2⟩

end WienerUnit

private noncomputable def erratumU (x : PathSpace wienerUnitParams) : ℝ :=
  PathSpace.eval wienerUnitParams_halfTime x - PathSpace.eval wienerUnitParams.endTime x / 2

private lemma erratumU_eq_sub_smul : erratumU = PathSpace.eval wienerUnitParams_halfTime -
    (1 / 2 : ℝ) • PathSpace.eval wienerUnitParams.endTime := by
  ext x; simp [erratumU, div_eq_mul_inv, mul_comm]

private lemma measurable_erratumU : Measurable erratumU :=
  (PathSpace.measurable_eval _).sub ((PathSpace.measurable_eval _).div_const 2)

private lemma wienerUnitParams_memLp_eval (t : wienerUnitParams.TimeInterval) :
    MemLp (PathSpace.eval t) 2 wienerUnitParams.gbmpMeasure :=
  (wienerUnitParams_hasLaw_eval t).memLp (memLp_id_gaussianReal 2)

private lemma wienerUnitParams_hasLaw_eval_halfTime :
    HasLaw (PathSpace.eval wienerUnitParams_halfTime) (gaussianReal 0 (1 / 2 : ℝ≥0))
      wienerUnitParams.gbmpMeasure := by
  have h := wienerUnitParams_hasLaw_eval wienerUnitParams_halfTime
  rwa [show (⟨wienerUnitParams_halfTime.1, wienerUnitParams_halfTime.2.1⟩ : ℝ≥0) =
    (1 / 2 : ℝ≥0) from by ext; simp] at h

private lemma wienerUnitParams_cov_half_end :
    cov[PathSpace.eval wienerUnitParams_halfTime,
      PathSpace.eval wienerUnitParams.endTime; wienerUnitParams.gbmpMeasure] = 1 / 2 := by
  let s := wienerUnitParams_halfTime; let t := wienerUnitParams.endTime
  have hst : s ≤ t := show s.1 ≤ t.1 by
    simp [s, t, coe_wienerUnitParams_halfTime, GBMPParams.coe_endTime, wienerUnitParams_T]
    norm_num
  have hv := (wienerUnitParams.hasLaw_increment_gbmpMeasure hst).variance_eq
  rw [show (fun x ↦ (PathSpace.eval t x - wienerUnitParams.a t.1) -
        (PathSpace.eval s x - wienerUnitParams.a s.1)) = PathSpace.eval t - PathSpace.eval s
      from by ext x; simp [wienerUnitParams_a_apply],
    show (⟨wienerUnitParams.b t.1 - wienerUnitParams.b s.1, sub_nonneg.mpr
        (wienerUnitParams.monotoneOn_b s.2 t.2 hst)⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) from by
      ext; simp [s, t, wienerUnitParams_b_apply, coe_wienerUnitParams_halfTime,
        GBMPParams.coe_endTime, wienerUnitParams_T]; norm_num,
    variance_sub (wienerUnitParams_memLp_eval t) (wienerUnitParams_memLp_eval s),
    wienerUnitParams_hasLaw_eval_endTime.variance_eq,
    wienerUnitParams_hasLaw_eval_halfTime.variance_eq, variance_id_gaussianReal,
    variance_id_gaussianReal, covariance_comm] at hv; norm_num at hv; linarith

private lemma wienerUnitParams_hasGaussianLaw_erratum_pair :
    HasGaussianLaw (fun x : PathSpace wienerUnitParams ↦
      (erratumU x, PathSpace.eval wienerUnitParams.endTime x)) wienerUnitParams.gbmpMeasure := by
  let I : Finset wienerUnitParams.TimeInterval :=
    {wienerUnitParams_halfTime, wienerUnitParams.endTime}
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
    ⟨wienerUnitParams_halfTime, Finset.mem_insert_self _ _⟩
  let p₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
    ⟨wienerUnitParams.endTime, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  rw [show (fun x ↦ (erratumU x, PathSpace.eval wienerUnitParams.endTime x)) =
      (ContinuousLinearMap.prod (p₁ - (1 / 2 : ℝ) • p₂) p₂) ∘ (fun x ↦ I.restrict
        (fun t ↦ PathSpace.eval t x)) from by
      ext x <;> simp [p₁, p₂, erratumU, div_eq_mul_inv, mul_comm]]
  exact (wienerUnitParams.isGaussianProcess_eval_gbmpMeasure.hasGaussianLaw I).map _

private lemma wienerUnitParams_indepFun_erratum :
    IndepFun erratumU (PathSpace.eval wienerUnitParams.endTime) wienerUnitParams.gbmpMeasure := by
  refine wienerUnitParams_hasGaussianLaw_erratum_pair.indepFun_of_covariance_eq_zero ?_
  have h₁ := wienerUnitParams_memLp_eval wienerUnitParams_halfTime
  have h₂ := wienerUnitParams_memLp_eval wienerUnitParams.endTime
  rw [erratumU_eq_sub_smul, covariance_sub_left h₁ (h₂.const_smul (1 / 2 : ℝ)) h₂,
    covariance_smul_left, wienerUnitParams_cov_half_end, covariance_self h₂.aemeasurable,
    wienerUnitParams_hasLaw_eval_endTime.variance_eq, variance_id_gaussianReal]; norm_num

private lemma wienerUnitParams_hasLaw_erratum_U :
    HasLaw erratumU (gaussianReal 0 (1 / 4 : ℝ≥0)) wienerUnitParams.gbmpMeasure := by
  have h₁ := wienerUnitParams_memLp_eval wienerUnitParams_halfTime
  have h₂ := wienerUnitParams_memLp_eval wienerUnitParams.endTime
  refine ⟨measurable_erratumU.aemeasurable, ?_⟩
  rw [wienerUnitParams_hasGaussianLaw_erratum_pair.fst.map_eq_gaussianReal,
    show ∫ x, erratumU x ∂wienerUnitParams.gbmpMeasure = 0 from by
      rw [erratumU_eq_sub_smul]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_sub (h₁.integrable one_le_two) ((h₂.integrable one_le_two).const_mul _),
        integral_const_mul, wienerUnitParams_hasLaw_eval_halfTime.integral_eq,
        wienerUnitParams_hasLaw_eval_endTime.integral_eq, integral_id_gaussianReal,
        integral_id_gaussianReal]; norm_num,
    show Var[erratumU; wienerUnitParams.gbmpMeasure] = 1 / 4 from by
      rw [erratumU_eq_sub_smul, variance_sub h₁ (h₂.const_smul (1 / 2 : ℝ)), variance_smul,
        covariance_smul_right, wienerUnitParams_cov_half_end,
        wienerUnitParams_hasLaw_eval_halfTime.variance_eq,
        wienerUnitParams_hasLaw_eval_endTime.variance_eq, variance_id_gaussianReal,
        variance_id_gaussianReal]; norm_num]; congr 1; ext; norm_num

private lemma wienerUnitParams_integral_erratum_F {r : ℝ} (hr : 0 < r) :
    ∫ x, Complex.exp (-Complex.I * (((r ^ (-1 / 2 : ℝ)) * erratumU x) ^ 2 : ℝ))
        ∂wienerUnitParams.gbmpMeasure = (1 + Complex.I / (2 * (r : ℂ))) ^ (-(1 : ℂ) / 2) := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (((r ^ (-1 / 2 : ℝ)) * u) ^ 2 : ℝ))
  have hg_asm : AEStronglyMeasurable g (gaussianReal 0 (1 / 4 : ℝ≥0)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).pow 2)))).aestronglyMeasurable
  have hmap := wienerUnitParams_hasLaw_erratum_U.integral_comp hg_asm
  dsimp only [Function.comp_def, g] at hmap
  rw [hmap, integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)]
  let b : ℂ := 2 + Complex.I * (r⁻¹ : ℂ)
  rw [show (fun u : ℝ ↦ gaussianPDFReal 0 (1 / 4 : ℝ≥0) u • g u) = fun u : ℝ ↦
      (Real.sqrt (Real.pi / 2) : ℂ)⁻¹ * Complex.exp (-b * (u : ℂ) ^ 2) from by
    ext u; rw [gaussianPDFReal_def, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]
    dsimp only [g, b]
    rw [show (2 * Real.pi * ((1 / 4 : ℝ≥0) : ℝ)) = Real.pi / 2 by push_cast; ring,
      show -((u - 0) ^ 2) / (2 * ((1 / 4 : ℝ≥0) : ℝ)) = -2 * u ^ 2 by push_cast; ring,
      Complex.ofReal_inv, mul_assoc, ← Complex.exp_add]
    exact congrArg (fun z : ℂ ↦ (Real.sqrt (Real.pi / 2) : ℂ)⁻¹ * Complex.exp z) (by
      rw [mul_pow, show (r ^ (-1 / 2 : ℝ)) ^ 2 = r⁻¹ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num; rw [Real.rpow_neg_one]]
      push_cast; ring), integral_const_mul, integral_gaussian_complex (by simp [b] : 0 < b.re)]
  have h1_slit : (1 + Complex.I / (2 * (r : ℂ))) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl <| by
      simp [show Complex.I / (2 * (r : ℂ)) = (1 / (2 * r) : ℝ) * Complex.I by push_cast; ring])
  have hsplit : (Real.pi : ℂ) / b =
      ((Real.pi / 2 : ℝ) : ℂ) * (1 + Complex.I / (2 * (r : ℂ)))⁻¹ := by
    dsimp only [b]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne',
      Complex.slitPlane_ne_zero h1_slit, show (2 : ℂ) + Complex.I * (r⁻¹ : ℂ) ≠ 0 from
        fun h0 ↦ by have := congrArg Complex.re h0; simp at this]
  have hsqrt : (Real.sqrt (Real.pi / 2) : ℂ)⁻¹ * ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one]
  rw [hsplit, TauCeti.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.mp h1_slit).1, ← Complex.cpow_neg,
    ← mul_assoc, hsqrt, one_mul]; norm_num

/-- Erratum 2 counterexample (`main.tex` lines 836--971): on classical Wiener space
`wienerUnitParams` with `k₁ = k₂ = varSupp`, `θ = varElem`, `q = 1 / 2`, and
`F(x) = exp(-i (x(1/2) - x(1)/2)^2)`, all Lemma 4.2 assumptions hold and both `(1)` and `(2)`
exist (both equal `0`), yet `(3)` (`E_x^{anf_{1/2}}[F(Z_{k₁}(x, ·))]`) does NOT exist because its
analytic continuation `(1 + i / (2 λ))^{-1/2}` blows up as `λ → -i / 2` in `ℂ_+`. -/
theorem cameronStorvick_erratum_counterexample :
    let P := wienerUnitParams
    let k₁ := GBMPParams.SuppStar.varSupp P; let k₂ := GBMPParams.SuppStar.varSupp P
    let θ := GBMPParams.CameronMartinSpace.varElem P; let q : ℝ := 1 / 2
    let F : PathSpace P → ℂ := fun x ↦
      Complex.exp (-Complex.I * ((PathSpace.eval wienerUnitParams_halfTime x -
        PathSpace.eval P.endTime x / 2) ^ 2 : ℝ))
    (∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure) ∧
    (∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0) ∧
    (∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar
        (ρ • x) ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure) ∧
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q 0 ∧
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q 0 ∧
    ¬ P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q := by
  intro P k₁ k₂ θ q F
  have hF_eq (r : ℝ) (x : PathSpace P) :
      F (r • x) = Complex.exp (-Complex.I * ((r * erratumU x) ^ 2 : ℝ)) := by
    simp only [F, PathSpace.eval_smul, show r * PathSpace.eval wienerUnitParams_halfTime x -
      r * PathSpace.eval P.endTime x / 2 = r * erratumU x from by dsimp only [erratumU]; ring]
  have hF_int : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x ↦
      F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := fun ρ _ ↦ by
    have haesm : AEStronglyMeasurable
        (fun x ↦ Complex.exp (-Complex.I * ((ρ * erratumU x) ^ 2 : ℝ))) P.gbmpMeasure :=
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul measurable_erratumU).pow_const 2)))).aestronglyMeasurable
    refine Integrable.of_bound (by simpa [k₁, P.gaussianPath_varStar, hF_eq] using haesm) 1
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [k₁, GBMPParams.SuppStar.toStar_varSupp, P.gaussianPath_varStar, hF_eq,
          show -Complex.I * (((ρ * erratumU x) ^ 2 : ℝ) : ℂ) =
            ((-((ρ * erratumU x) ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hshift (y : PathSpace P) (α : ℝ) : F (y + α • θ.toPath) = F y := by
    refine congrArg (fun u : ℝ ↦ Complex.exp (-Complex.I * (u ^ 2 : ℝ))) ?_
    simp [P, θ, PathSpace.eval_add, PathSpace.eval_smul,
      GBMPParams.CameronMartinSpace.toPath_varElem, PathSpace.eval_varPath,
      coe_wienerUnitParams_halfTime, GBMPParams.coe_endTime, wienerUnitParams_b_apply,
      wienerUnitParams_T]; ring
  have hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x + α • P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0 := fun x ↦ by
    simp only [k₁, k₂, GBMPParams.SuppStar.toStar_varSupp, P.gaussianPath_varStar,
      P.hadamardProd_varStar, hshift]; exact differentiableAt_const _
  have hvar_zero (y : PathSpace P) (ρ : ℝ) : P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar y ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath) = 0 := by
    simp only [GBMPParams.firstVariation_def, GBMPParams.directionalFirstVariation_def,
      k₁, k₂, GBMPParams.SuppStar.toStar_varSupp, P.gaussianPath_varStar,
      P.hadamardProd_varStar, GBMPParams.CameronMartinSpace.toPath_smul, smul_smul, hshift,
      deriv_const']
  have hvar_int : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar (ρ • x) ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath))
      P.gbmpMeasure := fun ρ _ ↦ by simp_rw [hvar_zero]; exact integrable_zero _ _ _
  have h1 : P.HasAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F k₁.toCameronMartinStar
      k₂.toCameronMartinStar x (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q 0 := by
    simpa [show (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
      (P.hadamardProd θ k₁.toCameronMartinStar).toPath) = fun _ ↦ 0 from funext fun x ↦ by
        simpa using hvar_zero x 1] using P.hasAnalyticScaledFeynmanIntegral_const 0 q
  have h2 : P.HasAnalyticScaledFeynmanIntegral (fun x ↦
      (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        F (P.gaussianPath k₁.toCameronMartinStar x)) q 0 := by
    let I₂ : PathSpace P → ℂ := fun x ↦ (P.pwzIntegral θ
      (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) * F (P.gaussianPath k₁.toCameronMartinStar x)
    have hstep : wienerUnitParams.stepCM P.endTime = θ := by
      ext t; rw [wienerUnitParams.eval_stepCM P.endTime t, min_eq_left
        (by rw [GBMPParams.coe_endTime]; exact t.2.2),
        GBMPParams.CameronMartinSpace.toPath_varElem, PathSpace.eval_varPath]
    have hI2_zero (r : ℝ) : ∫ x, I₂ (r • x) ∂P.gbmpMeasure = 0 := by
      let φ₁ : ℝ → ℂ := fun u ↦ (r : ℂ) * (u : ℂ)
      let φ₂ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * ((r * u) ^ 2 : ℝ))
      have hφ₁ : Measurable φ₁ := Complex.continuous_ofReal.measurable.const_mul (r : ℂ)
      have hφ₂ : Measurable φ₂ := Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul measurable_id).pow_const 2)))
      have hae : (fun x ↦ I₂ (r • x)) =ᵐ[P.gbmpMeasure]
          fun x ↦ (φ₁ ∘ PathSpace.eval P.endTime) x * (φ₂ ∘ erratumU) x := by
        filter_upwards [P.pwzIntegral_stepCM_ae P.endTime] with x hx
        rw [hstep] at hx; dsimp only [I₂, Function.comp_apply, φ₁, φ₂]
        simp only [k₁, k₂, GBMPParams.SuppStar.toStar_varSupp, P.gaussianPath_varStar,
          P.pwzIntegral_smul_path, hF_eq, hx]; push_cast; ring
      have hV0 : ∫ x, (φ₁ ∘ PathSpace.eval P.endTime) x ∂P.gbmpMeasure = 0 := by
        dsimp only [Function.comp_apply, φ₁]; rw [integral_const_mul, integral_complex_ofReal,
          wienerUnitParams_hasLaw_eval_endTime.integral_eq, integral_id_gaussianReal]; simp
      rw [integral_congr_ae hae, (wienerUnitParams_indepFun_erratum.symm.comp hφ₁
        hφ₂).integral_fun_mul_eq_mul_integral
          (hφ₁.comp (PathSpace.measurable_eval P.endTime)).aestronglyMeasurable
          (hφ₂.comp measurable_erratumU).aestronglyMeasurable, hV0, zero_mul]
    exact (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ q 0).mpr
      ⟨(P.byparts_step2_scaled k₁ k₂ θ F hF_int hdiff hvar_int).2.1, fun _ ↦ (0 : ℂ),
        analyticOnNhd_const, fun r _ ↦ (hI2_zero _).symm, tendsto_const_nhds⟩
  have hnot3 : ¬ P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q := by
    rintro ⟨val, hval⟩; obtain ⟨_, J, hJ_an, hJ_pos, htend⟩ :=
      (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd _ _ _).mp
        ((P.hasAnalyticFeynmanIntegral_iff _ _ _ _).mp hval)
    let b : ℂ → ℂ := fun z ↦ 1 + Complex.I / (2 * z)
    have h_slit : ∀ z ∈ GBMPParams.openComplexHalfPlane, b z ∈ Complex.slitPlane := fun z hz ↦
      Complex.mem_slitPlane_iff.mpr <| Or.inr <| by
        simp only [b, Complex.add_im, Complex.one_im, zero_add, Complex.div_im, Complex.I_re,
          Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, one_mul, add_zero, zero_div]
        exact (div_pos (mul_pos two_pos hz) (Complex.normSq_pos.mpr <| mul_ne_zero two_ne_zero <|
          Complex.slitPlane_ne_zero (GBMPParams.openComplexHalfPlane_subset_slitPlane hz))).ne'
    have hbase_an : AnalyticOnNhd ℂ b GBMPParams.openComplexHalfPlane := by
      rw [show b = fun z ↦ 1 + Complex.I * (2 * z)⁻¹ by ext z; simp [b, div_eq_mul_inv]]
      exact analyticOnNhd_const.add (analyticOnNhd_const.mul ((analyticOnNhd_const.mul
        analyticOnNhd_id).inv fun _ hz ↦ mul_ne_zero two_ne_zero
          (Complex.slitPlane_ne_zero (GBMPParams.openComplexHalfPlane_subset_slitPlane hz))))
    have hEq := GBMPParams.eqOn_openComplexHalfPlane_of_eq_pos hJ_an
      (hbase_an.cpow analyticOnNhd_const h_slit) fun r hr ↦ by
        rw [hJ_pos r hr]; simp only [k₁, GBMPParams.SuppStar.toStar_varSupp,
          P.gaussianPath_varStar, hF_eq, show (-(1 / 2 : ℝ)) = -1 / 2 by norm_num]
        exact wienerUnitParams_integral_erratum_F hr
    let lam_n : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - Complex.I * (q : ℂ)
    have hlam_mem (n : ℕ) : lam_n n ∈ GBMPParams.openComplexHalfPlane := by
      simp only [lam_n, GBMPParams.mem_openComplexHalfPlane_iff, Complex.sub_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_self, sub_zero]; positivity
    have hlam_tend := GBMPParams.tendsto_ofReal_inv_nat_sub_I_mul q
    have hbase0 : Tendsto (fun n ↦ ‖b (lam_n n)‖) atTop (𝓝 0) := by
      rw [← show ‖b (-Complex.I * (q : ℂ))‖ = 0 by dsimp only [b, q]; push_cast; ring_nf; simp]
      exact (continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul
        continuousAt_id) (mul_ne_zero two_ne_zero (GBMPParams.neg_I_mul_ne_zero
          (by norm_num [q]))))).norm.tendsto.comp (tendsto_nhdsWithin_iff.mp hlam_tend).1
    have hsqrt : Tendsto (fun n ↦ ‖b (lam_n n)‖ ^ (1 / 2 : ℝ)) atTop (𝓝[>] 0) := by
      have ht :=
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hbase0
      rw [Real.zero_rpow (by norm_num)] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
        (Filter.Eventually.of_forall fun n ↦ Real.rpow_pos_of_pos
          (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (h_slit _ (hlam_mem n)))) _)
    have hnorm_eq (n : ℕ) : ‖J (lam_n n)‖ = (‖b (lam_n n)‖ ^ (1 / 2 : ℝ))⁻¹ := by
      rw [hEq (hlam_mem n), show (-(1 : ℂ) / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _)]
    exact not_tendsto_atTop_of_tendsto_nhds (htend.comp hlam_tend).norm
      (hsqrt.inv_tendsto_nhdsGT_zero.congr fun n ↦ (hnorm_eq n).symm)
  exact ⟨hF_int, hdiff, hvar_int, h1, h2, hnot3⟩

end Papers.arxiv_2104_06542
