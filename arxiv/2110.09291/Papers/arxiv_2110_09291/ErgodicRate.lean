module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Derrick Wing Kwan
   Ng, Chau Yuen, Lu Gan, Lajos Hanzo, "Reconfigurable Intelligent Surface-Enhanced OFDM
   Communications via Delay Adjustable Metasurface", arXiv:2110.09291 (v1),
   https://arxiv.org/abs/2110.09291. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09291.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import PaperLib.Probability.Distributions.Rayleigh

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Ergodic Achievable Rate Analysis for Delay-Adjustable RIS-OFDM (Lemma 2)

Formalization of Section V-B **Lemma 2** (`bare_jrnl_comsoc.tex` lines 272–289, equations
`(25)`–`(28)`) of *Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay
Adjustable Metasurface* (`arXiv:2110.09291v1`).

## Main declarations

- `map_norm_eval_properComplexGaussianMeasure`, `hasLaw_norm_eval_properComplexGaussianMeasure`:
  exact Rayleigh distribution `ProbabilityTheory.rayleighMeasure (ρ / √2)` for the modulus `|h|`
  of a centered proper complex Gaussian channel `h ~ 𝒞𝒩(0, ρ²)`.
- `integral_id_rayleighMeasure_div_sqrt_two`, `integral_sq_rayleighMeasure_div_sqrt_two`,
  `variance_id_rayleighMeasure_div_sqrt_two`, `integral_of_hasLaw_rayleigh`,
  `variance_of_hasLaw_rayleigh`: exact mean `(√π / 2) * ρ`, second moment `ρ²`, and variance
  `((4 - π) / 4) * ρ²` of `|h|` (`(27)`).
- `equalPowerAlloc`, `powerFeasible_equalPowerAlloc`, `instFlatRate`,
  `achievableRate_equalPowerAlloc_of_flatCFR`, `equalPowerAlloc_isMaxOn_flatCFR`: equal power
  allocation `p_n = P / N`, closed-form instantaneous flat-channel rate `(28)`, and global
  optimality of equal power allocation when all subcarriers share equal CFR gain `(26)`.
- `IndependentRayleighMagnitudes`, `independentRayleighMagnitudes_pi`, `coherentAmplitudeSum`,
  `integral_coherentAmplitudeSum`, `variance_coherentAmplitudeSum`,
  `integral_sq_coherentAmplitudeSum`: exact finite-`M` mean, variance, and second moment of the
  coherently superimposed amplitude sum `d_M = ∑_{k=1}^K ∑_{m=1}^M |h_{k,m}|` (`(27)`–`(28)`).
- `lemma2ClosedFormRate`, `integral_instFlatRate_lt_lemma2ClosedFormRate`,
  `tendsto_integral_instFlatRate_sub_lemma2ClosedFormRate`: closed-form rate formula `(25)`,
  strict finite-`M` Jensen upper bound (`𝔼[R_M] < R_Lemma2(M)` for every finite `M ≥ 1`), and
  asymptotic `M → ∞` convergence `𝔼[R_M] - R_Lemma2(M) → 0` (`(28)`).

## Source correspondence

- `bare_jrnl_comsoc.tex` Section V-B: lines 272–289, Lemma 2 and equations `(25)`–`(28)`.

## Formalization Notes

- Equation `(25)` in `bare_jrnl_comsoc.tex` writes `𝔼(R) = ...` as an equality in the limit
  `M → ∞` after replacing `𝔼[log₂(1 + c d_M²)]` by `log₂(1 + c 𝔼[d_M²])` in `(28)`. By strict
  concavity of `log₂(1 + ·)`, for every finite `M ≥ 1` (`K ≥ 1`, `P > 0`, `ρ_k > 0`) the strict
  Jensen inequality `𝔼[R_M] < R_Lemma2(M)` holds (`integral_instFlatRate_lt_lemma2ClosedFormRate`),
  while the discrepancy vanishes as `M → ∞`
  (`tendsto_integral_instFlatRate_sub_lemma2ClosedFormRate`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology ComplexOrder

namespace Papers.arxiv_2110_09291

/-! ### 1. Proper Complex Gaussian Channel Modulus and Rayleigh Moments -/

section ProperComplexRayleigh

private lemma sqrt_sq_div_two {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt (ρ ^ 2 / 2) = ρ / Real.sqrt 2 := by
  rw [Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le]

/-- If a proper complex Gaussian vector has mean `0`, positive semidefinite covariance `C`, and
diagonal entry `(C i i).re = ρ ^ 2` (`0 < ρ`), then the modulus `‖z i‖` has law
`ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)`. -/
theorem map_norm_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (hC : C.PosSemidef) (i : ι) {ρ : ℝ} (hρ : 0 < ρ)
    (hii : (C i i).re = ρ ^ 2) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 C).map (fun z : ι → ℂ ↦ ‖z i‖) =
      ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2) := by
  have hdiag : 0 < (C i i).re := by rw [hii]; positivity
  have hscale : 0 < ρ / Real.sqrt 2 := div_pos hρ (Real.sqrt_pos.2 two_pos)
  have hmod := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : ι → ℂ) hC i hdiag
  simp only [Pi.zero_apply, sub_zero, hii, sqrt_sq_div_two hρ] at hmod
  rw [hmod, ProbabilityTheory.rayleighMeasure_eq_chiMeasure hscale]

/-- Random-variable law version: if `Z` has law `properComplexGaussianMeasure 0 C` with
`C.PosSemidef` and `(C i i).re = ρ ^ 2` (`0 < ρ`), then `fun ω ↦ ‖Z ω i‖` has law
`ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)`. -/
theorem hasLaw_norm_eval_properComplexGaussianMeasure {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : ProbabilityTheory.HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (i : ι) {ρ : ℝ} (hρ : 0 < ρ) (hii : (C i i).re = ρ ^ 2) :
    ProbabilityTheory.HasLaw (fun ω ↦ ‖Z ω i‖)
      (ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)) P :=
  (ProbabilityTheory.HasLaw.mk
    (by fun_prop : Measurable (fun z : ι → ℂ ↦ ‖z i‖)).aemeasurable
    (map_norm_eval_properComplexGaussianMeasure C hC i hρ hii)).fun_comp hZ

/-- Mean of `rayleighMeasure (ρ / √2)` (`0 < ρ`): `(√π / 2) * ρ`
(`bare_jrnl_comsoc.tex` eq. `(27)`). -/
theorem integral_id_rayleighMeasure_div_sqrt_two {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x, x ∂ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2) =
      (Real.sqrt Real.pi / 2) * ρ := by
  have hscale : 0 < ρ / Real.sqrt 2 := div_pos hρ (Real.sqrt_pos.2 two_pos)
  rw [ProbabilityTheory.integral_id_rayleighMeasure hscale, Real.sqrt_div Real.pi_nonneg]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  field_simp [(Real.sqrt_pos.2 two_pos).ne']
  nlinarith [hsq2, Real.sqrt_nonneg Real.pi]

/-- Second moment of `rayleighMeasure (ρ / √2)` (`0 < ρ`): `ρ ^ 2`. -/
theorem integral_sq_rayleighMeasure_div_sqrt_two {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x, x ^ 2 ∂ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2) = ρ ^ 2 := by
  have hscale : 0 < ρ / Real.sqrt 2 := div_pos hρ (Real.sqrt_pos.2 two_pos)
  rw [ProbabilityTheory.integral_sq_rayleighMeasure hscale, div_pow, Real.sq_sqrt two_pos.le]
  ring

/-- Variance of `rayleighMeasure (ρ / √2)` (`0 < ρ`): `((4 - π) / 4) * ρ ^ 2`
(`bare_jrnl_comsoc.tex` eq. `(27)`). -/
theorem variance_id_rayleighMeasure_div_sqrt_two {ρ : ℝ} (hρ : 0 < ρ) :
    ProbabilityTheory.variance id (ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)) =
      ((4 - Real.pi) / 4) * ρ ^ 2 := by
  have hscale : 0 < ρ / Real.sqrt 2 := div_pos hρ (Real.sqrt_pos.2 two_pos)
  rw [ProbabilityTheory.variance_id_rayleighMeasure hscale, div_pow, Real.sq_sqrt two_pos.le]
  ring

/-- `MemLp X 2 P` for a random variable `X` with law `rayleighMeasure (ρ / √2)`. -/
theorem memLp_two_of_hasLaw_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ρ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)) P) :
    MemLp X 2 P :=
  hX.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (ProbabilityTheory.integrable_pow_rayleighMeasure _ 2))

/-- Mean of a random variable `X` with law `rayleighMeasure (ρ / √2)` (`0 < ρ`). -/
theorem integral_of_hasLaw_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)) P) :
    ∫ ω, X ω ∂P = (Real.sqrt Real.pi / 2) * ρ := by
  rw [hX.integral_eq, integral_id_rayleighMeasure_div_sqrt_two hρ]

/-- Variance of a random variable `X` with law `rayleighMeasure (ρ / √2)` (`0 < ρ`). -/
theorem variance_of_hasLaw_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.rayleighMeasure (ρ / Real.sqrt 2)) P) :
    ProbabilityTheory.variance X P = ((4 - Real.pi) / 4) * ρ ^ 2 := by
  rw [hX.variance_eq, variance_id_rayleighMeasure_div_sqrt_two hρ]

end ProperComplexRayleigh

/-! ### 2. Frequency-Flat Aligned CFR and Equal Power Allocation Optimality -/

section FlatCFRAndEqualPA

/-- Equal transmit power allocation `p_n = P / N` across `N` OFDM subcarriers
(`bare_jrnl_comsoc.tex` line 280). -/
noncomputable def equalPowerAlloc (N : ℕ) (P : ℝ) : Fin N → ℝ :=
  fun _ ↦ P / (N : ℝ)

theorem equalPowerAlloc_def (N : ℕ) (P : ℝ) :
    equalPowerAlloc N P = fun _ : Fin N ↦ P / (N : ℝ) := by
  rfl

@[simp, grind =]
theorem equalPowerAlloc_apply (N : ℕ) (P : ℝ) (n : Fin N) :
    equalPowerAlloc N P n = P / (N : ℝ) := by
  rfl

/-- Equal power allocation satisfies `PowerFeasible P` whenever `N ≥ 1` and `P ≥ 0`. -/
theorem powerFeasible_equalPowerAlloc {N : ℕ} (hN : 1 ≤ N) {P : ℝ} (hP : 0 ≤ P) :
    PowerFeasible P (equalPowerAlloc N P) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ ↦ div_nonneg hP hNpos.le, ?_⟩
  simp only [equalPowerAlloc_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact (mul_div_cancel₀ P hNpos.ne').le

/-- Instantaneous achievable OFDM rate `(N / (N + N_CP)) * log₂(1 + d² P / (N Γ σ²))` for a
frequency-flat channel of common CFR magnitude `d` under equal power allocation
(`bare_jrnl_comsoc.tex` eq. `(28)`). -/
noncomputable def instFlatRate (N Ncp : ℕ) (P Γ σSq d : ℝ) : ℝ :=
  ((N : ℝ) / (N + Ncp : ℝ)) * Real.logb 2 (1 + d ^ 2 * P / ((N : ℝ) * Γ * σSq))

theorem instFlatRate_def (N Ncp : ℕ) (P Γ σSq d : ℝ) :
    instFlatRate N Ncp P Γ σSq d =
      ((N : ℝ) / (N + Ncp : ℝ)) * Real.logb 2 (1 + d ^ 2 * P / ((N : ℝ) * Γ * σSq)) := by
  rfl

/-- `instFlatRate` is nonnegative whenever `P ≥ 0`, `Γ > 0`, and `σSq > 0`. -/
theorem instFlatRate_nonneg (N Ncp : ℕ) {P Γ σSq : ℝ} (hP : 0 ≤ P) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (d : ℝ) : 0 ≤ instFlatRate N Ncp P Γ σSq d := by
  rw [instFlatRate_def]
  refine mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two ?_)
  have hterm : 0 ≤ d ^ 2 * P / ((N : ℝ) * Γ * σSq) := by positivity
  linarith

/-- When all subcarriers have equal channel gain `‖subcarrierCFR ... n‖ = d`, equal power
allocation achieves `instFlatRate N Ncp P Γ σSq d` (`bare_jrnl_comsoc.tex` eqs. `(26)`, `(28)`). -/
theorem achievableRate_equalPowerAlloc_of_flatCFR {K M N : ℕ} (Ncp : ℕ)
    {Γ σSq : ℝ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (P : ℝ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (d : ℝ)
    (hflat : ∀ n : Fin N, ‖subcarrierCFR L h φ τ n‖ = d) :
    achievableRate Ncp Γ σSq L h (equalPowerAlloc N P) φ τ = instFlatRate N Ncp P Γ σSq d := by
  rw [achievableRate_def, instFlatRate_def]
  have hterm : ∀ n : Fin N,
      Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * equalPowerAlloc N P n / (Γ * σSq)) =
        Real.logb 2 (1 + d ^ 2 * P / ((N : ℝ) * Γ * σSq)) := fun n ↦ by
    rw [hflat n, equalPowerAlloc_apply]
    congr 2
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Global optimality of equal power allocation on frequency-flat CFR** (`bare_jrnl_comsoc.tex`
line 280): when `‖subcarrierCFR ... n‖ = d` for all `n : Fin N` (`N ≥ 1`), equal power allocation
`p_n = P / N` maximizes `achievableRate` over all `PowerFeasible P p`. -/
theorem equalPowerAlloc_isMaxOn_flatCFR {K M N : ℕ} (hN : 1 ≤ N) (Ncp : ℕ)
    {P Γ σSq : ℝ} (hΓ : 0 < Γ) (hσ : 0 < σSq) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (d : ℝ)
    (hflat : ∀ n : Fin N, ‖subcarrierCFR L h φ τ n‖ = d)
    {p : Fin N → ℝ} (hp : PowerFeasible P p) :
    achievableRate Ncp Γ σSq L h p φ τ ≤
      achievableRate Ncp Γ σSq L h (equalPowerAlloc N P) φ τ := by
  rw [achievableRate_equalPowerAlloc_of_flatCFR Ncp L h P φ τ d hflat,
    achievableRate_def, instFlatRate_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := d ^ 2 / (Γ * σSq)
  have hc : 0 ≤ c := by positivity
  have hw_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ (N : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hNpos.le
  have hw_sum : ∑ _n ∈ (Finset.univ : Finset (Fin N)), (N : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hNpos.ne'
  have hx_mem : ∀ n ∈ (Finset.univ : Finset (Fin N)), 1 + c * p n ∈ Set.Ioi (0 : ℝ) := by
    intro n _
    change (0 : ℝ) < 1 + c * p n
    have hterm : 0 ≤ c * p n := mul_nonneg hc (hp.1 n)
    linarith
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_nonneg hw_sum hx_mem
  simp only [smul_eq_mul] at hjensen
  have hsum_arg :
      ∑ n ∈ (Finset.univ : Finset (Fin N)), (N : ℝ)⁻¹ * (1 + c * p n) ≤
        1 + d ^ 2 * P / ((N : ℝ) * Γ * σSq) := by
    calc
      ∑ n ∈ (Finset.univ : Finset (Fin N)), (N : ℝ)⁻¹ * (1 + c * p n)
      _ = (∑ _n : Fin N, (N : ℝ)⁻¹) + ∑ n : Fin N, (N : ℝ)⁻¹ * (c * p n) := by
            simp only [mul_add, mul_one, Finset.sum_add_distrib]
      _ = 1 + c * (N : ℝ)⁻¹ * ∑ n : Fin N, p n := by
            rw [hw_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            ring
      _ ≤ 1 + c * (N : ℝ)⁻¹ * P := by
            gcongr
            exact hp.2
      _ = 1 + d ^ 2 * P / ((N : ℝ) * Γ * σSq) := by
            dsimp [c]
            ring
  have hsum_pos : 0 < ∑ n ∈ (Finset.univ : Finset (Fin N)), (N : ℝ)⁻¹ * (1 + c * p n) :=
    Finset.sum_pos (fun n hn ↦ mul_pos (inv_pos.mpr hNpos) (hx_mem n hn))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hlog_bound :
      (N : ℝ)⁻¹ * ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)) ≤
        Real.logb 2 (1 + d ^ 2 * P / ((N : ℝ) * Γ * σSq)) := by
    have hrewrite :
        (N : ℝ)⁻¹ * ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)) =
          (∑ n : Fin N, (N : ℝ)⁻¹ * Real.log (1 + c * p n)) / Real.log 2 := by
      simp only [Real.logb]
      rw [← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hflat n]
      have harg : 1 + d ^ 2 * p n / (Γ * σSq) = 1 + c * p n := by dsimp [c]; ring
      rw [harg]
    rw [hrewrite, Real.logb]
    exact div_le_div_of_nonneg_right
      (hjensen.trans (Real.log_le_log hsum_pos hsum_arg)) hlog2.le
  have hpre :
      (N + Ncp : ℝ)⁻¹ *
          ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)) =
        ((N : ℝ) / (N + Ncp : ℝ)) *
          ((N : ℝ)⁻¹ * ∑ n : Fin N,
            Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq))) := by
    rw [div_eq_mul_inv, mul_comm (N : ℝ) (N + Ncp : ℝ)⁻¹, mul_assoc (N + Ncp : ℝ)⁻¹,
      ← mul_assoc (N : ℝ), mul_inv_cancel₀ hNpos.ne', one_mul]
  rw [hpre]
  exact mul_le_mul_of_nonneg_left hlog_bound (by positivity)

end FlatCFRAndEqualPA

/-! ### 3. Exact Finite-`M` Moments of the Coherent Amplitude Sum `d_M` -/

section CoherentAmplitudeSumMoments

/-- Predicate asserting that the channel magnitudes `X ω k m` are mutually independent Rayleigh
random variables with scale `ρ k / √2` (`h_{k,m} ~ 𝒞𝒩(0, ρ_k²)`). -/
@[expose] def IndependentRayleighMagnitudes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (ρ : Fin K → ℝ) (X : Ω → Fin K → Fin M → ℝ) : Prop :=
  (∀ k : Fin K, ∀ m : Fin M,
    ProbabilityTheory.HasLaw (fun ω ↦ X ω k m)
      (ProbabilityTheory.rayleighMeasure (ρ k / Real.sqrt 2)) P) ∧
  ProbabilityTheory.iIndepFun (fun (km : Fin K × Fin M) ω ↦ X ω km.1 km.2) P

@[grind =]
theorem independentRayleighMagnitudes_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (ρ : Fin K → ℝ) (X : Ω → Fin K → Fin M → ℝ) :
    IndependentRayleighMagnitudes P ρ X ↔
      (∀ k : Fin K, ∀ m : Fin M,
        ProbabilityTheory.HasLaw (fun ω ↦ X ω k m)
          (ProbabilityTheory.rayleighMeasure (ρ k / Real.sqrt 2)) P) ∧
      ProbabilityTheory.iIndepFun (fun (km : Fin K × Fin M) ω ↦ X ω km.1 km.2) P :=
  Iff.rfl

/-- Canonical product-space witness for `IndependentRayleighMagnitudes` on
`((Fin K × Fin M) → ℝ)` under `Measure.pi`, showing that the Lemma 2 hypotheses (together with
`IsProbabilityMeasure`) are jointly inhabited for arbitrary `K, M : ℕ` and positive scales
`ρ k > 0`. -/
theorem independentRayleighMagnitudes_pi {K M : ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) :
    IndependentRayleighMagnitudes
      (Measure.pi fun km : Fin K × Fin M ↦
        ProbabilityTheory.rayleighMeasure (ρ km.1 / Real.sqrt 2))
      ρ (fun ω k m ↦ ω (k, m)) := by
  let μ : (Fin K × Fin M) → Measure ℝ :=
    fun km ↦ ProbabilityTheory.rayleighMeasure (ρ km.1 / Real.sqrt 2)
  have : ∀ km : Fin K × Fin M, IsProbabilityMeasure (μ km) := fun km ↦
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure
      (div_pos (hρ km.1) (Real.sqrt_pos.2 two_pos))
  refine ⟨fun k m ↦ ⟨(measurable_pi_apply (k, m)).aemeasurable, ?_⟩, ?_⟩
  · exact (MeasureTheory.measurePreserving_eval μ (k, m)).map_eq
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id

/-- Coherently superimposed channel amplitude sum `d_M = ∑_{k=1}^K ∑_{m=1}^M |h_{k,m}|`
(`bare_jrnl_comsoc.tex` eq. `(26)`). -/
def coherentAmplitudeSum {Ω : Type*} {K : ℕ} (M : ℕ) (X : Ω → Fin K → Fin M → ℝ)
    (ω : Ω) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, X ω k m

theorem coherentAmplitudeSum_def {Ω : Type*} {K : ℕ} (M : ℕ) (X : Ω → Fin K → Fin M → ℝ)
    (ω : Ω) :
    coherentAmplitudeSum M X ω = ∑ k : Fin K, ∑ m : Fin M, X ω k m := by
  rfl

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (∑ i ∈ s, f i) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) P := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
        simp
    | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `coherentAmplitudeSum M X` lies in `L²(P)` under `IndependentRayleighMagnitudes`. -/
theorem memLp_coherentAmplitudeSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (M : ℕ) {ρ : Fin K → ℝ}
    {X : Ω → Fin K → Fin M → ℝ} (hX : IndependentRayleighMagnitudes P ρ X) :
    MemLp (coherentAmplitudeSum M X) 2 P := by
  have hEq : coherentAmplitudeSum M X =
      ∑ k ∈ (Finset.univ : Finset (Fin K)), ∑ m ∈ (Finset.univ : Finset (Fin M)),
        fun ω ↦ X ω k m := by
    ext ω
    simp [coherentAmplitudeSum_def]
  rw [hEq]
  exact memLp_finset_sum_aux _ fun k _ ↦ memLp_finset_sum_aux _ fun m _ ↦
    memLp_two_of_hasLaw_rayleigh (hX.1 k m)

/-- Exact finite-`M` expectation `𝔼[d_M] = (√π / 2) M ∑_{k=1}^K ρ_k`
(`bare_jrnl_comsoc.tex` eq. `(27)`). -/
theorem integral_coherentAmplitudeSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (M : ℕ) {ρ : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    ∫ ω, coherentAmplitudeSum M X ω ∂P =
      (Real.sqrt Real.pi / 2) * (M : ℝ) * ∑ k : Fin K, ρ k := by
  simp only [coherentAmplitudeSum_def]
  have hint_k : ∀ k : Fin K, Integrable (fun ω ↦ ∑ m : Fin M, X ω k m) P := fun k ↦ by
    have h1 := (memLp_finset_sum_aux (Finset.univ : Finset (Fin M)) fun m _ ↦
      memLp_two_of_hasLaw_rayleigh (hX.1 k m)).integrable one_le_two
    convert h1 using 1
    ext ω
    simp
  rw [integral_finset_sum_aux (f := fun k ω ↦ ∑ m : Fin M, X ω k m) _ fun k _ ↦ hint_k k]
  have hinner : ∀ k : Fin K,
      (∫ ω, ∑ m : Fin M, X ω k m ∂P) = (M : ℝ) * ((Real.sqrt Real.pi / 2) * ρ k) := fun k ↦ by
    rw [integral_finset_sum_aux (f := fun m ω ↦ X ω k m) _ fun m _ ↦
      (memLp_two_of_hasLaw_rayleigh (hX.1 k m)).integrable one_le_two]
    have hconst : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        ∫ ω, X ω k m ∂P = (Real.sqrt Real.pi / 2) * ρ k := fun m _ ↦
      integral_of_hasLaw_rayleigh (hρ k) (hX.1 k m)
    rw [Finset.sum_congr rfl hconst]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
  have hpull : ∑ k : Fin K, (M : ℝ) * (Real.sqrt Real.pi / 2 * ρ k) =
      ((M : ℝ) * (Real.sqrt Real.pi / 2)) * ∑ k : Fin K, ρ k := by
    simp_rw [← mul_assoc, ← Finset.mul_sum]
  rw [hpull]
  ring

/-- Exact finite-`M` variance `Var(d_M) = ((4 - π) / 4) M ∑_{k=1}^K ρ_k²`
(`bare_jrnl_comsoc.tex` eq. `(27)`). -/
theorem variance_coherentAmplitudeSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (M : ℕ) {ρ : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    ProbabilityTheory.variance (coherentAmplitudeSum M X) P =
      ((4 - Real.pi) / 4) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2 := by
  have hEq : coherentAmplitudeSum M X =
      ∑ km ∈ (Finset.univ : Finset (Fin K × Fin M)), fun ω ↦ X ω km.1 km.2 := by
    ext ω
    simp only [coherentAmplitudeSum_def, Finset.sum_apply, Fintype.sum_prod_type]
  rw [hEq, ProbabilityTheory.IndepFun.variance_sum
    (fun km _ ↦ memLp_two_of_hasLaw_rayleigh (hX.1 km.1 km.2))
    (fun km₁ _ km₂ _ hne ↦ hX.2.indepFun hne)]
  have hterm : ∀ km ∈ (Finset.univ : Finset (Fin K × Fin M)),
      ProbabilityTheory.variance (fun ω ↦ X ω km.1 km.2) P =
        ((4 - Real.pi) / 4) * ρ km.1 ^ 2 := fun km _ ↦
    variance_of_hasLaw_rayleigh (hρ km.1) (hX.1 km.1 km.2)
  rw [Finset.sum_congr rfl hterm, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Exact finite-`M` second moment
`𝔼[d_M²] = (π M² (∑_{k=1}^K ρ_k)² + (4 - π) M ∑_{k=1}^K ρ_k²) / 4`
(`bare_jrnl_comsoc.tex` eq. `(28)`). -/
theorem integral_sq_coherentAmplitudeSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (M : ℕ) {ρ : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P =
      (Real.pi * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 +
        (4 - Real.pi) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2) / 4 := by
  have hLp := memLp_coherentAmplitudeSum M hX
  have hvar := ProbabilityTheory.variance_eq_sub hLp
  simp only [Pi.pow_apply] at hvar
  rw [variance_coherentAmplitudeSum M hρ hX, integral_coherentAmplitudeSum M hρ hX] at hvar
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  calc
    ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P
    _ = ((4 - Real.pi) / 4) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2 +
          ((Real.sqrt Real.pi / 2) * (M : ℝ) * ∑ k : Fin K, ρ k) ^ 2 := by linarith
    _ = (Real.pi * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 +
          (4 - Real.pi) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2) / 4 := by
          calc
            ((4 - Real.pi) / 4) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2 +
                ((Real.sqrt Real.pi / 2) * (M : ℝ) * ∑ k : Fin K, ρ k) ^ 2
            _ = ((4 - Real.pi) / 4) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2 +
                  (Real.sqrt Real.pi ^ 2 / 4) * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 := by
                  ring
            _ = ((4 - Real.pi) / 4) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2 +
                  (Real.pi / 4) * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 := by
                  rw [hsqpi]
            _ = (Real.pi * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 +
                  (4 - Real.pi) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2) / 4 := by
                  ring

end CoherentAmplitudeSumMoments

/-! ### 4. Lemma 2 Closed-Form Formula, Finite-`M` Strict Jensen Bound, and `M → ∞` Limit -/

section Lemma2FormulaAndAsymptotics

/-- Closed-form ergodic rate expression `(25)` in **Lemma 2** of `bare_jrnl_comsoc.tex`:
`(N / (N + N_CP)) * log₂(1 + ((π M² (∑ ρ_k)² + (4 - π) M ∑ ρ_k²) P) / (4 N Γ σ²))`. -/
noncomputable def lemma2ClosedFormRate {K : ℕ} (N Ncp M : ℕ) (P Γ σSq : ℝ)
    (ρ : Fin K → ℝ) : ℝ :=
  ((N : ℝ) / (N + Ncp : ℝ)) *
    Real.logb 2
      (1 + ((Real.pi * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 +
        (4 - Real.pi) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2) * P) /
        (4 * (N : ℝ) * Γ * σSq))

theorem lemma2ClosedFormRate_def {K : ℕ} (N Ncp M : ℕ) (P Γ σSq : ℝ) (ρ : Fin K → ℝ) :
    lemma2ClosedFormRate N Ncp M P Γ σSq ρ =
      ((N : ℝ) / (N + Ncp : ℝ)) *
        Real.logb 2
          (1 + ((Real.pi * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 +
            (4 - Real.pi) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2) * P) /
            (4 * (N : ℝ) * Γ * σSq)) := by
  rfl

/-- Substitution of `𝔼[d_M²]` into `instFlatRate N Ncp P Γ σSq (√𝔼[d_M²])` yields
`lemma2ClosedFormRate N Ncp M P Γ σSq ρ` (`bare_jrnl_comsoc.tex` eq. `(28)`). -/
theorem instFlatRate_sqrt_integral_sq_eq_lemma2ClosedFormRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (N Ncp M : ℕ) (Ptx Γ σSq : ℝ)
    {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k) {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    instFlatRate N Ncp Ptx Γ σSq
        (Real.sqrt (∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P)) =
      lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ := by
  have hsq_nonneg : 0 ≤ ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  rw [instFlatRate_def, Real.sq_sqrt hsq_nonneg, integral_sq_coherentAmplitudeSum M hρ hX,
    lemma2ClosedFormRate_def]
  congr 2
  ring

/-- The instantaneous flat-channel rate `ω ↦ instFlatRate N Ncp Ptx Γ σSq (d_M ω)` is integrable
under `IndependentRayleighMagnitudes` (`Ptx ≥ 0`, `Γ > 0`, `σSq > 0`). -/
theorem integrable_instFlatRate_coherentAmplitudeSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (N Ncp M : ℕ)
    {Ptx Γ σSq : ℝ} (hPtx : 0 ≤ Ptx) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    {ρ : Fin K → ℝ} {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    Integrable (fun ω ↦ instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M X ω)) P := by
  have hLp := memLp_coherentAmplitudeSum M hX
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M X ω)) P := by
    have harg : Measurable (fun d : ℝ ↦ 1 + d ^ 2 * Ptx / ((N : ℝ) * Γ * σSq)) := by fun_prop
    have hfn : Measurable (fun d : ℝ ↦ instFlatRate N Ncp Ptx Γ σSq d) :=
      measurable_const.mul ((Real.measurable_log.comp harg).div_const _)
    exact (hfn.comp_aemeasurable hLp.aemeasurable).aestronglyMeasurable
  set C : ℝ := ((N : ℝ) / (N + Ncp : ℝ)) * (Ptx / ((N : ℝ) * Γ * σSq * Real.log 2))
  refine (hLp.integrable_sq.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (instFlatRate_nonneg N Ncp hPtx hΓ hσ _)]
  simp only [instFlatRate_def, Real.logb, C]
  set u : ℝ := coherentAmplitudeSum M X ω ^ 2 * Ptx / ((N : ℝ) * Γ * σSq)
  have hu : 0 ≤ u := by positivity
  have hlog : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hfac : 0 ≤ (N : ℝ) / (N + Ncp : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : ((N : ℝ) / (N + Ncp : ℝ)) * (Real.log (1 + u) / Real.log 2) ≤
      ((N : ℝ) / (N + Ncp : ℝ)) * (u / Real.log 2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hlog2.le) hfac
  have halg : ((N : ℝ) / (N + Ncp : ℝ)) * (u / Real.log 2) =
      ((N : ℝ) / (N + Ncp : ℝ)) * (Ptx / ((N : ℝ) * Γ * σSq * Real.log 2)) *
        coherentAmplitudeSum M X ω ^ 2 := by
    dsimp [u]
    ring
  linarith

private lemma log_one_add_le_tangent {u u₀ : ℝ} (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) :
    Real.log (1 + u) ≤ Real.log (1 + u₀) + (u - u₀) / (1 + u₀) := by
  have h1 : 0 < 1 + u := by linarith
  have h0 : 0 < 1 + u₀ := by linarith
  have hdiv : Real.log (1 + u) - Real.log (1 + u₀) = Real.log ((1 + u) / (1 + u₀)) :=
    (Real.log_div h1.ne' h0.ne').symm
  have hle := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  have halg : (1 + u) / (1 + u₀) - 1 = (u - u₀) / (1 + u₀) := by
    field_simp [h0.ne']
    ring
  linarith

private lemma log_one_add_lt_tangent {u u₀ : ℝ} (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) (hne : u ≠ u₀) :
    Real.log (1 + u) < Real.log (1 + u₀) + (u - u₀) / (1 + u₀) := by
  have h1 : 0 < 1 + u := by linarith
  have h0 : 0 < 1 + u₀ := by linarith
  have hdiv : Real.log (1 + u) - Real.log (1 + u₀) = Real.log ((1 + u) / (1 + u₀)) :=
    (Real.log_div h1.ne' h0.ne').symm
  have hratio_ne : (1 + u) / (1 + u₀) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq h0.ne'] at h
    exact hne (by linarith)
  have hlt := Real.log_lt_sub_one_of_pos (div_pos h1 h0) hratio_ne
  have halg : (1 + u) / (1 + u₀) - 1 = (u - u₀) / (1 + u₀) := by
    field_simp [h0.ne']
    ring
  linarith

/-- Non-strict Jensen upper bound for all `M`:
`𝔼[instFlatRate N Ncp Ptx Γ σSq d_M] ≤ lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ`. -/
theorem integral_instFlatRate_le_lemma2ClosedFormRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (N Ncp M : ℕ)
    {Ptx Γ σSq : ℝ} (hPtx : 0 ≤ Ptx) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k) {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    (∫ ω, instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M X ω) ∂P) ≤
      lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ := by
  rw [← instFlatRate_sqrt_integral_sq_eq_lemma2ClosedFormRate N Ncp M Ptx Γ σSq hρ hX]
  have hsq_nonneg : 0 ≤ ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  rw [instFlatRate_def, Real.sq_sqrt hsq_nonneg]
  set c : ℝ := Ptx / ((N : ℝ) * Γ * σSq)
  have hc : 0 ≤ c := by positivity
  set u₀ : ℝ := c * ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P
  have hu₀ : 0 ≤ u₀ := mul_nonneg hc hsq_nonneg
  have hLp := memLp_coherentAmplitudeSum M hX
  have hY_int : Integrable (fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2) P :=
    hLp.integrable_sq.const_mul c
  have hY_mean : ∫ ω, c * coherentAmplitudeSum M X ω ^ 2 ∂P = u₀ := by
    rw [integral_const_mul]
  have hnum_int : Integrable (fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2 - u₀) P :=
    hY_int.sub (integrable_const _)
  have htan_int : Integrable
      (fun ω ↦ Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀)) P :=
    (integrable_const _).add (hnum_int.div_const _)
  have htan_eval :
      (∫ ω, (Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀)) ∂P) =
        Real.log (1 + u₀) := by
    rw [integral_add (f := fun _ : Ω ↦ Real.log (1 + u₀))
      (g := fun ω ↦ (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀))
      (integrable_const _) (hnum_int.div_const _),
      integral_const, probReal_univ, one_smul, integral_div,
      integral_sub (f := fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2) (g := fun _ : Ω ↦ u₀)
        hY_int (integrable_const _),
      hY_mean, integral_const, probReal_univ, one_smul]
    ring
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2)) P := by
    have hmeas_log : AEMeasurable (fun ω ↦ Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2)) P :=
      (Real.measurable_log.comp (by fun_prop : Measurable fun y : ℝ ↦ 1 + c * y)).comp_aemeasurable
        (hLp.aemeasurable.pow_const 2)
    refine hY_int.mono' hmeas_log.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hu : 0 ≤ c * coherentAmplitudeSum M X ω ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c * coherentAmplitudeSum M X ω ^ 2)
    linarith
  have hlog_le :
      (∫ ω, Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) ∂P) ≤ Real.log (1 + u₀) := by
    calc
      ∫ ω, Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) ∂P
      _ ≤ ∫ ω, (Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀)) ∂P :=
            integral_mono (f := fun ω ↦ Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2))
              (g := fun ω ↦
                Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀))
              hlog_int htan_int fun ω ↦ log_one_add_le_tangent (by positivity) hu₀
      _ = Real.log (1 + u₀) := htan_eval
  have hfac : 0 ≤ ((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2 := by
    have := Real.log_pos one_lt_two
    positivity
  have hrewrite_lhs :
      (∫ ω, instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M X ω) ∂P) =
        (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) *
          ∫ ω, Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) ∂P := by
    have harg : ∀ ω, ((N : ℝ) / (N + Ncp : ℝ)) *
        Real.logb 2 (1 + coherentAmplitudeSum M X ω ^ 2 * Ptx / ((N : ℝ) * Γ * σSq)) =
        (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) *
          Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) := fun ω ↦ by
      simp only [Real.logb]
      have h1 : 1 + coherentAmplitudeSum M X ω ^ 2 * Ptx / ((N : ℝ) * Γ * σSq) =
          1 + c * coherentAmplitudeSum M X ω ^ 2 := by dsimp [c]; ring
      rw [h1]
      ring
    simp only [instFlatRate_def]
    rw [integral_congr_ae (Filter.Eventually.of_forall harg)]
    exact integral_const_mul (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) _
  have hrewrite_rhs :
      ((N : ℝ) / (N + Ncp : ℝ)) *
          Real.logb 2 (1 + (∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P) * Ptx / ((N : ℝ) * Γ * σSq)) =
        (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) * Real.log (1 + u₀) := by
    simp only [Real.logb]
    have harg : 1 + (∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P) * Ptx / ((N : ℝ) * Γ * σSq) =
        1 + u₀ := by dsimp [u₀, c]; ring
    rw [harg]
    ring
  rw [hrewrite_lhs, hrewrite_rhs]
  exact mul_le_mul_of_nonneg_left hlog_le hfac

/-- **Finite-`M` strict Jensen upper bound**: for every finite `M ≥ 1` (`K ≥ 1`, `N ≥ 1`, `Ptx > 0`,
`Γ > 0`, `σSq > 0`, `ρ_k > 0`), `Var(d_M) > 0`, so strict concavity of `log₂(1 + ·)` yields the
strict inequality `𝔼[R_M] < R_Lemma2(M)`. -/
theorem integral_instFlatRate_lt_lemma2ClosedFormRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (Ncp M : ℕ) (hM : 1 ≤ M) {Ptx Γ σSq : ℝ} (hPtx : 0 < Ptx) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k) {X : Ω → Fin K → Fin M → ℝ}
    (hX : IndependentRayleighMagnitudes P ρ X) :
    (∫ ω, instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M X ω) ∂P) <
      lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ := by
  rw [← instFlatRate_sqrt_integral_sq_eq_lemma2ClosedFormRate N Ncp M Ptx Γ σSq hρ hX]
  have hsq_nonneg : 0 ≤ ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  rw [instFlatRate_def, Real.sq_sqrt hsq_nonneg]
  set c : ℝ := Ptx / ((N : ℝ) * Γ * σSq)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < c := by positivity
  set u₀ : ℝ := c * ∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P
  have hu₀ : 0 ≤ u₀ := mul_nonneg hc.le hsq_nonneg
  have hLp := memLp_coherentAmplitudeSum M hX
  have hY_int : Integrable (fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2) P :=
    hLp.integrable_sq.const_mul c
  have hY_mean : ∫ ω, c * coherentAmplitudeSum M X ω ^ 2 ∂P = u₀ := by
    rw [integral_const_mul]
  have hnum_int : Integrable (fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2 - u₀) P :=
    hY_int.sub (integrable_const _)
  have htan_int : Integrable
      (fun ω ↦ Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀)) P :=
    (integrable_const _).add (hnum_int.div_const _)
  have htan_eval :
      (∫ ω, (Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀)) ∂P) =
        Real.log (1 + u₀) := by
    rw [integral_add (f := fun _ : Ω ↦ Real.log (1 + u₀))
      (g := fun ω ↦ (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀))
      (integrable_const _) (hnum_int.div_const _),
      integral_const, probReal_univ, one_smul, integral_div,
      integral_sub (f := fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2) (g := fun _ : Ω ↦ u₀)
        hY_int (integrable_const _),
      hY_mean, integral_const, probReal_univ, one_smul]
    ring
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2)) P := by
    have hmeas_log : AEMeasurable (fun ω ↦ Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2)) P :=
      (Real.measurable_log.comp (by fun_prop : Measurable fun y : ℝ ↦ 1 + c * y)).comp_aemeasurable
        (hLp.aemeasurable.pow_const 2)
    refine hY_int.mono' hmeas_log.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hu : 0 ≤ c * coherentAmplitudeSum M X ω ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c * coherentAmplitudeSum M X ω ^ 2)
    linarith
  set diff : Ω → ℝ := fun ω ↦
    (Real.log (1 + u₀) + (c * coherentAmplitudeSum M X ω ^ 2 - u₀) / (1 + u₀)) -
      Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2)
  have hdiff_nonneg : 0 ≤ diff := fun ω ↦
    sub_nonneg.mpr (log_one_add_le_tangent (by positivity) hu₀)
  have hdiff_int : Integrable diff P := htan_int.sub hlog_int
  have hnot_ae_eq : ¬ ((fun ω ↦ c * coherentAmplitudeSum M X ω ^ 2) =ᵐ[P] fun _ ↦ u₀) := by
    intro hae
    have hae_pos : ∀ᵐ ω ∂P, 0 < coherentAmplitudeSum M X ω := by
      have hall : ∀ km : Fin K × Fin M, ∀ᵐ ω ∂P, 0 < X ω km.1 km.2 := fun km ↦
        ((hX.1 km.1 km.2).ae_iff (by measurability : Measurable (fun x : ℝ ↦ 0 < x))).2
          (ProbabilityTheory.ae_pos_rayleighMeasure
            (div_pos (hρ km.1) (Real.sqrt_pos.2 two_pos)))
      filter_upwards [ae_all_iff.2 hall] with ω hω
      simp only [coherentAmplitudeSum_def]
      refine Finset.sum_pos (fun k _ ↦ Finset.sum_pos (fun m _ ↦ hω (k, m)) ?_) ?_
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    have hae_d : coherentAmplitudeSum M X =ᵐ[P] fun _ ↦ Real.sqrt (u₀ / c) := by
      filter_upwards [hae, hae_pos] with ω hω hpos
      have hsq : coherentAmplitudeSum M X ω ^ 2 = u₀ / c := by
        rw [eq_div_iff hc.ne', mul_comm]
        exact hω
      rw [← hsq, Real.sqrt_sq hpos.le]
    have hvar_zero : ProbabilityTheory.variance (coherentAmplitudeSum M X) P = 0 := by
      rw [ProbabilityTheory.variance_congr hae_d]
      have hsub := ProbabilityTheory.variance_sub_const
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ Real.sqrt (u₀ / c)) P)
        (Real.sqrt (u₀ / c))
      simp only [sub_self] at hsub
      change ProbabilityTheory.variance (0 : Ω → ℝ) P = _ at hsub
      rw [ProbabilityTheory.variance_zero] at hsub
      exact hsub.symm
    have hvar_pos : 0 < ProbabilityTheory.variance (coherentAmplitudeSum M X) P := by
      rw [variance_coherentAmplitudeSum M hρ hX]
      have hpi4 : 0 < 4 - Real.pi := by linarith [Real.pi_lt_four]
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_pos : 0 < ∑ k : Fin K, ρ k ^ 2 :=
        Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hρ k))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      positivity
    linarith
  have hsupp_pos : 0 < P (Function.support diff) := by
    by_contra hzero
    have hzero_eq : P (Function.support diff) = 0 := eq_bot_iff.mpr (not_lt.mp hzero)
    have hae_zero : ∀ᵐ ω ∂P, diff ω = 0 := by
      rw [ae_iff]
      convert hzero_eq using 2
      ext ω
      simp [Function.mem_support]
    apply hnot_ae_eq
    filter_upwards [hae_zero] with ω hω
    by_contra hne
    have hlt := log_one_add_lt_tangent (u := c * coherentAmplitudeSum M X ω ^ 2)
      (by positivity) hu₀ hne
    dsimp [diff] at hω
    linarith
  have hdiff_pos : 0 < ∫ ω, diff ω ∂P :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int).2 hsupp_pos
  have hlog_lt :
      (∫ ω, Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) ∂P) < Real.log (1 + u₀) := by
    have heq : (∫ ω, diff ω ∂P) =
        Real.log (1 + u₀) - ∫ ω, Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) ∂P := by
      rw [integral_sub htan_int hlog_int, htan_eval]
    linarith
  have hfac : 0 < ((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2 := by
    have := Real.log_pos one_lt_two
    positivity
  have hrewrite_lhs :
      (∫ ω, instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M X ω) ∂P) =
        (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) *
          ∫ ω, Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) ∂P := by
    have harg : ∀ ω, ((N : ℝ) / (N + Ncp : ℝ)) *
        Real.logb 2 (1 + coherentAmplitudeSum M X ω ^ 2 * Ptx / ((N : ℝ) * Γ * σSq)) =
        (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) *
          Real.log (1 + c * coherentAmplitudeSum M X ω ^ 2) := fun ω ↦ by
      simp only [Real.logb]
      have h1 : 1 + coherentAmplitudeSum M X ω ^ 2 * Ptx / ((N : ℝ) * Γ * σSq) =
          1 + c * coherentAmplitudeSum M X ω ^ 2 := by dsimp [c]; ring
      rw [h1]
      ring
    simp only [instFlatRate_def]
    rw [integral_congr_ae (Filter.Eventually.of_forall harg)]
    exact integral_const_mul (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) _
  have hrewrite_rhs :
      ((N : ℝ) / (N + Ncp : ℝ)) *
          Real.logb 2 (1 + (∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P) * Ptx / ((N : ℝ) * Γ * σSq)) =
        (((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2) * Real.log (1 + u₀) := by
    simp only [Real.logb]
    have harg : 1 + (∫ ω, coherentAmplitudeSum M X ω ^ 2 ∂P) * Ptx / ((N : ℝ) * Γ * σSq) =
        1 + u₀ := by dsimp [u₀, c]; ring
    rw [harg]
    ring
  rw [hrewrite_lhs, hrewrite_rhs]
  exact mul_lt_mul_of_pos_left hlog_lt hfac

private lemma log_one_add_sq_div_tendsto_zero :
    Filter.Tendsto (fun M : ℕ ↦ Real.log (1 + (M : ℝ) ^ 2) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  have hsqrt_bound : ∀ u : ℝ, 0 ≤ u → Real.log (1 + u) ≤ 2 * Real.sqrt (1 + u) := by
    intro u hu
    have h1 : 0 < 1 + u := by linarith
    have hexp1 : Real.sqrt (1 + u) ≤ Real.exp (Real.sqrt (1 + u)) := by
      linarith [Real.add_one_le_exp (Real.sqrt (1 + u))]
    have hexp2 : 1 + u ≤ Real.exp (2 * Real.sqrt (1 + u)) := by
      calc
        1 + u = Real.sqrt (1 + u) * Real.sqrt (1 + u) := (Real.mul_self_sqrt h1.le).symm
        _ ≤ Real.exp (Real.sqrt (1 + u)) * Real.exp (Real.sqrt (1 + u)) :=
              mul_self_le_mul_self (Real.sqrt_nonneg _) hexp1
        _ = Real.exp (2 * Real.sqrt (1 + u)) := by
              rw [← Real.exp_add]
              congr 1
              ring
    calc
      Real.log (1 + u) ≤ Real.log (Real.exp (2 * Real.sqrt (1 + u))) :=
            Real.log_le_log h1 hexp2
      _ = 2 * Real.sqrt (1 + u) := Real.log_exp _
  have hiter_bound : ∀ M : ℕ, 1 ≤ M →
      Real.log (1 + (M : ℝ) ^ 2) / (M : ℝ) ≤ 4 * Real.sqrt 2 / Real.sqrt (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have h1 : 0 < 1 + (M : ℝ) ^ 2 := by positivity
    have hlog_twice : Real.log (1 + (M : ℝ) ^ 2) ≤
        4 * Real.sqrt (Real.sqrt (1 + (M : ℝ) ^ 2)) := by
      have hsq : Real.log (1 + (M : ℝ) ^ 2) = 2 * Real.log (Real.sqrt (1 + (M : ℝ) ^ 2)) := by
        calc
          Real.log (1 + (M : ℝ) ^ 2)
          _ = Real.log (Real.sqrt (1 + (M : ℝ) ^ 2) ^ (2 : ℕ)) := by
                rw [Real.sq_sqrt h1.le]
          _ = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (1 + (M : ℝ) ^ 2)) :=
                Real.log_pow (Real.sqrt (1 + (M : ℝ) ^ 2)) 2
          _ = 2 * Real.log (Real.sqrt (1 + (M : ℝ) ^ 2)) := by norm_num
      have hstep := hsqrt_bound (Real.sqrt (1 + (M : ℝ) ^ 2) - 1) (by
        rw [sub_nonneg, Real.le_sqrt zero_le_one h1.le]
        nlinarith)
      have hadd : 1 + (Real.sqrt (1 + (M : ℝ) ^ 2) - 1) = Real.sqrt (1 + (M : ℝ) ^ 2) := by ring
      rw [hadd] at hstep
      linarith
    have hinner_le : Real.sqrt (1 + (M : ℝ) ^ 2) ≤ 2 * (M : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    have houter_le : Real.sqrt (Real.sqrt (1 + (M : ℝ) ^ 2)) ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hinner_le
    have hnum_le : Real.log (1 + (M : ℝ) ^ 2) ≤ 4 * (Real.sqrt 2 * Real.sqrt (M : ℝ)) :=
      hlog_twice.trans (mul_le_mul_of_nonneg_left houter_le (by norm_num))
    calc
      Real.log (1 + (M : ℝ) ^ 2) / (M : ℝ)
      _ ≤ (4 * (Real.sqrt 2 * Real.sqrt (M : ℝ))) / (M : ℝ) :=
            div_le_div_of_nonneg_right hnum_le hMpos.le
      _ = 4 * Real.sqrt 2 / Real.sqrt (M : ℝ) := by
            have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
              Real.mul_self_sqrt hMpos.le
            have hrtne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.2 hMpos).ne'
            calc
              (4 * (Real.sqrt 2 * Real.sqrt (M : ℝ))) / (M : ℝ)
              _ = (4 * Real.sqrt 2 * Real.sqrt (M : ℝ)) /
                    (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by rw [hsqM]; ring
              _ = 4 * Real.sqrt 2 / Real.sqrt (M : ℝ) := by field_simp [hrtne]
  have hupper : Filter.Tendsto (fun M : ℕ ↦ 4 * Real.sqrt 2 / Real.sqrt (M : ℝ))
      Filter.atTop (nhds 0) := by
    have hrt : Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun M ↦ div_nonneg
      (Real.log_nonneg (by nlinarith [sq_nonneg (M : ℝ)])) (Nat.cast_nonneg M)
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact hiter_bound M hM

private lemma good_event_log_ratio_le {c m μ v δ z : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hμ : 0 < μ) (hv : 0 < v) (hδ : 0 < δ) (hδ_lt : δ < μ)
    (hv_le : v / m ≤ δ) (hz : |z| < δ) :
    Real.log (1 + c * m ^ 2 * (μ ^ 2 + v / m)) - Real.log (1 + c * m ^ 2 * (μ + z) ^ 2) ≤
      Real.log ((μ ^ 2 + δ) / (μ - δ) ^ 2) := by
  have hsub_pos : 0 < μ - δ := sub_pos.mpr hδ_lt
  have hlow : μ - δ ≤ μ + z := by linarith [(abs_lt.mp hz).1]
  have hden_pos : 0 < c * m ^ 2 * (μ - δ) ^ 2 := by positivity
  have hnum_ge : c * m ^ 2 * (μ - δ) ^ 2 ≤ c * m ^ 2 * (μ + z) ^ 2 := by gcongr
  have hnum_le : c * m ^ 2 * (μ ^ 2 + v / m) ≤ c * m ^ 2 * (μ ^ 2 + δ) := by gcongr
  have hA_le_B : c * m ^ 2 * (μ - δ) ^ 2 ≤ c * m ^ 2 * (μ ^ 2 + δ) := by
    gcongr
    nlinarith
  have hB_pos : 0 < c * m ^ 2 * (μ ^ 2 + δ) := lt_of_lt_of_le hden_pos hA_le_B
  have h1_pos : 0 < 1 + c * m ^ 2 * (μ ^ 2 + v / m) := by positivity
  have h2_pos : 0 < 1 + c * m ^ 2 * (μ + z) ^ 2 := by positivity
  have hratio :
      (1 + c * m ^ 2 * (μ ^ 2 + v / m)) / (1 + c * m ^ 2 * (μ + z) ^ 2) ≤
        (μ ^ 2 + δ) / (μ - δ) ^ 2 := by
    calc
      (1 + c * m ^ 2 * (μ ^ 2 + v / m)) / (1 + c * m ^ 2 * (μ + z) ^ 2)
      _ ≤ (1 + c * m ^ 2 * (μ ^ 2 + δ)) / (1 + c * m ^ 2 * (μ - δ) ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ ≤ (c * m ^ 2 * (μ ^ 2 + δ)) / (c * m ^ 2 * (μ - δ) ^ 2) := by
            rw [div_le_div_iff₀ (by linarith) hden_pos]
            nlinarith
      _ = (μ ^ 2 + δ) / (μ - δ) ^ 2 := by
            field_simp [hc.ne', hm.ne', hsub_pos.ne']
  rw [← Real.log_div h1_pos.ne' h2_pos.ne']
  exact Real.log_le_log (div_pos h1_pos h2_pos) hratio

private lemma log_bound_two_factors {c m μ v : ℝ} (hc : 0 < c) (hm : 1 ≤ m)
    (hμ : 0 < μ) (hv : 0 < v) :
    Real.log (1 + c * m ^ 2 * (μ ^ 2 + v / m)) ≤
      Real.log (1 + c * (μ ^ 2 + v)) + Real.log (1 + m ^ 2) := by
  have hm_pos : 0 < m := by linarith
  have hv_le : v / m ≤ v := div_le_self hv.le hm
  have hcm : 0 ≤ c * m ^ 2 := by positivity
  have h1 : c * m ^ 2 * (μ ^ 2 + v / m) ≤ c * (μ ^ 2 + v) * m ^ 2 := by
    nlinarith [hcm]
  have hprod : 1 + c * m ^ 2 * (μ ^ 2 + v / m) ≤ (1 + c * (μ ^ 2 + v)) * (1 + m ^ 2) := by
    nlinarith [sq_nonneg m]
  calc
    Real.log (1 + c * m ^ 2 * (μ ^ 2 + v / m))
    _ ≤ Real.log ((1 + c * (μ ^ 2 + v)) * (1 + m ^ 2)) :=
          Real.log_le_log (by positivity) hprod
    _ = Real.log (1 + c * (μ ^ 2 + v)) + Real.log (1 + m ^ 2) :=
          Real.log_mul (by positivity) (by positivity)

/-- **Asymptotic `M → ∞` convergence in Lemma 2** (`bare_jrnl_comsoc.tex` eqs. `(25)`, `(28)`,
lines 273, 286–288): as the number of elements `M` per RIS grows without bound, the difference
between the true ergodic achievable rate `𝔼[instFlatRate N Ncp Ptx Γ σSq d_M]` and the
closed-form formula `lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ` converges to `0`. -/
theorem tendsto_integral_instFlatRate_sub_lemma2ClosedFormRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (Ncp : ℕ)
    {Ptx Γ σSq : ℝ} (hPtx : 0 ≤ Ptx) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (X : (M : ℕ) → Ω → Fin K → Fin M → ℝ)
    (hX : ∀ M : ℕ, IndependentRayleighMagnitudes P ρ (X M)) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (∫ ω, instFlatRate N Ncp Ptx Γ σSq (coherentAmplitudeSum M (X M) ω) ∂P) -
          lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ)
      Filter.atTop (nhds 0) := by
  rcases hPtx.eq_or_lt with rfl | hPtx_pos
  · have hzero : (fun M : ℕ ↦
        (∫ ω, instFlatRate N Ncp 0 Γ σSq (coherentAmplitudeSum M (X M) ω) ∂P) -
          lemma2ClosedFormRate N Ncp M 0 Γ σSq ρ) = fun _ ↦ 0 := by
      ext M
      simp [instFlatRate_def, lemma2ClosedFormRate_def]
    rw [hzero]
    exact tendsto_const_nhds
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := Ptx / ((N : ℝ) * Γ * σSq)
  have hc : 0 < c := by dsimp [c]; positivity
  let α : ℝ := ((N : ℝ) / (N + Ncp : ℝ)) / Real.log 2
  have hα : 0 < α := by dsimp [α]; positivity
  let μ : ℝ := (Real.sqrt Real.pi / 2) * ∑ k : Fin K, ρ k
  have hμ : 0 < μ := by
    have hsum : 0 < ∑ k : Fin K, ρ k :=
      Finset.sum_pos (fun k _ ↦ hρ k) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    dsimp [μ]
    positivity
  let v : ℝ := ((4 - Real.pi) / 4) * ∑ k : Fin K, ρ k ^ 2
  have hv : 0 < v := by
    have hpi4 : 0 < 4 - Real.pi := by linarith [Real.pi_lt_four]
    have hsum : 0 < ∑ k : Fin K, ρ k ^ 2 :=
      Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hρ k))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    dsimp [v]
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := ε / α
  have hε₀ : 0 < ε₀ := div_pos hε hα
  have hcont_ratio : ContinuousAt (fun δ : ℝ ↦ Real.log ((μ ^ 2 + δ) / (μ - δ) ^ 2)) 0 := by
    refine Real.continuousAt_log ?_ |>.comp ?_
    · simp [hμ.ne']
    · exact (continuous_const.add continuous_id').continuousAt.div
        ((continuous_const.sub continuous_id').pow 2).continuousAt (by simp [hμ.ne'])
  have hval0 : Real.log ((μ ^ 2 + 0) / (μ - 0) ^ 2) = 0 := by
    simp [hμ.ne']
  rw [Metric.continuousAt_iff] at hcont_ratio
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_ratio (ε₀ / 2) (by linarith)
  let δ : ℝ := min (μ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_μ : δ < μ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_small : Real.log ((μ ^ 2 + δ) / (μ - δ) ^ 2) ≤ ε₀ / 2 := by
    have hdist : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith [min_le_right (μ / 2) (δ₁ / 2)]
    have h := hδ₁ hdist
    rw [hval0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  let C₀ : ℝ := c * (μ ^ 2 + v)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have htail_lim : Filter.Tendsto
      (fun M : ℕ ↦ (Real.log (1 + C₀) + Real.log (1 + (M : ℝ) ^ 2)) * (v / (δ ^ 2 * (M : ℝ))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ ↦ Real.log (1 + C₀) * (v / δ ^ 2) / (M : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto
        (fun M : ℕ ↦ (v / δ ^ 2) * (Real.log (1 + (M : ℝ) ^ 2) / (M : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul log_one_add_sq_div_tendsto_zero
    have heq : (fun M : ℕ ↦
        (Real.log (1 + C₀) + Real.log (1 + (M : ℝ) ^ 2)) * (v / (δ ^ 2 * (M : ℝ)))) =
        fun M : ℕ ↦ Real.log (1 + C₀) * (v / δ ^ 2) / (M : ℝ) +
          (v / δ ^ 2) * (Real.log (1 + (M : ℝ) ^ 2) / (M : ℝ)) := by
      ext M
      ring
    rw [heq]
    simpa using h1.add h2
  rw [Metric.tendsto_atTop] at htail_lim
  obtain ⟨M₁, hM₁⟩ := htail_lim (ε₀ / 2) (by linarith)
  refine ⟨max 1 (max M₁ (Nat.ceil (v / δ) + 1)), fun M hM ↦ ?_⟩
  have hM_ge1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_geM₁ : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_ge_ceil : Nat.ceil (v / δ) + 1 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
  have hv_div_M : v / (M : ℝ) ≤ δ := by
    have hceil : v / δ ≤ (M : ℝ) :=
      (Nat.le_ceil (v / δ)).trans (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ hMpos]
    rw [div_le_iff₀ hδ_pos] at hceil
    linarith
  have hjensen_upper := integral_instFlatRate_le_lemma2ClosedFormRate N Ncp M hPtx_pos.le hΓ hσ
    hρ (hX M)
  let dM : Ω → ℝ := coherentAmplitudeSum M (X M)
  let ZM : Ω → ℝ := fun ω ↦ (M : ℝ)⁻¹ * dM ω - μ
  have hLp_d : MemLp dM 2 P := memLp_coherentAmplitudeSum M (hX M)
  have hLp_Z : MemLp ZM 2 P := (hLp_d.const_mul (M : ℝ)⁻¹).sub (memLp_const μ)
  have hmean_Z : ∫ ω, ZM ω ∂P = 0 := by
    dsimp [ZM]
    rw [integral_sub (f := fun ω ↦ (M : ℝ)⁻¹ * dM ω) (g := fun _ : Ω ↦ μ)
      (hLp_d.integrable one_le_two |>.const_mul _) (integrable_const _),
      integral_const_mul, integral_coherentAmplitudeSum M hρ (hX M), integral_const,
      probReal_univ, one_smul]
    dsimp [μ]
    field_simp [hMpos.ne']
    ring
  have hvar_Z : ProbabilityTheory.variance ZM P = v / (M : ℝ) := by
    dsimp [ZM]
    rw [ProbabilityTheory.variance_sub_const (hLp_d.const_mul (M : ℝ)⁻¹).aestronglyMeasurable μ,
      ProbabilityTheory.variance_const_mul, variance_coherentAmplitudeSum M hρ (hX M)]
    dsimp [v]
    field_simp [hMpos.ne']
  let ZM' : Ω → ℝ := hLp_Z.aestronglyMeasurable.mk ZM
  have hZM_ae : ZM =ᵐ[P] ZM' := hLp_Z.aestronglyMeasurable.ae_eq_mk
  have hLp_Z' : MemLp ZM' 2 P := hLp_Z.ae_eq hZM_ae
  have hmean_Z' : ∫ ω, ZM' ω ∂P = 0 := (integral_congr_ae hZM_ae).symm.trans hmean_Z
  have hvar_Z' : ProbabilityTheory.variance ZM' P = v / (M : ℝ) :=
    (ProbabilityTheory.variance_congr hZM_ae).symm.trans hvar_Z
  let fM : Ω → ℝ := fun ω ↦ Real.log (1 + c * (M : ℝ) ^ 2 * (μ + ZM' ω) ^ 2)
  let LM : ℝ := Real.log (1 + c * (M : ℝ) ^ 2 * (μ ^ 2 + v / (M : ℝ)))
  have hfM_ae_eq : (fun ω ↦ instFlatRate N Ncp Ptx Γ σSq (dM ω)) =ᵐ[P] fun ω ↦ α * fM ω := by
    filter_upwards [hZM_ae] with ω hω
    simp only [instFlatRate_def, Real.logb, fM, α, c]
    have hd : dM ω = (M : ℝ) * (μ + ZM' ω) := by
      rw [← hω]
      dsimp [ZM]
      field_simp [hMpos.ne']
      ring
    conv_lhs => rw [hd]
    have harg : 1 + ((M : ℝ) * (μ + ZM' ω)) ^ 2 * Ptx / ((N : ℝ) * Γ * σSq) =
        1 + Ptx / ((N : ℝ) * Γ * σSq) * (M : ℝ) ^ 2 * (μ + ZM' ω) ^ 2 := by
      ring
    rw [harg]
    ring
  have hLM_eq : lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ = α * LM := by
    simp only [lemma2ClosedFormRate_def, Real.logb, LM, α, c, μ, v]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
    have harg :
        1 + ((Real.pi * (M : ℝ) ^ 2 * (∑ k : Fin K, ρ k) ^ 2 +
          (4 - Real.pi) * (M : ℝ) * ∑ k : Fin K, ρ k ^ 2) * Ptx) /
          (4 * (N : ℝ) * Γ * σSq) =
        1 + Ptx / ((N : ℝ) * Γ * σSq) * (M : ℝ) ^ 2 *
          (((Real.sqrt Real.pi / 2) * ∑ k : Fin K, ρ k) ^ 2 +
            ((4 - Real.pi) / 4) * (∑ k : Fin K, ρ k ^ 2) / (M : ℝ)) := by
      have h1 : ((Real.sqrt Real.pi / 2) * ∑ k : Fin K, ρ k) ^ 2 =
          (Real.pi / 4) * (∑ k : Fin K, ρ k) ^ 2 := by
        rw [mul_pow, div_pow, hsqpi]
        ring
      rw [h1]
      field_simp [hMpos.ne', hNpos.ne', hΓ.ne', hσ.ne']
    rw [harg]
    ring
  have hfM_int : Integrable fM P := by
    have h1 := integrable_instFlatRate_coherentAmplitudeSum N Ncp M hPtx_pos.le hΓ hσ (hX M)
    have h2 : Integrable (fun ω ↦ α * fM ω) P := h1.congr hfM_ae_eq
    simpa [inv_mul_cancel_left₀ hα.ne'] using h2.const_mul α⁻¹
  let A : Set Ω := {ω | |ZM' ω| < δ}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt hLp_Z.aestronglyMeasurable.measurable_mk.norm measurable_const
  have hpt : ∀ ω, LM - fM ω ≤
      A.indicator (fun _ ↦ ε₀ / 2) ω + Aᶜ.indicator (fun _ ↦ LM) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      exact (good_event_log_ratio_le hc hMpos hμ hv hδ_pos hδ_lt_μ hv_div_M hω).trans hδ_small
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add]
      have hf_nonneg : 0 ≤ fM ω := by
        change 0 ≤ Real.log (1 + c * (M : ℝ) ^ 2 * (μ + ZM' ω) ^ 2)
        refine Real.log_nonneg ?_
        have hpos : 0 ≤ c * (M : ℝ) ^ 2 * (μ + ZM' ω) ^ 2 := by positivity
        linarith
      linarith
  have hLM_nonneg : 0 ≤ LM := by
    change 0 ≤ Real.log (1 + c * (M : ℝ) ^ 2 * (μ ^ 2 + v / (M : ℝ)))
    refine Real.log_nonneg ?_
    have hpos : 0 ≤ c * (M : ℝ) ^ 2 * (μ ^ 2 + v / (M : ℝ)) := by positivity
    linarith
  have hLM_upper : LM ≤ Real.log (1 + C₀) + Real.log (1 + (M : ℝ) ^ 2) :=
    log_bound_two_factors hc hM_ge1_real hμ hv
  have hcheb : P.real Aᶜ ≤ v / (δ ^ 2 * (M : ℝ)) := by
    have hset : Aᶜ = {ω | δ ≤ |ZM' ω - ∫ ω', ZM' ω' ∂P|} := by
      ext ω
      simp [A, hmean_Z']
    rw [hset]
    have hmeas := ProbabilityTheory.meas_ge_le_variance_div_sq hLp_Z' hδ_pos
    rw [hvar_Z'] at hmeas
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
    rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
    simp only [Measure.real]
    calc
      (P {ω | δ ≤ |ZM' ω - ∫ ω', ZM' ω' ∂P|}).toReal
      _ ≤ (v / (M : ℝ)) / δ ^ 2 := htoReal
      _ = v / (δ ^ 2 * (M : ℝ)) := by ring
  have htail_small : LM * P.real Aᶜ < ε₀ / 2 := by
    have h1 := hM₁ M hM_geM₁
    have hlog_nonneg : 0 ≤ Real.log (1 + C₀) + Real.log (1 + (M : ℝ) ^ 2) :=
      add_nonneg (Real.log_nonneg (by linarith))
        (Real.log_nonneg (by nlinarith [sq_nonneg (M : ℝ)]))
    have hprod_nonneg :
        0 ≤ (Real.log (1 + C₀) + Real.log (1 + (M : ℝ) ^ 2)) * (v / (δ ^ 2 * (M : ℝ))) :=
      mul_nonneg hlog_nonneg (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nonneg] at h1
    exact (mul_le_mul hLM_upper hcheb measureReal_nonneg hlog_nonneg).trans_lt h1
  have hint_diff : LM - ∫ ω, fM ω ∂P < ε₀ := by
    have h_ind1 : Integrable (A.indicator (fun _ : Ω ↦ ε₀ / 2)) P :=
      (integrable_const _).indicator hA_meas
    have h_ind2 : Integrable (Aᶜ.indicator (fun _ : Ω ↦ LM)) P :=
      (integrable_const _).indicator hA_meas.compl
    have hPA_le : P.real A ≤ 1 := by
      simp only [Measure.real]
      calc
        (P A).toReal ≤ (P Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top P Set.univ) (measure_mono (Set.subset_univ A))
        _ = 1 := by simp
    have hle_sum : LM - ∫ ω, fM ω ∂P ≤ (ε₀ / 2) * 1 + LM * P.real Aᶜ := by
      calc
        LM - ∫ ω, fM ω ∂P
        _ = ∫ ω, (LM - fM ω) ∂P := by
              rw [integral_sub (f := fun _ : Ω ↦ LM) (g := fM) (integrable_const _) hfM_int,
                integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, (A.indicator (fun _ : Ω ↦ ε₀ / 2) ω + Aᶜ.indicator (fun _ : Ω ↦ LM) ω) ∂P :=
              integral_mono (f := fun ω ↦ LM - fM ω)
                (g := fun ω ↦ A.indicator (fun _ : Ω ↦ ε₀ / 2) ω + Aᶜ.indicator (fun _ : Ω ↦ LM) ω)
                ((integrable_const _).sub hfM_int) (h_ind1.add h_ind2) hpt
        _ = (ε₀ / 2) * P.real A + LM * P.real Aᶜ := by
              rw [integral_add (f := A.indicator (fun _ : Ω ↦ ε₀ / 2))
                (g := Aᶜ.indicator (fun _ : Ω ↦ LM)) h_ind1 h_ind2,
                integral_indicator_const _ hA_meas,
                integral_indicator_const _ hA_meas.compl, smul_eq_mul, smul_eq_mul,
                mul_comm (P.real A), mul_comm (P.real Aᶜ)]
        _ ≤ (ε₀ / 2) * 1 + LM * P.real Aᶜ := by
              gcongr
    linarith
  have hdiff_eq :
      (∫ ω, instFlatRate N Ncp Ptx Γ σSq (dM ω) ∂P) -
        lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ =
      α * ((∫ ω, fM ω ∂P) - LM) := by
    rw [integral_congr_ae hfM_ae_eq, integral_const_mul, hLM_eq]
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (sub_nonpos.mpr hjensen_upper), neg_sub]
  have hneg :
      lemma2ClosedFormRate N Ncp M Ptx Γ σSq ρ -
        (∫ ω, instFlatRate N Ncp Ptx Γ σSq (dM ω) ∂P) =
      α * (LM - ∫ ω, fM ω ∂P) := by
    linarith
  rw [hneg]
  calc
    α * (LM - ∫ ω, fM ω ∂P) < α * ε₀ := mul_lt_mul_of_pos_left hint_diff hα
    _ = ε := mul_div_cancel₀ ε hα.ne'

end Lemma2FormulaAndAsymptotics

end Papers.arxiv_2110_09291
