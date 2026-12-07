module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxHMellin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_10105.FundamentalSolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Fox H-Representation, Fourier Transform, Moments, and Errata for the Fundamental Solution

This module formalizes Proposition 5.3, Proposition 5.4(i), (iii), and (iv),
and the Section 5 formalization notes of Abadias, Alvarez, and Díaz
(`arXiv:2102.10105v2`, `main.tex`, lines 903, 980, 1001–1128) on a
finite-dimensional real inner product space `E`, proved under standard Lean axioms.

## Main Results

* `Papers.«arxiv-2102.10105».fundamentalSol_eq_foxHMellin`: Proposition 5.3 Mellin–Barnes Fox
  `H^{3,0}_{1,3}` representation of `\mathcal{G}^α_{n,h}(x)` away from `0` for `0 < α < 1`,
  `0 < h < 2 ^ ((1 - α)⁻¹)`, `1 ≤ n`, and any abscissa `σ > 0`.
* `Papers.«arxiv-2102.10105».fundamentalSol_pos_of_le_one` and
  `Papers.«arxiv-2102.10105».fundamentalSol_pos_of_finrank_le_one`: Proposition 5.4(i) direct
  series positivity for `0 < h ≤ 1` (globally on `E` when `Module.finrank ℝ E ≤ 1`).
* `Papers.«arxiv-2102.10105».pdeFourier_fundamentalSol_eq_integral` and
  `Papers.«arxiv-2102.10105».pdeFourier_fundamentalSol_eq_discreteMittagLeffler`:
  Proposition 5.4(iii) PDE Fourier transform as a Gamma–Mittag-Leffler integral for all `ξ : E`,
  and via `discreteMittagLeffler` on the convergent frequency ball `‖ξ‖ ^ 2 < h ^ (-α)`.
* `Papers.«arxiv-2102.10105».integrable_norm_sq_mul_fundamentalSol` and
  `Papers.«arxiv-2102.10105».integral_norm_sq_mul_fundamentalSol`: Proposition 5.4(iv) second
  moment `∫ ‖x‖² \mathcal{G}^α_{n,h}(x) dx = Γ(3) N h^α k^{α+1}(n - 1)`.

## Formalization Notes

* `Papers.«arxiv-2102.10105».erratum_fundamentalSol_diverges_large_step`: counterexample on
  `ℝ¹` at `h = 9, α = 1 / 2, n = 1` showing that the `fundamentalSol` series diverges
  everywhere when `h ≥ 2 ^ ((1 - α)⁻¹)`, refuting unconditioned `h > 0` claims in Theorem 5.1,
  Prop. 5.2, and Prop. 5.4(ii).
* `Papers.«arxiv-2102.10105».erratum_prop5_4_iii_large_freq`: counterexample on `ℝ¹` at
  `h = 1, α = 1 / 2, n = 1, ‖ξ‖² = 4` showing that `main.tex:1086` fails outside `‖ξ‖² < h^{-α}`.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology
open scoped RealInnerProductSpace Convolution ContDiff ENNReal NNReal

section FoxHAndProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Shared Subordination Product Measure and Algebra Helpers -/

private lemma integrable_subordinationWeight {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (_hn : 1 ≤ n) (σ : ℝ) (hσ : 0 ≤ σ) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        Real.scaledWright α (1 - α) p.1 p.2 * p.2 ^ σ)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 * p.2 ^ σ
  let Φ₀ : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
      (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0) * p.2 ^ σ
  have hΦ₀_meas : Measurable Φ₀ :=
    (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
      (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))).mul
      (measurable_snd.pow_const σ)
  have hae_s : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
      (ae_restrict_mem measurableSet_Ioi)
  have hΦ_meas : AEStronglyMeasurable Φ (μ₀.prod μ₀) := by
    refine hΦ₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae_s] with p hp
    simp [Φ, Φ₀, hp]
  rw [integrable_prod_iff hΦ_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hint := (Real.integrableOn_rpow_mul_scaledWright_one_sub hα0 hα1 hs0
      (γ := σ) (by linarith)).const_mul (Real.exp (-s / h) * s ^ (n - 1))
    exact IntegrableOn.congr_fun hint (fun t _ => by dsimp [Φ]; ring) measurableSet_Ioi
  · have hσ_gt : -1 < ((n - 1 : ℕ) : ℝ) + α * σ := by
      have hn1 : (0 : ℝ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    set C : ℝ := Real.Gamma (σ + 1) / Real.Gamma (α * σ + 1)
    have hint_s : IntegrableOn (fun s : ℝ =>
        C * (s ^ (((n - 1 : ℕ) : ℝ) + α * σ) * Real.exp (-h⁻¹ * s))) (Set.Ioi (0 : ℝ)) volume :=
      (Real.integrableOn_rpow_mul_exp_neg_mul hσ_gt (inv_pos.mpr hh)).const_mul C
    refine hint_s.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hcongr_norm : (∫ t : ℝ, ‖Φ (s, t)‖ ∂μ₀) =
        (Real.exp (-s / h) * s ^ (n - 1)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ σ * Real.scaledWright α (1 - α) s t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      have hnn : 0 ≤ Φ (s, t) := by
        dsimp [Φ]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
          (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le))
          (Real.rpow_nonneg ht0.le σ)
      rw [Real.norm_of_nonneg hnn]
      dsimp [Φ]; ring
    rw [hcongr_norm, Real.integral_rpow_mul_scaledWright_one_sub hα0 hα1 hs0 (by linarith)]
    dsimp only [C]
    rw [Real.rpow_add hs0, Real.rpow_natCast, show -s / h = -h⁻¹ * s by ring]
    ring

private lemma rpow_mul_exp_neg_le_factorial {p u : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) :
    u ^ p * Real.exp (-u) ≤ (⌈p⌉₊.factorial : ℝ) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 : u ^ p ≤ 1 := Real.rpow_le_one hu hu1 hp
    have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h3 : (1 : ℝ) ≤ (⌈p⌉₊.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    exact ((mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)).trans h3
  · have hk : u ^ p ≤ u ^ ⌈p⌉₊ := by
      rw [← Real.rpow_natCast u ⌈p⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil p)
    have hexp : u ^ ⌈p⌉₊ / (⌈p⌉₊.factorial : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu ⌈p⌉₊
    have hfac : (0 : ℝ) < (⌈p⌉₊.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle : u ^ ⌈p⌉₊ ≤ (⌈p⌉₊.factorial : ℝ) * Real.exp u := by
      rw [div_le_iff₀ hfac, mul_comm] at hexp; exact hexp
    calc u ^ p * Real.exp (-u) ≤ u ^ ⌈p⌉₊ * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ ≤ ((⌈p⌉₊.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = (⌈p⌉₊.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
      _ = (⌈p⌉₊.factorial : ℝ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma ofReal_rpow_div_cpow {h α t : ℝ} (hh : 0 < h) (ht : 0 < t) (w : ℂ) :
    ((h ^ α / t : ℝ) : ℂ) ^ (-w) = (h : ℂ) ^ (-(α : ℂ) * w) * (t : ℂ) ^ w := by
  have hhα : 0 < h ^ α := Real.rpow_pos_of_pos hh α
  have h1 : ((h ^ α / t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hhα ht).ne'
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero h1, ← Complex.ofReal_log (div_pos hhα ht).le,
    Real.log_div hhα.ne' ht.ne', Real.log_rpow hh, Complex.ofReal_sub, Complex.ofReal_mul,
    sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg,
    Complex.cpow_def_of_ne_zero hh_ne, Complex.cpow_def_of_ne_zero ht_ne,
    ← Complex.ofReal_log hh.le, ← Complex.ofReal_log ht.le]
  congr 2 <;> ring

private lemma ofReal_inv_cpow_neg {h : ℝ} (hh : 0 < h) (s : ℂ) :
    ((h⁻¹ : ℝ) : ℂ) ^ (-s) = (h : ℂ) ^ s := by
  have hi_ne : ((h⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hh).ne'
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [Complex.cpow_def_of_ne_zero hi_ne, Complex.cpow_def_of_ne_zero hh_ne,
    ← Complex.ofReal_log (inv_pos.mpr hh).le, ← Complex.ofReal_log hh.le,
    Real.log_inv, Complex.ofReal_neg, neg_mul_neg]

private lemma measurable_if_pos_ofReal_cpow (w : ℂ) :
    Measurable (fun z : ℝ => if 0 < z then (z : ℂ) ^ w else 0) := by
  have hmeas : Measurable (fun z : ℝ =>
      if 0 < z then Complex.exp (((Real.log z : ℝ) : ℂ) * w) else 0) :=
    Measurable.ite measurableSet_Ioi
      (Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp Real.measurable_log).mul_const w))
      measurable_const
  have heq : (fun z : ℝ => if 0 < z then (z : ℂ) ^ w else 0) = fun z : ℝ =>
      if 0 < z then Complex.exp (((Real.log z : ℝ) : ℂ) * w) else 0 := by
    ext z
    by_cases hz : 0 < z
    · simp only [hz, ↓reduceIte]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
        ← Complex.ofReal_log hz.le]
    · simp [hz]
  rw [heq]
  exact hmeas

/-! ### Proposition 5.3: Fox H-Function Representation -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Proposition 5.3** (`main.tex:1001–1065`): Mellin–Barnes Fox
`H^{3,0}_{1,3}` representation of `\mathcal{G}^α_{n,h}(x)` away from `0` (`x ≠ 0`), for
`0 < α < 1`, `0 < h < 2 ^ ((1 - α)⁻¹)`, `1 ≤ n`, and any abscissa `σ > 0`. -/
theorem fundamentalSol_eq_foxHMellin {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    fundamentalSol h α n x =
      (Real.Gamma (n : ℝ) * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ‖x‖ ^ Module.finrank ℝ E)⁻¹ *
        Real.foxHMellin σ 3 0 ![(1, α)]
          ![((n : ℂ), α), (((Module.finrank ℝ E : ℂ) / 2), 1), (1, 1)]
          (‖x‖ ^ 2 / (4 * h ^ α)) := by
  set N : ℕ := Module.finrank ℝ E
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hhα_pos : 0 < h ^ α := Real.rpow_pos_of_pos hh α
  set z₀ : ℝ := ‖x‖ ^ 2 / (4 * h ^ α)
  have hz₀_pos : 0 < z₀ := by positivity
  let K : ℝ → ℝ × ℝ → ℝ := fun z p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 *
      ((h ^ α * z / p.2) ^ ((N : ℝ) / 2) * Real.exp (-(h ^ α * z / p.2)))
  let F : ℝ → ℝ := fun z => h ^ (-(n : ℝ)) * ∫ p : ℝ × ℝ, K z p ∂(μ₀.prod μ₀)
  have hae_st : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 ∧ 0 < p.2 :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
      (ae_restrict_mem measurableSet_Ioi)).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae
        (ae_restrict_mem measurableSet_Ioi))
  have hK_meas : ∀ z : ℝ, AEStronglyMeasurable (K z) (μ₀.prod μ₀) := fun z => by
    let K₀ : ℝ × ℝ → ℝ := fun p =>
      Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0) *
        ((h ^ α * z / p.2) ^ ((N : ℝ) / 2) * Real.exp (-(h ^ α * z / p.2)))
    have hK₀_meas : Measurable K₀ :=
      (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
        (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))).mul
        (((measurable_const.div measurable_snd).pow_const ((N : ℝ) / 2)).mul
          (Real.measurable_exp.comp (measurable_const.div measurable_snd).neg))
    refine hK₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae_st] with p ⟨hs0, _⟩
    simp [K, K₀, hs0]
  have hK_int : ∀ {z : ℝ}, 0 < z → Integrable (K z) (μ₀.prod μ₀) := fun {z} hz => by
    let C₀ : ℝ := (⌈(N : ℝ) / 2⌉₊.factorial : ℝ)
    refine ((integrable_subordinationWeight hh hα0 hα1 hn 0 le_rfl).const_mul C₀).mono'
      (hK_meas z) ?_
    filter_upwards [hae_st] with p ⟨hs0, ht0⟩
    have hu_nn : 0 ≤ h ^ α * z / p.2 := by positivity
    have hK_nn : 0 ≤ K z p := by
      dsimp [K]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
        (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le))
        (mul_nonneg (Real.rpow_nonneg hu_nn _) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg hK_nn, Real.rpow_zero, mul_one]
    dsimp [K]
    calc Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 *
          ((h ^ α * z / p.2) ^ ((N : ℝ) / 2) * Real.exp (-(h ^ α * z / p.2)))
        ≤ Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 * C₀ := by
          gcongr
          · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
              (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le)
          · exact rpow_mul_exp_neg_le_factorial (by positivity) hu_nn
      _ = C₀ * (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) := by
          ring
  have hF_z₀ : F z₀ = Real.Gamma (n : ℝ) * Real.pi ^ ((N : ℝ) / 2) * ‖x‖ ^ N *
      fundamentalSol h α n x := by
    have hpt : ∀ p : ℝ × ℝ, 0 < p.2 →
        K z₀ p = (Real.pi ^ ((N : ℝ) / 2) * ‖x‖ ^ N) *
          (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 *
            TauCeti.heatKernel p.2 x) := fun p ht0 => by
      have hz_eq : h ^ α * z₀ / p.2 = ‖x‖ ^ 2 / (4 * p.2) := by
        dsimp [z₀]; field_simp [hhα_pos.ne']
      have hhk_eq : (‖x‖ ^ 2 / (4 * p.2)) ^ ((N : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * p.2))) =
          Real.pi ^ ((N : ℝ) / 2) * ‖x‖ ^ N * TauCeti.heatKernel p.2 x := by
        rw [TauCeti.heatKernel_apply,
          show -(Module.finrank ℝ E : ℝ) / 2 = -((N : ℝ) / 2) by simp [N, neg_div],
          show (4 : ℝ) * Real.pi * p.2 = Real.pi * (4 * p.2) by ring,
          Real.mul_rpow Real.pi_pos.le (by positivity), Real.rpow_neg Real.pi_pos.le,
          Real.rpow_neg (by positivity),
          show ‖x‖ ^ N = (‖x‖ ^ 2) ^ ((N : ℝ) / 2) by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le,
              show ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) by norm_num; ring,
              Real.rpow_natCast],
          Real.div_rpow (sq_nonneg ‖x‖) (by positivity)]
        have hpi0 : Real.pi ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        rw [← div_eq_mul_inv, show -‖x‖ ^ 2 / (4 * p.2) = -(‖x‖ ^ 2 / (4 * p.2)) by ring]
        field_simp [hpi0]
      dsimp [K]
      rw [hz_eq, hhk_eq]
      ring
    have hprod_eq : ∫ p : ℝ × ℝ, K z₀ p ∂(μ₀.prod μ₀) =
        (Real.pi ^ ((N : ℝ) / 2) * ‖x‖ ^ N) *
          ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
              TauCeti.heatKernel t x := by
      have hae_pt : K z₀ =ᵐ[μ₀.prod μ₀] fun p : ℝ × ℝ =>
          (Real.pi ^ ((N : ℝ) / 2) * ‖x‖ ^ N) *
            (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 *
              TauCeti.heatKernel p.2 x) := by
        filter_upwards [hae_st] with p ⟨_, ht0⟩
        exact hpt p ht0
      rw [integral_congr_ae hae_pt, integral_const_mul,
        integral_prod _ (integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx)]
    have hsymm := fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hx
    have hh_pow : h ^ (-(n : ℝ)) = (h ^ n)⁻¹ := by
      rw [← Real.rpow_natCast h n, Real.rpow_neg hh.le]
    have hhn_ne : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
    have hGn_ne : Real.Gamma (n : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
    dsimp [F]
    rw [hprod_eq, hsymm, hh_pow]
    field_simp [hhn_ne, hGn_ne]
  have hF_cont : ContinuousAt F z₀ := by
    let C₀ : ℝ := (⌈(N : ℝ) / 2⌉₊.factorial : ℝ)
    let bound : ℝ × ℝ → ℝ := fun p =>
      C₀ * (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2)
    have hcont_int : ContinuousAt (fun z => ∫ p : ℝ × ℝ, K z p ∂(μ₀.prod μ₀)) z₀ := by
      refine continuousAt_of_dominated (bound := bound)
        (Eventually.of_forall hK_meas) ?_ ?_ ?_
      · filter_upwards [Ioi_mem_nhds hz₀_pos] with z hz
        have hz0 : 0 < z := hz
        filter_upwards [hae_st] with p ⟨hs0, ht0⟩
        have hu_nn : 0 ≤ h ^ α * z / p.2 := by positivity
        have hK_nn : 0 ≤ K z p := by
          dsimp [K]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
            (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le))
            (mul_nonneg (Real.rpow_nonneg hu_nn _) (Real.exp_pos _).le)
        rw [Real.norm_of_nonneg hK_nn]
        dsimp [K, bound]
        calc Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 *
              ((h ^ α * z / p.2) ^ ((N : ℝ) / 2) * Real.exp (-(h ^ α * z / p.2)))
            ≤ Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 * C₀ := by
              gcongr
              · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
                  (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le)
              · exact rpow_mul_exp_neg_le_factorial (by positivity) hu_nn
          _ = bound p := by dsimp [bound]; ring
      · simpa [bound] using (integrable_subordinationWeight hh hα0 hα1 hn 0 le_rfl).const_mul C₀
      · filter_upwards [hae_st] with p ⟨_, ht0⟩
        dsimp [K]
        refine continuousAt_const.mul ?_
        have hlin : Continuous (fun z : ℝ => h ^ α * z / p.2) :=
          (continuous_const.mul continuous_id).div_const p.2
        exact (hlin.continuousAt.rpow_const (Or.inl (by positivity))).mul
          (Real.continuous_exp.comp hlin.neg).continuousAt
    exact continuousAt_const.mul hcont_int
  let Ψ : ℂ → (ℝ × ℝ) × ℝ → ℂ := fun w q =>
    (q.2 : ℂ) ^ (w - 1) * (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * (K q.2 q.1 : ℂ))
  have hΨ_int : ∀ {w : ℂ}, w.re = σ → Integrable (Ψ w) ((μ₀.prod μ₀).prod μ₀) := by
    intro w hw
    let Ψ₀ : (ℝ × ℝ) × ℝ → ℂ := fun q =>
      (if 0 < q.2 then (q.2 : ℂ) ^ (w - 1) else 0) * (((h ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-q.1.1 / h) * q.1.1 ^ (n - 1) *
          (if 0 < q.1.1 then Real.scaledWright α (1 - α) q.1.1 q.1.2 else 0) *
          ((h ^ α * q.2 / q.1.2) ^ ((N : ℝ) / 2) *
            Real.exp (-(h ^ α * q.2 / q.1.2))) : ℝ) : ℂ))
    have hK₀_meas : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0)) :=
      ((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
        (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))
    have hΨ₀_meas : Measurable Ψ₀ :=
      ((measurable_if_pos_ofReal_cpow (w - 1)).comp measurable_snd).mul
        (measurable_const.mul (Complex.measurable_ofReal.comp
          ((hK₀_meas.comp measurable_fst).mul
            ((((measurable_const.mul measurable_snd).div measurable_fst.snd).pow_const
              ((N : ℝ) / 2)).mul (Real.measurable_exp.comp
                (((measurable_const.mul measurable_snd).div measurable_fst.snd).neg))))))
    have hae_q : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μ₀.prod μ₀).prod μ₀),
        (0 < q.1.1 ∧ 0 < q.1.2) ∧ 0 < q.2 :=
      ((Measure.quasiMeasurePreserving_fst (μ := μ₀.prod μ₀) (ν := μ₀)).ae hae_st).and
        ((Measure.quasiMeasurePreserving_snd (μ := μ₀.prod μ₀) (ν := μ₀)).ae
          (ae_restrict_mem measurableSet_Ioi))
    have hΨ_meas : AEStronglyMeasurable (Ψ w) ((μ₀.prod μ₀).prod μ₀) := by
      refine hΨ₀_meas.aestronglyMeasurable.congr ?_
      filter_upwards [hae_q] with q ⟨⟨hs0, _⟩, hz0⟩
      simp [Ψ, Ψ₀, K, hs0, hz0]
    rw [integrable_prod_iff hΨ_meas]
    have hγ_gt : -1 < σ + (N : ℝ) / 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hΨ_slice_eq : ∀ {p : ℝ × ℝ}, 0 < p.1 → 0 < p.2 → ∀ {z : ℝ}, 0 < z →
        ‖Ψ w (p, z)‖ =
          (h ^ (-(n : ℝ)) * Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
            Real.scaledWright α (1 - α) p.1 p.2 * (h ^ α / p.2) ^ ((N : ℝ) / 2)) *
            (z ^ (σ + (N : ℝ) / 2 - 1) * Real.exp (-(h ^ α / p.2) * z)) := by
      intro p hs0 ht0 z hz0
      have hsw_nn := Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le
      have hK_nn : 0 ≤ K z p := by
        dsimp [K]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
          hsw_nn) (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
      dsimp [Ψ]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0, Complex.sub_re,
        Complex.one_re, hw, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hh.le _), Real.norm_of_nonneg hK_nn]
      dsimp [K]
      rw [show h ^ α * z / p.2 = (h ^ α / p.2) * z by ring,
        show -((h ^ α / p.2) * z) = -(h ^ α / p.2) * z by ring,
        Real.mul_rpow (by positivity) hz0.le,
        show z ^ (σ + (N : ℝ) / 2 - 1) = z ^ (σ - 1) * z ^ ((N : ℝ) / 2) by
          rw [← Real.rpow_add hz0]; congr 1; ring]
      ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_st] with p ⟨hs0, ht0⟩
      have hc_pos : 0 < h ^ α / p.2 := div_pos hhα_pos ht0
      have hint_z := (Real.integrableOn_rpow_mul_exp_neg_mul hγ_gt hc_pos).const_mul
        (h ^ (-(n : ℝ)) * Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
          Real.scaledWright α (1 - α) p.1 p.2 * (h ^ α / p.2) ^ ((N : ℝ) / 2))
      have hz_meas : AEStronglyMeasurable (fun z : ℝ => Ψ w (p, z)) μ₀ := by
        have hcont_z : ContinuousOn (fun z : ℝ => Ψ w (p, z)) (Set.Ioi (0 : ℝ)) := by
          intro z hz
          have hz0 : 0 < z := hz
          dsimp [Ψ, K]
          have h1 : ContinuousAt (fun z : ℝ => (z : ℂ) ^ (w - 1)) z :=
            Complex.continuousAt_ofReal_cpow_const z (w - 1) (Or.inr hz0.ne')
          have h2 : Continuous (fun z : ℝ => (h ^ α * z / p.2) ^ ((N : ℝ) / 2) *
              Real.exp (-(h ^ α * z / p.2))) :=
            ((continuous_const.mul continuous_id).div_const p.2).rpow_const
              (fun _ => Or.inr (by positivity)) |>.mul
              (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const p.2).neg)
          exact (h1.mul (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.mul h2.continuousAt)))).continuousWithinAt
        exact hcont_z.aestronglyMeasurable measurableSet_Ioi
      refine hint_z.mono' hz_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (hΨ_slice_eq hs0 ht0 hz).le
    · have hint_st := (integrable_subordinationWeight hh hα0 hα1 hn σ hσ.le).const_mul
        (h ^ (-(n : ℝ)) * h ^ (-α * σ) * Real.Gamma (σ + (N : ℝ) / 2))
      refine hint_st.congr ?_
      filter_upwards [hae_st] with p ⟨hs0, ht0⟩
      have hc_pos : 0 < h ^ α / p.2 := div_pos hhα_pos ht0
      have hint_eq : (∫ z : ℝ, ‖Ψ w (p, z)‖ ∂μ₀) =
          (h ^ (-(n : ℝ)) * Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
            Real.scaledWright α (1 - α) p.1 p.2 * (h ^ α / p.2) ^ ((N : ℝ) / 2)) *
            ∫ z in Set.Ioi (0 : ℝ),
              z ^ (σ + (N : ℝ) / 2 - 1) * Real.exp (-(h ^ α / p.2) * z) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun z hz => hΨ_slice_eq hs0 ht0 hz
      have hpow_comb : (h ^ α / p.2) ^ ((N : ℝ) / 2) *
          (h ^ α / p.2) ^ (-(σ + (N : ℝ) / 2)) = h ^ (-α * σ) * p.2 ^ σ := by
        rw [← Real.rpow_add hc_pos,
          show (N : ℝ) / 2 + -(σ + (N : ℝ) / 2) = -σ by ring,
          Real.div_rpow hhα_pos.le ht0.le, Real.rpow_neg hhα_pos.le, Real.rpow_neg ht0.le,
          ← Real.rpow_mul hh.le, div_inv_eq_mul, ← Real.rpow_neg hh.le, neg_mul]
      rw [hint_eq, Real.integral_rpow_mul_exp_neg_mul hγ_gt hc_pos,
        show σ + (N : ℝ) / 2 - 1 + 1 = σ + (N : ℝ) / 2 by ring]
      symm
      calc (h ^ (-(n : ℝ)) * Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) p.1 p.2 * (h ^ α / p.2) ^ ((N : ℝ) / 2)) *
            (Real.Gamma (σ + (N : ℝ) / 2) * (h ^ α / p.2) ^ (-(σ + (N : ℝ) / 2)))
          = h ^ (-(n : ℝ)) * Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) p.1 p.2 * Real.Gamma (σ + (N : ℝ) / 2) *
              ((h ^ α / p.2) ^ ((N : ℝ) / 2) * (h ^ α / p.2) ^ (-(σ + (N : ℝ) / 2))) := by ring
        _ = _ := by rw [hpow_comb]; ring
  have hMellinConv : MellinConvergent (fun z : ℝ => (F z : ℂ)) σ := by
    have hz_int := (hΨ_int (w := (σ : ℂ)) rfl).integral_prod_right
    refine hz_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
    have hofReal : ((∫ p : ℝ × ℝ, K z p ∂(μ₀.prod μ₀) : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, (K z p : ℂ) ∂(μ₀.prod μ₀) :=
      integral_complex_ofReal.symm
    dsimp [F, Ψ]
    rw [Complex.ofReal_mul, hofReal, ← integral_const_mul, ← integral_const_mul]
  have hmellin : ∀ y : ℝ,
      mellin (fun z : ℝ => (F z : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) =
        Complex.foxHMellinIntegrand 3 0 ![(1, α)]
          ![((n : ℂ), α), (((N : ℂ) / 2), 1), (1, 1)] ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hw : w.re = σ := by simp [w]
    have hN2 : (((N : ℝ) / 2 : ℝ) : ℂ) = (N : ℂ) / 2 := by push_cast; rfl
    have hswap1 : mellin (fun z : ℝ => (F z : ℂ)) w =
        ∫ z : ℝ, ∫ p : ℝ × ℝ, Ψ w (p, z) ∂(μ₀.prod μ₀) ∂μ₀ := by
      rw [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      have hofReal : ((∫ p : ℝ × ℝ, K z p ∂(μ₀.prod μ₀) : ℝ) : ℂ) =
          ∫ p : ℝ × ℝ, (K z p : ℂ) ∂(μ₀.prod μ₀) :=
        integral_complex_ofReal.symm
      dsimp [F, Ψ]
      rw [Complex.ofReal_mul, hofReal, ← integral_const_mul, ← integral_const_mul]
    have hΨw := hΨ_int hw
    have hswap2 : (∫ z : ℝ, ∫ p : ℝ × ℝ, Ψ w (p, z) ∂(μ₀.prod μ₀) ∂μ₀) =
        ∫ s : ℝ, ∫ t : ℝ, ∫ z : ℝ, Ψ w ((s, t), z) ∂μ₀ ∂μ₀ ∂μ₀ := by
      rw [← integral_integral_swap hΨw, integral_prod _ hΨw.integral_prod_left]
    have hinner_z : ∀ s t : ℝ, 0 < s → 0 < t →
        (∫ z in Set.Ioi (0 : ℝ), Ψ w ((s, t), z)) =
          (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * ((Real.exp (-s / h) * s ^ (n - 1) : ℝ) : ℂ) *
            Complex.Gamma (w + (N : ℂ) / 2) * (h : ℂ) ^ (-(α : ℂ) * w)) *
            ((t : ℂ) ^ w * (Real.scaledWright α (1 - α) s t : ℂ)) := by
      intro s t hs0 ht0
      have hc_pos : 0 < h ^ α / t := div_pos hhα_pos ht0
      have hcongr : (∫ z in Set.Ioi (0 : ℝ), Ψ w ((s, t), z)) =
          (((h ^ (-(n : ℝ)) * (Real.exp (-s / h) * s ^ (n - 1) *
            Real.scaledWright α (1 - α) s t) * (h ^ α / t) ^ ((N : ℝ) / 2) : ℝ) : ℂ)) *
            ∫ z in Set.Ioi (0 : ℝ), (z : ℂ) ^ (w + (N : ℂ) / 2 - 1) *
              Complex.exp (-(z : ℂ) * ((h ^ α / t : ℝ) : ℂ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        have hz0 : 0 < z := hz
        have h1 : (z : ℂ) ^ (w + (N : ℂ) / 2 - 1) =
            (z : ℂ) ^ (w - 1) * (z : ℂ) ^ ((N : ℂ) / 2) := by
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hz0.ne')]
          congr 1; ring
        have h2' : (((h ^ α * z / t) ^ ((N : ℝ) / 2) : ℝ) : ℂ) =
            (((h ^ α / t) ^ ((N : ℝ) / 2) : ℝ) : ℂ) * (z : ℂ) ^ ((N : ℂ) / 2) := by
          rw [show h ^ α * z / t = (h ^ α / t) * z by ring,
            Real.mul_rpow hc_pos.le hz0.le, Complex.ofReal_mul,
            Complex.ofReal_cpow hz0.le ((N : ℝ) / 2), hN2]
        dsimp [Ψ, K]
        simp only [Complex.ofReal_mul, Complex.ofReal_exp]
        rw [h1, h2',
          show ((-(h ^ α * z / t) : ℝ) : ℂ) = -(z : ℂ) * ((h ^ α / t : ℝ) : ℂ) by
            push_cast; ring]
        ring
      have hw_re : -1 < (w + (N : ℂ) / 2 - 1).re := by
        simp only [Complex.sub_re, Complex.add_re, hw, Complex.div_ofNat_re, Complex.natCast_re,
          Complex.one_re]
        linarith [Nat.cast_nonneg (α := ℝ) N]
      have hz_re : 0 < ((h ^ α / t : ℝ) : ℂ).re := by simpa using hc_pos
      have hpow_comb : (((h ^ α / t) ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
          ((h ^ α / t : ℝ) : ℂ) ^ (-(w + (N : ℂ) / 2)) =
          (h : ℂ) ^ (-(α : ℂ) * w) * (t : ℂ) ^ w := by
        rw [Complex.ofReal_cpow hc_pos.le ((N : ℝ) / 2), hN2,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne'),
          show (N : ℂ) / 2 + -(w + (N : ℂ) / 2) = -w by ring,
          ofReal_rpow_div_cpow hh ht0 w]
      rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul hw_re hz_re,
        show w + (N : ℂ) / 2 - 1 + 1 = w + (N : ℂ) / 2 by ring]
      calc (((h ^ (-(n : ℝ)) * (Real.exp (-s / h) * s ^ (n - 1) *
            Real.scaledWright α (1 - α) s t) * (h ^ α / t) ^ ((N : ℝ) / 2) : ℝ) : ℂ)) *
            (Complex.Gamma (w + (N : ℂ) / 2) * ((h ^ α / t : ℝ) : ℂ) ^ (-(w + (N : ℂ) / 2)))
          = ((h ^ (-(n : ℝ)) : ℝ) : ℂ) * ((Real.exp (-s / h) * s ^ (n - 1) : ℝ) : ℂ) *
              (Real.scaledWright α (1 - α) s t : ℂ) * Complex.Gamma (w + (N : ℂ) / 2) *
              ((((h ^ α / t) ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
                ((h ^ α / t : ℝ) : ℂ) ^ (-(w + (N : ℂ) / 2))) := by
            simp only [Complex.ofReal_mul]; ring
        _ = _ := by rw [hpow_comb]; ring
    have hmiddle_t : ∀ s : ℝ, 0 < s →
        (∫ t in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ), Ψ w ((s, t), z)) =
          (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * Complex.Gamma (w + (N : ℂ) / 2) *
            (h : ℂ) ^ (-(α : ℂ) * w) *
            (Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + 1))) *
            ((s : ℂ) ^ ((n : ℂ) - 1 + (α : ℂ) * w) *
              Complex.exp (-(s : ℂ) * ((h⁻¹ : ℝ) : ℂ))) := by
      intro s hs0
      have hcongr_t : (∫ t in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ), Ψ w ((s, t), z)) =
          (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * ((Real.exp (-s / h) * s ^ (n - 1) : ℝ) : ℂ) *
            Complex.Gamma (w + (N : ℂ) / 2) * (h : ℂ) ^ (-(α : ℂ) * w)) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ w * (Real.scaledWright α (1 - α) s t : ℂ) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hinner_z s t hs0 ht
      have hml_t := Real.integral_cpow_mul_scaledWright (β := 1 - α) (w := w) hα0 hα1 hs0
        (by rw [hw]; linarith)
      have hparam1 : (α : ℂ) * w + (α : ℂ) + ((1 - α : ℝ) : ℂ) = (α : ℂ) * w + 1 := by
        push_cast; ring
      have hparam2 : (α : ℂ) * w + (α : ℂ) + ((1 - α : ℝ) : ℂ) - 1 = (α : ℂ) * w := by
        push_cast; ring
      rw [hparam2, hparam1] at hml_t
      have hs_pow : ((Real.exp (-s / h) * s ^ (n - 1) : ℝ) : ℂ) * (s : ℂ) ^ ((α : ℂ) * w) =
          (s : ℂ) ^ ((n : ℂ) - 1 + (α : ℂ) * w) * Complex.exp (-(s : ℂ) * ((h⁻¹ : ℝ) : ℂ)) := by
        have hsn : ((s ^ (n - 1) : ℝ) : ℂ) = (s : ℂ) ^ ((n : ℂ) - 1) := by
          rw [← Real.rpow_natCast s (n - 1), Complex.ofReal_cpow hs0.le, Nat.cast_sub hn,
            Nat.cast_one]
          push_cast; rfl
        rw [Complex.ofReal_mul, hsn, Complex.ofReal_exp,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs0.ne')]
        push_cast
        rw [show -(s : ℂ) * (h : ℂ)⁻¹ = -(s : ℂ) / (h : ℂ) by ring]
        ring
      rw [hcongr_t, hml_t]
      calc (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * ((Real.exp (-s / h) * s ^ (n - 1) : ℝ) : ℂ) *
            Complex.Gamma (w + (N : ℂ) / 2) * (h : ℂ) ^ (-(α : ℂ) * w)) *
            (Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + 1) * (s : ℂ) ^ ((α : ℂ) * w))
          = (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * Complex.Gamma (w + (N : ℂ) / 2) *
              (h : ℂ) ^ (-(α : ℂ) * w) *
              (Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + 1))) *
              (((Real.exp (-s / h) * s ^ (n - 1) : ℝ) : ℂ) * (s : ℂ) ^ ((α : ℂ) * w)) := by ring
        _ = _ := by rw [hs_pow]
    have houter_s : (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        ∫ z in Set.Ioi (0 : ℝ), Ψ w ((s, t), z)) =
        (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * Complex.Gamma (w + (N : ℂ) / 2) *
          (h : ℂ) ^ (-(α : ℂ) * w) *
          (Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + 1))) *
          (Complex.Gamma ((n : ℂ) + (α : ℂ) * w) * (h : ℂ) ^ ((n : ℂ) + (α : ℂ) * w)) := by
      have hcongr_s : (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
          ∫ z in Set.Ioi (0 : ℝ), Ψ w ((s, t), z)) =
          (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * Complex.Gamma (w + (N : ℂ) / 2) *
            (h : ℂ) ^ (-(α : ℂ) * w) *
            (Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + 1))) *
            ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ ((n : ℂ) - 1 + (α : ℂ) * w) *
              Complex.exp (-(s : ℂ) * ((h⁻¹ : ℝ) : ℂ)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun s hs => hmiddle_t s hs
      have hw_re_s : -1 < ((n : ℂ) - 1 + (α : ℂ) * w).re := by
        simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hw]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hz_re_s : 0 < ((h⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hh
      rw [hcongr_s, Complex.integral_cpow_mul_exp_neg_mul hw_re_s hz_re_s,
        show (n : ℂ) - 1 + (α : ℂ) * w + 1 = (n : ℂ) + (α : ℂ) * w by ring,
        ofReal_inv_cpow_neg hh]
    have hh_cancel : ((h ^ (-(n : ℝ)) : ℝ) : ℂ) * (h : ℂ) ^ (-(α : ℂ) * w) *
        (h : ℂ) ^ ((n : ℂ) + (α : ℂ) * w) = 1 := by
      rw [Complex.ofReal_cpow hh.le (-(n : ℝ)),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hh.ne'),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
      have hexp0 : ((-(n : ℝ) : ℝ) : ℂ) + -(α : ℂ) * w + ((n : ℂ) + (α : ℂ) * w) = 0 := by
        push_cast; ring
      rw [hexp0, Complex.cpow_zero]
    rw [hswap1, hswap2, houter_s, Complex.foxHMellinIntegrand_three_zero_one_three]
    calc (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * Complex.Gamma (w + (N : ℂ) / 2) *
          (h : ℂ) ^ (-(α : ℂ) * w) *
          (Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + 1))) *
          (Complex.Gamma ((n : ℂ) + (α : ℂ) * w) * (h : ℂ) ^ ((n : ℂ) + (α : ℂ) * w))
        = (((h ^ (-(n : ℝ)) : ℝ) : ℂ) * (h : ℂ) ^ (-(α : ℂ) * w) *
            (h : ℂ) ^ ((n : ℂ) + (α : ℂ) * w)) *
            ((Complex.Gamma ((n : ℂ) + (α : ℂ) * w) * Complex.Gamma ((N : ℂ) / 2 + w) *
              Complex.Gamma (1 + w)) / Complex.Gamma (1 + (α : ℂ) * w)) := by
            rw [add_comm (w : ℂ) ((N : ℂ) / 2), add_comm w 1, add_comm ((α : ℂ) * w) 1]; ring
      _ = _ := by rw [hh_cancel, one_mul]
  have hvert : Complex.VerticalIntegrable (Complex.foxHMellinIntegrand 3 0 ![(1, α)]
      ![((n : ℂ), α), (((N : ℂ) / 2), 1), (1, 1)]) σ :=
    Complex.verticalIntegrable_foxHMellinIntegrand_three_zero_one_three hα0
      (by simp) (by simp) (by simp) (by simp)
      (by simp only [Complex.natCast_re]; exact add_pos (Nat.cast_pos.mpr hn) (mul_pos hα0 hσ))
      (by simp only [Complex.div_ofNat_re, Complex.natCast_re]; positivity)
      (by simp only [Complex.one_re]; positivity)
      (by simp only [Complex.one_re]; positivity)
  have hfox := Real.eq_foxHMellin_of_mellin_eq hz₀_pos hF_cont hMellinConv hvert hmellin
  rw [hfox, hF_z₀]
  have hden_ne : Real.Gamma (n : ℝ) * Real.pi ^ ((N : ℝ) / 2) * ‖x‖ ^ N ≠ 0 := by
    have h1 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
    have h2 := (Real.rpow_pos_of_pos Real.pi_pos ((N : ℝ) / 2)).ne'
    have h3 := pow_ne_zero N hx_pos.ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]

/-! ### Proposition 5.4(i): Direct Series Positivity for `0 < h ≤ 1` -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Proposition 5.4(i)** (`main.tex:1078, 1100`): direct series proof
of strict positivity `0 < \mathcal{G}^α_{n,h}(x)` away from `0` for `0 < h ≤ 1`, `0 < α < 1`,
and `1 ≤ n`. -/
theorem fundamentalSol_pos_of_le_one {h α : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) {n : ℕ} (_hn : 1 ≤ n) {x : E} (hx : x ≠ 0) :
    0 < fundamentalSol h α n x := by
  have hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹) :=
    hh1.trans_lt (Real.one_lt_rpow one_lt_two (inv_pos.mpr (sub_pos.mpr hα1)))
  have hs := (summable_abs_discreteScaledWright_mul_discreteGaussian hh hα0 hα1 hh2 n hx).of_abs
  rw [fundamentalSol_apply]
  refine hs.tsum_pos (fun j => mul_nonneg
    (discreteScaledWright_nonneg hh hh1 hα0 hα1 (sub_nonneg.mpr hα1.le) (n - 1) j)
    (discreteGaussian_nonneg (j + 1) hh.le x)) 0 ?_
  exact mul_pos
    (discreteScaledWright_pos_zero_right hh α (sub_pos.mpr hα1) (n - 1))
    (discreteGaussian_pos le_rfl hh hx)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Proposition 5.4(i)** (global 1D case, `main.tex:1078`): when
`Module.finrank ℝ E ≤ 1` and `0 < h ≤ 1`, `0 < \mathcal{G}^α_{n,h}(x)` for EVERY `x : E`
(including `x = 0`). -/
theorem fundamentalSol_pos_of_finrank_le_one {h α : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) {n : ℕ} (_hn : 1 ≤ n) (hdim : Module.finrank ℝ E ≤ 1) (x : E) :
    0 < fundamentalSol h α n x := by
  have hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹) :=
    hh1.trans_lt (Real.one_lt_rpow one_lt_two (inv_pos.mpr (sub_pos.mpr hα1)))
  have hs := (summable_abs_discreteScaledWright_mul_discreteGaussian_of_finrank_le_one hh hα0 hα1
    hh2 n hdim x).of_abs
  rw [fundamentalSol_apply]
  refine hs.tsum_pos (fun j => mul_nonneg
    (discreteScaledWright_nonneg hh hh1 hα0 hα1 (sub_nonneg.mpr hα1.le) (n - 1) j)
    (discreteGaussian_nonneg (j + 1) hh.le x)) 0 ?_
  exact mul_pos
    (discreteScaledWright_pos_zero_right hh α (sub_pos.mpr hα1) (n - 1))
    (discreteGaussian_pos_of_finrank_le_one le_rfl hh hdim x)

/-! ### Proposition 5.4(iii): PDE Fourier Transform -/

/-- **Proposition 5.4(iii)** (unconditional integral form for all `ξ : E`,
`main.tex:1112–1117`): for `0 < α < 1`, `0 < h < 2 ^ ((1 - α)⁻¹)`,
`1 ≤ n`, and every `ξ : E`,
`ℱ(\mathcal{G}^α_{n,h})(ξ) = (h^n Γ(n))⁻¹ ∫_0^∞ e^{-s/h} s^{n-1} E_{α,1}(-‖ξ‖² s^α) ds`. -/
theorem pdeFourier_fundamentalSol_eq_integral {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) (ξ : E) :
    pdeFourier (fun x => (fundamentalSol h α n x : ℂ)) ξ =
      (((h ^ n * Real.Gamma (n : ℝ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s / h) * s ^ (n - 1) *
          Real.mittagLeffler α 1 (-‖ξ‖ ^ 2 * s ^ α) : ℝ) : ℂ) := by
  have hc_int : (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) = 1 := by
    have hgamma := Real.integral_rpow_mul_exp_neg_mul
      (γ := ((n - 1 : ℕ) : ℝ)) (c := h⁻¹)
      (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]) (inv_pos.mpr hh)
    have hcongr : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) =
        ∫ s in Set.Ioi (0 : ℝ), s ^ ((n - 1 : ℕ) : ℝ) * Real.exp (-h⁻¹ * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ => by
        rw [Real.rpow_natCast, show -s / h = -h⁻¹ * s by ring, mul_comm]
    have hGn_ne : Real.Gamma (n : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
    have hhn_ne : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
    rw [hcongr, hgamma, show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring,
      Real.rpow_neg (inv_pos.mpr hh).le, Real.inv_rpow hh.le, inv_inv, Real.rpow_natCast]
    field_simp [hhn_ne, hGn_ne]
  by_cases hN : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hN
    have hξ0 : ξ = 0 := hsub.elim ξ 0
    have hvol : ∫ _ : E, (1 : ℝ) = 1 := by
      have hhk1 : ∀ x : E, TauCeti.heatKernel 1 x = 1 := fun x => by
        rw [TauCeti.heatKernel_apply, hsub.elim x 0, hN]; simp
      simpa [hhk1] using TauCeti.integral_heatKernel (E := E) zero_lt_one
    have hLHS : pdeFourier (fun x : E => (fundamentalSol h α n x : ℂ)) ξ = 1 := by
      rw [pdeFourier_apply]
      have hcongr : (fun x : E =>
          Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * (fundamentalSol h α n x : ℂ)) =
          fun _ => ((1 : ℝ) : ℂ) := by
        ext x
        rw [hsub.elim x 0, hξ0, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          one_mul, fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hN, Complex.ofReal_one]
      rw [hcongr, integral_complex_ofReal, hvol, Complex.ofReal_one]
    have hRHS : ((h ^ n * Real.Gamma (n : ℝ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s / h) * s ^ (n - 1) * Real.mittagLeffler α 1 (-‖ξ‖ ^ 2 * s ^ α)) = 1 := by
      simp_rw [hξ0, norm_zero, zero_pow two_ne_zero, neg_zero, zero_mul,
        Real.mittagLeffler_zero, Real.Gamma_one, inv_one, mul_one]
      exact hc_int
    rw [hLHS, hRHS, Complex.ofReal_one]
  · set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    have hnt : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (Nat.pos_of_ne_zero hN)
    have hae_x : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff, show {x : E | ¬ x ≠ 0} = {(0 : E)} by ext x; simp]
      exact measure_singleton (0 : E)
    have hae_st : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 ∧ 0 < p.2 :=
      ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
        (ae_restrict_mem measurableSet_Ioi)).and
        ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae
          (ae_restrict_mem measurableSet_Ioi))
    let Φ : (ℝ × ℝ) × E → ℂ := fun q =>
      Complex.exp (-Complex.I * ((⟪q.2, ξ⟫_ℝ : ℝ) : ℂ)) *
        ((Real.exp (-q.1.1 / h) * q.1.1 ^ (n - 1) *
          Real.scaledWright α (1 - α) q.1.1 q.1.2 * TauCeti.heatKernel q.1.2 q.2 : ℝ) : ℂ)
    let Φ₀ : (ℝ × ℝ) × E → ℂ := fun q =>
      Complex.exp (-Complex.I * ((⟪q.2, ξ⟫_ℝ : ℝ) : ℂ)) *
        ((Real.exp (-q.1.1 / h) * q.1.1 ^ (n - 1) *
          (if 0 < q.1.1 then Real.scaledWright α (1 - α) q.1.1 q.1.2 else 0) *
          TauCeti.heatKernel q.1.2 q.2 : ℝ) : ℂ)
    have hhk_meas : Measurable (fun q : (ℝ × ℝ) × E => TauCeti.heatKernel q.1.2 q.2) := by
      simp_rw [TauCeti.heatKernel_apply]
      exact ((measurable_const.mul measurable_fst.snd).pow_const _).mul
        (Real.measurable_exp.comp
          (((measurable_snd.norm.pow_const 2).neg).div (measurable_const.mul measurable_fst.snd)))
    have hΦ₀_meas : Measurable Φ₀ :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_snd.inner continuous_const)))).measurable.mul
        (Complex.measurable_ofReal.comp
          ((((Real.measurable_exp.comp (measurable_fst.fst.neg.div_const h)).mul
            (measurable_fst.fst.pow_const (n - 1))).mul
            ((measurable_ite_scaledWright hα1 (1 - α)).comp measurable_fst)).mul hhk_meas))
    have hae_q : ∀ᵐ q : (ℝ × ℝ) × E ∂((μ₀.prod μ₀).prod volume),
        0 < q.1.1 ∧ 0 < q.1.2 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ₀.prod μ₀) (ν := volume)).ae hae_st
    have hΦ_meas : AEStronglyMeasurable Φ ((μ₀.prod μ₀).prod volume) := by
      refine hΦ₀_meas.aestronglyMeasurable.congr ?_
      filter_upwards [hae_q] with q ⟨hs0, _⟩
      simp [Φ, Φ₀, hs0]
    have hΦ_int : Integrable Φ ((μ₀.prod μ₀).prod volume) := by
      rw [integrable_prod_iff hΦ_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [hae_st] with p ⟨hs0, ht0⟩
        have hdom := (TauCeti.integrable_heatKernel (E := E) ht0).const_mul
          (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2)
        have hhk_c : Continuous (TauCeti.heatKernel (E := E) p.2) :=
          (TauCeti.contDiff_heatKernel (E := E) (k := ⊤) p.2).continuous
        have hcont_x : Continuous (fun x : E => Φ (p, x)) := by
          dsimp [Φ]
          refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (continuous_const.mul hhk_c))
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
        refine hdom.mono' hcont_x.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        dsimp [Φ]
        rw [norm_mul, show -Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) =
            ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (pow_nonneg hs0.le _)) (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le)
              hs0 ht0.le)) (TauCeti.heatKernel_pos ht0 x).le)]
      · have hint_st := integrable_subordinationWeight hh hα0 hα1 hn 0 le_rfl
        refine hint_st.congr ?_
        filter_upwards [hae_st] with p ⟨hs0, ht0⟩
        have hpt_norm : (fun x : E => ‖Φ (p, x)‖) = fun x : E =>
            (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) *
              TauCeti.heatKernel p.2 x := funext fun x => by
          dsimp [Φ]
          rw [norm_mul, show -Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) =
              ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (pow_nonneg hs0.le _)) (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le)
                hs0 ht0.le)) (TauCeti.heatKernel_pos ht0 x).le)]
        rw [hpt_norm, integral_const_mul, TauCeti.integral_heatKernel ht0, mul_one,
          Real.rpow_zero, mul_one]
    have hL : pdeFourier (fun x : E => (fundamentalSol h α n x : ℂ)) ξ =
        (((h ^ n * Real.Gamma (n : ℝ))⁻¹ : ℝ) : ℂ) *
          ∫ x : E, ∫ p : ℝ × ℝ, Φ (p, x) ∂(μ₀.prod μ₀) := by
      rw [pdeFourier_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae_x] with x hx
      rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hx,
        ← integral_prod _ (integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx),
        Complex.ofReal_mul, ← integral_complex_ofReal, mul_left_comm]
      dsimp [Φ]
      congr 1
      rw [← integral_const_mul]
    have hR : (∫ p : ℝ × ℝ, ∫ x : E, Φ (p, x) ∂volume ∂(μ₀.prod μ₀)) =
        ((∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) *
          Real.mittagLeffler α 1 (-‖ξ‖ ^ 2 * s ^ α) : ℝ) : ℂ) := by
      have hinner_x : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀),
          (∫ x : E, Φ (p, x)) =
            ((Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
              (Real.exp (-‖ξ‖ ^ 2 * p.2) * Real.scaledWright α (1 - α) p.1 p.2) : ℝ) : ℂ) := by
        filter_upwards [hae_st] with p ⟨_, ht0⟩
        have hcongr_x : (∫ x : E, Φ (p, x)) =
            ((Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
                Real.scaledWright α (1 - α) p.1 p.2 : ℝ) : ℂ) *
              pdeFourier (fun x : E => (TauCeti.heatKernel p.2 x : ℂ)) ξ := by
          rw [pdeFourier_apply, ← integral_const_mul]
          congr 1; ext x; dsimp [Φ]; push_cast; ring
        rw [hcongr_x, pdeFourier_heatKernel ht0 ξ, show -(p.2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
          ((-‖ξ‖ ^ 2 * p.2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
        push_cast; ring
      have hint_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
          (Real.exp (-‖ξ‖ ^ 2 * p.2) * Real.scaledWright α (1 - α) p.1 p.2)) (μ₀.prod μ₀) := by
        refine (integrable_subordinationWeight hh hα0 hα1 hn 0 le_rfl).mono' ?_ ?_
        · exact ((hΦ_int.integral_prod_left).congr hinner_x).re.aestronglyMeasurable.congr
            (Eventually.of_forall fun p => by
              simp only [RCLike.re_eq_complex_re, Complex.ofReal_re])
        · filter_upwards [hae_st] with p ⟨hs0, ht0⟩
          have hnn : 0 ≤ Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
              (Real.exp (-‖ξ‖ ^ 2 * p.2) * Real.scaledWright α (1 - α) p.1 p.2) :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
              (mul_nonneg (Real.exp_pos _).le
                (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le))
          rw [Real.norm_of_nonneg hnn, Real.rpow_zero, mul_one]
          have hexp1 : Real.exp (-‖ξ‖ ^ 2 * p.2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              ht0.le)
          calc Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
                (Real.exp (-‖ξ‖ ^ 2 * p.2) * Real.scaledWright α (1 - α) p.1 p.2)
              ≤ Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
                  (1 * Real.scaledWright α (1 - α) p.1 p.2) := by
                gcongr
                exact Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le
            _ = _ := by ring
      rw [integral_congr_ae hinner_x, integral_complex_ofReal, integral_prod _ hint_prod]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      dsimp only
      rw [integral_const_mul, Real.integral_exp_mul_scaledWright hα0 hα1 (1 - α) hs0 (-‖ξ‖ ^ 2),
        show α + (1 - α) - 1 = 0 by ring, Real.rpow_zero, one_mul,
        show α + (1 - α) = 1 by ring]
    rw [hL, ← integral_integral_swap hΦ_int, hR, Complex.ofReal_mul]

private lemma ae_summable_discreteScaledWright_mul_discreteGaussian {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    ∀ᵐ x : E ∂volume, Summable fun j : ℕ =>
      discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x := by
  by_cases hN : Module.finrank ℝ E ≤ 1
  · exact Eventually.of_forall fun x =>
      (summable_abs_discreteScaledWright_mul_discreteGaussian_of_finrank_le_one hh hα0 hα1 hh2 n
        hN x).of_abs
  · push Not at hN
    have hnt : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
    have hae_x : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff, show {x : E | ¬ x ≠ 0} = {(0 : E)} by ext x; simp]
      exact measure_singleton (0 : E)
    filter_upwards [hae_x] with x hx
    exact (summable_abs_discreteScaledWright_mul_discreteGaussian hh hα0 hα1 hh2 n hx).of_abs

/-- **Proposition 5.4(iii)** (discrete Mittag-Leffler form,
`main.tex:1086`): for `0 < α < 1`, `0 < h < 2 ^ ((1 - α)⁻¹)`, `1 ≤ n`, and `‖ξ‖ ^ 2 < h ^ (-α)`,
`ℱ(\mathcal{G}^α_{n,h})(ξ) = h⁻¹ \mathcal{E}^h_{α,1}(-‖ξ‖², n)`. -/
theorem pdeFourier_fundamentalSol_eq_discreteMittagLeffler {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) {ξ : E}
    (hξ : ‖ξ‖ ^ 2 < h ^ (-α)) :
    pdeFourier (fun x => (fundamentalSol h α n x : ℂ)) ξ =
      (h : ℂ)⁻¹ * discreteMittagLeffler h α 1 (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) n := by
  let F : ℕ → E → ℂ := fun j x =>
    Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      ((discreteScaledWright h α (1 - α) (n - 1) j : ℂ) * (discreteGaussian (j + 1) h x : ℂ))
  have hF_int : ∀ j : ℕ, Integrable (F j) volume := fun j => by
    have hcont : Continuous (fun x : E => Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
    have hint_g : Integrable (fun x : E =>
        ((discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x : ℝ) : ℂ))
        volume :=
      (((integrable_discreteGaussian (Nat.succ_pos j) hh).const_mul
        (discreteScaledWright h α (1 - α) (n - 1) j)).smul_const (1 : ℂ)).congr
        (Eventually.of_forall fun x => by simp [Complex.real_smul])
    refine (hint_g.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)).congr
      (Eventually.of_forall fun x => by dsimp [F]; push_cast; ring)
    rw [show -Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hF_sum : Summable fun j : ℕ => ∫ x : E, ‖F j x‖ := by
    refine (summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (n - 1)).congr
      fun j => ?_
    have hpt : (fun x : E => ‖F j x‖) = fun x : E =>
        |discreteScaledWright h α (1 - α) (n - 1) j| * discreteGaussian (j + 1) h x := funext
      fun x => by
        dsimp [F]
        rw [norm_mul, show -Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) =
            ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (discreteGaussian_nonneg (j + 1) hh.le x)]
    rw [hpt, integral_const_mul, integral_discreteGaussian (Nat.succ_pos j) hh, mul_one]
  have hhs := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hae_sum : (fun x : E => ∑' j : ℕ, F j x) =ᵐ[volume]
      fun x : E => Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
        (fundamentalSol h α n x : ℂ) := by
    filter_upwards [ae_summable_discreteScaledWright_mul_discreteGaussian (E := E)
      hh hα0 hα1 hh2 n] with x hsumm
    dsimp [F]
    rw [tsum_mul_left, fundamentalSol_apply, Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
  have hLHS : pdeFourier (fun x : E => (fundamentalSol h α n x : ℂ)) ξ =
      ∑' j : ℕ, ∫ x : E, F j x := by
    rw [pdeFourier_apply, ← integral_congr_ae hae_sum, hhs.tsum_eq]
  have hterm : (fun j : ℕ => ∫ x : E, F j x) = fun j : ℕ =>
      (discreteScaledWright h α (1 - α) (n - 1) j : ℂ) *
        ((h : ℂ) ^ (j + 1))⁻¹ * (((h : ℂ)⁻¹ - (-((‖ξ‖ ^ 2 : ℝ) : ℂ))) ^ (j + 1))⁻¹ := by
    ext j
    have hint_j : ∫ x : E, F j x =
        (discreteScaledWright h α (1 - α) (n - 1) j : ℂ) *
          pdeFourier (fun x : E => (discreteGaussian (j + 1) h x : ℂ)) ξ := by
      rw [pdeFourier_apply, ← integral_const_mul]
      congr 1; ext x; dsimp [F]; ring
    have hinv_eq : ((1 + (h : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ (j + 1))⁻¹ =
        ((h : ℂ) ^ (j + 1))⁻¹ * (((h : ℂ)⁻¹ - (-((‖ξ‖ ^ 2 : ℝ) : ℂ))) ^ (j + 1))⁻¹ := by
      rw [← mul_inv, ← mul_pow, sub_neg_eq_add, mul_add,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne')]
    rw [hint_j, pdeFourier_discreteGaussian (Nat.succ_pos j) hh ξ, hinv_eq, mul_assoc]
  have hlam : ‖-((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ < h ^ (-α) := by
    simpa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hξ
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have habs_lt : |1 - h ^ (1 - α)| < 1 := by
    rw [abs_sub_lt_iff]
    refine ⟨by linarith [Real.rpow_pos_of_pos hh (1 - α)], ?_⟩
    have hlt : h ^ (1 - α) < ((2 : ℝ) ^ (1 - α)⁻¹) ^ (1 - α) := Real.rpow_lt_rpow hh.le hh2 h1α
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h1α.ne', Real.rpow_one] at hlt
    linarith
  have hdom : |1 - h ^ (1 - α)| < ‖1 - (h : ℂ) * (-((‖ξ‖ ^ 2 : ℝ) : ℂ))‖ := by
    have h1_ge : (1 : ℝ) ≤ ‖1 - (h : ℂ) * (-((‖ξ‖ ^ 2 : ℝ) : ℂ))‖ := by
      rw [mul_neg, sub_neg_eq_add, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [mul_nonneg hh.le (sq_nonneg ‖ξ‖)]
    exact habs_lt.trans_le h1_ge
  have hml := hasSum_discreteScaledWright_mul_inv_sub_pow hh hα0 hα1 (1 - α) hn hlam hdom
  rw [show α + (1 - α) = 1 by ring] at hml
  rw [hLHS, hterm, hml.tsum_eq]

/-! ### Proposition 5.4(iv): Second Moment -/

private lemma summable_norm_sq_mul_discreteScaledWright_mul_discreteGaussian {h α : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    Summable fun j : ℕ => ∫ x : E,
      ‖discreteScaledWright h α (1 - α) (n - 1) j *
        (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖ := by
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbd⟩ :=
    exists_abs_discreteScaledWright_le_geom hh hα0 hα1 hh2 (1 - α) (n - 1)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hpoly : Summable fun j : ℕ => ((j : ℝ) + 1) * q ^ j := by
    refine ((summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).add
      (summable_geometric_of_lt_one hq0.le hq1)).congr fun j => ?_
    simp only [pow_one]; ring
  refine (hpoly.mul_left (C * (2 * (Module.finrank ℝ E : ℝ) * h))).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
  have hint_eq : (∫ x : E, ‖discreteScaledWright h α (1 - α) (n - 1) j *
      (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖) =
      |discreteScaledWright h α (1 - α) (n - 1) j| *
        (2 * (Module.finrank ℝ E : ℝ) * ((j : ℝ) + 1) * h) := by
    have hpt : (fun x : E => ‖discreteScaledWright h α (1 - α) (n - 1) j *
        (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖) =
        fun x : E => |discreteScaledWright h α (1 - α) (n - 1) j| *
          (‖x‖ ^ 2 * discreteGaussian (j + 1) h x) := funext fun x => by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (discreteGaussian_nonneg (j + 1) hh.le x))]
    rw [hpt, integral_const_mul, (integral_norm_sq_mul_discreteGaussian (Nat.succ_pos j) hh).2]
    push_cast; rfl
  rw [hint_eq]
  calc |discreteScaledWright h α (1 - α) (n - 1) j| *
        (2 * (Module.finrank ℝ E : ℝ) * ((j : ℝ) + 1) * h)
      ≤ (C * q ^ j) * (2 * (Module.finrank ℝ E : ℝ) * ((j : ℝ) + 1) * h) := by
        gcongr; exact hbd j
    _ = C * (2 * (Module.finrank ℝ E : ℝ) * h) * (((j : ℝ) + 1) * q ^ j) := by ring

/-- **Proposition 5.4(iv)** (integrability, `main.tex:1090`):
`x ↦ ‖x‖² \mathcal{G}^α_{n,h}(x)` belongs to `L^1(E)` for `0 < α < 1`, `0 < h < 2 ^ ((1 - α)⁻¹)`,
and `1 ≤ n`. -/
theorem integrable_norm_sq_mul_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (_hn : 1 ≤ n) :
    Integrable (fun x : E => ‖x‖ ^ 2 * fundamentalSol h α n x) volume := by
  refine ⟨((continuous_norm.pow 2).aestronglyMeasurable).mul
    (measurable_fundamentalSol hh α n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let f : ℕ → E → ℝ := fun j x =>
    discreteScaledWright h α (1 - α) (n - 1) j * (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)
  have hae_le : (fun x : E => ‖‖x‖ ^ 2 * fundamentalSol h α n x‖ₑ) ≤ᵐ[volume]
      fun x : E => ∑' j : ℕ, ‖f j x‖ₑ := by
    filter_upwards [ae_summable_discreteScaledWright_mul_discreteGaussian (E := E)
      hh hα0 hα1 hh2 n] with x hs
    rw [fundamentalSol_apply, ← hs.tsum_mul_left]
    exact (congrArg eNorm (tsum_congr fun j => by dsimp [f]; ring)).trans_le
      eNorm_tsum_le_tsum_eNorm
  have hterm_meas : ∀ j : ℕ, Measurable fun x : E => ‖f j x‖ₑ := fun j =>
    (measurable_const.mul ((continuous_norm.pow 2).measurable.mul
      (measurable_discreteGaussian (Nat.succ_pos j) hh))).eNorm
  have hterm_int : ∀ j : ℕ, ∫⁻ x : E, ‖f j x‖ₑ = ENNReal.ofReal (∫ x : E, ‖f j x‖) := fun j =>
    (ofReal_integral_norm_eq_lintegral_eNorm
      ((integral_norm_sq_mul_discreteGaussian (Nat.succ_pos j) hh).1.const_mul _)).symm
  refine (lintegral_mono_ae hae_le).trans_lt ?_
  rw [lintegral_tsum (fun j => (hterm_meas j).aemeasurable)]
  simp_rw [hterm_int]
  have hs_int :=
    summable_norm_sq_mul_discreteScaledWright_mul_discreteGaussian (E := E) hh hα0 hα1 hh2 n
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs_int]
  exact ENNReal.ofReal_lt_top

/-- **Proposition 5.4(iv)** (`main.tex:1090, 1121–1127`): exact second
moment `∫_E ‖x‖² \mathcal{G}^α_{n,h}(x) dx = Γ(3) N h^α k^{α+1}(n - 1)` for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`. -/
theorem integral_norm_sq_mul_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (_hn : 1 ≤ n) :
    ∫ x : E, ‖x‖ ^ 2 * fundamentalSol h α n x =
      Real.Gamma 3 * (Module.finrank ℝ E : ℝ) * h ^ α * cesaroNumberReal (α + 1) (n - 1) := by
  let f : ℕ → E → ℝ := fun j x =>
    discreteScaledWright h α (1 - α) (n - 1) j * (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)
  have hF_int : ∀ j : ℕ, Integrable (f j) volume := fun j =>
    (integral_norm_sq_mul_discreteGaussian (Nat.succ_pos j) hh).1.const_mul _
  have hF_sum :=
    summable_norm_sq_mul_discreteScaledWright_mul_discreteGaussian (E := E) hh hα0 hα1 hh2 n
  have hhs := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hae_eq : (fun x : E => ∑' j : ℕ, f j x) =ᵐ[volume]
      fun x : E => ‖x‖ ^ 2 * fundamentalSol h α n x := by
    filter_upwards [ae_summable_discreteScaledWright_mul_discreteGaussian (E := E)
      hh hα0 hα1 hh2 n] with x hs
    rw [fundamentalSol_apply, ← hs.tsum_mul_left]
    exact tsum_congr fun j => by dsimp [f]; ring
  have hces2 : ∀ j : ℕ, cesaroNumberReal 2 j = (j : ℝ) + 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [cesaroNumberReal_succ, ih]
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj1]; push_cast; ring
  have hces_sum := (hasSum_discreteScaledWright_mul_cesaroNumberReal hh hα0 hα1 hh2 (1 - α) 2
    (n - 1)).mul_left (2 * (Module.finrank ℝ E : ℝ) * h)
  have hterm : (fun j : ℕ => ∫ x : E, f j x) = fun j : ℕ =>
      (2 * (Module.finrank ℝ E : ℝ) * h) *
        (discreteScaledWright h α (1 - α) (n - 1) j * cesaroNumberReal 2 j) := by
    ext j
    dsimp [f]
    rw [integral_const_mul, (integral_norm_sq_mul_discreteGaussian (Nat.succ_pos j) hh).2,
      hces2 j]
    push_cast; ring
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hh_pow : 2 * (Module.finrank ℝ E : ℝ) * h *
      (h ^ (1 - α + 2 * (α - 1)) * cesaroNumberReal (1 - α + 2 * α) (n - 1)) =
      Real.Gamma 3 * (Module.finrank ℝ E : ℝ) * h ^ α * cesaroNumberReal (α + 1) (n - 1) := by
    rw [hG3, show 1 - α + 2 * α = α + 1 by ring, show 1 - α + 2 * (α - 1) = α - 1 by ring]
    have hh_mul : h * h ^ (α - 1) = h ^ α := by
      conv_lhs => left; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh, show (1 : ℝ) + (α - 1) = α by ring]
    calc 2 * (Module.finrank ℝ E : ℝ) * h * (h ^ (α - 1) * cesaroNumberReal (α + 1) (n - 1))
        = 2 * (Module.finrank ℝ E : ℝ) * (h * h ^ (α - 1)) *
            cesaroNumberReal (α + 1) (n - 1) := by ring
      _ = _ := by rw [hh_mul]
  rw [← integral_congr_ae hae_eq, ← hhs.tsum_eq, hterm, hces_sum.tsum_eq, hh_pow]

end FoxHAndProperties

/-! ### Section 5 Source Discrepancy Counterexamples -/

section Errata

private lemma nine_rpow_half : (9 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 3 := by
  rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma discreteGaussian_nine_lower_bound (x : EuclideanSpace ℝ (Fin 1)) {j : ℕ}
    (hj : 3 ≤ j) :
    (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 36) / (18 * (j : ℝ)) ≤
      discreteGaussian (j + 1) 9 x := by
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hint_full := integrableOn_discreteGaussian_integrand_of_finrank_le_one
    (Nat.succ_pos j) (by norm_num : (0 : ℝ) < 9) hdim x
  rw [Nat.succ_sub_one] at hint_full
  have hint_full_jm1 : IntegrableOn (fun t : ℝ => Real.exp (-t / 9) * t ^ (j - 1))
      (Set.Ioi (0 : ℝ)) volume := by
    have h0 := Real.integrableOn_rpow_mul_exp_neg_mul (γ := ((j - 1 : ℕ) : ℝ))
      (c := (9 : ℝ)⁻¹) (by linarith [Nat.cast_nonneg (α := ℝ) (j - 1)]) (by norm_num)
    refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, show -t / 9 = -(9 : ℝ)⁻¹ * t by ring, mul_comm]
  have hIoi9 : (∫ t in Set.Ioi (9 : ℝ), Real.exp (-t / 9) * t ^ (j - 1)) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 9) * t ^ (j - 1)) -
        ∫ t in Set.Ioc (0 : ℝ) 9, Real.exp (-t / 9) * t ^ (j - 1) := by
    have hunion : Set.Ioc (0 : ℝ) 9 ∪ Set.Ioi 9 = Set.Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 9))
      measurableSet_Ioi
      (hint_full_jm1.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full_jm1.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
    rw [hunion] at hsplit
    linarith
  have hfull_eq : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 9) * t ^ (j - 1)) =
      (9 : ℝ) ^ j * ((j - 1).factorial : ℝ) := by
    have h0 := Real.integral_rpow_mul_exp_neg_mul (γ := ((j - 1 : ℕ) : ℝ))
      (c := (9 : ℝ)⁻¹) (by linarith [Nat.cast_nonneg (α := ℝ) (j - 1)]) (by norm_num)
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 9) * t ^ (j - 1)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((j - 1 : ℕ) : ℝ) * Real.exp (-(9 : ℝ)⁻¹ * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [Real.rpow_natCast, show -t / 9 = -(9 : ℝ)⁻¹ * t by ring, mul_comm]
    rw [hcongr, h0, show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by
        rw [Nat.cast_sub hj1, Nat.cast_one]; ring,
      Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv, Real.rpow_natCast,
      show (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hj1, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial, mul_comm]
  have hIoc_le : (∫ t in Set.Ioc (0 : ℝ) 9, Real.exp (-t / 9) * t ^ (j - 1)) ≤ (9 : ℝ) ^ j := by
    have hvol : volume (Set.Ioc (0 : ℝ) 9) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hconst : IntegrableOn (fun _ : ℝ => (9 : ℝ) ^ (j - 1)) (Set.Ioc (0 : ℝ) 9) volume :=
      integrableOn_const hvol
    have hmono := setIntegral_mono_on (hint_full_jm1.mono_set Set.Ioc_subset_Ioi_self)
      hconst measurableSet_Ioc fun t ht => by
      have ht0 : 0 ≤ t := ht.1.le
      have hexp1 : Real.exp (-t / 9) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpow : t ^ (j - 1) ≤ (9 : ℝ) ^ (j - 1) := pow_le_pow_left₀ ht0 ht.2 _
      exact (mul_le_mul hexp1 hpow (pow_nonneg ht0 _) zero_le_one).trans_eq (one_mul _)
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
    calc (9 : ℝ) * (9 : ℝ) ^ (j - 1) = (9 : ℝ) ^ (j - 1 + 1) := by rw [pow_succ]; ring
      _ = (9 : ℝ) ^ j := by rw [Nat.sub_add_cancel hj1]
  have hfac_ge2 : (2 : ℝ) ≤ ((j - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : 2 ≤ j - 1)
  have hIoi9_ge : (1 / 2 : ℝ) * (9 : ℝ) ^ j * ((j - 1).factorial : ℝ) ≤
      ∫ t in Set.Ioi (9 : ℝ), Real.exp (-t / 9) * t ^ (j - 1) := by
    rw [hIoi9, hfull_eq]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9) j]
  set c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 36)
  have hc_nn : 0 ≤ c := by positivity
  have hmono_9 : c * ∫ t in Set.Ioi (9 : ℝ), Real.exp (-t / 9) * t ^ (j - 1) ≤
      ∫ t in Set.Ioi (9 : ℝ), Real.exp (-t / 9) * t ^ j * TauCeti.heatKernel t x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hint_full_jm1.mono_set (Set.Ioi_subset_Ioi (by norm_num))).const_mul c)
      (hint_full.mono_set (Set.Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi fun t ht => ?_
    have ht9 : (9 : ℝ) < t := ht
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hhk_ge : c * t ^ (-1 : ℝ) ≤ TauCeti.heatKernel t x := by
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one,
        show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
        show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
        Real.mul_rpow (by positivity) ht0.le]
      have hrpow_le : t ^ (-1 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have hexp_le : Real.exp (-‖x‖ ^ 2 / 36) ≤ Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      dsimp [c]
      calc (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 36) * t ^ (-1 : ℝ)
          = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-1 : ℝ) * Real.exp (-‖x‖ ^ 2 / 36) := by ring
        _ ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
              Real.exp (-‖x‖ ^ 2 / (4 * t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hexp_le
              (Real.exp_pos _).le (by positivity)
    have hpow_jm1 : t ^ j * t ^ (-1 : ℝ) = t ^ (j - 1) := by
      rw [Real.rpow_neg_one]
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      have ht_ne : t ≠ 0 := ht0.ne'
      field_simp [ht_ne]
    calc c * (Real.exp (-t / 9) * t ^ (j - 1))
        = Real.exp (-t / 9) * t ^ j * (c * t ^ (-1 : ℝ)) := by
          rw [← hpow_jm1]; ring
      _ ≤ Real.exp (-t / 9) * t ^ j * TauCeti.heatKernel t x :=
          mul_le_mul_of_nonneg_left hhk_ge (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0.le _))
  have hmono_0 : ∫ t in Set.Ioi (9 : ℝ), Real.exp (-t / 9) * t ^ j * TauCeti.heatKernel t x ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 9) * t ^ j * TauCeti.heatKernel t x := by
    refine setIntegral_mono_set hint_full ?_
      (Eventually.of_forall fun _ ht => Set.Ioi_subset_Ioi (by norm_num) ht)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mem_Ioi.mp ht).le _))
      (TauCeti.heatKernel_pos ht x).le
  have hfac_rec : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
  have hpre_nn : 0 ≤ ((9 : ℝ) ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _)
      (Real.Gamma_pos_of_pos (by positivity)).le)
  rw [discreteGaussian_apply, Nat.add_sub_cancel]
  have hcomb : c * ((1 / 2 : ℝ) * (9 : ℝ) ^ j * ((j - 1).factorial : ℝ)) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 9) * t ^ j * TauCeti.heatKernel t x :=
    ((mul_le_mul_of_nonneg_left hIoi9_ge hc_nn).trans hmono_9).trans hmono_0
  have h9j_ne : (9 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hfac_ne : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc c / (18 * (j : ℝ))
      = ((9 : ℝ) ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
          (c * ((1 / 2 : ℝ) * (9 : ℝ) ^ j * ((j - 1).factorial : ℝ))) := by
        rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial j, hfac_rec, pow_succ]
        field_simp [h9j_ne, hfac_ne, hj_pos.ne']; ring
    _ ≤ ((9 : ℝ) ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 9) * t ^ j * TauCeti.heatKernel t x :=
        mul_le_mul_of_nonneg_left hcomb hpre_nn

/-- Counterexample to unconditioned `h > 0` claims in Theorem 5.1, Proposition 5.2, and
Proposition 5.4(ii) (`main.tex:903, 980, 1082`): at `h = 9, α = 1/2, n = 1` on `ℝ¹`, the
subordination series for `fundamentalSol 9 (1/2) 1 x` diverges for every `x`, so
`fundamentalSol 9 (1/2) 1 = 0`, `∫ fundamentalSol 9 (1/2) 1 = 0 ≠ 1`, and
`fracHeatSol 9 (1/2) (fun _ => 1)` fails `IsDistributionalFracHeatSol`. -/
theorem erratum_fundamentalSol_diverges_large_step :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 9 ∧ 1 ≤ (1 : ℕ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        ¬ Summable (fun j : ℕ =>
          discreteScaledWright 9 (1 / 2) (1 - (1 / 2 : ℝ)) (1 - 1) j *
            discreteGaussian (j + 1) 9 x)) ∧
      fundamentalSol 9 (1 / 2) 1 = (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      (∫ x : EuclideanSpace ℝ (Fin 1), fundamentalSol 9 (1 / 2) 1 x) ≠ 1 ∧
      ¬ IsDistributionalFracHeatSol 9 (1 / 2)
          (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ))
          (fracHeatSol 9 (1 / 2) (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ))) := by
  have hnot : ∀ x : EuclideanSpace ℝ (Fin 1),
      ¬ Summable (fun j : ℕ =>
        discreteScaledWright 9 (1 / 2) (1 - (1 / 2 : ℝ)) (1 - 1) j *
          discreteGaussian (j + 1) 9 x) := by
    intro x hs
    set L : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 36) / 6
    have hL_pos : 0 < L := by positivity
    have hge : ∀ j : ℕ, 3 ≤ j → L ≤
        ‖discreteScaledWright 9 (1 / 2) (1 - (1 / 2 : ℝ)) (1 - 1) j *
          discreteGaussian (j + 1) 9 x‖ := fun j hj => by
      have hw : discreteScaledWright 9 (1 / 2) (1 - (1 / 2 : ℝ)) (1 - 1) j =
          (3 : ℝ) * (-2 : ℝ) ^ j := by
        rw [Nat.sub_self, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
          discreteScaledWright_zero_left (by norm_num) (1 / 2) (1 / 2) j, nine_rpow_half]
        norm_num
      have hdg := discreteGaussian_nine_lower_bound x hj
      have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      rw [hw, norm_mul, Real.norm_of_nonneg (discreteGaussian_nonneg (j + 1) (by norm_num) x),
        Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc L = 3 * (j : ℝ) *
            ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 36) / (18 * (j : ℝ))) := by
            dsimp [L]; field_simp [hj_pos.ne']; ring
        _ ≤ 3 * (2 : ℝ) ^ j * discreteGaussian (j + 1) 9 x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hj2 (by norm_num)) hdg (by positivity)
              (by positivity)
    have hlim : L ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      (hs.tendsto_atTop_zero.norm.trans_eq (by simp : 𝓝 ‖(0 : ℝ)‖ = 𝓝 0))
      (eventually_ge_atTop 3 |>.mono fun j hj => hge j hj)
    linarith
  have hzero : fundamentalSol 9 (1 / 2) 1 = (0 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    ext x
    rw [fundamentalSol_apply, Pi.zero_apply]
    exact tsum_eq_zero_of_not_summable (hnot x)
  have hint : (∫ x : EuclideanSpace ℝ (Fin 1), fundamentalSol 9 (1 / 2) 1 x) ≠ 1 := by
    rw [hzero]; simp
  have hnot_sol : ¬ IsDistributionalFracHeatSol 9 (1 / 2)
      (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ))
      (fracHeatSol 9 (1 / 2) (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ))) := by
    intro hsol
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := b.normed volume
    have hφ_cd : ContDiff ℝ 2 φ := b.contDiff_normed
    have hφ_cs : HasCompactSupport φ := b.hasCompactSupport_normed
    have hpde := ((isDistributionalFracHeatSol_iff _ _ _ _).mp hsol).2 le_rfl φ hφ_cd hφ_cs
    have hu1 : fracHeatSol 9 (1 / 2) (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ)) 1 = 0 := by
      ext x
      rw [fracHeatSol_of_one_le _ _ _ le_rfl, hzero]
      simp [convolution_def]
    have hcap : ∀ x : EuclideanSpace ℝ (Fin 1),
        caputoFracDiff 9 (1 / 2)
          (fracHeatSol 9 (1 / 2) (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ))) 1 x =
            -(1 / 3) := by
      intro x
      rw [caputoFracDiff_def, fracSum_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        cesaroNumberReal_zero_right, one_smul, Pi.smul_apply, backwardDiff_def, Nat.sub_self,
        hu1, fracHeatSol_zero]
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, zero_sub]
      rw [nine_rpow_half]
      norm_num
    simp_rw [hcap, hu1, Pi.zero_apply, zero_mul] at hpde
    rw [integral_zero, integral_const_mul, show ∫ x, φ x = 1 from b.integral_normed,
      mul_one] at hpde
    norm_num at hpde
  exact ⟨by norm_num, by norm_num, by norm_num, le_rfl, hnot, hzero, hint, hnot_sol⟩

/-- Counterexample to unconditioned `ξ ∈ ℝ^N` in Proposition 5.4(iii) (`main.tex:1086`): at
`h = 1, α = 1/2, n = 1` and `ξ = (2 : ℝ) • EuclideanSpace.single 0 1` (`‖ξ‖² = 4 ≥ 1 = h^{-α}`),
`pdeFourier (fun x => (fundamentalSol 1 (1/2) 1 x : ℂ)) ξ = 1/5`, whereas the Mittag-Leffler
series diverges so `(1 : ℂ)⁻¹ * discreteMittagLeffler 1 (1/2) 1 (-4) 1 = 0`. -/
theorem erratum_prop5_4_iii_large_freq :
    let ξ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 1
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 1 ≤ (1 : ℕ) ∧
      (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ξ‖ ^ 2 ∧
      ¬ Summable (fun j : ℕ =>
        (((1 : ℝ) ^ ((1 / 2 : ℝ) * (j : ℝ) + 1) : ℝ) : ℂ) *
          cesaroNumber (((1 / 2 : ℝ) * (j : ℝ) + 1 : ℝ) : ℂ) (1 - 1) *
          (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ j) ∧
      pdeFourier (fun x : EuclideanSpace ℝ (Fin 1) => (fundamentalSol 1 (1 / 2) 1 x : ℂ)) ξ =
        (1 / 5 : ℂ) ∧
      (1 : ℂ)⁻¹ * discreteMittagLeffler 1 (1 / 2) 1 (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) 1 = 0 ∧
      pdeFourier (fun x : EuclideanSpace ℝ (Fin 1) => (fundamentalSol 1 (1 / 2) 1 x : ℂ)) ξ ≠
        (1 : ℂ)⁻¹ * discreteMittagLeffler 1 (1 / 2) 1 (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) 1 := by
  dsimp only
  set ξ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 1
  have hnorm : ‖ξ‖ ^ 2 = 4 := by
    have hs1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      simp
    rw [norm_smul, hs1, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hfs_eq : (fun x : EuclideanSpace ℝ (Fin 1) => (fundamentalSol 1 (1 / 2) 1 x : ℂ)) =
      fun x => (discreteGaussian 1 1 x : ℂ) := by
    ext x
    congr 1
    rw [fundamentalSol_apply, Nat.sub_self, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num]
    have hsw : ∀ j : ℕ, discreteScaledWright 1 (1 / 2) (1 / 2) 0 j =
        if j = 0 then 1 else 0 := fun j => by
      rw [discreteScaledWright_zero_left one_pos (1 / 2) (1 / 2) j, Real.one_rpow,
        Real.one_rpow, sub_self, one_mul]
      cases j with
      | zero => simp
      | succ k => simp
    rw [tsum_eq_single 0]
    · rw [hsw 0]; simp
    · intro j hj; rw [hsw j, ite_eq_right_iff.mpr fun h => absurd h hj, zero_mul]
  have hf_val : pdeFourier (fun x : EuclideanSpace ℝ (Fin 1) =>
      (fundamentalSol 1 (1 / 2) 1 x : ℂ)) ξ = (1 / 5 : ℂ) := by
    rw [hfs_eq, pdeFourier_discreteGaussian le_rfl one_pos ξ, hnorm]
    norm_num
  have hnot_ml : ¬ Summable (fun j : ℕ =>
      (((1 : ℝ) ^ ((1 / 2 : ℝ) * (j : ℝ) + 1) : ℝ) : ℂ) *
        cesaroNumber (((1 / 2 : ℝ) * (j : ℝ) + 1 : ℝ) : ℂ) (1 - 1) *
        (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ j) := by
    have hterm : (fun j : ℕ =>
        (((1 : ℝ) ^ ((1 / 2 : ℝ) * (j : ℝ) + 1) : ℝ) : ℂ) *
          cesaroNumber (((1 / 2 : ℝ) * (j : ℝ) + 1 : ℝ) : ℂ) (1 - 1) *
          (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ j) = fun j : ℕ => (-4 : ℂ) ^ j := by
      ext j
      rw [Nat.sub_self, cesaroNumber_zero_right, Real.one_rpow, hnorm]
      norm_num
    rw [hterm]
    intro hs
    have hge : ∀ j : ℕ, (1 : ℝ) ≤ ‖(-4 : ℂ) ^ j‖ := fun j => by
      rw [norm_pow, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      exact one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (hs.tendsto_atTop_zero.norm.trans_eq (by simp : 𝓝 ‖(0 : ℂ)‖ = 𝓝 0)) hge
    norm_num at h1
  have hml_zero : (1 : ℂ)⁻¹ * discreteMittagLeffler 1 (1 / 2) 1 (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) 1 = 0 := by
    rw [discreteMittagLeffler_apply, tsum_eq_zero_of_not_summable hnot_ml, mul_zero]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, ?_, hnot_ml, hf_val, hml_zero, ?_⟩
  · rw [hnorm, Real.one_rpow]; norm_num
  · rw [hf_val, hml_zero]; norm_num

end Errata

end Papers.arxiv_2102_10105

end
