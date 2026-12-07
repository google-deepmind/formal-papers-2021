module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A novel second-order
   nonstandard finite difference method for solving one-dimensional autonomous dynamical
   systems", arXiv:2105.15196, https://arxiv.org/abs/2105.15196, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106654. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15196.Scheme

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Exponential Nonstandard Denominator and Sharpness Witnesses

Formalization of Proposition 1 (`\label{Proposition1}`, `\eqref{eq:17}`) and unconditional scheme
existence from Subsection 3.2 of Manh Tuan Hoang, *A novel second-order nonstandard finite
difference method for solving one-dimensional autonomous dynamical systems*
(`TuanHM_ver2.tex`, `arXiv:2105.15196v3`), together with exact
sharpness and discrepancy counterexamples for `(H1)` and `(H2)` and a positive witness for the
quotient-bound stability theorem.

## Main declarations

* **Exponential nonstandard denominator, Proposition 1, and unconditional existence**:
  `Papers.«arxiv-2105.15196».expDenominatorRate`,
  `Papers.«arxiv-2105.15196».expDenominator`,
  `Papers.«arxiv-2105.15196».expDenominator_eq_integral`,
  `Papers.«arxiv-2105.15196».expDenominator_pos`,
  `Papers.«arxiv-2105.15196».isNonstandardDenominator_expDenominator`,
  `Papers.«arxiv-2105.15196».continuousOn_expDenominator`,
  `Papers.«arxiv-2105.15196».contDiff_expDenominator`,
  `Papers.«arxiv-2105.15196».expDenominator_zero`,
  `Papers.«arxiv-2105.15196».derivWithin_expDenominator_zero`,
  `Papers.«arxiv-2105.15196».iteratedDerivWithin_two_expDenominator_zero`,
  `Papers.«arxiv-2105.15196».expDenominator_mul_stability_lt_two`,
  `Papers.«arxiv-2105.15196».proposition1_expDenominator`,
  `Papers.«arxiv-2105.15196».nsfdStep_expDenominator_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».exists_nsfdStep_pos_elementaryStable_secondOrder`.
* **Source discrepancy witnesses and quotient-bound non-vacuity witness**:
  `Papers.«arxiv-2105.15196».cubicVanishDenom`,
  `Papers.«arxiv-2105.15196».not_isElementaryStableOn_cubicVanishDenom`,
  `Papers.«arxiv-2105.15196».logisticNegativeRate_counterexample`,
  `Papers.«arxiv-2105.15196».cubicDecay_lt_div_elementaryStable_witness`.

## Source correspondence

* `TuanHM_ver2.tex`, Section 3 (`\label{sec3}`), Subsection 3.2
  (lines 445–473):
  - Proposition 1 (`\label{Proposition1}`, `\eqref{eq:17}`):
    `Papers.«arxiv-2105.15196».expDenominatorRate`,
    `Papers.«arxiv-2105.15196».expDenominator`,
    `Papers.«arxiv-2105.15196».expDenominator_eq_integral`,
    `Papers.«arxiv-2105.15196».expDenominator_pos`,
    `Papers.«arxiv-2105.15196».isNonstandardDenominator_expDenominator`,
    `Papers.«arxiv-2105.15196».continuousOn_expDenominator`,
    `Papers.«arxiv-2105.15196».contDiff_expDenominator`,
    `Papers.«arxiv-2105.15196».expDenominator_zero`,
    `Papers.«arxiv-2105.15196».derivWithin_expDenominator_zero`,
    `Papers.«arxiv-2105.15196».iteratedDerivWithin_two_expDenominator_zero`,
    `Papers.«arxiv-2105.15196».expDenominator_mul_stability_lt_two`,
    `Papers.«arxiv-2105.15196».proposition1_expDenominator`,
    `Papers.«arxiv-2105.15196».nsfdStep_expDenominator_pos_elementaryStable_secondOrder`,
    `Papers.«arxiv-2105.15196».exists_nsfdStep_pos_elementaryStable_secondOrder`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 304–308, 340, and 435, Eq. `\eqref{eq:4}` and
  condition `(H1)` in Theorem `\ref{Maintheorem}`), the text requires only `\varphi(h, y) \ge 0`
  and omits regularity of `y \mapsto \varphi(h, y)`. Strict positivity `\varphi(h, y) > 0` for
  `h > 0, y \ge 0` (together with continuity of `y \mapsto \varphi(h, y)` for differentiability of
  the step map) is necessary for elementary stability: if `\varphi(h, y)` vanishes at some
  `h > 0` and `y \ge 0` with `f(y) \ne 0`, then `y` becomes a spurious fixed point of the scheme.
  Witness `Papers.«arxiv-2105.15196».not_isElementaryStableOn_cubicVanishDenom` constructs a
  `C^\infty` denominator `\varphi` satisfying `\varphi \ge 0`, `(H1)`, literal `(H2)`, `(H3)`, and
  `(H4)` for `y' = 1 - y^3` where elementary stability fails at `h = 1`.
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 359, 384–386, 437, and 460–463, Lemma 4
  (`\label{Maintheorem2}`), Eq. `\eqref{eq:9}`, condition `(H2)` in Theorem `\ref{Maintheorem}`,
  and Proposition `\ref{Proposition1}`), the paper divides by `2\beta f^-(y^*) - f'(y^*)` and states
  that `\lambda(y^*) > 0` for all `y^* \in \Omega^s`. Because `\lambda(y^*) = 2\beta f^-(y^*) -
  f'(y^*)` can be negative or zero when `\beta > 0`, `f^-(y^*) < 0`, and `f'(y^*) < 0` satisfy
  `2\beta f^-(y^*) \le f'(y^*)`, the cleared-denominator inequality
  `\varphi(h, y^*)(2\beta f^-(y^*) - f'(y^*)) < 2` is the exact condition for `J(y^*) > -1`,
  whereas the quotient bound `(H2)` reverses direction when `\lambda(y^*) < 0` (witnessed by
  `Papers.«arxiv-2105.15196».logisticNegativeRate_counterexample` on `f(y) = 2y - y^2` with
  `f^-(y) = -y`, `\beta = 5/4`, at `y^* = 2`, where `\lambda(2) = -3 < 0`).
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Exponential Nonstandard Denominator (`\eqref{eq:17}`) and Proposition 1 -/

/-- Rate function `-derivWithin f (Ici 0) y + 2 * β * fNeg y` governing `expDenominator`. -/
noncomputable def expDenominatorRate (f fNeg : ℝ → ℝ) (β y : ℝ) : ℝ :=
  -derivWithin f (Ici 0) y + 2 * β * fNeg y

theorem expDenominatorRate_def (f fNeg : ℝ → ℝ) (β y : ℝ) :
    expDenominatorRate f fNeg β y = -derivWithin f (Ici 0) y + 2 * β * fNeg y := rfl

@[simp, grind =]
theorem expDenominatorRate_apply (f fNeg : ℝ → ℝ) (β y : ℝ) :
    expDenominatorRate f fNeg β y = -derivWithin f (Ici 0) y + 2 * β * fNeg y := rfl

/-- State-dependent exponential nonstandard denominator function:
`(1 - Real.exp (-h * λ(y))) / λ(y)` when `λ(y) ≠ 0`, and `h` when `λ(y) = 0`, where
`λ(y) = expDenominatorRate f fNeg β y`. -/
noncomputable def expDenominator (f fNeg : ℝ → ℝ) (β h y : ℝ) : ℝ :=
  if expDenominatorRate f fNeg β y = 0 then h
  else (1 - Real.exp (-h * expDenominatorRate f fNeg β y)) / expDenominatorRate f fNeg β y

theorem expDenominator_def (f fNeg : ℝ → ℝ) (β h y : ℝ) :
    expDenominator f fNeg β h y =
      if expDenominatorRate f fNeg β y = 0 then h
      else (1 - Real.exp (-h * expDenominatorRate f fNeg β y)) / expDenominatorRate f fNeg β y :=
  rfl

@[simp, grind =]
theorem expDenominator_apply (f fNeg : ℝ → ℝ) (β h y : ℝ) :
    expDenominator f fNeg β h y =
      if expDenominatorRate f fNeg β y = 0 then h
      else (1 - Real.exp (-h * expDenominatorRate f fNeg β y)) / expDenominatorRate f fNeg β y :=
  rfl

/-- Integral representation of `expDenominator`: for every `h, y : ℝ`,
`expDenominator f fNeg β h y =
h * ∫ t in (0 : ℝ)..1, Real.exp (-t * h * expDenominatorRate f fNeg β y)`. -/
theorem expDenominator_eq_integral (f fNeg : ℝ → ℝ) (β h y : ℝ) :
    expDenominator f fNeg β h y =
      h * ∫ t in (0 : ℝ)..1, Real.exp (-t * h * expDenominatorRate f fNeg β y) := by
  let lam : ℝ := expDenominatorRate f fNeg β y
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t * h * lam)) (Icc 0 1) :=
    (Real.continuous_exp.comp ((continuous_id.neg.mul continuous_const).mul
      continuous_const)).continuousOn
  by_cases hlam : lam = 0
  · rw [expDenominator_apply]
    change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) =
      h * ∫ t in (0 : ℝ)..1, Real.exp (-t * h * lam)
    rw [ite_eq_left hlam]
    simp [hlam]
  · rw [expDenominator_apply]
    change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) =
      h * ∫ t in (0 : ℝ)..1, Real.exp (-t * h * lam)
    rw [ite_eq_right hlam]
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hc_ne : (-h * lam) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hh0) hlam
      have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ Real.exp ((-h * lam) * s) / (-h * lam))
            (Real.exp (-t * h * lam)) t := fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((-h * lam) * s))
            (Real.exp ((-h * lam) * t) * (-h * lam)) t := by
          simpa using ((hasDerivAt_id' t).const_mul (-h * lam)).exp
        convert hd.div_const (-h * lam) using 1
        rw [mul_div_cancel_right₀ _ hc_ne]; ring_nf
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (by fun_prop) hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
      rw [hftc, mul_one, mul_zero, Real.exp_zero]
      field_simp [hh0, hlam]; ring

/-- For every `h > 0` and every `y : ℝ`, `0 < expDenominator f fNeg β h y`. -/
theorem expDenominator_pos (f fNeg : ℝ → ℝ) (β : ℝ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    0 < expDenominator f fNeg β h y := by
  rw [expDenominator_eq_integral]
  refine mul_pos hh (intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨(1 / 2 : ℝ), by norm_num, ?_⟩)
  · exact (Real.continuous_exp.comp ((continuous_id.neg.mul continuous_const).mul
      continuous_const)).continuousOn
  · intro t _; exact (Real.exp_pos _).le
  · exact Real.exp_pos _

/-- `expDenominator f fNeg β` is a nonstandard denominator function for any `f, fNeg, β`. -/
theorem isNonstandardDenominator_expDenominator (f fNeg : ℝ → ℝ) (β : ℝ) :
    IsNonstandardDenominator (expDenominator f fNeg β) := by
  refine ⟨fun h hh y _ ↦ (expDenominator_pos f fNeg β hh y).le, fun y _ ↦ ?_⟩
  let lam : ℝ := expDenominatorRate f fNeg β y
  by_cases hlam : lam = 0
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards with h
    simp only [expDenominator_apply]
    change |((if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) - h)| ≤ 0 * ‖h ^ 2‖
    simp [hlam]
  · have h_ev : (fun h ↦ expDenominator f fNeg β h y - h) =ᶠ[𝓝[>] (0 : ℝ)]
        fun h ↦ (1 - Real.exp (-h * lam) - h * lam) / lam := by
      filter_upwards with h
      simp only [expDenominator_apply]
      change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) - h =
        (1 - Real.exp (-h * lam) - h * lam) / lam
      rw [ite_eq_right hlam]
      field_simp [hlam]
    let g : ℝ → ℝ := fun h ↦ (1 - Real.exp (-h * lam) - h * lam) / lam
    have hg : ContDiff ℝ 2 g := by fun_prop
    have hgt : (fun h ↦ g h - taylorWithinEval g 2 univ 0 h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 :=
      ((taylor_isLittleO_univ (x₀ := (0 : ℝ)) hg).isBigO.mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp only [sub_zero])
    have hg0 : g 0 = 0 := by simp [g]
    have hd1 : deriv g 0 = 0 := by
      have hd : HasDerivAt g 0 0 := by
        have harg : HasDerivAt (fun t : ℝ ↦ -t * lam) (-lam) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const lam
        have h1 : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (-h * lam)) lam 0 := by
          simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub harg.exp
        have h2 : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (-h * lam) - h * lam) (lam - lam) 0 :=
          h1.fun_sub (by simpa using (hasDerivAt_id' 0).mul_const lam)
        rw [sub_self] at h2
        simpa [g] using h2.div_const lam
      exact hd.deriv
    have h2term : (fun h : ℝ ↦ (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 g univ 0)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound |(2 : ℝ)⁻¹ * iteratedDerivWithin 2 g univ 0| ?_
      filter_upwards with h
      simp only [Real.norm_eq_abs]
      rw [show (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 g univ 0 =
        ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 g univ 0) * h ^ 2 by ring, abs_mul]
    refine (hgt.add h2term).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [h_ev] with h hev
    rw [hev]
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul, hg0, hd1,
      Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    dsimp [g]; ring

/-- If `f` is `C²` on `[0, ∞)` and `fNeg` is `C¹` on `[0, ∞)` (in particular `C⁰`), then
`y ↦ expDenominator f fNeg β h y` is continuous on `[0, ∞)` for every `h : ℝ`. -/
theorem continuousOn_expDenominator {f fNeg : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    (hfNeg : ContDiffOn ℝ 1 fNeg (Ici 0)) (β h : ℝ) :
    ContinuousOn (expDenominator f fNeg β h) (Ici 0) := by
  have hrate : ContinuousOn (expDenominatorRate f fNeg β) (Ici 0) := by
    have hf' : ContinuousOn (derivWithin f (Ici 0)) (Ici 0) :=
      (hf.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
    exact hf'.neg.add (continuousOn_const.mul hfNeg.continuousOn)
  have h_eq : EqOn (expDenominator f fNeg β h)
      (fun y ↦ h * ∫ t : unitInterval, Real.exp (-(t : ℝ) * h * expDenominatorRate f fNeg β y))
      (Ici 0) := fun y _ ↦ by
    rw [expDenominator_eq_integral, TauCeti.intervalIntegral_eq_integral_unitInterval]
  refine (continuousOn_const.mul ?_).congr h_eq
  let F : ℝ × unitInterval → ℝ :=
    fun p ↦ Real.exp (-(p.2 : ℝ) * h * expDenominatorRate f fNeg β p.1)
  have hF : ContinuousOn F (Ici (0 : ℝ) ×ˢ univ) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    exact ((continuous_subtype_val.comp continuous_snd).continuousOn.neg.mul continuousOn_const).mul
      (hrate.comp continuousOn_fst fun p hp ↦ hp.1)
  exact continuousOn_integral_of_compact_support isCompact_univ hF fun _ _ _ hmem ↦
    absurd (mem_univ _) hmem

/-- For every `y : ℝ`, `h ↦ expDenominator f fNeg β h y` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_expDenominator (f fNeg : ℝ → ℝ) (β y : ℝ) :
    ContDiff ℝ ⊤ (fun h ↦ expDenominator f fNeg β h y) := by
  let lam : ℝ := expDenominatorRate f fNeg β y
  by_cases hlam : lam = 0
  · have heq : (fun h ↦ expDenominator f fNeg β h y) = id := by
      ext h
      change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) = h
      rw [ite_eq_left hlam]
    rw [heq]; exact contDiff_id
  · have heq : (fun h ↦ expDenominator f fNeg β h y) =
        fun h ↦ (1 - Real.exp (-h * lam)) / lam := by
      ext h
      change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) =
        (1 - Real.exp (-h * lam)) / lam
      rw [ite_eq_right hlam]
    rw [heq]
    exact (contDiff_const.sub (contDiff_id.neg.mul contDiff_const).exp).div_const lam

/-- At step size `h = 0`, `expDenominator f fNeg β 0 y` vanishes. -/
theorem expDenominator_zero (f fNeg : ℝ → ℝ) (β y : ℝ) :
    expDenominator f fNeg β 0 y = 0 := by
  rw [expDenominator_eq_integral]; simp

/-- First right-derivative of `h ↦ expDenominator f fNeg β h y` at `h = 0` is `1`. -/
theorem derivWithin_expDenominator_zero (f fNeg : ℝ → ℝ) (β y : ℝ) :
    derivWithin (fun h ↦ expDenominator f fNeg β h y) (Ici 0) 0 = 1 := by
  let lam : ℝ := expDenominatorRate f fNeg β y
  have hd : HasDerivAt (fun h ↦ expDenominator f fNeg β h y) 1 0 := by
    by_cases hlam : lam = 0
    · have heq : (fun h ↦ expDenominator f fNeg β h y) = fun h ↦ h := by
        ext h
        change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) = h
        rw [ite_eq_left hlam]
      rw [heq]; exact hasDerivAt_id' (0 : ℝ)
    · have heq : (fun h ↦ expDenominator f fNeg β h y) =
          fun h ↦ (1 - Real.exp (-h * lam)) / lam := by
        ext h
        change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) =
          (1 - Real.exp (-h * lam)) / lam
        rw [ite_eq_right hlam]
      rw [heq]
      have h1 : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (-h * lam)) lam 0 := by
        have harg : HasDerivAt (fun h : ℝ ↦ -h * lam) (-lam) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const lam
        have hexp : HasDerivAt (fun h : ℝ ↦ Real.exp (-h * lam))
            (Real.exp (-(0 : ℝ) * lam) * (-lam)) 0 := harg.exp
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub hexp
      convert h1.div_const lam using 1
      rw [div_self hlam]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

/-- Second right-derivative of `h ↦ expDenominator f fNeg β h y` at `h = 0` equals
`derivWithin f (Ici 0) y - 2 * β * fNeg y`. -/
theorem iteratedDerivWithin_two_expDenominator_zero (f fNeg : ℝ → ℝ) (β y : ℝ) :
    iteratedDerivWithin 2 (fun h ↦ expDenominator f fNeg β h y) (Ici 0) 0 =
      derivWithin f (Ici 0) y - 2 * β * fNeg y := by
  let lam : ℝ := expDenominatorRate f fNeg β y
  have hu0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have h2_eq : iteratedDerivWithin 2 (fun h ↦ expDenominator f fNeg β h y) (Ici 0) 0 =
      iteratedDeriv 2 (fun h ↦ expDenominator f fNeg β h y) 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu0
        ((contDiff_expDenominator f fNeg β y).contDiffAt.of_le (by simp)) le_rfl]
  rw [h2_eq, iteratedDeriv_succ, iteratedDeriv_one]
  by_cases hlam : lam = 0
  · have h_ev : (fun h ↦ expDenominator f fNeg β h y) = fun h ↦ h := by
      ext h
      change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) = h
      rw [ite_eq_left hlam]
    rw [h_ev]
    have hlam0 : derivWithin f (Ici 0) y - 2 * β * fNeg y = 0 := by
      dsimp [lam, expDenominatorRate] at hlam; linarith
    simp [hlam0]
  · have h_ev : (fun h ↦ expDenominator f fNeg β h y) =
        fun h ↦ (1 - Real.exp (-h * lam)) / lam := by
      ext h
      change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) =
        (1 - Real.exp (-h * lam)) / lam
      rw [ite_eq_right hlam]
    have hd_all : ∀ h : ℝ, deriv (fun h ↦ (1 - Real.exp (-h * lam)) / lam) h =
        Real.exp (-h * lam) := fun h ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ -t * lam) (-lam) h := by
        simpa using (hasDerivAt_id' h).neg.mul_const lam
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * lam))
          (Real.exp (-h * lam) * (-lam)) h := harg.exp
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * lam))
          (0 - Real.exp (-h * lam) * (-lam)) h :=
        (hasDerivAt_const h (1 : ℝ)).fun_sub hexp
      rw [(h1.div_const lam).deriv]
      simp [field, hlam]
    rw [h_ev, funext hd_all]
    have h2 : HasDerivAt (fun h : ℝ ↦ Real.exp (-h * lam))
        (Real.exp (-(0 : ℝ) * lam) * (-lam)) 0 := by
      have harg : HasDerivAt (fun h : ℝ ↦ -h * lam) (-lam) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const lam
      exact harg.exp
    rw [h2.deriv]
    dsimp [lam, expDenominatorRate]
    simp; ring

/-- Cleared-denominator stability bound for `expDenominator`:
`expDenominator f fNeg β h y * (2 * β * fNeg y - derivWithin f (Ici 0) y) < 2` holds
unconditionally for ALL `h > 0` and ALL `y : ℝ` (regardless of the sign of
`2 * β * fNeg y - derivWithin f (Ici 0) y`). -/
theorem expDenominator_mul_stability_lt_two (f fNeg : ℝ → ℝ) (β : ℝ) {h : ℝ} (hh : 0 < h)
    (y : ℝ) :
    expDenominator f fNeg β h y * (2 * β * fNeg y - derivWithin f (Ici 0) y) < 2 := by
  let lam : ℝ := expDenominatorRate f fNeg β y
  have hlam_eq : 2 * β * fNeg y - derivWithin f (Ici 0) y = lam := by
    dsimp [lam, expDenominatorRate]; ring
  rw [hlam_eq]
  rcases lt_trichotomy lam 0 with hneg | hzero | hpos
  · exact (mul_neg_of_pos_of_neg (expDenominator_pos f fNeg β hh y) hneg).trans zero_lt_two
  · rw [hzero, mul_zero]; exact zero_lt_two
  · have h_eq : expDenominator f fNeg β h y * lam = 1 - Real.exp (-h * lam) := by
      change (if lam = 0 then h else (1 - Real.exp (-h * lam)) / lam) * lam =
        1 - Real.exp (-h * lam)
      rw [ite_eq_right hpos.ne']
      exact div_mul_cancel₀ _ hpos.ne'
    rw [h_eq]
    linarith [Real.exp_pos (-h * lam)]

/-- **Proposition 1 (`\label{Proposition1}`, `\eqref{eq:17}`)**: for any `C²` vector field `f`
on `[0, ∞)`, any `C¹` function `fNeg` on `[0, ∞)`, and any weight `β : ℝ`,
`expDenominator f fNeg β` satisfies `(H1)` (`IsNonstandardDenominator`, strict positivity for
`h > 0`, continuity in `y` on `[0, ∞)`, `C^∞` smoothness in `h`, vanishing at `h = 0`, and
right-derivative `1` at `h = 0`), the cleared-denominator stability bound `(H2)`, and the
second-derivative accuracy condition `(H3)`. -/
theorem proposition1_expDenominator {f fNeg : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    (hfNeg : ContDiffOn ℝ 1 fNeg (Ici 0)) (β : ℝ) :
    IsNonstandardDenominator (expDenominator f fNeg β) ∧
      (∀ h > 0, ∀ y : ℝ, 0 < expDenominator f fNeg β h y) ∧
      (∀ h : ℝ, ContinuousOn (expDenominator f fNeg β h) (Ici 0)) ∧
      (∀ y : ℝ, ContDiff ℝ ⊤ (fun h ↦ expDenominator f fNeg β h y)) ∧
      (∀ y : ℝ, expDenominator f fNeg β 0 y = 0) ∧
      (∀ y : ℝ, derivWithin (fun h ↦ expDenominator f fNeg β h y) (Ici 0) 0 = 1) ∧
      (∀ h > 0, ∀ y : ℝ,
        expDenominator f fNeg β h y * (2 * β * fNeg y - derivWithin f (Ici 0) y) < 2) ∧
      (∀ y : ℝ, iteratedDerivWithin 2 (fun h ↦ expDenominator f fNeg β h y) (Ici 0) 0 =
        derivWithin f (Ici 0) y - 2 * β * fNeg y) :=
  ⟨isNonstandardDenominator_expDenominator f fNeg β,
    fun _ hh y ↦ expDenominator_pos f fNeg β hh y,
    fun h ↦ continuousOn_expDenominator hf hfNeg β h,
    fun y ↦ contDiff_expDenominator f fNeg β y,
    fun y ↦ expDenominator_zero f fNeg β y,
    fun y ↦ derivWithin_expDenominator_zero f fNeg β y,
    fun _ hh y ↦ expDenominator_mul_stability_lt_two f fNeg β hh y,
    fun y ↦ iteratedDerivWithin_two_expDenominator_zero f fNeg β y⟩

/-- For any `C²` vector field `f` on `[0, ∞)` whose equilibria in `[0, ∞)` are hyperbolic, any
decomposition `IsPosMulNegDecomp f fPos fNeg`, and any weights `α, β` with `α + β = 1`, `α ≤ 0`,
and `0 ≤ β`, the NSFD scheme `nsfdStep fPos fNeg (expDenominator f fNeg β) α β` is
positivity-preserving, elementary stable relative to `[0, ∞)`, and accurate of order `2` on
`[0, ∞)`. -/
theorem nsfdStep_expDenominator_pos_elementaryStable_secondOrder {f fPos fNeg : ℝ → ℝ} {α β : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hαβ : α + β = 1) (hα : α ≤ 0) (hβ : 0 ≤ β) :
    IsPositivityPreserving (nsfdStep fPos fNeg (expDenominator f fNeg β) α β) ∧
      IsElementaryStableOn f (nsfdStep fPos fNeg (expDenominator f fNeg β) α β) (Ici 0) ∧
      IsOrderAccurateOn 2 f (nsfdStep fPos fNeg (expDenominator f fNeg β) α β) (Ici 0) := by
  obtain ⟨_, hpos, hcont, hcd, h0, hd1, hstab, hd2⟩ :=
    proposition1_expDenominator hf hdec.contDiffOn_neg β
  exact nsfdStep_pos_elementaryStable_secondOrder hf hdec hhyp hαβ hα hβ
    (fun h hh y _ ↦ hpos h hh y) (fun h _ ↦ hcont h)
    (fun y _ ↦ (hcd y).contDiffOn.of_le le_top)
    (fun y _ ↦ h0 y) (fun y _ ↦ hd1 y) (fun h hh yStar _ _ _ ↦ hstab h hh yStar)
    (fun y _ ↦ hd2 y)

/-- **Existence of a positivity-preserving, elementary stable, second-order NSFD scheme**:
for every `C²` vector field `f` on `[0, ∞)` with `0 ≤ f 0`, finitely many zeros on `[0, ∞)`, and
all equilibria in `[0, ∞)` hyperbolic, there exist `fPos`, `fNeg`, a nonstandard denominator `φ`,
and weights `α, β` satisfying `IsPosMulNegDecomp f fPos fNeg`, `α + β = 1`, `α ≤ 0`, and `0 ≤ β`
such that `nsfdStep fPos fNeg φ α β` is positivity-preserving, elementary stable relative to
`[0, ∞)`, and accurate of order `2` on `[0, ∞)`. -/
theorem exists_nsfdStep_pos_elementaryStable_secondOrder {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hf0 : 0 ≤ f 0)
    (hfin : {y ∈ Ici 0 | f y = 0}.Finite)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0) :
    ∃ (fPos fNeg : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (α β : ℝ),
      IsPosMulNegDecomp f fPos fNeg ∧ α + β = 1 ∧ α ≤ 0 ∧ 0 ≤ β ∧
      IsNonstandardDenominator φ ∧
      IsPositivityPreserving (nsfdStep fPos fNeg φ α β) ∧
      IsElementaryStableOn f (nsfdStep fPos fNeg φ α β) (Ici 0) ∧
      IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0) := by
  obtain ⟨fPos, fNeg, hdec⟩ := exists_pos_mul_neg_decomp hf hfin hf0
  refine ⟨fPos, fNeg, expDenominator f fNeg 1, 0, 1, hdec, by norm_num, le_rfl, zero_le_one,
    isNonstandardDenominator_expDenominator f fNeg 1, ?_⟩
  exact nsfdStep_expDenominator_pos_elementaryStable_secondOrder hf hdec hhyp (by norm_num) le_rfl
    zero_le_one

/-! ### 2. Source Discrepancy Counterexamples and Quotient-Bound Non-Vacuity Witness -/

/-- Smooth nonnegative denominator function
`h * (1 - h) ^ 2 / (1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3)`
that vanishes at step size `h = 1`. -/
noncomputable def cubicVanishDenom (h y : ℝ) : ℝ :=
  h * (1 - h) ^ 2 / (1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3)

theorem cubicVanishDenom_def (h y : ℝ) :
    cubicVanishDenom h y = h * (1 - h) ^ 2 / (1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3) := rfl

@[simp, grind =]
theorem cubicVanishDenom_apply (h y : ℝ) :
    cubicVanishDenom h y = h * (1 - h) ^ 2 / (1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3) := rfl

private lemma cubicVanishDenom_denom_pos {h y : ℝ} (hh : 0 ≤ h) :
    0 < 1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3 := by
  have h1 : 1 - 2 * h + 2 * h ^ 2 + h ^ 3 = (h - 1) ^ 2 + h ^ 2 + h ^ 3 := by ring
  nlinarith [sq_nonneg (h - 1), sq_nonneg h, sq_nonneg y, mul_nonneg (sq_nonneg y) hh]

private lemma cubicDecay_derivWithin {y : ℝ} (hy : y ∈ Ici (0 : ℝ)) :
    derivWithin (fun x : ℝ ↦ 1 - x ^ 3) (Ici 0) y = -3 * y ^ 2 := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 3) (-3 * y ^ 2) y := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 3) (0 - (3 : ℕ) * y ^ (3 - 1)) y :=
      (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 3 y)
    convert hsub using 1; norm_num
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

private lemma cubicDecay_eq_one_of_eq_zero {yStar : ℝ}
    (heq : (1 - yStar ^ 3 : ℝ) = 0) : yStar = 1 := by
  have hcube : yStar ^ 3 = 1 := by linarith
  have hfac : (yStar - 1) * (yStar ^ 2 + yStar + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | hquad
  · linarith
  · exfalso; nlinarith [sq_nonneg (yStar + 1 / 2)]

private lemma cubicDecay_finite_zeros :
    {y ∈ Ici (0 : ℝ) | (1 - y ^ 3 : ℝ) = 0}.Finite :=
  (Set.finite_singleton (1 : ℝ)).subset fun _ hy ↦ cubicDecay_eq_one_of_eq_zero hy.2

private lemma cubicDecay_hyperbolic :
    ∀ yStar ∈ Ici (0 : ℝ), (1 - yStar ^ 3 : ℝ) = 0 →
      derivWithin (fun x : ℝ ↦ 1 - x ^ 3) (Ici 0) yStar ≠ 0 := by
  intro yStar _ heq
  have h1 : yStar = 1 := cubicDecay_eq_one_of_eq_zero heq
  subst h1
  rw [cubicDecay_derivWithin (by norm_num)]; norm_num

private lemma cubicDecay_isPosMulNegDecomp :
    IsPosMulNegDecomp (fun y : ℝ ↦ 1 - y ^ 3) (fun _ ↦ 1) (fun y ↦ -y ^ 2) :=
  ⟨contDiffOn_const, contDiffOn_id.pow 2 |>.neg,
    const_mem_nonnegCone zero_le_one, fun y _ ↦ neg_nonpos.mpr (sq_nonneg y),
    fun y _ ↦ by ring⟩

/-- Counterexample showing necessity of strict positivity `0 < φ h y` (`h > 0`): for
`f(y) = 1 - y ^ 3` with `fPos(y) = 1`, `fNeg(y) = -y ^ 2`, `α = 0`, and `β = 1`, `f` is smooth with
`0 ≤ f 0`, finitely many zeros on `[0, ∞)`, and hyperbolic equilibria on `[0, ∞)`, and
`cubicVanishDenom` is a smooth nonstandard denominator satisfying the quotient stability bound and
second-order Taylor condition on `[0, ∞)`, yet `nsfdStep fPos fNeg cubicVanishDenom 0 1` fails
elementary stability on `[0, ∞)`. -/
theorem not_isElementaryStableOn_cubicVanishDenom :
    let f : ℝ → ℝ := fun y ↦ 1 - y ^ 3
    let fPos : ℝ → ℝ := fun _ ↦ 1
    let fNeg : ℝ → ℝ := fun y ↦ -y ^ 2
    ContDiff ℝ ⊤ f ∧ 0 ≤ f 0 ∧ {y ∈ Ici 0 | f y = 0}.Finite ∧
      (∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0) ∧
      IsPosMulNegDecomp f fPos fNeg ∧
      (∀ y : ℝ, ContDiffOn ℝ ⊤ (fun h ↦ cubicVanishDenom h y) (Ici 0)) ∧
      (∀ h ≥ 0, ContinuousOn (cubicVanishDenom h) (Ici 0)) ∧
      IsNonstandardDenominator cubicVanishDenom ∧
      (∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
        0 < 2 * (1 : ℝ) * fNeg yStar - derivWithin f (Ici 0) yStar ∧
          cubicVanishDenom h yStar <
            2 / (2 * (1 : ℝ) * fNeg yStar - derivWithin f (Ici 0) yStar)) ∧
      (∀ y ∈ Ici 0, iteratedDerivWithin 2 (fun h ↦ cubicVanishDenom h y) (Ici 0) 0 =
        derivWithin f (Ici 0) y - 2 * (1 : ℝ) * fNeg y) ∧
      ¬ IsElementaryStableOn f (nsfdStep fPos fNeg cubicVanishDenom 0 1) (Ici 0) := by
  dsimp only
  let f : ℝ → ℝ := fun y ↦ 1 - y ^ 3
  let fPos : ℝ → ℝ := fun _ ↦ 1
  let fNeg : ℝ → ℝ := fun y ↦ -y ^ 2
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const.sub (contDiff_id.pow 3)
  have h_cd_h : ∀ y : ℝ, ContDiffOn ℝ ⊤ (fun h ↦ cubicVanishDenom h y) (Ici 0) := fun y ↦ by
    have hden_cd :
        ContDiffOn ℝ ⊤ (fun h : ℝ ↦ 1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3) (Ici 0) :=
      (((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add
        (contDiffOn_const.mul (contDiffOn_id.pow 2))).add (contDiffOn_id.pow 3))
    exact (contDiffOn_id.mul ((contDiffOn_const.sub contDiffOn_id).pow 2)).div hden_cd
      fun h hh ↦ (cubicVanishDenom_denom_pos hh).ne'
  have h_cont_y : ∀ h ≥ 0, ContinuousOn (cubicVanishDenom h) (Ici 0) := fun h hh ↦ by
    refine ContinuousOn.div continuousOn_const ?_ fun y _ ↦ (cubicVanishDenom_denom_pos hh).ne'
    exact ((continuousOn_const.add (((continuousOn_id.pow 2).div_const 2).sub
      continuousOn_const |>.mul continuousOn_const)).add continuousOn_const).add continuousOn_const
  have h_nsd : IsNonstandardDenominator cubicVanishDenom := by
    refine ⟨fun h hh y _ ↦ div_nonneg (mul_nonneg hh.le (sq_nonneg _))
      (cubicVanishDenom_denom_pos hh.le).le, fun y _ ↦ ?_⟩
    let D : ℝ → ℝ := fun h ↦ 1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3
    have h_diff_eq2 : ∀ h ≥ 0, cubicVanishDenom h y - h =
        h ^ 2 * (-(y ^ 2 / 2) - h - h ^ 2) / D h := fun h hh ↦ by
      have hD : D h ≠ 0 := (cubicVanishDenom_denom_pos hh).ne'
      simp only [cubicVanishDenom_apply]
      change h * (1 - h) ^ 2 / D h - h = h ^ 2 * (-(y ^ 2 / 2) - h - h ^ 2) / D h
      field_simp [hD]; dsimp [D]; ring
    refine Asymptotics.IsBigO.of_bound (2 * (y ^ 2 / 2 + 2)) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with h hh
    have hD_low : 1 / 2 ≤ D h := by
      dsimp [D]
      have : -2 * h + 2 * h ^ 2 ≥ -1 / 2 := by nlinarith [sq_nonneg (h - 1 / 2)]
      nlinarith [mul_nonneg (sq_nonneg y) hh.1.le, pow_nonneg hh.1.le 3]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h_diff_eq2 h hh.1.le, abs_div,
      abs_of_pos (cubicVanishDenom_denom_pos hh.1.le), abs_mul, abs_pow]
    have hnum : |-(y ^ 2 / 2) - h - h ^ 2| ≤ y ^ 2 / 2 + 2 := by
      rw [show -(y ^ 2 / 2) - h - h ^ 2 = -(y ^ 2 / 2 + h + h ^ 2) by ring, abs_neg,
        abs_of_nonneg (add_nonneg (add_nonneg (by positivity) hh.1.le) (sq_nonneg h))]
      nlinarith [hh.1, hh.2]
    have hinv : (D h)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    calc |h| ^ 2 * |-(y ^ 2 / 2) - h - h ^ 2| / D h
        = |h| ^ 2 * |-(y ^ 2 / 2) - h - h ^ 2| * (D h)⁻¹ := div_eq_mul_inv _ _
      _ ≤ |h| ^ 2 * (y ^ 2 / 2 + 2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnum (sq_nonneg |h|)) hinv (inv_nonneg.mpr
          (cubicVanishDenom_denom_pos hh.1.le).le) (by positivity)
      _ = 2 * (y ^ 2 / 2 + 2) * |h| ^ 2 := by ring
  have h_h2 : ∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      0 < 2 * (1 : ℝ) * fNeg yStar - derivWithin f (Ici 0) yStar ∧
        cubicVanishDenom h yStar <
          2 / (2 * (1 : ℝ) * fNeg yStar - derivWithin f (Ici 0) yStar) := by
    intro h hh yStar _ heq _
    have h1 : yStar = 1 := cubicDecay_eq_one_of_eq_zero heq
    subst h1
    rw [cubicDecay_derivWithin (by norm_num)]
    dsimp [fNeg]
    norm_num
    have hden : 0 < 1 + -(3 / 2 * h) + 2 * h ^ 2 + h ^ 3 := by
      have := cubicVanishDenom_denom_pos (y := 1) hh.le
      linarith
    rw [div_lt_iff₀ hden]
    nlinarith [sq_nonneg h, pow_nonneg hh.le 3]
  have h_h3 : ∀ y ∈ Ici 0, iteratedDerivWithin 2 (fun h ↦ cubicVanishDenom h y) (Ici 0) 0 =
      derivWithin f (Ici 0) y - 2 * (1 : ℝ) * fNeg y := by
    intro y hy
    rw [cubicDecay_derivWithin hy]
    dsimp [fNeg]
    rw [show (-3 * y ^ 2 - 2 * (1 : ℝ) * (-y ^ 2)) = -y ^ 2 by ring]
    let D : ℝ → ℝ := fun h ↦ 1 + (y ^ 2 / 2 - 2) * h + 2 * h ^ 2 + h ^ 3
    let N : ℝ → ℝ := fun h ↦ h * (1 - h) ^ 2
    let φy : ℝ → ℝ := fun h ↦ cubicVanishDenom h y
    have hφ_c3 : ContDiffOn ℝ 3 φy (Ici 0) := (h_cd_h y).of_le (by norm_num)
    have hrem : (fun h ↦ φy h - (0 + h * 1 + h ^ 2 / 2 * (-y ^ 2))) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ 3 := by
      have h_id : ∀ h ≥ 0, φy h - (h - y ^ 2 / 2 * h ^ 2) =
          h ^ 3 * (y ^ 2 * (y ^ 2 / 4 - 1) - 1 + h * (y ^ 2 - 1) + h ^ 2 * (y ^ 2 / 2)) /
            D h := fun h hh ↦ by
        have hD : D h ≠ 0 := (cubicVanishDenom_denom_pos hh).ne'
        simp only [φy, cubicVanishDenom_apply]
        change h * (1 - h) ^ 2 / D h - (h - y ^ 2 / 2 * h ^ 2) = _
        field_simp [hD]; dsimp [D]; ring
      let B : ℝ := |y ^ 2 * (y ^ 2 / 4 - 1) - 1| + |y ^ 2 - 1| + |y ^ 2 / 2|
      refine Asymptotics.IsBigO.of_bound (2 * B) ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with h hh
      have hD_low : 1 / 2 ≤ D h := by
        dsimp [D]
        have : -2 * h + 2 * h ^ 2 ≥ -1 / 2 := by nlinarith [sq_nonneg (h - 1 / 2)]
        nlinarith [mul_nonneg (sq_nonneg y) hh.1.le, pow_nonneg hh.1.le 3]
      have hinv : (D h)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hnum_le :
          |y ^ 2 * (y ^ 2 / 4 - 1) - 1 + h * (y ^ 2 - 1) + h ^ 2 * (y ^ 2 / 2)| ≤ B := by
        have h1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact hh.2.le
        have h2 : |h ^ 2| ≤ 1 := by
          rw [abs_of_pos (sq_pos_of_pos hh.1)]; nlinarith [hh.1, hh.2]
        calc |y ^ 2 * (y ^ 2 / 4 - 1) - 1 + h * (y ^ 2 - 1) + h ^ 2 * (y ^ 2 / 2)|
            ≤ |y ^ 2 * (y ^ 2 / 4 - 1) - 1 + h * (y ^ 2 - 1)| + |h ^ 2 * (y ^ 2 / 2)| :=
              abs_add_le _ _
          _ ≤ |y ^ 2 * (y ^ 2 / 4 - 1) - 1| + |h * (y ^ 2 - 1)| + |h ^ 2 * (y ^ 2 / 2)| := by
              linarith [abs_add_le (y ^ 2 * (y ^ 2 / 4 - 1) - 1) (h * (y ^ 2 - 1))]
          _ = |y ^ 2 * (y ^ 2 / 4 - 1) - 1| + |h| * |y ^ 2 - 1| + |h ^ 2| * |y ^ 2 / 2| := by
              simp only [abs_mul]
          _ ≤ |y ^ 2 * (y ^ 2 / 4 - 1) - 1| + 1 * |y ^ 2 - 1| + 1 * |y ^ 2 / 2| := by
              gcongr
          _ = B := by dsimp [B]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show φy h - (0 + h * 1 + h ^ 2 / 2 * -y ^ 2) = φy h - (h - y ^ 2 / 2 * h ^ 2) by ring,
        h_id h hh.1.le, abs_div, abs_of_pos (cubicVanishDenom_denom_pos hh.1.le),
        abs_mul, abs_pow, div_eq_mul_inv]
      calc |h| ^ 3 * |y ^ 2 * (y ^ 2 / 4 - 1) - 1 + h * (y ^ 2 - 1) + h ^ 2 * (y ^ 2 / 2)| *
            (D h)⁻¹
          ≤ |h| ^ 3 * B * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnum_le (pow_nonneg (abs_nonneg h) 3)) hinv
              (inv_nonneg.mpr (cubicVanishDenom_denom_pos hh.1.le).le) (by positivity)
        _ = 2 * B * |h| ^ 3 := by ring
    have htaylor := (taylor_isLittleO (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0)
      hφ_c3).isBigO.mono (nhdsWithin_mono 0 fun _ hh ↦ (mem_Ioi.mp hh).le)
    have hφ0 : φy 0 = 0 := by simp [φy, cubicVanishDenom_apply]
    have hφ1 : derivWithin φy (Ici 0) 0 = 1 := by
      have hD0 : D 0 = 1 := by simp [D]
      have hDd : HasDerivAt D (y ^ 2 / 2 - 2) 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ 1 + (y ^ 2 / 2 - 2) * h) (y ^ 2 / 2 - 2) 0 := by
          simpa using
            (hasDerivAt_const 0 (1 : ℝ)).fun_add ((hasDerivAt_id' 0).const_mul (y ^ 2 / 2 - 2))
        have h2 : HasDerivAt (fun h : ℝ ↦ 2 * h ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)
        have h3 : HasDerivAt (fun h : ℝ ↦ h ^ 3) 0 0 := by
          simpa using (hasDerivAt_pow 3 (0 : ℝ))
        simpa [D] using (h1.fun_add h2).fun_add h3
      have hNd : HasDerivAt N 1 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ (1 - h) ^ 2) (-2) 0 := by
          have hsub : HasDerivAt (fun h : ℝ ↦ 1 - h) (-1) 0 := by
            simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)
          simpa using hsub.fun_pow 2
        simpa [N] using (hasDerivAt_id' 0).fun_mul h1
      have hdiv : HasDerivAt φy 1 0 := by
        simpa [φy, cubicVanishDenom_apply, N, D, hD0] using hNd.fun_div hDd (by simp [hD0])
      exact hdiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
    have hquad : (fun h : ℝ ↦ h ^ 2 / 2 * (iteratedDerivWithin 2 φy (Ici 0) 0 - (-y ^ 2)))
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
      have h3term : (fun h : ℝ ↦ (6 : ℝ)⁻¹ * h ^ 3 *
          iteratedDerivWithin 3 φy (Ici 0) 0) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
        refine Asymptotics.IsBigO.of_bound |(6 : ℝ)⁻¹ * iteratedDerivWithin 3 φy (Ici 0) 0| ?_
        filter_upwards with h
        simp only [Real.norm_eq_abs]
        rw [show (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 φy (Ici 0) 0 =
          ((6 : ℝ)⁻¹ * iteratedDerivWithin 3 φy (Ici 0) 0) * h ^ 3 by ring, abs_mul]
      have htaylor' : (fun h ↦ φy h - taylorWithinEval φy 3 (Ici 0) 0 h) =O[𝓝[>] (0 : ℝ)]
          fun h ↦ h ^ 3 := by simpa [sub_zero] using htaylor
      refine ((hrem.sub htaylor').sub h3term).congr' (Eventually.of_forall fun h ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, smul_eq_mul, hφ0, Nat.factorial_one, pow_one,
        iteratedDerivWithin_one, hφ1, Nat.factorial_two, Nat.cast_ofNat]
      norm_num [Nat.factorial]
      ring
    have hdiff0 := eq_zero_of_mul_sq_isBigO_cube <| hquad.congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    dsimp [φy] at hdiff0
    linarith
  have hnot : ¬ IsElementaryStableOn f (nsfdStep fPos fNeg cubicVanishDenom 0 1) (Ici 0) := by
    intro hstab
    have hfix1 := (hstab 1 zero_lt_one).1
    have h0_fp :
        (0 : ℝ) ∈ {y ∈ Ici 0 | Function.IsFixedPt (nsfdStep fPos fNeg cubicVanishDenom 0 1 1) y} :=
      ⟨le_rfl, by change nsfdStep fPos fNeg cubicVanishDenom 0 1 1 0 = 0
                  simp [nsfdStep_apply, cubicVanishDenom_apply]⟩
    rw [hfix1] at h0_fp
    have h0_eq : f 0 = 0 := h0_fp.2
    change 1 - (0 : ℝ) ^ 3 = 0 at h0_eq
    norm_num at h0_eq
  exact ⟨hf_cd, by norm_num, cubicDecay_finite_zeros, cubicDecay_hyperbolic,
    cubicDecay_isPosMulNegDecomp, h_cd_h, h_cont_y, h_nsd, h_h2, h_h3, hnot⟩

/-- Negative-rate witness for the quotient stability inequality: for `f(y) = 2 * y - y ^ 2` with
`fPos(y) = 2 * y`, `fNeg(y) = -y`, `α = -1 / 4`, `β = 5 / 4`, and `φ = expDenominator f fNeg β`,
`f` is smooth with `0 ≤ f 0`, finitely many zeros on `[0, ∞)`, and hyperbolic equilibria on
`[0, ∞)`, `2` is a stable equilibrium with `2 * β * fNeg 2 - derivWithin f (Ici 0) 2 = -3 < 0`, and
the quotient bound `φ h 2 < 2 / (2 * β * fNeg 2 - derivWithin f (Ici 0) 2)` fails for every
`h > 0`, while `nsfdStep fPos fNeg φ α β` remains positivity-preserving, elementary stable on
`[0, ∞)`, and accurate of order `2` on `[0, ∞)`. -/
theorem logisticNegativeRate_counterexample :
    let f : ℝ → ℝ := fun y ↦ 2 * y - y ^ 2
    let fPos : ℝ → ℝ := fun y ↦ 2 * y
    let fNeg : ℝ → ℝ := fun y ↦ -y
    let α : ℝ := -1 / 4
    let β : ℝ := 5 / 4
    let φ : ℝ → ℝ → ℝ := expDenominator f fNeg β
    ContDiff ℝ ⊤ f ∧ 0 ≤ f 0 ∧ {y ∈ Ici 0 | f y = 0}.Finite ∧
      (∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0) ∧
      IsPosMulNegDecomp f fPos fNeg ∧ α + β = 1 ∧ α ≤ 0 ∧ 0 ≤ β ∧
      f 2 = 0 ∧ derivWithin f (Ici 0) 2 < 0 ∧
      2 * β * fNeg 2 - derivWithin f (Ici 0) 2 = -3 ∧
      (∀ h > 0, ¬ (φ h 2 < 2 / (2 * β * fNeg 2 - derivWithin f (Ici 0) 2))) ∧
      IsPositivityPreserving (nsfdStep fPos fNeg φ α β) ∧
      IsElementaryStableOn f (nsfdStep fPos fNeg φ α β) (Ici 0) ∧
      IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0) := by
  dsimp only
  let f : ℝ → ℝ := fun y ↦ 2 * y - y ^ 2
  let fPos : ℝ → ℝ := fun y ↦ 2 * y
  let fNeg : ℝ → ℝ := fun y ↦ -y
  have hf_cd : ContDiff ℝ ⊤ f := (contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2)
  have hf_deriv : ∀ y ∈ Ici (0 : ℝ), derivWithin f (Ici 0) y = 2 - 2 * y := fun y hy ↦ by
    have hd : HasDerivAt f (2 - 2 * y) y := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 * 1 - (2 : ℕ) * y ^ (2 - 1)) y :=
        ((hasDerivAt_id' y).const_mul 2).sub (hasDerivAt_pow 2 y)
      convert hsub using 1; norm_num
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)
  have hfin : {y ∈ Ici 0 | f y = 0}.Finite := by
    refine ((Set.finite_singleton (2 : ℝ)).insert (0 : ℝ)).subset fun y hy ↦ ?_
    have hfac : y * (2 - y) = 0 := by dsimp [f] at hy; linarith [hy.2]
    rcases mul_eq_zero.mp hfac with rfl | h2
    · exact mem_insert 0 _
    · exact mem_insert_of_mem 0 (by linarith : y = 2)
  have hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0 := by
    intro yStar hyStar heq
    rw [hf_deriv yStar hyStar]
    have hfac : yStar * (2 - yStar) = 0 := by dsimp [f] at heq; linarith
    rcases mul_eq_zero.mp hfac with rfl | h2
    · norm_num
    · have : yStar = 2 := by linarith
      subst this; norm_num
  have hdec : IsPosMulNegDecomp f fPos fNeg :=
    ⟨contDiffOn_const.mul contDiffOn_id, contDiffOn_id.neg,
      fun y (hy : 0 ≤ y) ↦ by dsimp [fPos]; linarith,
      fun y (hy : 0 ≤ y) ↦ by dsimp [fNeg]; linarith,
      fun y _ ↦ by dsimp [f, fPos, fNeg]; ring⟩
  have hmain := nsfdStep_expDenominator_pos_elementaryStable_secondOrder (α := (-1 / 4 : ℝ))
    (β := (5 / 4 : ℝ)) (hf_cd.contDiffOn.of_le le_top) hdec hhyp
    (by norm_num) (by norm_num) (by norm_num)
  have hd2 : derivWithin f (Ici 0) 2 = -2 := by
    rw [hf_deriv 2 (by norm_num)]; norm_num
  refine ⟨hf_cd, by norm_num, hfin, hhyp, hdec, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [hd2]; norm_num, ?_, ?_, hmain⟩
  · change 2 * (5 / 4 : ℝ) * -(2 : ℝ) - derivWithin f (Ici 0) 2 = -3
    rw [hd2]; norm_num
  · intro h hh hlt
    change expDenominator f fNeg (5 / 4) h 2 <
        2 / (2 * (5 / 4 : ℝ) * -(2 : ℝ) - derivWithin f (Ici 0) 2) at hlt
    rw [hd2] at hlt
    have hpos := expDenominator_pos f fNeg (5 / 4) hh 2
    linarith

/-- Positive non-vacuity witness for `isElementaryStableOn_nsfdStep_of_lt_div`: for
`f(y) = 1 - y ^ 3` with `fPos(y) = 1`, `fNeg(y) = -y ^ 2`, `α = 0`, `β = 1`, and
`φ = expDenominator f fNeg 1`, `f` is smooth with `0 ≤ f 0`, finitely many zeros on `[0, ∞)`, and
hyperbolic equilibria on `[0, ∞)`, the effective stability rate
`2 * β * fNeg yStar - derivWithin f (Ici 0) yStar = 1 > 0` is strictly positive at the unique
stable equilibrium `yStar = 1`, the quotient stability bound
`φ h yStar < 2 / (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar)` holds for all `h > 0`, and
`nsfdStep fPos fNeg φ 0 1` is positivity-preserving, elementary stable on `[0, ∞)` (via
`isElementaryStableOn_nsfdStep_of_lt_div`), and accurate of order `2` on `[0, ∞)`. -/
theorem cubicDecay_lt_div_elementaryStable_witness :
    let f : ℝ → ℝ := fun y ↦ 1 - y ^ 3
    let fPos : ℝ → ℝ := fun _ ↦ 1
    let fNeg : ℝ → ℝ := fun y ↦ -y ^ 2
    let α : ℝ := 0
    let β : ℝ := 1
    let φ : ℝ → ℝ → ℝ := expDenominator f fNeg β
    ContDiff ℝ ⊤ f ∧ 0 ≤ f 0 ∧ {y ∈ Ici 0 | f y = 0}.Finite ∧
      (∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0) ∧
      IsPosMulNegDecomp f fPos fNeg ∧ α + β = 1 ∧ α ≤ 0 ∧ 0 ≤ β ∧
      (∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
        0 < 2 * β * fNeg yStar - derivWithin f (Ici 0) yStar) ∧
      (∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
        φ h yStar < 2 / (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar)) ∧
      IsPositivityPreserving (nsfdStep fPos fNeg φ α β) ∧
      IsElementaryStableOn f (nsfdStep fPos fNeg φ α β) (Ici 0) ∧
      IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0) := by
  dsimp only
  let f : ℝ → ℝ := fun y ↦ 1 - y ^ 3
  let fPos : ℝ → ℝ := fun _ ↦ 1
  let fNeg : ℝ → ℝ := fun y ↦ -y ^ 2
  let φ : ℝ → ℝ → ℝ := expDenominator f fNeg 1
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const.sub (contDiff_id.pow 3)
  have hdec : IsPosMulNegDecomp f fPos fNeg := cubicDecay_isPosMulNegDecomp
  obtain ⟨_, hφ_pos, hφ_cont, hφ_cd, hφ_0, hφ_d1, hφ_stab, hφ_d2⟩ :=
    proposition1_expDenominator (hf_cd.contDiffOn.of_le le_top) hdec.contDiffOn_neg 1
  have hrate_pos : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      0 < 2 * (1 : ℝ) * fNeg yStar - derivWithin f (Ici 0) yStar := by
    intro yStar _ heq _
    have h1 : yStar = 1 := cubicDecay_eq_one_of_eq_zero heq
    subst h1
    rw [cubicDecay_derivWithin (by norm_num)]
    dsimp [fNeg]
    norm_num
  have hstab : ∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      φ h yStar < 2 / (2 * (1 : ℝ) * fNeg yStar - derivWithin f (Ici 0) yStar) :=
    fun h hh yStar hyStar heq hd ↦
      (lt_div_iff₀ (hrate_pos yStar hyStar heq hd)).mpr (hφ_stab h hh yStar)
  have hpos : IsPositivityPreserving (nsfdStep fPos fNeg φ 0 1) :=
    isPositivityPreserving_nsfdStep hdec.pos_mem_nonnegCone hdec.neg_mem_nonposCone
      (fun h hh y _ ↦ (hφ_pos h hh y).le) le_rfl zero_le_one
  have helem : IsElementaryStableOn f (nsfdStep fPos fNeg φ 0 1) (Ici 0) :=
    isElementaryStableOn_nsfdStep_of_lt_div hdec cubicDecay_hyperbolic (by norm_num) le_rfl
      zero_le_one (fun h hh y _ ↦ hφ_pos h hh y) (fun h _ ↦ hφ_cont h) hrate_pos hstab
  have hacc : IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ 0 1) (Ici 0) :=
    isOrderAccurateOn_two_nsfdStep (hf_cd.contDiffOn.of_le le_top) hdec (by norm_num) zero_le_one
      (fun h hh y _ ↦ (hφ_pos h hh y).le)
      (fun y _ ↦ (hφ_cd y).contDiffOn.of_le le_top)
      (fun y _ ↦ hφ_0 y) (fun y _ ↦ hφ_d1 y) (fun y _ ↦ hφ_d2 y)
  exact ⟨hf_cd, by norm_num, cubicDecay_finite_zeros, cubicDecay_hyperbolic, hdec,
    by norm_num, le_rfl, zero_le_one, hrate_pos, hstab, hpos, helem, hacc⟩

end Papers.arxiv_2105_15196
