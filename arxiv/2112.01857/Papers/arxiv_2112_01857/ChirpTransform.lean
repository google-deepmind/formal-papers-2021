module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Properties of the Chirp Transform

This module formalizes the chirp transform and its basic harmonic analysis properties from
Section 2.2 of Chen and Wu (`arXiv:2112.01857v2`).

## Main declarations

- `Papers.«arxiv-2112.01857».chirpTransform`: the chirp transform
  `(Tf)(λ) = ∫ x : ℝ, f(x) * exp(-π * i * λ * x²)`.
- `Papers.«arxiv-2112.01857».norm_intervalIntegral_chirp_le`: uniform `O(λ^(-1/2))` oscillatory
  integral bound on finite intervals `[a, b]`.
- `Papers.«arxiv-2112.01857».improperChirpIic`: the improper Fresnel chirp integral
  `lim_{R → ∞} ∫ t in (-R)..x, exp(-π * i * λ * t²)`, together with convergence, uniform bound,
  and derivative.
- `Papers.«arxiv-2112.01857».InW011` and
  `Papers.«arxiv-2112.01857».norm_chirpTransform_le_of_inW011`:
  `O(‖f'‖₁ λ^(-1/2))` decay of the chirp transform for `f ∈ W₀^{1,1}(ℝ)`.
- `Papers.«arxiv-2112.01857».uniformContinuous_chirpTransform`: uniform continuity of `Tf` for
  `f ∈ L¹(ℝ)`.
- `Papers.«arxiv-2112.01857».hasDerivAt_chirpTransform`: differentiation formula
  `(d/dλ)(Tf)(λ) = -π i T(x² f)(λ)` when `f, x² f ∈ L¹(ℝ)`.
- `Papers.«arxiv-2112.01857».IsWeakType`, `Papers.«arxiv-2112.01857».not_isWeakType_chirpTransform`,
  and `Papers.«arxiv-2112.01857».not_isWeakType_two_two_chirpTransform`: failure of weak-type
  `(p, q)` inequalities whenever `2q/p - 2q + 4 ≠ 0`, in particular weak-type `(2, 2)`.

## Source correspondence

- Definition 3 (`def:chirp transform`, `arxiv.tex:221-227`): `chirpTransform`,
  `norm_chirpTransform_le_integral_norm`.
- Lemma 2 (`lemma decay of chirp transform`, `arxiv.tex:235-264`):
  `norm_intervalIntegral_chirp_le`, `improperChirpIic`, `tendsto_intervalIntegral_chirp_Iic`,
  `norm_improperChirpIic_le`, `hasDerivAt_improperChirpIic`, `norm_improperChirpUniv_le`.
- Proposition 1 (`prop CT decay`, `arxiv.tex:268-283`): `InW011`,
  `norm_chirpTransform_le_of_inW011`.
- Proposition 2 (`prop unif cont`, `arxiv.tex:289-302`): `uniformContinuous_chirpTransform`.
- Proposition 3 (`arxiv.tex:307-316`): `hasDerivAt_chirpTransform`.
- Proposition 4 (`arxiv.tex:326-353`) and Corollary 1 (`arxiv.tex:355-357`):
  `IsWeakType`, `not_isWeakType_chirpTransform`, `not_isWeakType_two_two_chirpTransform`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open MeasureTheory Filter Topology

/-! ### Definition 3: Chirp Transform -/

/-- The chirp transform `(Tf)(λ) = ∫ x : ℝ, f(x) * exp(-π * i * λ * x²)` of `f : ℝ → ℂ`
at chirp rate `λ : ℝ`. -/
@[expose] def chirpTransform (f : ℝ → ℂ) (lam : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)

/-- Definitional equality for `chirpTransform`. -/
theorem chirpTransform_def :
    chirpTransform = fun (f : ℝ → ℂ) (lam : ℝ) ↦
      ∫ x : ℝ, f x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `chirpTransform`. -/
@[simp]
theorem chirpTransform_apply (f : ℝ → ℂ) (lam : ℝ) :
    chirpTransform f lam =
      ∫ x : ℝ, f x * Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) :=
  rfl

private lemma norm_chirpKernel (lam x : ℝ) :
    ‖Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2).re = 0 := by
    have h1 : (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2 : ℂ) =
        ((-Real.pi * lam * x ^ 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- The chirp transform is bounded pointwise by the `L¹` norm of `f`. -/
theorem norm_chirpTransform_le_integral_norm (f : ℝ → ℂ) (lam : ℝ) :
    ‖chirpTransform f lam‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  rw [chirpTransform_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_chirpKernel, mul_one]

/-! ### Lemma 2: Oscillatory Decay and Improper Fresnel Chirp Integrals -/

private lemma hasDerivAt_chirpIBP {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        Complex.exp (-Real.pi * Complex.I * lam * t ^ 2) /
          (-2 * Real.pi * Complex.I * lam * t))
      (Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) -
        Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) *
          (Complex.I / (2 * Real.pi * lam * x ^ 2))) x := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  have harg : HasDerivAt (fun t : ℝ ↦ -Real.pi * Complex.I * lam * (t : ℂ) ^ 2)
      (-2 * Real.pi * Complex.I * lam * x) x := by
    refine ((hofReal.pow 2).const_mul (-Real.pi * Complex.I * lam)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * (t : ℂ) ^ 2))
      ((-2 * Real.pi * Complex.I * lam * x) *
        Complex.exp (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2)) x :=
    (harg.cexp).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * Complex.I * lam * (t : ℂ))
      (-2 * Real.pi * Complex.I * lam) x := by
    simpa using hofReal.const_mul (-2 * Real.pi * Complex.I * lam)
  have hden_ne : (-2 * Real.pi * Complex.I * lam * (x : ℂ)) ≠ 0 := by
    simp [hpi, Complex.I_ne_zero, hlamc, hxc]
  refine (hexp.div hden hden_ne).congr_deriv ?_
  field_simp [hpi, Complex.I_ne_zero, hlamc, hxc]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma norm_chirpIBP_boundary {lam x : ℝ} (hlam : 0 < lam) :
    ‖Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) /
        (-2 * Real.pi * Complex.I * lam * x)‖ =
      1 / (2 * Real.pi * lam * |x|) := by
  rw [norm_div, norm_chirpKernel]
  congr 1
  have h1 : -2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * lam * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : |(-2 : ℝ) * Real.pi * lam * x| = 2 * Real.pi * lam * |x| := by
    have : (-2 : ℝ) * Real.pi * lam * x = -(2 * Real.pi * lam * x) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, h2]

private lemma norm_intervalIntegral_chirp_of_neg {u v lam : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hlam : 0 < lam) :
    ‖∫ x in u..v, Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)‖ ≤
      3 / (2 * Real.pi * lam * (-v)) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)
  let rem : ℝ → ℂ := fun x ↦ φ x * (Complex.I / (2 * Real.pi * lam * x ^ 2))
  let F : ℝ → ℂ := fun x ↦ φ x / (-2 * Real.pi * Complex.I * lam * x)
  have hne : ∀ x ∈ Set.uIcc u v, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    linarith [hx.2]
  have hφ_cont : ContinuousOn φ (Set.uIcc u v) := by fun_prop
  have hrem_cont : ContinuousOn rem (Set.uIcc u v) := by
    refine hφ_cont.mul (continuousOn_const.div ?_ ?_)
    · fun_prop
    · intro x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne x hx)
      simp [Real.pi_ne_zero, hlam.ne', hx0]
  have hftc : ∫ x in u..v, (φ x - rem x) = F v - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_chirpIBP hlam (hne x hx))
      ((hφ_cont.sub hrem_cont).intervalIntegrable)
  have hsplit : ∫ x in u..v, φ x = (F v - F u) + ∫ x in u..v, rem x := by
    rw [← hftc,
      intervalIntegral.integral_sub hφ_cont.intervalIntegrable hrem_cont.intervalIntegrable]
    ring
  have hu : u < 0 := lt_of_le_of_lt huv hv
  have hnv_pos : 0 < -v := neg_pos.mpr hv
  have hF_bound : ‖F v - F u‖ ≤ 1 / (Real.pi * lam * (-v)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_chirpIBP_boundary hlam, norm_chirpIBP_boundary hlam,
      abs_of_neg hv, abs_of_neg hu]
    have hle : 1 / (2 * Real.pi * lam * (-u)) ≤ 1 / (2 * Real.pi * lam * (-v)) := by
      gcongr
    have hsum : 1 / (2 * Real.pi * lam * (-v)) + 1 / (2 * Real.pi * lam * (-v)) =
        1 / (Real.pi * lam * (-v)) := by ring
    linarith
  have hrem_bound : ‖∫ x in u..v, rem x‖ ≤ 1 / (2 * Real.pi * lam * (-v)) := by
    have hnorm : ∀ x ∈ Set.uIoc u v, ‖rem x‖ = (1 / (2 * Real.pi * lam)) * (x ^ 2)⁻¹ := by
      rw [Set.uIoc_of_le huv]
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.2]
      dsimp [rem, φ]
      rw [norm_mul, norm_chirpKernel, one_mul, norm_div, Complex.norm_I]
      have hden : (2 * (Real.pi : ℂ) * (lam : ℂ) * (x : ℂ) ^ 2) =
          ((2 * Real.pi * lam * x ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hden, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.uIcc u v) := by
      refine (Continuous.continuousOn (by fun_prop)).inv₀ fun x hx ↦ ?_
      exact pow_ne_zero 2 (hne x hx)
    have hint_inv : ∫ x in u..v, (x ^ 2)⁻¹ = (-v)⁻¹ - (-u)⁻¹ := by
      have hd : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := by
        intro x hx
        refine ((hasDerivAt_inv (hne x hx)).neg).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
      simp only [neg_inv]
    calc ‖∫ x in u..v, rem x‖
        ≤ ∫ x in u..v, ‖rem x‖ := intervalIntegral.norm_integral_le_integral_norm huv
      _ = ∫ x in u..v, (1 / (2 * Real.pi * lam)) * (x ^ 2)⁻¹ :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall hnorm)
      _ = (1 / (2 * Real.pi * lam)) * ∫ x in u..v, (x ^ 2)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / (2 * Real.pi * lam)) * ((-v)⁻¹ - (-u)⁻¹) := by rw [hint_inv]
      _ ≤ (1 / (2 * Real.pi * lam)) * (-v)⁻¹ := by
          have : 0 ≤ (-u)⁻¹ := inv_nonneg.mpr (by linarith)
          nlinarith [show (0 : ℝ) ≤ 1 / (2 * Real.pi * lam) by positivity]
      _ = 1 / (2 * Real.pi * lam * (-v)) := by ring
  rw [hsplit]
  have htot : 1 / (Real.pi * lam * (-v)) + 1 / (2 * Real.pi * lam * (-v)) =
      3 / (2 * Real.pi * lam * (-v)) := by ring
  calc ‖(F v - F u) + ∫ x in u..v, rem x‖
      ≤ ‖F v - F u‖ + ‖∫ x in u..v, rem x‖ := norm_add_le _ _
    _ ≤ 1 / (Real.pi * lam * (-v)) + 1 / (2 * Real.pi * lam * (-v)) :=
        add_le_add hF_bound hrem_bound
    _ = 3 / (2 * Real.pi * lam * (-v)) := htot

private lemma norm_intervalIntegral_chirp_of_pos {u v lam : ℝ}
    (huv : u ≤ v) (hu : 0 < u) (hlam : 0 < lam) :
    ‖∫ x in u..v, Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)‖ ≤
      3 / (2 * Real.pi * lam * u) := by
  have hneg : ∫ x in u..v, Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) =
      ∫ x in (-v)..(-u), Complex.exp (-Real.pi * Complex.I * lam * x ^ 2) := by
    rw [← intervalIntegral.integral_comp_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.ofReal_neg, neg_sq]
  rw [hneg]
  simpa only [neg_neg] using
    norm_intervalIntegral_chirp_of_neg (neg_le_neg huv) (neg_lt_zero.mpr hu) hlam

/-- **Lemma 2 (`lemma decay of chirp transform`, `arxiv.tex:235-264`)**: for any `a ≤ b` and
`0 < λ`, `‖∫ x in a..b, exp(-π * i * λ * x²)‖ ≤ (2√6 / √π) * λ^(-1/2)`. -/
theorem norm_intervalIntegral_chirp_le {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam) :
    ‖∫ x in a..b, Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)‖ ≤
      (2 * Real.sqrt 6 / Real.sqrt Real.pi) * lam ^ (-(1 / 2 : ℝ)) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)
  let s : ℝ := lam ^ (-(1 / 2 : ℝ))
  let r : ℝ := Real.sqrt (3 / (2 * Real.pi))
  let δ : ℝ := s * r
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hlam _
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hδ_pos : 0 < δ := mul_pos hs_pos hr_pos
  have hhalf_le : 3 / (2 * Real.pi * lam * δ) ≤ 3 / (Real.pi * lam * δ) + 2 * δ := by
    have hpos : 0 ≤ 3 / (2 * Real.pi * lam * δ) + 2 * δ := by positivity
    have heq : 3 / (Real.pi * lam * δ) + 2 * δ =
        3 / (2 * Real.pi * lam * δ) + (3 / (2 * Real.pi * lam * δ) + 2 * δ) := by ring
    linarith
  have hbound_split :
      ‖∫ x in a..b, φ x‖ ≤ 3 / (Real.pi * lam * δ) + 2 * δ := by
    by_cases hb : b ≤ -δ
    · have hb_neg : b < 0 := lt_of_le_of_lt hb (neg_lt_zero.mpr hδ_pos)
      have h1 := norm_intervalIntegral_chirp_of_neg hab hb_neg hlam
      have h2 : 3 / (2 * Real.pi * lam * (-b)) ≤ 3 / (2 * Real.pi * lam * δ) := by
        gcongr
        linarith
      exact h1.trans (h2.trans hhalf_le)
    · push Not at hb
      by_cases ha : δ ≤ a
      · have ha_pos : 0 < a := lt_of_lt_of_le hδ_pos ha
        have h1 := norm_intervalIntegral_chirp_of_pos hab ha_pos hlam
        have h2 : 3 / (2 * Real.pi * lam * a) ≤ 3 / (2 * Real.pi * lam * δ) := by
          gcongr
        exact h1.trans (h2.trans hhalf_le)
      · push Not at ha
        let c₁ : ℝ := max a (-δ)
        let c₂ : ℝ := min b δ
        have hac₁ : a ≤ c₁ := le_max_left _ _
        have hc₁c₂ : c₁ ≤ c₂ := max_le (le_min hab ha.le) (le_min hb.le (by linarith))
        have hc₂b : c₂ ≤ b := min_le_left _ _
        have hcont : Continuous φ := by fun_prop
        have hsplit : ∫ x in a..b, φ x =
            ((∫ x in a..c₁, φ x) + (∫ x in c₁..c₂, φ x)) + (∫ x in c₂..b, φ x) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (hcont.intervalIntegrable a c₁) (hcont.intervalIntegrable c₁ b),
              ← intervalIntegral.integral_add_adjacent_intervals
                (hcont.intervalIntegrable c₁ c₂) (hcont.intervalIntegrable c₂ b),
              add_assoc]
        have hleft : ‖∫ x in a..c₁, φ x‖ ≤ 3 / (2 * Real.pi * lam * δ) := by
          by_cases haδ : a < -δ
          · have hc₁_eq : c₁ = -δ := max_eq_right haδ.le
            rw [hc₁_eq]
            simpa only [neg_neg] using
              norm_intervalIntegral_chirp_of_neg haδ.le (neg_lt_zero.mpr hδ_pos) hlam
          · push Not at haδ
            have hc₁_eq : c₁ = a := max_eq_left haδ
            rw [hc₁_eq, intervalIntegral.integral_same, norm_zero]
            positivity
        have hmid : ‖∫ x in c₁..c₂, φ x‖ ≤ 2 * δ := by
          calc ‖∫ x in c₁..c₂, φ x‖
              ≤ ∫ x in c₁..c₂, ‖φ x‖ := intervalIntegral.norm_integral_le_integral_norm hc₁c₂
            _ = ∫ x in c₁..c₂, (1 : ℝ) :=
                intervalIntegral.integral_congr_ae
                  (Eventually.of_forall fun x _ ↦ norm_chirpKernel lam x)
            _ = c₂ - c₁ := by simp
            _ ≤ δ - (-δ) := by
                have : c₂ ≤ δ := min_le_right _ _
                have : -δ ≤ c₁ := le_max_right _ _
                linarith
            _ = 2 * δ := by ring
        have hright : ‖∫ x in c₂..b, φ x‖ ≤ 3 / (2 * Real.pi * lam * δ) := by
          by_cases hbδ : δ < b
          · have hc₂_eq : c₂ = δ := min_eq_right hbδ.le
            rw [hc₂_eq]
            exact norm_intervalIntegral_chirp_of_pos hbδ.le hδ_pos hlam
          · push Not at hbδ
            have hc₂_eq : c₂ = b := min_eq_left hbδ
            rw [hc₂_eq, intervalIntegral.integral_same, norm_zero]
            positivity
        rw [hsplit]
        calc ‖((∫ x in a..c₁, φ x) + (∫ x in c₁..c₂, φ x)) + (∫ x in c₂..b, φ x)‖
            ≤ ‖(∫ x in a..c₁, φ x) + (∫ x in c₁..c₂, φ x)‖ + ‖∫ x in c₂..b, φ x‖ :=
              norm_add_le _ _
          _ ≤ (‖∫ x in a..c₁, φ x‖ + ‖∫ x in c₁..c₂, φ x‖) + ‖∫ x in c₂..b, φ x‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (3 / (2 * Real.pi * lam * δ) + 2 * δ) + 3 / (2 * Real.pi * lam * δ) :=
              add_le_add (add_le_add hleft hmid) hright
          _ = 3 / (Real.pi * lam * δ) + 2 * δ := by ring
  refine hbound_split.trans_eq ?_
  have hlam_s : lam * s = s⁻¹ := by
    calc lam * s = lam ^ (1 : ℝ) * lam ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = lam ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hlam (1 : ℝ) (-(1 / 2 : ℝ))).symm
      _ = lam ^ (-(-(1 / 2 : ℝ))) := by norm_num
      _ = s⁻¹ := Real.rpow_neg hlam.le (-(1 / 2 : ℝ))
  have hr_sq : r ^ 2 = 3 / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hconst : 3 / (Real.pi * r) + 2 * r = 2 * Real.sqrt 6 / Real.sqrt Real.pi := by
    have hpi_r : 2 * Real.pi * r ^ 2 = 3 := by
      rw [hr_sq]
      field_simp [Real.pi_ne_zero]
    have h1 : 3 / (Real.pi * r) + 2 * r = 6 / (Real.pi * r) := by
      field_simp [Real.pi_ne_zero, hr_pos.ne']
      linarith
    rw [h1]
    have hsq : (6 / (Real.pi * r)) ^ 2 = (2 * Real.sqrt 6 / Real.sqrt Real.pi) ^ 2 := by
      rw [div_pow, mul_pow, hr_sq, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt Real.pi_pos.le]
      field_simp [Real.pi_ne_zero]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  calc 3 / (Real.pi * lam * δ) + 2 * δ
      = 3 / (Real.pi * (lam * s) * r) + 2 * r * s := by dsimp [δ]; ring
    _ = 3 / (Real.pi * s⁻¹ * r) + 2 * r * s := by rw [hlam_s]
    _ = (3 / (Real.pi * r) + 2 * r) * s := by
        field_simp [hs_pos.ne', Real.pi_ne_zero, hr_pos.ne']
    _ = (2 * Real.sqrt 6 / Real.sqrt Real.pi) * s := by rw [hconst]

/-- The improper Fresnel chirp integral `lim_{R → ∞} ∫ t in (-R)..x, exp(-π * i * λ * t²)`
for `0 < λ` (extended by `0` for `λ ≤ 0`). -/
@[expose] def improperChirpIic (lam x : ℝ) : ℂ :=
  if 0 < lam then
    ((Real.sqrt (Real.pi * lam))⁻¹ : ℂ) *
      ((Real.fresnelCosTail (-Real.sqrt (Real.pi * lam) * x) : ℂ) -
        Complex.I * (Real.fresnelSinTail (-Real.sqrt (Real.pi * lam) * x) : ℂ))
  else
    0

/-- Definitional equality for `improperChirpIic`. -/
theorem improperChirpIic_def :
    improperChirpIic = fun (lam x : ℝ) ↦
      if 0 < lam then
        ((Real.sqrt (Real.pi * lam))⁻¹ : ℂ) *
          ((Real.fresnelCosTail (-Real.sqrt (Real.pi * lam) * x) : ℂ) -
            Complex.I * (Real.fresnelSinTail (-Real.sqrt (Real.pi * lam) * x) : ℂ))
      else
        0 :=
  rfl

/-- Evaluation formula for `improperChirpIic` when `0 < lam`. -/
@[simp]
theorem improperChirpIic_of_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    improperChirpIic lam x =
      ((Real.sqrt (Real.pi * lam))⁻¹ : ℂ) *
        ((Real.fresnelCosTail (-Real.sqrt (Real.pi * lam) * x) : ℂ) -
          Complex.I * (Real.fresnelSinTail (-Real.sqrt (Real.pi * lam) * x) : ℂ)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hlam).elim

/-- Convergence of the truncated chirp integral `∫ t in (-R)..x, exp(-π * i * λ * t²)` to
`improperChirpIic lam x` as `R → +∞` for `0 < λ`. -/
theorem tendsto_intervalIntegral_chirp_Iic {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (-R)..x, Complex.exp (-Real.pi * Complex.I * lam * t ^ 2))
      Filter.atTop (nhds (improperChirpIic lam x)) := by
  let c : ℝ := Real.sqrt (Real.pi * lam)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = Real.pi * lam := Real.sq_sqrt (by positivity)
  have hrewrite : ∀ R : ℝ,
      ∫ t in (-R)..x, Complex.exp (-Real.pi * Complex.I * lam * t ^ 2) =
        ((c⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ (∫ y in (-c * x)..(c * R), Complex.exp (Complex.I * (y : ℂ) ^ 2)) := by
    intro R
    have hpt : ∀ t : ℝ,
        Complex.exp (-Real.pi * Complex.I * lam * (t : ℂ) ^ 2) =
          starRingEnd ℂ (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) ^ 2)) := by
      intro t
      have harg : (-Real.pi * Complex.I * lam * (t : ℂ) ^ 2 : ℂ) =
          starRingEnd ℂ (Complex.I * ((c * t : ℝ) : ℂ) ^ 2) := by
        have hcc : ((c : ℂ) ^ 2) = (Real.pi : ℂ) * (lam : ℂ) := by exact_mod_cast hc_sq
        simp only [map_mul, Complex.conj_I, map_pow, Complex.conj_ofReal]
        push_cast
        linear_combination Complex.I * (t : ℂ) ^ 2 * hcc
      rw [harg, Complex.exp_conj]
    simp_rw [hpt]
    have hcont_ct : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) ^ 2) := by
      fun_prop
    have hconj_int :
        ∫ t in (-R)..x, (starRingEnd ℂ) (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) ^ 2)) =
          (starRingEnd ℂ)
            (∫ t in (-R)..x, Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) ^ 2)) := by
      simpa [Complex.conjCLE_apply] using
        Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
          (hcont_ct.intervalIntegrable (-R) x)
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) hc.ne' (a := -R) (b := x)
    rw [hconj_int, hmul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    have h1 : -(c * x) = -c * x := by ring
    have h2 : -(c * -R) = c * R := by ring
    have hneg :
        ∫ y in (c * -R)..(c * x), Complex.exp (Complex.I * (y : ℂ) ^ 2) =
          ∫ y in (-c * x)..(c * R), Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
      rw [← h1, ← h2, ← intervalIntegral.integral_comp_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [Complex.ofReal_neg, neg_sq]
    rw [hneg]
  have hscale : Tendsto (fun R : ℝ ↦ c * R) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hlim : Tendsto
      (fun R : ℝ ↦
        ((c⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ (∫ y in (-c * x)..(c * R), Complex.exp (Complex.I * (y : ℂ) ^ 2)))
      atTop (nhds (improperChirpIic lam x)) := by
    have hbase := (Complex.continuous_conj.tendsto _).comp
      ((Real.tendsto_intervalIntegral_exp_I_sq_atTop (-c * x)).comp hscale)
    have hlim_val :
        ((c⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ
            ((Real.fresnelCosTail (-c * x) : ℂ) + Complex.I * (Real.fresnelSinTail (-c * x) : ℂ)) =
          improperChirpIic lam x := by
      rw [improperChirpIic_of_pos hlam]
      simp [c, map_add, map_mul, Complex.conj_I, sub_eq_add_neg]
    rw [← hlim_val]
    exact tendsto_const_nhds.mul hbase
  exact hlim.congr fun R ↦ (hrewrite R).symm

/-- Uniform `O(λ^(-1/2))` bound on the improper Fresnel chirp integral `improperChirpIic lam x`. -/
theorem norm_improperChirpIic_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ‖improperChirpIic lam x‖ ≤
      (2 * Real.sqrt 6 / Real.sqrt Real.pi) * lam ^ (-(1 / 2 : ℝ)) := by
  refine le_of_tendsto (tendsto_intervalIntegral_chirp_Iic hlam x).norm ?_
  filter_upwards [eventually_ge_atTop (-x)] with R hR
  exact norm_intervalIntegral_chirp_le (by linarith) hlam

/-- Derivative of `x ↦ improperChirpIic lam x` for `0 < λ`. -/
theorem hasDerivAt_improperChirpIic {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (improperChirpIic lam)
      (Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)) x := by
  let c : ℝ := Real.sqrt (Real.pi * lam)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = Real.pi * lam := Real.sq_sqrt (by positivity)
  have hinner : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
    simpa using (hasDerivAt_id x).const_mul (-c)
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.fresnelCosTail (-c * t) : ℂ))
      (((-Real.cos ((-c * x) ^ 2) * (-c) : ℝ)) : ℂ) x :=
    ((Real.hasDerivAt_fresnelCosTail (-c * x)).comp x hinner).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.fresnelSinTail (-c * t) : ℂ))
      (((-Real.sin ((-c * x) ^ 2) * (-c) : ℝ)) : ℂ) x :=
    ((Real.hasDerivAt_fresnelSinTail (-c * x)).comp x hinner).ofReal_comp
  have hcomb : HasDerivAt
      (fun t : ℝ ↦
        ((c⁻¹ : ℝ) : ℂ) *
          ((Real.fresnelCosTail (-c * t) : ℂ) - Complex.I * (Real.fresnelSinTail (-c * t) : ℂ)))
      (Complex.exp (-Real.pi * Complex.I * lam * x ^ 2)) x := by
    refine ((hcos.sub (hsin.const_mul Complex.I)).const_mul ((c⁻¹ : ℝ) : ℂ)).congr_deriv ?_
    have h1 : ((-c * x) ^ 2 : ℝ) = Real.pi * lam * x ^ 2 := by
      calc (-c * x) ^ 2 = c ^ 2 * x ^ 2 := by ring
        _ = Real.pi * lam * x ^ 2 := by rw [hc_sq]
    rw [h1]
    have h2 : (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2) =
        ((-(Real.pi * lam * x ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    field_simp [hc.ne']
    ring
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp [c]
  rw [improperChirpIic_of_pos hlam t]
  push_cast
  rfl

/-- Convergence of the symmetric truncated chirp integral `∫ t in (-R)..R, exp(-π * i * λ * t²)`
as `R → +∞` for `0 < λ`. -/
theorem tendsto_intervalIntegral_chirp_univ {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (-R)..R, Complex.exp (-Real.pi * Complex.I * lam * t ^ 2))
      Filter.atTop (nhds (2 * improperChirpIic lam 0)) := by
  have hsplit : ∀ R : ℝ,
      ∫ t in (-R)..R, Complex.exp (-Real.pi * Complex.I * lam * t ^ 2) =
        2 * ∫ t in (-R)..(0 : ℝ), Complex.exp (-Real.pi * Complex.I * lam * t ^ 2) := by
    intro R
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * t ^ 2)) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hsym : ∫ t in (0 : ℝ)..R, Complex.exp (-Real.pi * Complex.I * lam * t ^ 2) =
        ∫ t in (-R)..(0 : ℝ), Complex.exp (-Real.pi * Complex.I * lam * t ^ 2) := by
      have hneg := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * (t : ℂ) ^ 2))
        (a := (0 : ℝ)) (b := R)
      simp only [neg_zero, Complex.ofReal_neg, neg_sq] at hneg
      simpa using hneg
    rw [hsym]
    ring
  exact (tendsto_const_nhds.mul (tendsto_intervalIntegral_chirp_Iic hlam 0)).congr
    fun R ↦ (hsplit R).symm

/-- Uniform `O(λ^(-1/2))` bound on the full improper Fresnel chirp integral
`2 * improperChirpIic lam 0`. -/
theorem norm_improperChirpUniv_le {lam : ℝ} (hlam : 0 < lam) :
    ‖2 * improperChirpIic lam 0‖ ≤
      (2 * Real.sqrt 6 / Real.sqrt Real.pi) * lam ^ (-(1 / 2 : ℝ)) := by
  refine le_of_tendsto (tendsto_intervalIntegral_chirp_univ hlam).norm ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact norm_intervalIntegral_chirp_le (by linarith) hlam

/-! ### Proposition 1: Decay of the Chirp Transform on `W₀^{1,1}(ℝ)` -/

/-- Membership of `f : ℝ → ℂ` with weak derivative `f' : ℝ → ℂ` in the Sobolev space
`W₀^{1,1}(ℝ)`: `f, f' ∈ L¹(ℝ)`, `f'` is the weak derivative of `f` on `ℝ`, and `f(x) → 0`
as `|x| → ∞`. -/
@[expose] def InW011 (f f' : ℝ → ℂ) : Prop :=
  MeasureTheory.Integrable f MeasureTheory.volume ∧
    MeasureTheory.Integrable f' MeasureTheory.volume ∧
    TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⊤ f f' 1 ∧
    Filter.Tendsto f (Filter.cocompact ℝ) (nhds 0)

/-- Characterization of `InW011`. -/
@[simp]
theorem inW011_iff (f f' : ℝ → ℂ) :
    InW011 f f' ↔
      MeasureTheory.Integrable f MeasureTheory.volume ∧
        MeasureTheory.Integrable f' MeasureTheory.volume ∧
        TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⊤ f f' 1 ∧
        Filter.Tendsto f (Filter.cocompact ℝ) (nhds 0) :=
  Iff.rfl

private lemma eq_zero_of_tendsto_atTop_of_ae_eq {f g : ℝ → ℂ} {L : ℂ}
    (hf : Tendsto f atTop (nhds 0)) (hg : Tendsto g atTop (nhds L))
    (hae : f =ᵐ[volume] g) : L = 0 := by
  by_contra hL
  have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
  have hf_ev := (Metric.tendsto_nhds.mp hf) (‖L‖ / 2) hpos
  have hg_ev := (Metric.tendsto_nhds.mp hg) (‖L‖ / 2) hpos
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf_ev.and hg_ev)
  have hsub : Set.Ici M ⊆ {t : ℝ | f t ≠ g t} := by
    intro t ht heq
    obtain ⟨hft, hgt⟩ := hM t ht
    rw [heq, dist_zero_right] at hft
    rw [dist_eq_norm] at hgt
    have htri : ‖L‖ ≤ ‖g t - L‖ + ‖g t‖ := by
      calc ‖L‖ = ‖-(g t - L) + g t‖ := by ring_nf
        _ ≤ ‖-(g t - L)‖ + ‖g t‖ := norm_add_le _ _
        _ = ‖g t - L‖ + ‖g t‖ := by rw [norm_neg]
    linarith
  have hzero : volume (Set.Ici M) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  simp [Real.volume_Ici] at hzero

private lemma eq_zero_of_tendsto_atBot_of_ae_eq {f g : ℝ → ℂ} {L : ℂ}
    (hf : Tendsto f atBot (nhds 0)) (hg : Tendsto g atBot (nhds L))
    (hae : f =ᵐ[volume] g) : L = 0 := by
  by_contra hL
  have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
  have hf_ev := (Metric.tendsto_nhds.mp hf) (‖L‖ / 2) hpos
  have hg_ev := (Metric.tendsto_nhds.mp hg) (‖L‖ / 2) hpos
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hf_ev.and hg_ev)
  have hsub : Set.Iic M ⊆ {t : ℝ | f t ≠ g t} := by
    intro t ht heq
    obtain ⟨hft, hgt⟩ := hM t ht
    rw [heq, dist_zero_right] at hft
    rw [dist_eq_norm] at hgt
    have htri : ‖L‖ ≤ ‖g t - L‖ + ‖g t‖ := by
      calc ‖L‖ = ‖-(g t - L) + g t‖ := by ring_nf
        _ ≤ ‖-(g t - L)‖ + ‖g t‖ := norm_add_le _ _
        _ = ‖g t - L‖ + ‖g t‖ := by rw [norm_neg]
    linarith
  have hzero : volume (Set.Iic M) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  simp [Real.volume_Iic] at hzero

private lemma tendsto_primitive_atTop_and_atBot_zero
    {f f' : ℝ → ℂ} {c : ℂ} (hf' : Integrable f' volume)
    (hvanish : Tendsto f (cocompact ℝ) (nhds 0))
    (hae : f =ᵐ[volume] fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s) :
    Tendsto (fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s) atTop (nhds 0) ∧
      Tendsto (fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s) atBot (nhds 0) := by
  let g : ℝ → ℂ := fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s
  have htop_lim : Tendsto g atTop (nhds (c + ∫ s in Set.Ioi (0 : ℝ), f' s)) := by
    dsimp [g]
    refine tendsto_const_nhds.add ?_
    have hdom : Tendsto (fun t : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc 0 t) f' s)
        atTop (nhds (∫ s in Set.Ioi (0 : ℝ), f' s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f' s‖)
        (Eventually.of_forall fun t ↦
          (hf'.indicator measurableSet_Ioc).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
        hf'.norm.integrableOn ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop s] with t ht
      exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs, ht⟩) _
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  have hbot_lim : Tendsto g atBot (nhds (c - ∫ s in Set.Iic (0 : ℝ), f' s)) := by
    dsimp [g]
    rw [sub_eq_add_neg]
    refine tendsto_const_nhds.add ?_
    have hdom : Tendsto (fun t : ℝ ↦ ∫ s in Set.Iic (0 : ℝ), Set.indicator (Set.Ioc t 0) f' s)
        atBot (nhds (∫ s in Set.Iic (0 : ℝ), f' s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f' s‖)
        (Eventually.of_forall fun t ↦
          (hf'.indicator measurableSet_Ioc).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
        hf'.norm.integrableOn ?_
      rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards with s hs
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_lt_atBot s] with t ht
      exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, hs⟩) _
    refine hdom.neg.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Iic_self]
  have hL_top :=
    eq_zero_of_tendsto_atTop_of_ae_eq (hvanish.mono_left atTop_le_cocompact) htop_lim hae
  have hL_bot :=
    eq_zero_of_tendsto_atBot_of_ae_eq (hvanish.mono_left atBot_le_cocompact) hbot_lim hae
  rw [hL_top] at htop_lim
  rw [hL_bot] at hbot_lim
  exact ⟨htop_lim, hbot_lim⟩

private lemma intervalIntegral_primitive_mul_deriv_eq_sub
    {f' : ℝ → ℂ} {c : ℂ} {Φ Φ' : ℝ → ℂ} (hf' : Integrable f' volume)
    (hΦ : ∀ x : ℝ, HasDerivAt Φ (Φ' x) x) (hΦ'_cont : Continuous Φ')
    {R : ℝ} (hR : 0 ≤ R) :
    let g : ℝ → ℂ := fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s
    ∫ t in (-R)..R, g t * Φ' t =
      g R * Φ R - g (-R) * Φ (-R) - ∫ s in (-R)..R, f' s * Φ s := by
  intro g
  have hdiff : ∀ t : ℝ, g t = g (-R) + ∫ s in (-R)..t, f' s := by
    intro t
    dsimp [g]
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (hf'.intervalIntegrable (a := 0) (b := -R)) (hf'.intervalIntegrable (a := -R) (b := t))]
  have hR_le : -R ≤ R := by linarith
  have hFubini :
      ∫ t in (-R)..R, (∫ s in (-R)..t, f' s) * Φ' t =
        ∫ s in (-R)..R, f' s * (Φ R - Φ s) := by
    let I : Set ℝ := Set.Ioc (-R) R
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ∈ I}
    let K : ℝ × ℝ → ℂ := fun p ↦ if p ∈ S then f' p.1 * Φ' p.2 else 0
    have hM_bound : ∃ M : ℝ, ∀ t ∈ I, ‖Φ' t‖ ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'_cont.continuousOn
      exact ⟨M, fun t ht ↦ hM t (Set.Ioc_subset_Icc_self ht)⟩
    obtain ⟨M, hM⟩ := hM_bound
    have hK_meas : AEStronglyMeasurable K ((volume.restrict I).prod (volume.restrict I)) := by
      have hmeas_set : MeasurableSet S :=
        (measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_Ioc.preimage measurable_snd)
      have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f' p.1 * Φ' p.2)
          ((volume.restrict I).prod (volume.restrict I)) :=
        (hf'.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul
          (hΦ'_cont.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      have hK_eq_ind : K = S.indicator (fun p ↦ f' p.1 * Φ' p.2) := by
        ext p
        simp [K, Set.indicator]
      rw [hK_eq_ind]
      exact hprod_meas.indicator hmeas_set
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦ ‖f' p.1‖ * max M 0)
        ((volume.restrict I).prod (volume.restrict I)) := by
      simpa only [mul_one] using
        (hf'.norm.integrableOn.mul_const (max M 0)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    have hK_int : Integrable K ((volume.restrict I).prod (volume.restrict I)) := by
      refine hdom_int.mono' hK_meas (Eventually.of_forall fun p ↦ ?_)
      dsimp [K]
      split_ifs with hpS
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hM p.2 hpS.2).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
    have hswap := integral_integral_swap (f := fun s t ↦ K (s, t)) hK_int
    rw [intervalIntegral.integral_of_le hR_le, intervalIntegral.integral_of_le hR_le]
    have h_lhs : ∫ t in I, (∫ s in (-R)..t, f' s) * Φ' t = ∫ t in I, ∫ s in I, K (s, t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [intervalIntegral.integral_of_le ht.1.le, ← integral_mul_const]
      have hsub : Set.Ioc (-R) t ⊆ I := Set.Ioc_subset_Ioc_right ht.2
      rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [K, S, Set.indicator]
      split_ifs with hs_mem hst hst'
      · rfl
      · exact (hst ⟨hs_mem.2, ht⟩).elim
      · exfalso
        apply hs_mem
        exact ⟨by linarith [‹s ∈ I›.1], hst'.1⟩
      · rfl
    have h_rhs : ∫ s in I, f' s * (Φ R - Φ s) = ∫ s in I, ∫ t in I, K (s, t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hftc_s : Φ R - Φ s = ∫ t in s..R, Φ' t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ t)
          (hΦ'_cont.intervalIntegrable s R)).symm
      rw [hftc_s, intervalIntegral.integral_of_le hs.2, ← integral_const_mul]
      have hsub : Set.Ioc s R ⊆ I := Set.Ioc_subset_Ioc_left hs.1.le
      rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
      have hne_s : ∀ᵐ t ∂volume, t ≠ s := compl_mem_ae_iff.mpr (measure_singleton s)
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hne_s] with t hne_t ht
      dsimp [K, S, Set.indicator]
      split_ifs with ht_mem hle hle'
      · rfl
      · exact (hle ⟨ht_mem.1.le, ht⟩).elim
      · exfalso
        apply ht_mem
        exact ⟨lt_of_le_of_ne hle'.1 hne_t.symm, ht.2⟩
      · rfl
    rw [h_lhs, h_rhs, hswap]
  have h1 : ∫ t in (-R)..R, g t * Φ' t =
      (∫ t in (-R)..R, g (-R) * Φ' t) + ∫ t in (-R)..R, (∫ s in (-R)..t, f' s) * Φ' t := by
    have hrew : ∀ t : ℝ, g t * Φ' t = g (-R) * Φ' t + (∫ s in (-R)..t, f' s) * Φ' t := fun t ↦ by
      rw [hdiff t, add_mul]
    simp_rw [hrew]
    refine intervalIntegral.integral_add
      ((continuous_const.mul hΦ'_cont).intervalIntegrable (-R) R) ?_
    have hprim_cont : Continuous (fun t : ℝ ↦ ∫ s in (-R)..t, f' s) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ hf'.intervalIntegrable (a := a) (b := b)) (-R)
    exact (hprim_cont.mul hΦ'_cont).intervalIntegrable (-R) R
  have h2 : ∫ t in (-R)..R, g (-R) * Φ' t = g (-R) * (Φ R - Φ (-R)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ t)
        (hΦ'_cont.intervalIntegrable (-R) R)]
  have h3 : ∫ s in (-R)..R, f' s * (Φ R - Φ s) =
      (∫ s in (-R)..R, f' s) * Φ R - ∫ s in (-R)..R, f' s * Φ s := by
    have hrew : ∀ s : ℝ, f' s * (Φ R - Φ s) = f' s * Φ R - f' s * Φ s := fun s ↦ by ring
    simp_rw [hrew]
    have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ x).continuousAt
    rw [intervalIntegral.integral_sub
          ((hf'.intervalIntegrable (a := -R) (b := R)).mul_const _)
          ((hf'.intervalIntegrable (a := -R) (b := R)).mul_continuousOn hΦ_cont.continuousOn),
        intervalIntegral.integral_mul_const]
  rw [h1, h2, hFubini, h3]
  have hdiff_R : g R - g (-R) = ∫ s in (-R)..R, f' s := by
    rw [hdiff R]
    ring
  rw [← hdiff_R]
  ring

/-- **Proposition 1 (`prop CT decay`, `arxiv.tex:268-283`)**: for `f ∈ W₀^{1,1}(ℝ)` with weak
derivative `f'` and `0 < λ`, `‖Tf(λ)‖ ≤ (2√6 / √π) * ‖f'‖₁ * λ^(-1/2)`. -/
theorem norm_chirpTransform_le_of_inW011 {f f' : ℝ → ℂ} (hf : InW011 f f')
    {lam : ℝ} (hlam : 0 < lam) :
    ‖chirpTransform f lam‖ ≤
      (2 * Real.sqrt 6 / Real.sqrt Real.pi) * (∫ x : ℝ, ‖f' x‖) * lam ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hf_int, hf'_int, hweak, hvanish⟩ := hf
  obtain ⟨c, hae⟩ := TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_top hweak 0
  let g : ℝ → ℂ := fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s
  obtain ⟨hg_top, hg_bot⟩ := tendsto_primitive_atTop_and_atBot_zero hf'_int hvanish hae
  let Φ : ℝ → ℂ := improperChirpIic lam
  let Φ' : ℝ → ℂ := fun t ↦ Complex.exp (-Real.pi * Complex.I * lam * t ^ 2)
  have hΦ'_cont : Continuous Φ' := by fun_prop
  let M : ℝ := (2 * Real.sqrt 6 / Real.sqrt Real.pi) * lam ^ (-(1 / 2 : ℝ))
  have hΦ_bound : ∀ x : ℝ, ‖Φ x‖ ≤ M := fun x ↦ norm_improperChirpIic_le hlam x
  have hgΦ'_int : Integrable (fun t : ℝ ↦ g t * Φ' t) volume := by
    have hfΦ'_int : Integrable (fun t : ℝ ↦ f t * Φ' t) volume := by
      refine hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul hΦ'_cont.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [norm_mul, norm_chirpKernel, mul_one]
    exact hfΦ'_int.congr (hae.mono fun t ht ↦ by dsimp [g]; rw [ht])
  have hf'Φ_int : Integrable (fun s : ℝ ↦ f' s * Φ s) volume := by
    have hΦ_meas : AEStronglyMeasurable Φ volume :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_improperChirpIic hlam x).continuousAt).aestronglyMeasurable
    refine (hf'_int.norm.mul_const M).mono' (hf'_int.aestronglyMeasurable.mul hΦ_meas) ?_
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hΦ_bound s) (norm_nonneg _)
  have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, g t * Φ' t) atTop
      (nhds (chirpTransform f lam)) := by
    have hct_eq : chirpTransform f lam = ∫ t : ℝ, g t * Φ' t := by
      rw [chirpTransform_apply]
      dsimp [g]
      exact integral_congr_ae (hae.mono fun t ht ↦ by dsimp [Φ']; rw [ht])
    rw [hct_eq]
    have hdom : Tendsto (fun R : ℝ ↦ ∫ t : ℝ, Set.indicator (Set.Ioc (-R) R) (fun u ↦ g u * Φ' u) t)
        atTop (nhds (∫ t : ℝ, g t * Φ' t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t * Φ' t‖)
        (Eventually.of_forall fun R ↦ (hgΦ'_int.indicator measurableSet_Ioc).aestronglyMeasurable)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ _)
        hgΦ'_int.norm ?_
      filter_upwards with t
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_gt_atTop |t|] with R hR
      obtain ⟨ht1, ht2⟩ := abs_lt.mp hR
      exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht1, ht2.le⟩) _
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  have hlim_rhs : Tendsto
      (fun R : ℝ ↦ g R * Φ R - g (-R) * Φ (-R) - ∫ s in (-R)..R, f' s * Φ s)
      atTop (nhds (-∫ s : ℝ, f' s * Φ s)) := by
    have hterm1 : Tendsto (fun R : ℝ ↦ g R * Φ R) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun R : ℝ ↦ ‖g R‖ * M) (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hΦ_bound R) (norm_nonneg _)
      · simpa using hg_top.norm.mul_const M
    have hterm2 : Tendsto (fun R : ℝ ↦ g (-R) * Φ (-R)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun R : ℝ ↦ ‖g (-R)‖ * M) (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hΦ_bound (-R)) (norm_nonneg _)
      · have hg_neg : Tendsto (fun R : ℝ ↦ g (-R)) atTop (nhds 0) :=
          hg_bot.comp tendsto_neg_atTop_atBot
        simpa using hg_neg.norm.mul_const M
    have hterm3 : Tendsto (fun R : ℝ ↦ ∫ s in (-R)..R, f' s * Φ s) atTop
        (nhds (∫ s : ℝ, f' s * Φ s)) := by
      have hdom : Tendsto
          (fun R : ℝ ↦ ∫ s : ℝ, Set.indicator (Set.Ioc (-R) R) (fun u ↦ f' u * Φ u) s)
          atTop (nhds (∫ s : ℝ, f' s * Φ s)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f' s * Φ s‖)
          (Eventually.of_forall fun R ↦
            (hf'Φ_int.indicator measurableSet_Ioc).aestronglyMeasurable)
          (Eventually.of_forall fun R ↦
            Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
          hf'Φ_int.norm ?_
        filter_upwards with s
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_gt_atTop |s|] with R hR
        obtain ⟨hs1, hs2⟩ := abs_lt.mp hR
        exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs1, hs2.le⟩) _
      refine hdom.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
    have hcomb := (hterm1.sub hterm2).sub hterm3
    simpa only [sub_zero, zero_sub] using hcomb
  have hev_eq : (fun R : ℝ ↦ ∫ t in (-R)..R, g t * Φ' t) =ᶠ[atTop]
      (fun R : ℝ ↦ g R * Φ R - g (-R) * Φ (-R) - ∫ s in (-R)..R, f' s * Φ s) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact intervalIntegral_primitive_mul_deriv_eq_sub hf'_int
      (hasDerivAt_improperChirpIic hlam) hΦ'_cont hR
  have hct_ibp : chirpTransform f lam = -∫ s : ℝ, f' s * Φ s :=
    tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  rw [hct_ibp, norm_neg]
  calc ‖∫ s : ℝ, f' s * Φ s‖
      ≤ ∫ s : ℝ, ‖f' s * Φ s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, ‖f' s‖ * M := by
        refine integral_mono hf'Φ_int.norm (hf'_int.norm.mul_const M) fun s ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hΦ_bound s) (norm_nonneg _)
    _ = (∫ s : ℝ, ‖f' s‖) * M := integral_mul_const _ _
    _ = (2 * Real.sqrt 6 / Real.sqrt Real.pi) * (∫ x : ℝ, ‖f' x‖) * lam ^ (-(1 / 2 : ℝ)) := by
        dsimp [M]
        ring

/-! ### Proposition 2: Uniform Continuity of the Chirp Transform -/

private lemma norm_exp_I_mul_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt γ (Complex.I * γ t) t := by
    intro t _
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
    refine ((hofReal.const_mul Complex.I).cexp).congr_deriv ?_
    dsimp [γ]
    ring
  have hcont : Continuous (fun t : ℝ ↦ Complex.I * γ t) := by
    dsimp [γ]
    fun_prop
  have hftc : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ∫ t in (0 : ℝ)..θ, Complex.I * γ t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
    simpa [γ] using this.symm
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun t _ ↦ ?_).trans
    (by simp)
  dsimp [γ]
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]

/-- **Proposition 2 (`prop unif cont`, `arxiv.tex:289-302`)**: for `f ∈ L¹(ℝ)`, the chirp
transform `Tf` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_chirpTransform {f : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    UniformContinuous (chirpTransform f) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hlim_ball : Tendsto (fun r : ℝ ↦ ∫ x in Set.Icc (-r) r, ‖f x‖) atTop
      (nhds (∫ x : ℝ, ‖f x‖)) := by
    have hdom : Tendsto (fun r : ℝ ↦ ∫ x : ℝ, Set.indicator (Set.Icc (-r) r) (fun u ↦ ‖f u‖) x)
        atTop (nhds (∫ x : ℝ, ‖f x‖)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
        (Eventually.of_forall fun r ↦ (hf.norm.indicator measurableSet_Icc).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ Eventually.of_forall fun x ↦
          (norm_indicator_le_norm_self _ _).trans_eq (norm_norm _))
        hf.norm ?_
      filter_upwards with x
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop |x|] with r hr
      exact Set.indicator_of_mem (abs_le.mp hr) _
    refine hdom.congr fun r ↦ ?_
    rw [integral_indicator measurableSet_Icc]
  have hlim_compl : Tendsto (fun r : ℝ ↦ ∫ x in (Set.Icc (-r) r)ᶜ, ‖f x‖) atTop (nhds 0) := by
    have hsub : ∀ r : ℝ,
        ∫ x in (Set.Icc (-r) r)ᶜ, ‖f x‖ = (∫ x : ℝ, ‖f x‖) - ∫ x in Set.Icc (-r) r, ‖f x‖ := by
      intro r
      have := integral_add_compl (measurableSet_Icc (a := -r) (b := r)) hf.norm
      linarith
    simp_rw [hsub]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x : ℝ, ‖f x‖)).sub hlim_ball
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim_compl) (ε / 4) (by linarith))
  let r : ℝ := max r₀ 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail : ∫ x in (Set.Icc (-r) r)ᶜ, ‖f x‖ < ε / 4 := by
    have := hr₀ r (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at this
    exact this
  let I₁ : ℝ := ∫ x : ℝ, ‖f x‖
  have hI₁_nonneg : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let δ : ℝ := ε / (2 * Real.pi * r ^ 2 * (I₁ + 1) + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {lam₁ lam₂} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  let h : ℝ := lam₁ - lam₂
  have hh_lt : |h| < δ := hdist
  have hdiff_int : chirpTransform f lam₁ - chirpTransform f lam₂ =
      ∫ x : ℝ, f x * Complex.exp (-Real.pi * Complex.I * lam₂ * x ^ 2) *
        (Complex.exp (-Real.pi * Complex.I * h * x ^ 2) - 1) := by
    have hint1 : Integrable (fun x : ℝ ↦ f x * Complex.exp (-Real.pi * Complex.I * lam₁ * x ^ 2))
        volume := by
      refine hf.norm.mono'
        (hf.aestronglyMeasurable.mul (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Real.pi * Complex.I * lam₁ * (x : ℂ) ^ 2)).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, norm_chirpKernel, mul_one]
    have hint2 : Integrable (fun x : ℝ ↦ f x * Complex.exp (-Real.pi * Complex.I * lam₂ * x ^ 2))
        volume := by
      refine hf.norm.mono'
        (hf.aestronglyMeasurable.mul (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Real.pi * Complex.I * lam₂ * (x : ℂ) ^ 2)).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, norm_chirpKernel, mul_one]
    rw [chirpTransform_apply, chirpTransform_apply, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hexp_eq : Complex.exp (-Real.pi * Complex.I * lam₁ * (x : ℂ) ^ 2) =
        Complex.exp (-Real.pi * Complex.I * lam₂ * (x : ℂ) ^ 2) *
          Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [h]
      push_cast
      ring
    rw [hexp_eq]
    ring
  rw [Complex.dist_eq, hdiff_int]
  let g_diff : ℝ → ℂ := fun x ↦ f x * Complex.exp (-Real.pi * Complex.I * lam₂ * x ^ 2) *
    (Complex.exp (-Real.pi * Complex.I * h * x ^ 2) - 1)
  have hg_bound_all : ∀ x : ℝ, ‖g_diff x‖ ≤ 2 * ‖f x‖ := by
    intro x
    dsimp [g_diff]
    rw [norm_mul, norm_mul, norm_chirpKernel, mul_one]
    have h2 : ‖Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2) - 1‖
          ≤ ‖Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_chirpKernel, norm_one]
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (f x)]
  have hg_int : Integrable g_diff volume := by
    refine (hf.norm.const_mul 2).mono' ?_ (Eventually.of_forall hg_bound_all)
    have hc1 : Continuous fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam₂ * (x : ℂ) ^ 2) := by
      fun_prop
    have hc2 : Continuous fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2) - 1 := by
      fun_prop
    exact (hf.aestronglyMeasurable.mul hc1.aestronglyMeasurable).mul hc2.aestronglyMeasurable
  have hg_bound_in : ∀ x ∈ Set.Icc (-r) r, ‖g_diff x‖ ≤ (Real.pi * |h| * r ^ 2) * ‖f x‖ := by
    intro x hx
    dsimp [g_diff]
    rw [norm_mul, norm_mul, norm_chirpKernel, mul_one]
    have hexp_arg : (-Real.pi * Complex.I * h * (x : ℂ) ^ 2 : ℂ) =
        Complex.I * ((-Real.pi * h * x ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hosc : ‖Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2) - 1‖ ≤
        Real.pi * |h| * r ^ 2 := by
      rw [hexp_arg]
      refine (norm_exp_I_mul_ofReal_sub_one_le _).trans ?_
      have habs : |-Real.pi * h * x ^ 2| = Real.pi * |h| * x ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_sq]
      rw [habs]
      have hx_sq : x ^ 2 ≤ r ^ 2 := by
        nlinarith [hx.1, hx.2]
      exact mul_le_mul_of_nonneg_left hx_sq (by positivity)
    calc ‖f x‖ * ‖Complex.exp (-Real.pi * Complex.I * h * (x : ℂ) ^ 2) - 1‖
        ≤ ‖f x‖ * (Real.pi * |h| * r ^ 2) :=
          mul_le_mul_of_nonneg_left hosc (norm_nonneg _)
      _ = (Real.pi * |h| * r ^ 2) * ‖f x‖ := mul_comm _ _
  calc ‖∫ x : ℝ, g_diff x‖
      ≤ ∫ x : ℝ, ‖g_diff x‖ := norm_integral_le_integral_norm _
    _ = (∫ x in Set.Icc (-r) r, ‖g_diff x‖) + ∫ x in (Set.Icc (-r) r)ᶜ, ‖g_diff x‖ :=
        (integral_add_compl measurableSet_Icc hg_int.norm).symm
    _ ≤ (∫ x in Set.Icc (-r) r, (Real.pi * |h| * r ^ 2) * ‖f x‖) +
          ∫ x in (Set.Icc (-r) r)ᶜ, 2 * ‖f x‖ := by
        refine add_le_add
          (setIntegral_mono_on hg_int.norm.integrableOn (hf.norm.const_mul _).integrableOn
            measurableSet_Icc hg_bound_in)
          (setIntegral_mono_on hg_int.norm.integrableOn (hf.norm.const_mul 2).integrableOn
            measurableSet_Icc.compl fun x _ ↦ hg_bound_all x)
    _ = (Real.pi * |h| * r ^ 2) * (∫ x in Set.Icc (-r) r, ‖f x‖) +
          2 * (∫ x in (Set.Icc (-r) r)ᶜ, ‖f x‖) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ (Real.pi * δ * r ^ 2) * (I₁ + 1) + 2 * (ε / 4) := by
        have hin_le : ∫ x in Set.Icc (-r) r, ‖f x‖ ≤ I₁ + 1 := by
          have : ∫ x in Set.Icc (-r) r, ‖f x‖ ≤ I₁ :=
            setIntegral_le_integral hf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          linarith
        have h1 : (Real.pi * |h| * r ^ 2) * (∫ x in Set.Icc (-r) r, ‖f x‖) ≤
            (Real.pi * δ * r ^ 2) * (I₁ + 1) := by
          refine mul_le_mul ?_ hin_le (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh_lt.le Real.pi_pos.le) (sq_nonneg r)
        linarith
    _ < ε / 2 + ε / 2 := by
        have h1 : (Real.pi * δ * r ^ 2) * (I₁ + 1) < ε / 2 := by
          dsimp [δ]
          rw [div_eq_mul_inv]
          have hden_pos : 0 < 2 * Real.pi * r ^ 2 * (I₁ + 1) + 1 := by positivity
          have hnum_lt : 2 * (Real.pi * r ^ 2 * (I₁ + 1)) <
              2 * Real.pi * r ^ 2 * (I₁ + 1) + 1 := by
            linarith
          calc Real.pi * (ε * (2 * Real.pi * r ^ 2 * (I₁ + 1) + 1)⁻¹) * r ^ 2 * (I₁ + 1)
              = (ε / 2) * ((2 * (Real.pi * r ^ 2 * (I₁ + 1))) *
                  (2 * Real.pi * r ^ 2 * (I₁ + 1) + 1)⁻¹) := by ring
            _ < (ε / 2) * 1 := by
                refine mul_lt_mul_of_pos_left ?_ (half_pos hε)
                rw [mul_inv_lt_iff₀ hden_pos]
                linarith
            _ = ε / 2 := mul_one _
        linarith
    _ = ε := add_halves ε

/-! ### Proposition 3: Differentiability of the Chirp Transform -/

/-- **Proposition 3 (`arxiv.tex:307-316`)**: if `f ∈ L¹(ℝ)` and `x ↦ x² f(x) ∈ L¹(ℝ)`, then `Tf`
is differentiable at every `λ ∈ ℝ` with derivative `-π i T(x² f)(λ)`. -/
theorem hasDerivAt_chirpTransform {f : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f MeasureTheory.volume)
    (hx2f : MeasureTheory.Integrable (fun x : ℝ ↦ (x : ℂ) ^ 2 * f x) MeasureTheory.volume)
    (lam : ℝ) :
    HasDerivAt (chirpTransform f)
      (-Real.pi * Complex.I * chirpTransform (fun x : ℝ ↦ (x : ℂ) ^ 2 * f x) lam) lam := by
  let F : ℝ → ℝ → ℂ := fun t x ↦ f x * Complex.exp (-Real.pi * Complex.I * t * x ^ 2)
  let F' : ℝ → ℝ → ℂ := fun t x ↦
    -Real.pi * Complex.I * ((x : ℂ) ^ 2 * f x) *
      Complex.exp (-Real.pi * Complex.I * t * x ^ 2)
  let bound : ℝ → ℝ := fun x ↦ Real.pi * ‖(x : ℂ) ^ 2 * f x‖
  have hF_meas : ∀ᶠ t in nhds lam, AEStronglyMeasurable (F t) volume := by
    filter_upwards with t
    have hc : Continuous fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * t * (x : ℂ) ^ 2) := by
      fun_prop
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hF_int : Integrable (F lam) volume := by
    refine hf.norm.mono' ?_ ?_
    · have hc : Continuous fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2) := by
        fun_prop
      exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · filter_upwards with x
      dsimp [F]
      rw [norm_mul, norm_chirpKernel, mul_one]
  have hF'_meas : AEStronglyMeasurable (F' lam) volume := by
    have hc : Continuous fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * lam * (x : ℂ) ^ 2) := by
      fun_prop
    exact (hx2f.aestronglyMeasurable.const_mul (-Real.pi * Complex.I)).mul hc.aestronglyMeasurable
  have hbound_le : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball lam 1, ‖F' t x‖ ≤ bound x := by
    filter_upwards with x t _
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_chirpKernel, mul_one]
  have hbound_int : Integrable bound volume := hx2f.norm.const_mul Real.pi
  have hderiv_pt :
      ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball lam 1, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    filter_upwards with x t _
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
    have harg : HasDerivAt (fun s : ℝ ↦ -Real.pi * Complex.I * (s : ℂ) * (x : ℂ) ^ 2)
        (-Real.pi * Complex.I * (x : ℂ) ^ 2) t := by
      refine (((hofReal.const_mul (-Real.pi * Complex.I)).mul_const ((x : ℂ) ^ 2))).congr_deriv ?_
      ring
    refine ((harg.cexp).const_mul (f x)).congr_deriv ?_
    dsimp [F']
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam zero_lt_one) hF_meas hF_int hF'_meas hbound_le hbound_int hderiv_pt).2
  have hint_eq : ∫ x : ℝ, F' lam x =
      -Real.pi * Complex.I * chirpTransform (fun x : ℝ ↦ (x : ℂ) ^ 2 * f x) lam := by
    dsimp [F']
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [hint_eq] at hmain
  exact hmain

/-! ### Proposition 4 and Corollary 1: Failure of Weak-Type `(p, q)` Inequalities -/

/-- Weak-type `(p, q)` boundedness of an operator `T : (ℝ → ℂ) → (ℝ → ℂ)` with respect to
Lebesgue measure on `ℝ`. -/
@[expose] def IsWeakType (T : (ℝ → ℂ) → (ℝ → ℂ)) (p q : ℝ) : Prop :=
  ∃ C > 0, ∀ f : ℝ → ℂ, MeasureTheory.MemLp f (ENNReal.ofReal p) MeasureTheory.volume →
    ∀ η > 0, MeasureTheory.volume {lam : ℝ | η < ‖T f lam‖} ≤
      ENNReal.ofReal ((C * (∫ x : ℝ, ‖f x‖ ^ p) ^ (1 / p) / η) ^ q)

/-- Characterization of `IsWeakType`. -/
@[simp]
theorem isWeakType_iff (T : (ℝ → ℂ) → (ℝ → ℂ)) (p q : ℝ) :
    IsWeakType T p q ↔
      ∃ C > 0, ∀ f : ℝ → ℂ, MeasureTheory.MemLp f (ENNReal.ofReal p) MeasureTheory.volume →
        ∀ η > 0, MeasureTheory.volume {lam : ℝ | η < ‖T f lam‖} ≤
          ENNReal.ofReal ((C * (∫ x : ℝ, ‖f x‖ ^ p) ^ (1 / p) / η) ^ q) :=
  Iff.rfl

private def gaussianTestFun (p α x : ℝ) : ℂ :=
  ((α ^ (1 / p) * Real.exp (-Real.pi * α ^ 2 * x ^ 2 / p) : ℝ) : ℂ)

private lemma norm_gaussianTestFun_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) (x : ℝ) :
    ‖gaussianTestFun p α x‖ ^ p = α * Real.exp (-Real.pi * α ^ 2 * x ^ 2) := by
  dsimp [gaussianTestFun]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hα.le,
    one_div_mul_cancel hp.ne', Real.rpow_one, ← Real.exp_mul]
  congr 2
  field_simp [hp.ne']

private lemma integral_norm_gaussianTestFun_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    ∫ x : ℝ, ‖gaussianTestFun p α x‖ ^ p = 1 := by
  have hneg : ∀ x : ℝ, -Real.pi * α ^ 2 * x ^ 2 = -(Real.pi * α ^ 2) * x ^ 2 := fun _ ↦ by ring
  simp_rw [norm_gaussianTestFun_rpow hp hα, hneg]
  rw [integral_const_mul, integral_gaussian (Real.pi * α ^ 2)]
  have hdiv : Real.pi / (Real.pi * α ^ 2) = (α⁻¹) ^ 2 := by
    field_simp [Real.pi_ne_zero, hα.ne']
  rw [hdiv, Real.sqrt_sq (inv_nonneg.mpr hα.le), mul_inv_cancel₀ hα.ne']

private lemma memLp_gaussianTestFun {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α) :
    MemLp (gaussianTestFun p α) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcont : Continuous (gaussianTestFun p α) := by
    unfold gaussianTestFun
    fun_prop
  have hneg : ∀ x : ℝ, -Real.pi * α ^ 2 * x ^ 2 = -(Real.pi * α ^ 2) * x ^ 2 := fun _ ↦ by ring
  have hint : Integrable (fun x : ℝ ↦ ‖gaussianTestFun p α x‖ ^ p) volume := by
    simp_rw [norm_gaussianTestFun_rpow hp_pos hα, hneg]
    exact (integrable_exp_neg_mul_sq (show 0 < Real.pi * α ^ 2 by positivity)).const_mul α
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne hp_top hcont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  have hrew : (fun x : ℝ ↦ ‖gaussianTestFun p α x‖ₑ ^ p) =
      fun x : ℝ ↦ ENNReal.ofReal (‖gaussianTestFun p α x‖ ^ p) := by
    ext x
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [hrew]
  exact hint.lintegral_lt_top

private lemma norm_chirpTransform_gaussianTestFun_pow_four
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) (lam : ℝ) :
    ‖chirpTransform (gaussianTestFun p α) lam‖ ^ 4 =
      α ^ (4 / p) / (α ^ 4 / p ^ 2 + lam ^ 2) := by
  let b : ℂ := ((Real.pi * α ^ 2 / p : ℝ) : ℂ) + ((Real.pi * lam : ℝ) : ℂ) * Complex.I
  have hb_re : 0 < b.re := by
    simp only [b, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero]
    positivity
  have hct_eq : chirpTransform (gaussianTestFun p α) lam =
      ((α ^ (1 / p) : ℝ) : ℂ) * ∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2) := by
    rw [chirpTransform_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [gaussianTestFun]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [b]
    push_cast
    ring
  have hsq := integral_gaussian_sq_complex hb_re
  have hnorm_sq : ‖∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2)‖ ^ 2 = Real.pi / ‖b‖ := by
    rw [← norm_pow, hsq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hb_norm_sq : ‖b‖ ^ 2 = Real.pi ^ 2 * (α ^ 4 / p ^ 2 + lam ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [b, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero, Complex.add_im, Complex.mul_I_im, zero_add]
    field_simp [hp.ne']
  have h1 : ‖chirpTransform (gaussianTestFun p α) lam‖ ^ 4 =
      (α ^ (1 / p)) ^ 4 * (Real.pi ^ 2 / ‖b‖ ^ 2) := by
    rw [hct_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hα _)]
    calc (α ^ (1 / p) * ‖∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2)‖) ^ 4
        = (α ^ (1 / p)) ^ 4 * (‖∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2)‖ ^ 2) ^ 2 := by ring
      _ = (α ^ (1 / p)) ^ 4 * (Real.pi / ‖b‖) ^ 2 := by rw [hnorm_sq]
      _ = (α ^ (1 / p)) ^ 4 * (Real.pi ^ 2 / ‖b‖ ^ 2) := by ring
  rw [h1, hb_norm_sq, ← Real.rpow_natCast (α ^ (1 / p)) 4, ← Real.rpow_mul hα.le]
  have hexp : (1 / p) * (4 : ℕ) = 4 / p := by
    push_cast
    ring
  rw [hexp]
  field_simp [Real.pi_ne_zero, hp.ne']

/-- **Proposition 4 (`arxiv.tex:326-353`)**: for `1 ≤ p` and `q : ℝ` with `2q/p - 2q + 4 ≠ 0`,
the chirp transform is not of weak-type `(p, q)` (no sign assumption on `q` is needed). -/
theorem not_isWeakType_chirpTransform {p q : ℝ} (hp : 1 ≤ p)
    (hne : 2 * q / p - 2 * q + 4 ≠ 0) :
    ¬ IsWeakType chirpTransform p q := by
  intro ⟨C, hC, hweak⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h_alpha : ∀ α : ℝ, 0 < α →
      2 * Real.sqrt 15 * α ^ 2 / p ≤
        (C / ((1 / 2) * α ^ (1 / p - 1) * Real.sqrt p)) ^ q := by
    intro α hα
    let η : ℝ := (1 / 2) * α ^ (1 / p - 1) * Real.sqrt p
    have hη_pos : 0 < η := by positivity
    let R₀ : ℝ := Real.sqrt 15 * α ^ 2 / p
    have hR₀_pos : 0 < R₀ := by positivity
    have hη_pow4 : η ^ 4 = (1 / 16) * α ^ (4 / p - 4) * p ^ 2 := by
      have hrp : (α ^ (1 / p - 1)) ^ 4 = α ^ (4 / p - 4) := by
        rw [← Real.rpow_natCast (α ^ (1 / p - 1)) 4, ← Real.rpow_mul hα.le]
        congr 1
        push_cast
        ring
      have hsq : (Real.sqrt p) ^ 4 = p ^ 2 := by
        calc (Real.sqrt p) ^ 4 = ((Real.sqrt p) ^ 2) ^ 2 := by ring
          _ = p ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
      dsimp [η]
      calc ((1 / 2) * α ^ (1 / p - 1) * Real.sqrt p) ^ 4
          = (1 / 16) * (α ^ (1 / p - 1)) ^ 4 * (Real.sqrt p) ^ 4 := by ring
        _ = (1 / 16) * α ^ (4 / p - 4) * p ^ 2 := by rw [hrp, hsq]
    have hR₀_sq : R₀ ^ 2 = α ^ (4 / p) / η ^ 4 - α ^ 4 / p ^ 2 := by
      have hrp_split : α ^ (4 / p) = α ^ (4 / p - 4) * α ^ 4 := by
        rw [← Real.rpow_natCast α 4, ← Real.rpow_add hα]
        congr 1
        push_cast
        ring
      rw [hη_pow4, hrp_split]
      have hR_lhs : R₀ ^ 2 = 15 * α ^ 4 / p ^ 2 := by
        dsimp [R₀]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
        ring
      rw [hR_lhs]
      have hα_rp_ne : α ^ (4 / p - 4) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      field_simp [hα_rp_ne, hp_pos.ne']
      ring
    have hR₀_mul : η ^ 4 * R₀ ^ 2 = α ^ (4 / p) - η ^ 4 * (α ^ 4 / p ^ 2) := by
      rw [hR₀_sq, mul_sub, mul_div_cancel₀ _ (pow_pos hη_pos 4).ne']
    have hset : {lam : ℝ | η < ‖chirpTransform (gaussianTestFun p α) lam‖} = Set.Ioo (-R₀) R₀ := by
      ext lam
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      have hden_pos : 0 < α ^ 4 / p ^ 2 + lam ^ 2 := by positivity
      have h4_iff : η < ‖chirpTransform (gaussianTestFun p α) lam‖ ↔
          η ^ 4 < ‖chirpTransform (gaussianTestFun p α) lam‖ ^ 4 := by
        constructor
        · intro h
          exact pow_lt_pow_left₀ h hη_pos.le (by norm_num)
        · intro h
          by_contra hle
          push Not at hle
          have := pow_le_pow_left₀ (norm_nonneg _) hle 4
          linarith
      rw [h4_iff, norm_chirpTransform_gaussianTestFun_pow_four hp_pos hα lam,
        lt_div_iff₀ hden_pos]
      constructor
      · intro h
        have hmul_lt : η ^ 4 * lam ^ 2 < η ^ 4 * R₀ ^ 2 := by linarith [hR₀_mul]
        have hlt : lam ^ 2 < R₀ ^ 2 :=
          lt_of_mul_lt_mul_left hmul_lt (pow_nonneg hη_pos.le 4)
        have habs : |lam| < |R₀| := sq_lt_sq.mp hlt
        rw [abs_of_pos hR₀_pos] at habs
        exact abs_lt.mp habs
      · intro h
        have habs : |lam| < |R₀| := by
          rw [abs_of_pos hR₀_pos]
          exact abs_lt.mpr h
        have hlt : lam ^ 2 < R₀ ^ 2 := sq_lt_sq.mpr habs
        have hmul_lt : η ^ 4 * lam ^ 2 < η ^ 4 * R₀ ^ 2 :=
          mul_lt_mul_of_pos_left hlt (pow_pos hη_pos 4)
        linarith [hR₀_mul]
    have hbound := hweak (gaussianTestFun p α) (memLp_gaussianTestFun hp hα) η hη_pos
    rw [hset, Real.volume_Ioo, integral_norm_gaussianTestFun_rpow hp_pos hα,
      Real.one_rpow, mul_one] at hbound
    have hsub_R₀ : R₀ - -R₀ = 2 * Real.sqrt 15 * α ^ 2 / p := by
      dsimp [R₀]
      ring
    rw [hsub_R₀] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by positivity) _)).mp hbound
  let K : ℝ := (p ^ 2 / 60) * (2 * C / Real.sqrt p) ^ (2 * q)
  let γ : ℝ := 2 * q / p - 2 * q + 4
  have h_pow_le : ∀ α : ℝ, 0 < α → α ^ γ ≤ K := by
    intro α hα
    have h1 := h_alpha α hα
    have h2 : (2 * Real.sqrt 15 * α ^ 2 / p) ^ 2 ≤
        ((C / ((1 / 2) * α ^ (1 / p - 1) * Real.sqrt p)) ^ q) ^ 2 := by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2)
    have hlhs : (2 * Real.sqrt 15 * α ^ 2 / p) ^ 2 = 60 * α ^ 4 / p ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
      ring
    have hrhs : ((C / ((1 / 2) * α ^ (1 / p - 1) * Real.sqrt p)) ^ q) ^ 2 =
        (2 * C / Real.sqrt p) ^ (2 * q) * α ^ (2 * q - 2 * q / p) := by
      have hdiv : C / ((1 / 2) * α ^ (1 / p - 1) * Real.sqrt p) =
          (2 * C / Real.sqrt p) * α ^ (1 - 1 / p) := by
        have hinv : (α ^ (1 / p - 1))⁻¹ = α ^ (1 - 1 / p) := by
          rw [← Real.rpow_neg hα.le]
          congr 1
          ring
        calc C / ((1 / 2) * α ^ (1 / p - 1) * Real.sqrt p)
            = (2 * C / Real.sqrt p) * (α ^ (1 / p - 1))⁻¹ := by
                field_simp [hp_pos.ne']
          _ = (2 * C / Real.sqrt p) * α ^ (1 - 1 / p) := by rw [hinv]
      rw [hdiv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hα.le]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    rw [hlhs, hrhs] at h2
    have hmul := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ (p ^ 2 / 60) * α ^ (2 * q / p - 2 * q) by positivity)
    have hleft_simp : (p ^ 2 / 60) * α ^ (2 * q / p - 2 * q) * (60 * α ^ 4 / p ^ 2) = α ^ γ := by
      calc (p ^ 2 / 60) * α ^ (2 * q / p - 2 * q) * (60 * α ^ 4 / p ^ 2)
          = α ^ (2 * q / p - 2 * q) * α ^ (4 : ℝ) := by
              rw [← Real.rpow_natCast α 4]
              norm_num
              field_simp [hp_pos.ne']
        _ = α ^ γ := (Real.rpow_add hα _ _).symm
    have hright_simp :
        (p ^ 2 / 60) * α ^ (2 * q / p - 2 * q) *
          ((2 * C / Real.sqrt p) ^ (2 * q) * α ^ (2 * q - 2 * q / p)) = K := by
      have hcancel : α ^ (2 * q / p - 2 * q) * α ^ (2 * q - 2 * q / p) = 1 := by
        rw [← Real.rpow_add hα]
        have : 2 * q / p - 2 * q + (2 * q - 2 * q / p) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc (p ^ 2 / 60) * α ^ (2 * q / p - 2 * q) *
            ((2 * C / Real.sqrt p) ^ (2 * q) * α ^ (2 * q - 2 * q / p))
          = ((p ^ 2 / 60) * (2 * C / Real.sqrt p) ^ (2 * q)) *
              (α ^ (2 * q / p - 2 * q) * α ^ (2 * q - 2 * q / p)) := by ring
        _ = K := by rw [hcancel, mul_one]
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hmγ : 0 < -γ := neg_pos.mpr hneg
    let α : ℝ := ((K + 1) ^ (1 / (-γ)))⁻¹
    have hα : 0 < α := by positivity
    have hval : α ^ γ = K + 1 := by
      dsimp [α]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul (by positivity)]
      have hexp : (1 / (-γ)) * (-γ) = 1 := one_div_mul_cancel hmγ.ne'
      rw [hexp, Real.rpow_one]
    linarith [h_pow_le α hα]
  · let α : ℝ := (K + 1) ^ (1 / γ)
    have hα : 0 < α := by positivity
    have hval : α ^ γ = K + 1 := by
      dsimp [α]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one]
    linarith [h_pow_le α hα]

/-- **Corollary 1 (`arxiv.tex:355-357`)**: the chirp transform is not of weak-type `(2, 2)`. -/
theorem not_isWeakType_two_two_chirpTransform :
    ¬ IsWeakType chirpTransform 2 2 :=
  not_isWeakType_chirpTransform (by norm_num) (by norm_num)

end Papers.arxiv_2112_01857
