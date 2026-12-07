module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3: Nonexistence of Positive Solutions to the 1D Anisotropic ODE

This module formalizes the 1D ODE analysis from Section 3 (lines 533–673) of Yating Niu,
*Liouville type theorem of integral equation with anisotropic structure* (`arXiv:2107.03902v2`),
under standard Lean axioms:

- **Lemma 3.3** (`\label{lem9}`, `lemma_3_3_monotone_quantity`): monotonicity of
  $M(t) = t u'(t) + (b - 1) u(t)$ and positivity $t u'(t) + (b - 1) u(t) \ge 0$ for $t > 0$.
- **Zero-nonlinearity counterexample** (`ode_counterexample_zero_nonlinearity`): in the standalone
  ODE problem (3.7) (`\eqref{pr1}`), $f \equiv 0$ admits the constant positive solution $u \equiv 1$
  violating the decay estimate (3.11) (`\eqref{l7}`).
- **Lemma 3.4** (`\label{lem10}`, `ode_nonlinearity_zero_at_zero`,
  `deriv_nonpos_of_isAnisotropicODESolution`, `lemma_3_4_apriori_decay`): $f(0) = 0$,
  monotonicity $u'(t) \le 0$, and the a priori decay bounds
  $u(t) \le C t^{-(n+b-2)/2}$ and $|u'(t)| \le C t^{-(n+b)/2}$.
- **Proposition 3.1** (`\label{pro1}`, `proposition_3_1_no_positive_ode_solution`): Pohozaev-Rellich
  identities (3.13)–(3.16) (`\eqref{l9}`–`\eqref{l12}`) and nonexistence of positive $C^2$
  solutions to problem (3.7) (`\eqref{pr1}`) for any nonzero admissible nonlinearity $f$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter intervalIntegral MeasureTheory Metric Set Topology

/-! ### Differentiability and Regularity Helpers for `IsAnisotropicODESolution` -/

theorem contDiff_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : ContDiff ℝ 2 u := by
  exact ((isAnisotropicODESolution_iff b f u).mp hu).1

theorem pos_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 ≤ t) : 0 < u t := by
  exact ((isAnisotropicODESolution_iff b f u).mp hu).2.1 t ht

theorem ode_eq_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 ≤ t) :
    t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (u t) = 0 := by
  exact ((isAnisotropicODESolution_iff b f u).mp hu).2.2.1 t ht

theorem deriv_zero_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : deriv u 0 = 0 := by
  exact ((isAnisotropicODESolution_iff b f u).mp hu).2.2.2

theorem differentiable_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : Differentiable ℝ u := by
  have h2 : ContDiff ℝ (1 + 1) u := contDiff_of_isAnisotropicODESolution hu
  exact (contDiff_succ_iff_deriv.mp h2).1

theorem contDiff_one_deriv_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : ContDiff ℝ 1 (deriv u) := by
  have h2 : ContDiff ℝ (1 + 1) u := contDiff_of_isAnisotropicODESolution hu
  exact (contDiff_succ_iff_deriv.mp h2).2.2

theorem differentiable_deriv_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : Differentiable ℝ (deriv u) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv u) := contDiff_one_deriv_of_isAnisotropicODESolution hu
  exact (contDiff_succ_iff_deriv.mp h1).1

theorem continuous_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : Continuous u := by
  exact (contDiff_of_isAnisotropicODESolution hu).continuous

theorem continuous_deriv_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : Continuous (deriv u) := by
  exact (contDiff_one_deriv_of_isAnisotropicODESolution hu).continuous

theorem continuous_deriv_deriv_of_isAnisotropicODESolution {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) : Continuous (deriv (deriv u)) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv u) := contDiff_one_deriv_of_isAnisotropicODESolution hu
  exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous

/-- For $t > 0$, dividing the anisotropic ODE (3.7) (`\eqref{pr1}`) by $t^{b-1}$ gives
$t u''(t) + b u'(t) + t f(u(t)) = 0$ (line 554). -/
theorem ode_reduced_eq_of_pos {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 < t) :
    t * deriv (deriv u) t + b * deriv u t + t * f (u t) = 0 := by
  have hode := ode_eq_of_isAnisotropicODESolution hu ht.le
  have hpow : t ^ b = t ^ (b - 1) * t := by
    have hadd : b - 1 + 1 = b := sub_add_cancel b 1
    rw [← hadd, Real.rpow_add_one ht.ne' (b - 1), hadd]
  rw [hpow] at hode
  have htb1 : 0 < t ^ (b - 1) := Real.rpow_pos_of_pos ht (b - 1)
  have hmul : t ^ (b - 1) * (t * deriv (deriv u) t + b * deriv u t + t * f (u t)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left htb1.ne'

/-! ### Lemma 3.3 (`\label{lem9}`) -/

/-- The auxiliary monotone quantity $M(t) = t u'(t) + (b - 1) u(t)$ from the proof of Lemma 3.3
(`\label{lem9}`, line 560). -/
noncomputable def odeMonotoneQuantity (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * deriv u t + (b - 1) * u t

theorem odeMonotoneQuantity_def (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    odeMonotoneQuantity b u t = t * deriv u t + (b - 1) * u t := by rfl

@[simp]
theorem odeMonotoneQuantity_apply (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    odeMonotoneQuantity b u t = t * deriv u t + (b - 1) * u t := by rfl

theorem hasDerivAt_odeMonotoneQuantity {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) (t : ℝ) :
    HasDerivAt (odeMonotoneQuantity b u) (t * deriv (deriv u) t + b * deriv u t) t := by
  have hu' : HasDerivAt u (deriv u t) t :=
    (differentiable_of_isAnisotropicODESolution hu t).hasDerivAt
  have hu'' : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    (differentiable_deriv_of_isAnisotropicODESolution hu t).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ s * deriv u s) (1 * deriv u t + t * deriv (deriv u) t) t :=
    (hasDerivAt_id t).mul hu''
  have h2 : HasDerivAt (fun s ↦ (b - 1) * u s) ((b - 1) * deriv u t) t :=
    hu'.const_mul (b - 1)
  have h12 :
      HasDerivAt (fun s ↦ s * deriv u s + (b - 1) * u s)
        (1 * deriv u t + t * deriv (deriv u) t + (b - 1) * deriv u t) t :=
    h1.add h2
  have hfun : (fun s ↦ s * deriv u s + (b - 1) * u s) = odeMonotoneQuantity b u := by
    funext s
    rfl
  have hval :
      1 * deriv u t + t * deriv (deriv u) t + (b - 1) * deriv u t =
        t * deriv (deriv u) t + b * deriv u t := by
    ring
  rwa [hfun, hval] at h12

theorem hasDerivAt_odeMonotoneQuantity_of_pos {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (odeMonotoneQuantity b u) (-(t * f (u t))) t := by
  have h := hasDerivAt_odeMonotoneQuantity hu t
  have hode := ode_reduced_eq_of_pos hu ht
  have heq : t * deriv (deriv u) t + b * deriv u t = -(t * f (u t)) := by linarith
  rwa [heq] at h

/-- In the proof of Lemma 3.3 (`\label{lem9}`, line 560), the function
$M(t) = t u'(t) + (b - 1) u(t)$ is non-increasing on $[0,+\infty)$. -/
theorem antitoneOn_odeMonotoneQuantity {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) :
    AntitoneOn (odeMonotoneQuantity b u) (Ici 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hdiff : Differentiable ℝ (odeMonotoneQuantity b u) :=
    fun t ↦ (hasDerivAt_odeMonotoneQuantity hu t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_odeMonotoneQuantity_of_pos hu ht).deriv]
  have hfu : 0 ≤ f (u t) :=
    remark_1_1_nonneg hn hb0 hf (pos_of_isAnisotropicODESolution hu ht.le).le
  have htfu : 0 ≤ t * f (u t) := mul_nonneg ht.le hfu
  linarith

/-- **Lemma 3.3** (`\label{lem9}`, equation (3.8) `\eqref{l3}`, lines 546–572):
Let $u \in C^2$ be a positive solution of problem (3.7) (`\eqref{pr1}`). Then for every $t > 0$,
$$t u'(t) + (b - 1) u(t) \ge 0.$$

*Source correspondence*: Lemma 3.3 (`\label{lem9}`), lines 546–572 of `arXiv:2107.03902v2`. -/
theorem lemma_3_3_monotone_quantity {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 < t) :
    0 ≤ t * deriv u t + (b - 1) * u t := by
  by_contra hlt
  push Not at hlt
  set t₁ := t
  have ht₁ : 0 < t₁ := ht
  set M₁ := odeMonotoneQuantity b u t₁
  have hM₁ : M₁ < 0 := hlt
  have hanti := antitoneOn_odeMonotoneQuantity hn hb hf hu
  -- Step 1 (line 566): for all s ≥ t₁, deriv u s ≤ M₁ / s
  have hderiv_le : ∀ s ≥ t₁, deriv u s ≤ M₁ / s := by
    intro s hs
    have hs_pos : 0 < s := ht₁.trans_le hs
    have hMs : odeMonotoneQuantity b u s ≤ M₁ := hanti ht₁.le hs_pos.le hs
    rw [odeMonotoneQuantity_apply] at hMs
    have hus_pos : 0 < u s := pos_of_isAnisotropicODESolution hu hs_pos.le
    have hbu_pos : 0 < (b - 1) * u s := mul_pos (sub_pos.mpr hb) hus_pos
    have hs_deriv : s * deriv u s ≤ M₁ := by linarith
    rwa [le_div_iff₀ hs_pos, mul_comm]
  -- Step 2 (lines 568-570): u s - u t₁ ≤ M₁ * (Real.log s - Real.log t₁) for all s ≥ t₁
  let φ : ℝ → ℝ := fun s ↦ u s - u t₁ - M₁ * (Real.log s - Real.log t₁)
  have hφ_cont : ContinuousOn φ (Ici t₁) := by
    refine ((continuous_of_isAnisotropicODESolution hu).continuousOn.sub continuousOn_const).sub ?_
    refine continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)
    exact ContinuousOn.log continuousOn_id fun s hs ↦ (ht₁.trans_le hs).ne'
  have hφ_hasDeriv : ∀ s > t₁, HasDerivAt φ (deriv u s - M₁ * s⁻¹) s := by
    intro s hs
    have hs_pos : 0 < s := ht₁.trans hs
    have hu' : HasDerivAt u (deriv u s) s :=
      (differentiable_of_isAnisotropicODESolution hu s).hasDerivAt
    have hlog : HasDerivAt (fun r ↦ Real.log r - Real.log t₁) s⁻¹ s :=
      (Real.hasDerivAt_log hs_pos.ne').sub_const (Real.log t₁)
    exact (hu'.sub_const (u t₁)).sub (hlog.const_mul M₁)
  have hφ_diff : DifferentiableOn ℝ φ (interior (Ici t₁)) := by
    rw [interior_Ici]
    intro s hs
    exact (hφ_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hφ_anti : AntitoneOn φ (Ici t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₁) hφ_cont hφ_diff ?_
    intro s hs
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hφ_hasDeriv s hs).deriv]
    have hle := hderiv_le s hs.le
    rw [div_eq_mul_inv] at hle
    linarith
  -- Step 3 (lines 571-572): evaluate at large s to contradict u s > 0
  have hut₁_pos : 0 < u t₁ := pos_of_isAnisotropicODESolution hu ht₁.le
  have hexp_arg_pos : 0 < -u t₁ / M₁ + 1 := by
    have hdiv : 0 < -u t₁ / M₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hut₁_pos) hM₁
    linarith
  set s := t₁ * Real.exp (-u t₁ / M₁ + 1)
  have hs_ge : t₁ ≤ s := by
    have : 1 ≤ Real.exp (-u t₁ / M₁ + 1) := Real.one_le_exp hexp_arg_pos.le
    nlinarith
  have hs_pos : 0 < s := ht₁.trans_le hs_ge
  have hφ_le : φ s ≤ φ t₁ := hφ_anti (le_refl t₁) hs_ge hs_ge
  have hφ_t₁ : φ t₁ = 0 := by simp [φ]
  have hlog_s : Real.log s - Real.log t₁ = -u t₁ / M₁ + 1 := by
    have : s / t₁ = Real.exp (-u t₁ / M₁ + 1) := by
      dsimp [s]
      rw [mul_div_cancel_left₀ _ ht₁.ne']
    rw [← Real.log_div hs_pos.ne' ht₁.ne', this, Real.log_exp]
  have hφ_s : φ s = u s - M₁ := by
    dsimp [φ]
    rw [hlog_s, mul_add, mul_div_cancel₀ _ hM₁.ne, mul_one]
    ring
  rw [hφ_s, hφ_t₁] at hφ_le
  have hus_pos : 0 < u s := pos_of_isAnisotropicODESolution hu hs_pos.le
  linarith

/-! ### Counterexample for $f \equiv 0$ in Standalone ODE Problem (3.7) (`\eqref{pr1}`) -/

/-- In the standalone 1D ODE problem (3.7) (`\eqref{pr1}`), the zero nonlinearity $f \equiv 0$
satisfies `IsAdmissibleNonlinearity n b (fun _ ↦ 0)` and the constant function $u \equiv 1$
satisfies `IsAnisotropicODESolution b (fun _ ↦ 0) (fun _ ↦ 1)`, violating the decay bound
(3.11) (`\eqref{l7}`) of Lemma 3.4 and the nonexistence conclusion of Proposition 3.1 unless
$f \not\equiv 0$ (which the paper obtains from the integral equation (1.1) `\eqref{s3}` on
line 599). -/
theorem ode_counterexample_zero_nonlinearity {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b) :
    IsAdmissibleNonlinearity n b (fun _ ↦ 0) ∧
      IsAnisotropicODESolution b (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ¬ ∃ C > 0, ∀ t > 0, (1 : ℝ) ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdmissibleNonlinearity_iff]
    refine ⟨continuousOn_const, fun _ _ _ _ _ ↦ le_refl 0, ?_⟩
    intro x _ y _ _
    simp [quotientNonlinearity_apply]
  · rw [isAnisotropicODESolution_iff]
    refine ⟨contDiff_const, fun _ _ ↦ one_pos, fun t _ ↦ ?_, by simp⟩
    simp
  · rintro ⟨C, hC, hbound⟩
    have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    set p := ((n : ℝ) + b - 2) / 2
    have hp : 0 < p := by
      dsimp [p]
      linarith
    set t := (C + 1) ^ (1 / p)
    have hC1 : 0 < C + 1 := by linarith
    have ht : 0 < t := Real.rpow_pos_of_pos hC1 (1 / p)
    have hle := hbound t ht
    have hpow : t ^ (-p) = (C + 1)⁻¹ := by
      dsimp [t]
      have hexp : 1 / p * (-p) = -1 := by
        field_simp [hp.ne']
      rw [← Real.rpow_mul hC1.le, hexp, Real.rpow_neg_one]
    rw [hpow] at hle
    have hmul : 1 * (C + 1) ≤ C * (C + 1)⁻¹ * (C + 1) :=
      mul_le_mul_of_nonneg_right hle hC1.le
    rw [one_mul, inv_mul_cancel_right₀ hC1.ne'] at hmul
    linarith

/-! ### Lemma 3.4 (`\label{lem10}`) -/

/-- The weighted ODE flux $t^b u'(t)$ from equations (3.9)–(3.10) (`\eqref{l4}`–`\eqref{l5}`,
lines 586–592) and equation (3.12) (`\eqref{l6}`, lines 601–620). -/
noncomputable def weightedOdeFlux (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ b * deriv u t

theorem weightedOdeFlux_def (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    weightedOdeFlux b u t = t ^ b * deriv u t := by rfl

@[simp]
theorem weightedOdeFlux_apply (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    weightedOdeFlux b u t = t ^ b * deriv u t := by rfl

theorem weightedOdeFlux_zero {b : ℝ} (hb : 0 < b) (u : ℝ → ℝ) :
    weightedOdeFlux b u 0 = 0 := by
  rw [weightedOdeFlux_apply, Real.zero_rpow hb.ne', zero_mul]

theorem continuous_weightedOdeFlux {b : ℝ} (hb : 0 < b) {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) :
    Continuous (weightedOdeFlux b u) := by
  have hfun : weightedOdeFlux b u = fun t ↦ t ^ b * deriv u t := by
    funext t
    rfl
  rw [hfun]
  exact (continuous_id.rpow_const fun _ ↦ Or.inr hb.le).mul
    (continuous_deriv_of_isAnisotropicODESolution hu)

theorem hasDerivAt_weightedOdeFlux {b : ℝ} {f u : ℝ → ℝ}
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightedOdeFlux b u) (-(t ^ b * f (u t))) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ b) (b * t ^ (b - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hu'' : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    (differentiable_deriv_of_isAnisotropicODESolution hu t).hasDerivAt
  have hmul :
      HasDerivAt (fun s ↦ s ^ b * deriv u s)
        (b * t ^ (b - 1) * deriv u t + t ^ b * deriv (deriv u) t) t :=
    hpow.mul hu''
  have hfun : (fun s ↦ s ^ b * deriv u s) = weightedOdeFlux b u := by
    funext s
    rfl
  have hode := ode_eq_of_isAnisotropicODESolution hu ht.le
  have hval :
      b * t ^ (b - 1) * deriv u t + t ^ b * deriv (deriv u) t = -(t ^ b * f (u t)) := by
    linarith
  rwa [hfun, hval] at hmul

/-- First step in the proof of Lemma 3.4 (`\label{lem10}`, equations (3.9)–(3.10)
`\eqref{l4}`–`\eqref{l5}`, lines 585–598):
if $u$ is a positive $C^2$ solution of problem (3.7) (`\eqref{pr1}`), then $f(0) = 0$.

*Source correspondence*: Proof of Lemma 3.4 (`\label{lem10}`), lines 585–598 of
`arXiv:2107.03902v2`. -/
theorem ode_nonlinearity_zero_at_zero {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) : f 0 = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  have hf0_nonneg : 0 ≤ f 0 := remark_1_1_nonneg hn hb0 hf (le_refl 0)
  have hf_mono : MonotoneOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).2.1
  by_contra hne
  have hf0_pos : 0 < f 0 := lt_of_le_of_ne hf0_nonneg (Ne.symm hne)
  -- Step 1 (lines 586-592): integrate (t^b u'(t))' ≤ -f(0) t^b on [0, t]
  let φ₁ : ℝ → ℝ := fun t ↦ weightedOdeFlux b u t + f 0 / (b + 1) * t ^ (b + 1)
  have hφ₁_cont : Continuous φ₁ :=
    (continuous_weightedOdeFlux hb0 hu).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hb1.le))
  have hφ₁_hasDeriv :
      ∀ t > 0, HasDerivAt φ₁ (-(t ^ b * f (u t)) + f 0 * t ^ b) t := by
    intro t ht
    have h1 := hasDerivAt_weightedOdeFlux hu ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (b + 1)) ((b + 1) * t ^ b) t := by
      convert Real.hasDerivAt_rpow_const (Or.inl ht.ne') using 2
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ f 0 / (b + 1) * s ^ (b + 1)) (f 0 * t ^ b) t := by
      convert hpow.const_mul (f 0 / (b + 1)) using 1
      field_simp [hb1.ne']
    exact h1.add h2
  have hφ₁_diff : DifferentiableOn ℝ φ₁ (interior (Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hφ₁_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hφ₁_anti : AntitoneOn φ₁ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ₁_cont.continuousOn hφ₁_diff ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hφ₁_hasDeriv t ht).deriv]
    have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht.le
    have hfu_ge : f 0 ≤ f (u t) := hf_mono (le_refl 0) hut_pos.le hut_pos.le
    have htb_pos : 0 < t ^ b := Real.rpow_pos_of_pos ht b
    nlinarith
  have hderiv_le : ∀ t > 0, deriv u t ≤ -(f 0 / (b + 1)) * t := by
    intro t ht
    have hle : φ₁ t ≤ φ₁ 0 := hφ₁_anti (le_refl 0) ht.le ht.le
    have hφ₁_0 : φ₁ 0 = 0 := by
      dsimp [φ₁]
      rw [weightedOdeFlux_zero hb0, Real.zero_rpow hb1.ne', mul_zero, add_zero]
    rw [hφ₁_0] at hle
    dsimp [φ₁] at hle
    rw [weightedOdeFlux_apply, Real.rpow_add_one ht.ne' b] at hle
    have htb_pos : 0 < t ^ b := Real.rpow_pos_of_pos ht b
    have hmul : t ^ b * (deriv u t + f 0 / (b + 1) * t) ≤ 0 := by linarith
    have hnonpos : deriv u t + f 0 / (b + 1) * t ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul htb_pos
    linarith
  -- Step 2 (lines 593-597): integrate u'(t) ≤ -(f(0)/(b+1)) t on [0, t]
  let φ₂ : ℝ → ℝ := fun t ↦ u t + f 0 / (2 * (b + 1)) * t ^ 2
  have hφ₂_cont : Continuous φ₂ :=
    (continuous_of_isAnisotropicODESolution hu).add
      (continuous_const.mul (continuous_id.pow 2))
  have hφ₂_hasDeriv :
      ∀ t > 0, HasDerivAt φ₂ (deriv u t + f 0 / (b + 1) * t) t := by
    intro t _
    have hu' : HasDerivAt u (deriv u t) t :=
      (differentiable_of_isAnisotropicODESolution hu t).hasDerivAt
    have hmul_id : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hsq : HasDerivAt (fun s : ℝ ↦ f 0 / (2 * (b + 1)) * s ^ 2) (f 0 / (b + 1) * t) t := by
      have hc := hmul_id.const_mul (f 0 / (2 * (b + 1)))
      have hfun :
          (fun s : ℝ ↦ f 0 / (2 * (b + 1)) * (s * s)) =
            fun s : ℝ ↦ f 0 / (2 * (b + 1)) * s ^ 2 := by
        funext s
        ring
      have hval : f 0 / (2 * (b + 1)) * (1 * t + t * 1) = f 0 / (b + 1) * t := by
        field_simp [hb1.ne']
        ring
      rwa [hfun, hval] at hc
    exact hu'.add hsq
  have hφ₂_diff : DifferentiableOn ℝ φ₂ (interior (Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hφ₂_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hφ₂_anti : AntitoneOn φ₂ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ₂_cont.continuousOn hφ₂_diff ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hφ₂_hasDeriv t ht).deriv]
    have := hderiv_le t ht
    linarith
  have hu0_pos : 0 < u 0 := pos_of_isAnisotropicODESolution hu (le_refl 0)
  have harg_pos : 0 < 2 * (b + 1) * u 0 / f 0 + 1 := by positivity
  set t := Real.sqrt (2 * (b + 1) * u 0 / f 0 + 1)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr harg_pos
  have hφ₂_le : φ₂ t ≤ φ₂ 0 := hφ₂_anti (le_refl 0) ht_pos.le ht_pos.le
  have hφ₂_0 : φ₂ 0 = u 0 := by simp [φ₂]
  have htsq : t ^ 2 = 2 * (b + 1) * u 0 / f 0 + 1 := Real.sq_sqrt harg_pos.le
  have hφ₂_t : φ₂ t = u t + u 0 + f 0 / (2 * (b + 1)) := by
    dsimp [φ₂]
    rw [htsq, mul_add, mul_one]
    have hcancel : f 0 / (2 * (b + 1)) * (2 * (b + 1) * u 0 / f 0) = u 0 := by
      field_simp [hb1.ne', hf0_pos.ne']
    linarith
  rw [hφ₂_t, hφ₂_0] at hφ₂_le
  have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht_pos.le
  have hcoef_pos : 0 < f 0 / (2 * (b + 1)) := by positivity
  linarith

/-- If $f$ is an admissible nonlinearity that is not identically zero on $[0,+\infty)$, then
$f(t) > 0$ for all $t > 0$ (line 599). -/
theorem forall_pos_of_exists_ne_zero {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0) :
    ∀ t > 0, 0 < f t := by
  rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb hf with hzero | hpos
  · rcases hf_ne with ⟨t₀, ht₀, hne⟩
    exact False.elim (hne (hzero t₀ ht₀))
  · exact hpos

/-- In the proof of Lemma 3.4 (`\label{lem10}`, lines 601–605), the weighted flux $t^b u'(t)$
is non-increasing on $[0,+\infty)$. -/
theorem antitoneOn_weightedOdeFlux {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) :
    AntitoneOn (weightedOdeFlux b u) (Ici 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hcont := continuous_weightedOdeFlux hb0 hu
  have hdiff : DifferentiableOn ℝ (weightedOdeFlux b u) (interior (Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hasDerivAt_weightedOdeFlux hu ht).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn hdiff ?_
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_weightedOdeFlux hu ht).deriv]
  have hfu : 0 ≤ f (u t) :=
    remark_1_1_nonneg hn hb0 hf (pos_of_isAnisotropicODESolution hu ht.le).le
  have htb : 0 ≤ t ^ b := (Real.rpow_pos_of_pos ht b).le
  have hprod : 0 ≤ t ^ b * f (u t) := mul_nonneg htb hfu
  linarith

/-- Monotonicity and boundedness step in the proof of Lemma 3.4 (`\label{lem10}`, lines 601–607):
for every $t \ge 0$, $u'(t) \le 0$ and $u(t) \le u(0)$ (and $u$ is non-increasing on
$[0,+\infty)$).

*Source correspondence*: Proof of Lemma 3.4 (`\label{lem10}`), lines 601–607 of
`arXiv:2107.03902v2`. -/
theorem deriv_nonpos_of_isAnisotropicODESolution {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) :
    AntitoneOn u (Ici 0) ∧ ∀ t ≥ 0, deriv u t ≤ 0 ∧ u t ≤ u 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hflux_anti := antitoneOn_weightedOdeFlux hn hb hf hu
  have hderiv : ∀ t ≥ 0, deriv u t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [deriv_zero_of_isAnisotropicODESolution hu]
    · have hle : weightedOdeFlux b u t ≤ weightedOdeFlux b u 0 :=
        hflux_anti (le_refl 0) ht_pos.le ht_pos.le
      rw [weightedOdeFlux_zero hb0, weightedOdeFlux_apply] at hle
      exact nonpos_of_mul_nonpos_right hle (Real.rpow_pos_of_pos ht_pos b)
  have hu_anti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_of_isAnisotropicODESolution hu).continuousOn
      (differentiable_of_isAnisotropicODESolution hu).differentiableOn ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    exact hderiv t ht.le
  refine ⟨hu_anti, fun t ht ↦ ⟨hderiv t ht, hu_anti (le_refl 0) ht ht⟩⟩

/-- Power lower bound on $f(u(t))$ from the proof of Lemma 3.4 (`\label{lem10}`, lines 607–612):
for $c_0 = \frac{f(u(0))}{u(0)^{\tilde{\tau}}} > 0$, for all $t \ge 0$,
$f(u(t)) \ge c_0 u(t)^{\tilde{\tau}}$. -/
theorem exists_lower_bound_rpow_of_isAnisotropicODESolution {n : ℕ} {b : ℝ}
    (hn : 3 ≤ n) (hb : 1 < b) {f u : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0)
    (hu : IsAnisotropicODESolution b f u) :
    0 < quotientNonlinearity n b f (u 0) ∧
      ∀ t ≥ 0, quotientNonlinearity n b f (u 0) * (u t) ^ critExp n b ≤ f (u t) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hf_pos := forall_pos_of_exists_ne_zero hn hb0 hf hf_ne
  have hu0_pos : 0 < u 0 := pos_of_isAnisotropicODESolution hu (le_refl 0)
  have hc₀_pos : 0 < quotientNonlinearity n b f (u 0) := by
    rw [quotientNonlinearity_apply]
    exact div_pos (hf_pos (u 0) hu0_pos) (Real.rpow_pos_of_pos hu0_pos _)
  have hg_anti : AntitoneOn (quotientNonlinearity n b f) (Ioi 0) :=
    ((isAdmissibleNonlinearity_iff n b f).mp hf).2.2
  have hmono := (deriv_nonpos_of_isAnisotropicODESolution hn hb hf hu).2
  refine ⟨hc₀_pos, fun t ht ↦ ?_⟩
  have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht
  have hut_le : u t ≤ u 0 := (hmono t ht).2
  have hg_le : quotientNonlinearity n b f (u 0) ≤ quotientNonlinearity n b f (u t) :=
    hg_anti hut_pos hu0_pos hut_le
  have hpow_pos : 0 < (u t) ^ critExp n b := Real.rpow_pos_of_pos hut_pos _
  have hmul := mul_le_mul_of_nonneg_right hg_le hpow_pos.le
  rwa [quotientNonlinearity_mul_rpow f hut_pos] at hmul

/-- **Lemma 3.4** (`\label{lem10}`, equations (3.11)–(3.12) `\eqref{l7}`–`\eqref{l8}`,
lines 575–625):
Let $u \in C^2$ be a positive solution of problem (3.7) (`\eqref{pr1}`) with $f \not\equiv 0$ on
$[0,+\infty)$. Then there exists a constant $C > 0$ such that for all $t > 0$,
$$u(t) \le C t^{-\frac{n+b-2}{2}} \quad \text{and} \quad |u'(t)| \le C t^{-\frac{n+b}{2}}.$$

*Source correspondence*: Lemma 3.4 (`\label{lem10}`), lines 575–625 of `arXiv:2107.03902v2`. -/
theorem lemma_3_4_apriori_decay {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0)
    (hu : IsAnisotropicODESolution b f u) :
    ∃ C > 0, ∀ t > 0,
      u t ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) ∧
        |deriv u t| ≤ C * t ^ (-(((n : ℝ) + b) / 2)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnb2_pos : 0 < (n : ℝ) + b - 2 := by linarith
  set τ := critExp n b
  have hτ_gt_one : 1 < τ := one_lt_critExp hn hb0
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ_gt_one
  have hτ_sub_pos : 0 < τ - 1 := sub_pos.mpr hτ_gt_one
  have hτ_sub_eq : τ - 1 = 4 / ((n : ℝ) + b - 2) := critExp_sub_one hn hb0
  obtain ⟨hu_anti, hu_deriv_le⟩ := deriv_nonpos_of_isAnisotropicODESolution hn hb hf hu
  obtain ⟨hc₀_pos, hfu_lower⟩ :=
    exists_lower_bound_rpow_of_isAnisotropicODESolution hn hb hf hf_ne hu
  set c₀ := quotientNonlinearity n b f (u 0)
  -- Step 1 (lines 614-620): first integration on [0, t] gives
  -- -deriv u t * (u t) ^ (-τ) ≥ c₀ / (b + 1) * t for all t > 0
  have hstep1 : ∀ t > 0, c₀ / (b + 1) * t ≤ -deriv u t * (u t) ^ (-τ) := by
    intro t ht
    set A := c₀ * (u t) ^ τ
    let ψ₁ : ℝ → ℝ := fun s ↦ weightedOdeFlux b u s + A / (b + 1) * s ^ (b + 1)
    have hψ₁_cont : Continuous ψ₁ :=
      (continuous_weightedOdeFlux hb0 hu).add
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hb1.le))
    have hψ₁_hasDeriv :
        ∀ s > 0, HasDerivAt ψ₁ (-(s ^ b * f (u s)) + A * s ^ b) s := by
      intro s hs
      have h1 := hasDerivAt_weightedOdeFlux hu hs
      have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (b + 1)) ((b + 1) * s ^ b) s := by
        convert Real.hasDerivAt_rpow_const (Or.inl hs.ne') using 2
        ring
      have h2 : HasDerivAt (fun r : ℝ ↦ A / (b + 1) * r ^ (b + 1)) (A * s ^ b) s := by
        convert hpow.const_mul (A / (b + 1)) using 1
        field_simp [hb1.ne']
      exact h1.add h2
    have hψ₁_diff : DifferentiableOn ℝ ψ₁ (interior (Icc 0 t)) := by
      rw [interior_Icc]
      intro s hs
      exact (hψ₁_hasDeriv s hs.1).differentiableAt.differentiableWithinAt
    have hψ₁_anti : AntitoneOn ψ₁ (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ₁_cont.continuousOn hψ₁_diff ?_
      intro s hs
      rw [interior_Icc, mem_Ioo] at hs
      rw [(hψ₁_hasDeriv s hs.1).deriv]
      have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht.le
      have hus_ge : u t ≤ u s := hu_anti hs.1.le ht.le hs.2.le
      have hrpow_le : (u t) ^ τ ≤ (u s) ^ τ :=
        Real.rpow_le_rpow hut_pos.le hus_ge hτ_pos.le
      have hA_le : A ≤ f (u s) := by
        calc
          A = c₀ * (u t) ^ τ := rfl
          _ ≤ c₀ * (u s) ^ τ := mul_le_mul_of_nonneg_left hrpow_le hc₀_pos.le
          _ ≤ f (u s) := hfu_lower s hs.1.le
      have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs.1 b
      nlinarith
    have hle : ψ₁ t ≤ ψ₁ 0 :=
      hψ₁_anti ⟨le_refl 0, ht.le⟩ ⟨ht.le, le_refl t⟩ ht.le
    have hψ₁_0 : ψ₁ 0 = 0 := by
      dsimp [ψ₁]
      rw [weightedOdeFlux_zero hb0, Real.zero_rpow hb1.ne', mul_zero, add_zero]
    rw [hψ₁_0] at hle
    dsimp [ψ₁, A] at hle
    rw [weightedOdeFlux_apply, Real.rpow_add_one ht.ne' b] at hle
    have htb_pos : 0 < t ^ b := Real.rpow_pos_of_pos ht b
    have hmul : t ^ b * (deriv u t + c₀ * (u t) ^ τ / (b + 1) * t) ≤ 0 := by linarith
    have hnonpos : deriv u t + c₀ * (u t) ^ τ / (b + 1) * t ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul htb_pos
    have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht.le
    have hpow_pos : 0 < (u t) ^ τ := Real.rpow_pos_of_pos hut_pos τ
    have hassoc : c₀ * (u t) ^ τ / (b + 1) * t = c₀ / (b + 1) * t * (u t) ^ τ := by ring
    have hle' : c₀ / (b + 1) * t * (u t) ^ τ ≤ -deriv u t := by linarith
    have hmul' := mul_le_mul_of_nonneg_right hle' (inv_nonneg.mpr hpow_pos.le)
    rw [mul_inv_cancel_right₀ hpow_pos.ne', ← Real.rpow_neg hut_pos.le] at hmul'
    exact hmul'
  -- Step 2 (lines 621-624): second integration on [0, t] gives
  -- c₀ / (2 * (b + 1)) * t ^ 2 ≤ (u t) ^ (1 - τ) / (τ - 1)
  let ψ₂ : ℝ → ℝ := fun t ↦ (u t) ^ (1 - τ) / (τ - 1) - c₀ / (2 * (b + 1)) * t ^ 2
  have hψ₂_cont : ContinuousOn ψ₂ (Ici 0) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_id.pow 2))
    refine ContinuousOn.div_const ?_ (τ - 1)
    exact (continuous_of_isAnisotropicODESolution hu).continuousOn.rpow_const fun t ht ↦
      Or.inl (pos_of_isAnisotropicODESolution hu ht).ne'
  have hψ₂_hasDeriv :
      ∀ t > 0, HasDerivAt ψ₂ (-deriv u t * (u t) ^ (-τ) - c₀ / (b + 1) * t) t := by
    intro t ht
    have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht.le
    have hu' : HasDerivAt u (deriv u t) t :=
      (differentiable_of_isAnisotropicODESolution hu t).hasDerivAt
    have hrpow : HasDerivAt (fun s ↦ (u s) ^ (1 - τ))
        ((1 - τ) * (u t) ^ (1 - τ - 1) * deriv u t) t := by
      convert hu'.rpow_const (p := 1 - τ) (Or.inl hut_pos.ne') using 1
      ring
    have h1 : HasDerivAt (fun s ↦ (u s) ^ (1 - τ) / (τ - 1))
        (-deriv u t * (u t) ^ (-τ)) t := by
      convert hrpow.div_const (τ - 1) using 1
      have hexp : 1 - τ - 1 = -τ := by ring
      rw [hexp]
      have hne : τ - 1 ≠ 0 := hτ_sub_pos.ne'
      field_simp [hne]
      ring
    have hmul_id : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦ c₀ / (2 * (b + 1)) * s ^ 2) (c₀ / (b + 1) * t) t := by
      have hc := hmul_id.const_mul (c₀ / (2 * (b + 1)))
      have hfun :
          (fun s : ℝ ↦ c₀ / (2 * (b + 1)) * (s * s)) =
            fun s : ℝ ↦ c₀ / (2 * (b + 1)) * s ^ 2 := by
        funext s
        ring
      have hval : c₀ / (2 * (b + 1)) * (1 * t + t * 1) = c₀ / (b + 1) * t := by
        field_simp [hb1.ne']
        ring
      rwa [hfun, hval] at hc
    exact h1.sub h2
  have hψ₂_diff : DifferentiableOn ℝ ψ₂ (interior (Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hψ₂_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hψ₂_mono : MonotoneOn ψ₂ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ₂_cont hψ₂_diff ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hψ₂_hasDeriv t ht).deriv]
    have := hstep1 t ht
    linarith
  -- Deduce the explicit decay constant C₁ for u(t)
  set k := (τ - 1) * c₀ / (2 * (b + 1))
  have hk_pos : 0 < k := by positivity
  set C₁ := (k⁻¹) ^ (1 / (τ - 1))
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (inv_pos.mpr hk_pos) _
  set C := max C₁ ((b - 1) * C₁)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hψ₂_le : ψ₂ 0 ≤ ψ₂ t := hψ₂_mono (le_refl 0) ht.le ht.le
  have hu0_pos : 0 < u 0 := pos_of_isAnisotropicODESolution hu (le_refl 0)
  have hψ₂_0_pos : 0 < ψ₂ 0 := by
    dsimp [ψ₂]
    rw [sq, mul_zero, mul_zero, sub_zero]
    exact div_pos (Real.rpow_pos_of_pos hu0_pos _) hτ_sub_pos
  have hψ₂_t_pos : 0 < ψ₂ t := hψ₂_0_pos.trans_le hψ₂_le
  dsimp [ψ₂] at hψ₂_t_pos
  have hbound1 : c₀ / (2 * (b + 1)) * t ^ 2 ≤ (u t) ^ (1 - τ) / (τ - 1) := by linarith
  have hbound2 : k * t ^ 2 ≤ (u t) ^ (1 - τ) := by
    dsimp [k]
    have hmul := mul_le_mul_of_nonneg_left hbound1 hτ_sub_pos.le
    rwa [mul_div_cancel₀ _ hτ_sub_pos.ne', ← mul_assoc, mul_div_assoc'] at hmul
  have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht.le
  have h1_sub_τ : 1 - τ = -(τ - 1) := by ring
  rw [h1_sub_τ, Real.rpow_neg hut_pos.le] at hbound2
  have hkt2_pos : 0 < k * t ^ 2 := by positivity
  have hinv_le : (u t) ^ (τ - 1) ≤ (k * t ^ 2)⁻¹ :=
    (le_inv_comm₀ hkt2_pos (Real.rpow_pos_of_pos hut_pos _)).mp hbound2
  have hinv_eq : (k * t ^ 2)⁻¹ = k⁻¹ * t ^ (-2 : ℝ) := by
    rw [mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le]
    norm_num
  rw [hinv_eq] at hinv_le
  have hrpow_le :=
    Real.rpow_le_rpow (Real.rpow_pos_of_pos hut_pos _).le hinv_le
      (one_div_nonneg.mpr hτ_sub_pos.le)
  have hlhs : ((u t) ^ (τ - 1)) ^ (1 / (τ - 1)) = u t := by
    rw [← Real.rpow_mul hut_pos.le, mul_one_div_cancel hτ_sub_pos.ne', Real.rpow_one]
  have hrhs : (k⁻¹ * t ^ (-2 : ℝ)) ^ (1 / (τ - 1)) = C₁ * t ^ (-(((n : ℝ) + b - 2) / 2)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hk_pos.le) (Real.rpow_pos_of_pos ht _).le,
      ← Real.rpow_mul ht.le]
    congr 2
    rw [hτ_sub_eq]
    field_simp [hnb2_pos.ne']
    ring
  rw [hlhs, hrhs] at hrpow_le
  have hu_le_C : u t ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) := by
    calc
      u t ≤ C₁ * t ^ (-(((n : ℝ) + b - 2) / 2)) := hrpow_le
      _ ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht _).le
  -- Step 3 (line 625): combine (3.8) and (3.11) to bound |deriv u t|
  have hlem33 := lemma_3_3_monotone_quantity hn hb hf hu ht
  have hderiv_nonpos : deriv u t ≤ 0 := (hu_deriv_le t ht.le).1
  have habs_eq : |deriv u t| = -deriv u t := abs_of_nonpos hderiv_nonpos
  have hneg_deriv_le : -deriv u t ≤ (b - 1) * u t * t ^ (-1 : ℝ) := by
    have hmul : -deriv u t * t ≤ (b - 1) * u t := by linarith
    have hdiv : -deriv u t ≤ (b - 1) * u t / t := (le_div_iff₀ ht).mpr hmul
    rwa [div_eq_mul_inv, ← Real.rpow_neg_one] at hdiv
  have hexp_add :
      t ^ (-(((n : ℝ) + b - 2) / 2)) * t ^ (-1 : ℝ) = t ^ (-(((n : ℝ) + b) / 2)) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hderiv_le_C : |deriv u t| ≤ C * t ^ (-(((n : ℝ) + b) / 2)) := by
    rw [habs_eq]
    calc
      -deriv u t ≤ (b - 1) * u t * t ^ (-1 : ℝ) := hneg_deriv_le
      _ ≤ (b - 1) * (C₁ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos ht _).le
        exact mul_le_mul_of_nonneg_left hrpow_le (sub_pos.mpr hb).le
      _ = ((b - 1) * C₁) * (t ^ (-(((n : ℝ) + b - 2) / 2)) * t ^ (-1 : ℝ)) := by ring
      _ = ((b - 1) * C₁) * t ^ (-(((n : ℝ) + b) / 2)) := by rw [hexp_add]
      _ ≤ C * t ^ (-(((n : ℝ) + b) / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos ht _).le
  exact ⟨hu_le_C, hderiv_le_C⟩

/-! ### Proposition 3.1 (`\label{pro1}`) and Pohozaev-Rellich Identities (3.13)–(3.16) -/

/-- The primitive $F(x) = \int_0^x f(s) \, ds$ from the proof of Proposition 3.1
(`\label{pro1}`, line 629). -/
noncomputable def nonlinearityPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, f s

theorem nonlinearityPrimitive_def (f : ℝ → ℝ) (x : ℝ) :
    nonlinearityPrimitive f x = ∫ s in (0 : ℝ)..x, f s := by rfl

@[simp]
theorem nonlinearityPrimitive_apply (f : ℝ → ℝ) (x : ℝ) :
    nonlinearityPrimitive f x = ∫ s in (0 : ℝ)..x, f s := by rfl

theorem nonlinearityPrimitive_zero (f : ℝ → ℝ) :
    nonlinearityPrimitive f 0 = 0 := by
  simp [nonlinearityPrimitive_apply]

theorem hasDerivAt_nonlinearityPrimitive {n : ℕ} {b : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (nonlinearityPrimitive f) (f x) x := by
  have hf_cont : ContinuousOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hint : IntervalIntegrable f volume 0 x := by
    refine (hf_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.le]
    exact Icc_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume := by
    refine ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi ?_ x hx
    intro y hy
    exact hf_cont.continuousAt (Ici_mem_nhds hy)
  have hcont_at : ContinuousAt f x := hf_cont.continuousAt (Ici_mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

theorem hasDerivAt_nonlinearityPrimitive_comp {n : ℕ} {b : ℝ} {f u : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hu : IsAnisotropicODESolution b f u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ nonlinearityPrimitive f (u s)) (f (u t) * deriv u t) t := by
  have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht
  have hF : HasDerivAt (nonlinearityPrimitive f) (f (u t)) (u t) :=
    hasDerivAt_nonlinearityPrimitive hf hut_pos
  have hu' : HasDerivAt u (deriv u t) t :=
    (differentiable_of_isAnisotropicODESolution hu t).hasDerivAt
  exact hF.comp t hu'

theorem continuousOn_nonlinearityPrimitive_comp {n : ℕ} {b : ℝ} {f u : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hu : IsAnisotropicODESolution b f u) :
    ContinuousOn (fun s ↦ nonlinearityPrimitive f (u s)) (Ici 0) := by
  have hdiff : DifferentiableOn ℝ (fun s ↦ nonlinearityPrimitive f (u s)) (Ici 0) :=
    fun t ht ↦
      (hasDerivAt_nonlinearityPrimitive_comp hf hu ht).differentiableAt.differentiableWithinAt
  exact hdiff.continuousOn

/-- Bounds on $F(x) = \int_0^x f(s) \, ds$ from equations (3.15) and (3.16)
(`\eqref{l11}` and `\eqref{l12}`, lines 651 and 658–660): for every $x > 0$,
$$0 \le F(x) \le f(x) x \quad \text{and} \quad \frac{1}{\tilde{\tau} + 1} f(x) x \le F(x).$$ -/
theorem nonlinearityPrimitive_bounds {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) {x : ℝ} (hx : 0 < x) :
    0 ≤ nonlinearityPrimitive f x ∧
      nonlinearityPrimitive f x ≤ f x * x ∧
      f x * x / (critExp n b + 1) ≤ nonlinearityPrimitive f x := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  obtain ⟨hf_cont, hf_mono, hg_anti⟩ := (isAdmissibleNonlinearity_iff n b f).mp hf
  have hf_int : IntervalIntegrable f volume 0 x := by
    refine (hf_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.le]
    exact Icc_subset_Ici_self
  have hnonneg : 0 ≤ nonlinearityPrimitive f x := by
    rw [nonlinearityPrimitive_apply]
    exact intervalIntegral.integral_nonneg hx.le fun s hs ↦ remark_1_1_nonneg hn hb0 hf hs.1
  have hupper : nonlinearityPrimitive f x ≤ f x * x := by
    rw [nonlinearityPrimitive_apply]
    have hle :=
      intervalIntegral.integral_mono_on hx.le hf_int intervalIntegrable_const
        fun s hs ↦ hf_mono hs.1 hx.le hs.2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
    exact hle
  -- Lower bound (3.16) (\eqref{l12}): F(x) ≥ f(x) * x / (critExp n b + 1)
  set τ := critExp n b
  have hτ_pos : 0 < τ := critExp_pos hn hb0
  have hτ1_pos : 0 < τ + 1 := by linarith
  let g₀ : ℝ → ℝ := fun s ↦ f x / x ^ τ * s ^ τ
  let G₀ : ℝ → ℝ := fun s ↦ f x / ((τ + 1) * x ^ τ) * s ^ (τ + 1)
  have hg₀_cont : Continuous g₀ :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hτ_pos.le)
  have hG₀_cont : Continuous G₀ :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hτ1_pos.le)
  have hG₀_deriv : ∀ s ∈ Ioo 0 x, HasDerivAt G₀ (g₀ s) s := by
    intro s hs
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (τ + 1)) ((τ + 1) * s ^ τ) s := by
      convert Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') using 2
      ring
    convert hpow.const_mul (f x / ((τ + 1) * x ^ τ)) using 1
    dsimp [g₀]
    have hpow_x : x ^ τ ≠ 0 := (Real.rpow_pos_of_pos hx τ).ne'
    field_simp [hτ1_pos.ne', hpow_x]
  have hint_g₀ : ∫ s in (0 : ℝ)..x, g₀ s = f x * x / (τ + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hG₀_cont.continuousOn
      hG₀_deriv hg₀_cont.continuousOn.intervalIntegrable]
    have hG₀_0 : G₀ 0 = 0 := by
      dsimp [G₀]
      rw [Real.zero_rpow hτ1_pos.ne', mul_zero]
    rw [hG₀_0, sub_zero]
    dsimp [G₀]
    rw [Real.rpow_add_one hx.ne' τ]
    have hpow_x : x ^ τ ≠ 0 := (Real.rpow_pos_of_pos hx τ).ne'
    field_simp [hτ1_pos.ne', hpow_x]
  have hg₀_le_f : ∀ s ∈ Icc 0 x, g₀ s ≤ f s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · dsimp [g₀]
      rw [Real.zero_rpow hτ_pos.ne', mul_zero]
      exact remark_1_1_nonneg hn hb0 hf (le_refl 0)
    · have hg_le : quotientNonlinearity n b f x ≤ quotientNonlinearity n b f s :=
        hg_anti hs_pos hx hs.2
      rw [quotientNonlinearity_apply] at hg_le
      have hs_pow_pos : 0 < s ^ τ := Real.rpow_pos_of_pos hs_pos τ
      have hmul := mul_le_mul_of_nonneg_right hg_le hs_pow_pos.le
      rwa [quotientNonlinearity_mul_rpow f hs_pos] at hmul
  have hlower : f x * x / (τ + 1) ≤ nonlinearityPrimitive f x := by
    rw [← hint_g₀, nonlinearityPrimitive_apply]
    exact intervalIntegral.integral_mono_on hx.le hg₀_cont.continuousOn.intervalIntegrable
      hf_int hg₀_le_f
  exact ⟨hnonneg, hupper, hlower⟩

/-- First Pohozaev-Rellich identity (3.13) (`\eqref{l9}`, lines 629–632):
multiplying problem (3.7) (`\eqref{pr1}`) by $u$ and integrating by parts on $(0, t)$ yields
$$t^b u(t) u'(t) - \int_0^t s^b (u'(s))^2 \, ds + \int_0^t s^b f(u(s)) u(s) \, ds = 0.$$

*Source correspondence*: Equation (3.13) (`\eqref{l9}`), lines 629–632 of `arXiv:2107.03902v2`. -/
theorem pohozaev_identity_3_13 {n : ℕ} {b : ℝ} (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 ≤ t) :
    t ^ b * u t * deriv u t -
      (∫ s in (0 : ℝ)..t, s ^ b * (deriv u s) ^ 2) +
      (∫ s in (0 : ℝ)..t, s ^ b * f (u s) * u s) = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hf_cont : ContinuousOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  let g₁ : ℝ → ℝ := fun s ↦ weightedOdeFlux b u s * u s
  let q₁ : ℝ → ℝ := fun s ↦ s ^ b * (deriv u s) ^ 2
  let q₂ : ℝ → ℝ := fun s ↦ s ^ b * f (u s) * u s
  have hg₁_cont : Continuous g₁ :=
    (continuous_weightedOdeFlux hb0 hu).mul (continuous_of_isAnisotropicODESolution hu)
  have hq₁_cont : Continuous q₁ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).mul
      ((continuous_deriv_of_isAnisotropicODESolution hu).pow 2)
  have hfu_cont : ContinuousOn (fun s ↦ f (u s)) (Ici 0) :=
    hf_cont.comp (continuous_of_isAnisotropicODESolution hu).continuousOn
      fun s hs ↦ (pos_of_isAnisotropicODESolution hu hs).le
  have hq₂_cont : ContinuousOn q₂ (Ici 0) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).continuousOn).mul hfu_cont).mul
      (continuous_of_isAnisotropicODESolution hu).continuousOn
  have hq₁_int : IntervalIntegrable q₁ volume 0 t := hq₁_cont.continuousOn.intervalIntegrable
  have hq₂_int : IntervalIntegrable q₂ volume 0 t := by
    refine (hq₂_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hg₁_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g₁ (q₁ s - q₂ s) s := by
    intro s hs
    have h1 := hasDerivAt_weightedOdeFlux hu hs.1
    have h2 := (differentiable_of_isAnisotropicODESolution hu s).hasDerivAt
    convert h1.mul h2 using 1
    dsimp [q₁, q₂]
    rw [weightedOdeFlux_apply]
    ring
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg₁_cont.continuousOn
      hg₁_deriv (hq₁_int.sub hq₂_int)
  rw [intervalIntegral.integral_sub hq₁_int hq₂_int] at hftc
  have hg₁_0 : g₁ 0 = 0 := by
    dsimp [g₁]
    rw [weightedOdeFlux_zero hb0, zero_mul]
  have hg₁_t : g₁ t = t ^ b * u t * deriv u t := by
    dsimp [g₁]
    rw [weightedOdeFlux_apply]
    ring
  rw [hg₁_0, hg₁_t, sub_zero] at hftc
  linarith

/-- Second Pohozaev-Rellich identity (3.14) (`\eqref{l10}`, lines 633–636):
multiplying problem (3.7) (`\eqref{pr1}`) by $t u'(t)$ and integrating by parts on $(0, t)$ yields
$$\frac{1}{2} t^{b+1} (u'(t))^2 + \frac{b-1}{2} \int_0^t s^b (u'(s))^2 \, ds
  + t^{b+1} F(u(t)) - (b+1) \int_0^t s^b F(u(s)) \, ds = 0.$$

*Source correspondence*: Equation (3.14) (`\eqref{l10}`), lines 633–636 of `arXiv:2107.03902v2`. -/
theorem pohozaev_identity_3_14 {n : ℕ} {b : ℝ} (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * t ^ (b + 1) * (deriv u t) ^ 2 +
      (b - 1) / 2 * (∫ s in (0 : ℝ)..t, s ^ b * (deriv u s) ^ 2) +
      t ^ (b + 1) * nonlinearityPrimitive f (u t) -
      (b + 1) * (∫ s in (0 : ℝ)..t, s ^ b * nonlinearityPrimitive f (u s)) = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  let g₂ : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * s ^ (b + 1) * (deriv u s) ^ 2 + s ^ (b + 1) * nonlinearityPrimitive f (u s)
  let q₁ : ℝ → ℝ := fun s ↦ s ^ b * (deriv u s) ^ 2
  let q₃ : ℝ → ℝ := fun s ↦ s ^ b * nonlinearityPrimitive f (u s)
  have hFu_cont : ContinuousOn (fun s ↦ nonlinearityPrimitive f (u s)) (Ici 0) :=
    continuousOn_nonlinearityPrimitive_comp hf hu
  have hg₂_cont : ContinuousOn g₂ (Icc 0 t) := by
    refine ContinuousOn.add ?_ ?_
    · exact ((continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hb1.le)).mul
        ((continuous_deriv_of_isAnisotropicODESolution hu).pow 2)).continuousOn
    · exact ((continuous_id.rpow_const fun _ ↦ Or.inr hb1.le).continuousOn).mul
        (hFu_cont.mono Icc_subset_Ici_self)
  have hq₁_cont : Continuous q₁ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).mul
      ((continuous_deriv_of_isAnisotropicODESolution hu).pow 2)
  have hq₃_cont : ContinuousOn q₃ (Ici 0) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).continuousOn).mul hFu_cont
  have hq₁_int : IntervalIntegrable q₁ volume 0 t := hq₁_cont.continuousOn.intervalIntegrable
  have hq₃_int : IntervalIntegrable q₃ volume 0 t := by
    refine (hq₃_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hg₂_deriv :
      ∀ s ∈ Ioo 0 t,
        HasDerivAt g₂ ((b + 1) * q₃ s - (b - 1) / 2 * q₁ s) s := by
    intro s hs
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (b + 1)) ((b + 1) * s ^ b) s := by
      convert Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') using 2
      ring
    have hu'' : HasDerivAt (deriv u) (deriv (deriv u) s) s :=
      (differentiable_deriv_of_isAnisotropicODESolution hu s).hasDerivAt
    have hdu_sq :
        HasDerivAt (fun r : ℝ ↦ (deriv u r) ^ 2) (2 * deriv u s * deriv (deriv u) s) s := by
      have hmul :
          HasDerivAt (fun r : ℝ ↦ deriv u r * deriv u r)
            (deriv (deriv u) s * deriv u s + deriv u s * deriv (deriv u) s) s :=
        hu''.mul hu''
      have hfun : (fun r : ℝ ↦ deriv u r * deriv u r) = fun r : ℝ ↦ (deriv u r) ^ 2 := by
        funext r
        ring
      have hval :
          deriv (deriv u) s * deriv u s + deriv u s * deriv (deriv u) s =
            2 * deriv u s * deriv (deriv u) s := by
        ring
      rwa [hfun, hval] at hmul
    have hterm1 :
        HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ (b + 1) * (deriv u r) ^ 2)
          ((1 / 2 : ℝ) * ((b + 1) * s ^ b) * (deriv u s) ^ 2 +
            (1 / 2 : ℝ) * s ^ (b + 1) * (2 * deriv u s * deriv (deriv u) s)) s :=
      (hpow.const_mul (1 / 2 : ℝ)).mul hdu_sq
    have hFu_deriv := hasDerivAt_nonlinearityPrimitive_comp hf hu hs.1.le
    have hterm2 :
        HasDerivAt (fun r : ℝ ↦ r ^ (b + 1) * nonlinearityPrimitive f (u r))
          ((b + 1) * s ^ b * nonlinearityPrimitive f (u s) +
            s ^ (b + 1) * (f (u s) * deriv u s)) s :=
      hpow.mul hFu_deriv
    convert hterm1.add hterm2 using 1
    dsimp [q₁, q₃]
    have hode := ode_reduced_eq_of_pos hu hs.1
    have hsb1 : s ^ (b + 1) = s ^ b * s := Real.rpow_add_one hs.1.ne' b
    rw [hsb1]
    have hsub : s * deriv (deriv u) s + s * f (u s) = -(b * deriv u s) := by linarith
    calc
      (b + 1) * (s ^ b * nonlinearityPrimitive f (u s)) -
          (b - 1) / 2 * (s ^ b * (deriv u s) ^ 2)
        = (1 / 2 : ℝ) * ((b + 1) * s ^ b) * (deriv u s) ^ 2 +
            (b + 1) * s ^ b * nonlinearityPrimitive f (u s) +
            s ^ b * deriv u s * (-(b * deriv u s)) := by ring
      _ = (1 / 2 : ℝ) * ((b + 1) * s ^ b) * (deriv u s) ^ 2 +
            (b + 1) * s ^ b * nonlinearityPrimitive f (u s) +
            s ^ b * deriv u s * (s * deriv (deriv u) s + s * f (u s)) := by rw [hsub]
      _ = (1 / 2 : ℝ) * ((b + 1) * s ^ b) * (deriv u s) ^ 2 +
            (1 / 2 : ℝ) * (s ^ b * s) * (2 * deriv u s * deriv (deriv u) s) +
            ((b + 1) * s ^ b * nonlinearityPrimitive f (u s) +
              (s ^ b * s) * (f (u s) * deriv u s)) := by ring
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg₂_cont hg₂_deriv
      ((hq₃_int.const_mul (b + 1)).sub (hq₁_int.const_mul ((b - 1) / 2)))
  rw [intervalIntegral.integral_sub (hq₃_int.const_mul (b + 1))
    (hq₁_int.const_mul ((b - 1) / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hg₂_0 : g₂ 0 = 0 := by
    dsimp [g₂]
    rw [Real.zero_rpow hb1.ne']
    ring
  rw [hg₂_0, sub_zero] at hftc
  dsimp [g₂, q₁, q₃] at hftc
  linarith

/-- Combined Pohozaev-Rellich inequality from lines 661–664 of the proof of Proposition 3.1
(`\label{pro1}`): combining (3.13) (`\eqref{l9}`), (3.14) (`\eqref{l10}`), and (3.16)
(`\eqref{l12}`), together with $u'(t) \le 0$, yields for all $t \ge 0$,
$$\frac{n - 1}{n + b} \int_0^t s^b f(u(s)) u(s) \, ds
  \le \frac{1}{2} t^{b+1} (u'(t))^2 + t^{b+1} F(u(t)).$$ -/
theorem pohozaev_combined_inequality {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f u : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    (hu : IsAnisotropicODESolution b f u) {t : ℝ} (ht : 0 ≤ t) :
    ((n : ℝ) - 1) / ((n : ℝ) + b) * (∫ s in (0 : ℝ)..t, s ^ b * f (u s) * u s) ≤
      (1 / 2 : ℝ) * t ^ (b + 1) * (deriv u t) ^ 2 +
        t ^ (b + 1) * nonlinearityPrimitive f (u t) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnb_pos : 0 < (n : ℝ) + b := by linarith
  have hnb2_pos : 0 < (n : ℝ) + b - 2 := by linarith
  have hτ1_pos : 0 < critExp n b + 1 := by
    have := critExp_pos hn hb0
    linarith
  have hid13 := pohozaev_identity_3_13 hb hf hu ht
  have hid14 := pohozaev_identity_3_14 hb hf hu ht
  -- Lower bound on ∫ s^b F(u(s)) ds from (3.16)
  have hf_cont : ContinuousOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hfu_cont : ContinuousOn (fun s ↦ f (u s)) (Ici 0) :=
    hf_cont.comp (continuous_of_isAnisotropicODESolution hu).continuousOn
      fun s hs ↦ (pos_of_isAnisotropicODESolution hu hs).le
  have hq₂_cont : ContinuousOn (fun s ↦ s ^ b * f (u s) * u s) (Ici 0) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).continuousOn).mul hfu_cont).mul
      (continuous_of_isAnisotropicODESolution hu).continuousOn
  have hq₃_cont : ContinuousOn (fun s ↦ s ^ b * nonlinearityPrimitive f (u s)) (Ici 0) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).continuousOn).mul
      (continuousOn_nonlinearityPrimitive_comp hf hu)
  have hq₂_int : IntervalIntegrable (fun s ↦ s ^ b * f (u s) * u s) volume 0 t := by
    refine (hq₂_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hq₃_int :
      IntervalIntegrable (fun s ↦ s ^ b * nonlinearityPrimitive f (u s)) volume 0 t := by
    refine (hq₃_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hint_le :
      (1 / (critExp n b + 1)) * (∫ s in (0 : ℝ)..t, s ^ b * f (u s) * u s) ≤
        ∫ s in (0 : ℝ)..t, s ^ b * nonlinearityPrimitive f (u s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht (hq₂_int.const_mul _) hq₃_int fun s hs ↦ ?_
    have hus_pos : 0 < u s := pos_of_isAnisotropicODESolution hu hs.1
    have hF_lower := (nonlinearityPrimitive_bounds hn hb hf hus_pos).2.2
    have hsb_nonneg : 0 ≤ s ^ b := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [Real.zero_rpow hb0.ne']
      · exact (Real.rpow_pos_of_pos hs_pos b).le
    have hmul := mul_le_mul_of_nonneg_left hF_lower hsb_nonneg
    calc
      1 / (critExp n b + 1) * (s ^ b * f (u s) * u s)
        = s ^ b * (f (u s) * u s / (critExp n b + 1)) := by ring
      _ ≤ s ^ b * nonlinearityPrimitive f (u s) := hmul
  have hmul_b1 := mul_le_mul_of_nonneg_left hint_le hb1.le
  rw [← mul_assoc, mul_one_div] at hmul_b1
  -- Also t^b u(t) u'(t) ≤ 0 since u'(t) ≤ 0
  have hderiv_nonpos : deriv u t ≤ 0 :=
    ((deriv_nonpos_of_isAnisotropicODESolution hn hb hf hu).2 t ht).1
  have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht
  have htb_nonneg : 0 ≤ t ^ b := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [Real.zero_rpow hb0.ne']
    · exact (Real.rpow_pos_of_pos ht_pos b).le
  have hflux_nonpos : (b - 1) / 2 * (t ^ b * u t * deriv u t) ≤ 0 := by
    have h1 : 0 ≤ (b - 1) / 2 := by linarith
    have h2 : 0 ≤ t ^ b * u t := mul_nonneg htb_nonneg hut_pos.le
    have h3 : t ^ b * u t * deriv u t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2 hderiv_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos h1 h3
  -- Algebraic simplification of the coefficient (b + 1) / (critExp n b + 1) - (b - 1) / 2
  have hcoef :
      (b + 1) / (critExp n b + 1) - (b - 1) / 2 = ((n : ℝ) - 1) / ((n : ℝ) + b) := by
    rw [critExp_add_one hn hb0]
    field_simp [hnb_pos.ne', hnb2_pos.ne']
    ring
  have hid13_eq :
      ∫ s in (0 : ℝ)..t, s ^ b * (deriv u s) ^ 2 =
        t ^ b * u t * deriv u t + ∫ s in (0 : ℝ)..t, s ^ b * f (u s) * u s := by
    linarith
  rw [hid13_eq, mul_add] at hid14
  have hcomb :
      ((b + 1) / (critExp n b + 1) - (b - 1) / 2) *
          (∫ s in (0 : ℝ)..t, s ^ b * f (u s) * u s) ≤
        (1 / 2 : ℝ) * t ^ (b + 1) * (deriv u t) ^ 2 +
          t ^ (b + 1) * nonlinearityPrimitive f (u t) := by
    rw [sub_mul]
    linarith
  rwa [hcoef] at hcomb

/-- **Proposition 3.1** (`\label{pro1}`, lines 533–544 & 627–673):
Let $n \ge 3$, $b > 1$, and $f$ satisfy the conditions of Theorem 1.1 (`\label{thm0}`) with
$f \not\equiv 0$ on $[0,+\infty)$. Then the 1D anisotropic ODE problem (3.7) (`\eqref{pr1}`)
has no positive solutions of class $C^2$.

*Source correspondence*: Proposition 3.1 (`\label{pro1}`), lines 533–544 and 627–673 of
`arXiv:2107.03902v2`. -/
theorem proposition_3_1_no_positive_ode_solution {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 1 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0) :
    ¬ ∃ u : ℝ → ℝ, IsAnisotropicODESolution b f u := by
  rintro ⟨u, hu⟩
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hnb_pos : 0 < (n : ℝ) + b := by linarith
  have hf_pos := forall_pos_of_exists_ne_zero hn hb0 hf hf_ne
  obtain ⟨C, hC_pos, hdecay⟩ := lemma_3_4_apriori_decay hn hb hf hf_ne hu
  have hf_cont : ContinuousOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hfu_cont : ContinuousOn (fun s ↦ f (u s)) (Ici 0) :=
    hf_cont.comp (continuous_of_isAnisotropicODESolution hu).continuousOn
      fun s hs ↦ (pos_of_isAnisotropicODESolution hu hs).le
  let q₁ : ℝ → ℝ := fun s ↦ s ^ b * (deriv u s) ^ 2
  let q₂ : ℝ → ℝ := fun s ↦ s ^ b * f (u s) * u s
  have hq₁_cont : Continuous q₁ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).mul
      ((continuous_deriv_of_isAnisotropicODESolution hu).pow 2)
  have hq₂_cont : ContinuousOn q₂ (Ici 0) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hb0.le).continuousOn).mul hfu_cont).mul
      (continuous_of_isAnisotropicODESolution hu).continuousOn
  have hq₂_nonneg : ∀ s ≥ 0, 0 ≤ q₂ s := by
    intro s hs
    dsimp [q₂]
    have hus_pos : 0 < u s := pos_of_isAnisotropicODESolution hu hs
    have hfu_nonneg : 0 ≤ f (u s) := remark_1_1_nonneg hn hb0 hf hus_pos.le
    have hsb_nonneg : 0 ≤ s ^ b := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [Real.zero_rpow hb0.ne']
      · exact (Real.rpow_pos_of_pos hs_pos b).le
    positivity
  -- Step 1 (lines 637-648): uniform upper bound on ∫_0^t s^b f(u(s)) u(s) ds for all t ≥ 1
  set M_inf := (∫ s in (0 : ℝ)..1, q₁ s) + C ^ 2 / ((n : ℝ) - 1) + C ^ 2
  have hint_q₂_upper : ∀ t ≥ 1, ∫ s in (0 : ℝ)..t, q₂ s ≤ M_inf := by
    intro t ht1
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have ht0 : 0 ≤ t := ht_pos.le
    have hid13 :
        t ^ b * u t * deriv u t - (∫ s in (0 : ℝ)..t, q₁ s) + (∫ s in (0 : ℝ)..t, q₂ s) = 0 :=
      pohozaev_identity_3_13 hb hf hu ht0
    have hderiv_nonpos : deriv u t ≤ 0 :=
      ((deriv_nonpos_of_isAnisotropicODESolution hn hb hf hu).2 t ht0).1
    have hut_pos : 0 < u t := pos_of_isAnisotropicODESolution hu ht0
    have htb_pos : 0 < t ^ b := Real.rpow_pos_of_pos ht_pos b
    have hu_t := (hdecay t ht_pos).1
    have hdu_t := (hdecay t ht_pos).2
    rw [abs_of_nonpos hderiv_nonpos] at hdu_t
    have hflux_bound : -(t ^ b * u t * deriv u t) ≤ C ^ 2 := by
      have hprod :
          u t * (-deriv u t) ≤
            (C * t ^ (-(((n : ℝ) + b - 2) / 2))) * (C * t ^ (-(((n : ℝ) + b) / 2))) :=
        mul_le_mul hu_t hdu_t (neg_nonneg.mpr hderiv_nonpos)
          (mul_nonneg hC_pos.le (Real.rpow_pos_of_pos ht_pos _).le)
      have hmul_tb := mul_le_mul_of_nonneg_left hprod htb_pos.le
      have hexp :
          t ^ b * ((C * t ^ (-(((n : ℝ) + b - 2) / 2))) * (C * t ^ (-(((n : ℝ) + b) / 2)))) =
            C ^ 2 * t ^ (1 - (n : ℝ)) := by
        calc
          t ^ b * ((C * t ^ (-(((n : ℝ) + b - 2) / 2))) * (C * t ^ (-(((n : ℝ) + b) / 2))))
            = C ^ 2 * (t ^ b * t ^ (-(((n : ℝ) + b - 2) / 2)) *
                t ^ (-(((n : ℝ) + b) / 2))) := by ring
          _ = C ^ 2 * t ^ (1 - (n : ℝ)) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 2
            ring
      have hrpow_le_one : t ^ (1 - (n : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      calc
        -(t ^ b * u t * deriv u t) = t ^ b * (u t * (-deriv u t)) := by ring
        _ ≤ t ^ b * ((C * t ^ (-(((n : ℝ) + b - 2) / 2))) *
              (C * t ^ (-(((n : ℝ) + b) / 2)))) := hmul_tb
        _ = C ^ 2 * t ^ (1 - (n : ℝ)) := hexp
        _ ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left hrpow_le_one (sq_nonneg C)
        _ = C ^ 2 := mul_one _
    have hq₂_le_q₁ : ∫ s in (0 : ℝ)..t, q₂ s ≤ (∫ s in (0 : ℝ)..t, q₁ s) + C ^ 2 := by
      linarith
    have hsplit :=
      intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 1) (c := t) (μ := volume)
        hq₁_cont.continuousOn.intervalIntegrable
        hq₁_cont.continuousOn.intervalIntegrable
    -- Bound ∫_1^t q₁(s) ds ≤ C^2 / (n - 1)
    let r : ℝ → ℝ := fun s ↦ C ^ 2 * s ^ (-(n : ℝ))
    let R : ℝ → ℝ := fun s ↦ -(C ^ 2 / ((n : ℝ) - 1)) * s ^ (1 - (n : ℝ))
    have hr_cont : ContinuousOn r (Icc 1 t) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (zero_lt_one.trans_le hs.1).ne')
    have hr_int : IntervalIntegrable r volume 1 t := by
      have : ContinuousOn r (uIcc 1 t) := by rwa [uIcc_of_le ht1]
      exact this.intervalIntegrable
    have hR_cont : ContinuousOn R (Icc 1 t) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (zero_lt_one.trans_le hs.1).ne')
    have hR_deriv : ∀ s ∈ Ioo 1 t, HasDerivAt R (r s) s := by
      intro s hs
      have hs_pos : 0 < s := zero_lt_one.trans hs.1
      have hpow :
          HasDerivAt (fun x : ℝ ↦ x ^ (1 - (n : ℝ))) ((1 - (n : ℝ)) * s ^ (-(n : ℝ))) s := by
        convert Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') using 2
        ring
      convert hpow.const_mul (-(C ^ 2 / ((n : ℝ) - 1))) using 1
      dsimp [r]
      field_simp [hn1_pos.ne']
      ring
    have hq₁_le_r : ∀ s ∈ Icc 1 t, q₁ s ≤ r s := by
      intro s hs
      have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
      have hdu := (hdecay s hs_pos).2
      have hsq : (deriv u s) ^ 2 ≤ (C * s ^ (-(((n : ℝ) + b) / 2))) ^ 2 := by
        rw [← sq_abs (deriv u s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdu 2
      have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs_pos b
      calc
        q₁ s = s ^ b * (deriv u s) ^ 2 := rfl
        _ ≤ s ^ b * (C * s ^ (-(((n : ℝ) + b) / 2))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hsb_pos.le
        _ = C ^ 2 * (s ^ b * (s ^ (-(((n : ℝ) + b) / 2))) ^ (2 : ℕ)) := by ring
        _ = C ^ 2 * s ^ (-(n : ℝ)) := by
          rw [← Real.rpow_natCast (s ^ (-(((n : ℝ) + b) / 2))) 2,
            ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
          congr 2
          push_cast
          ring
    have hint_r :
        ∫ s in (1 : ℝ)..t, q₁ s ≤ C ^ 2 / ((n : ℝ) - 1) := by
      have hmono :=
        intervalIntegral.integral_mono_on ht1
          hq₁_cont.continuousOn.intervalIntegrable hr_int hq₁_le_r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1 hR_cont hR_deriv
        hr_int] at hmono
      have hR1 : R 1 = -(C ^ 2 / ((n : ℝ) - 1)) := by
        dsimp [R]
        rw [Real.one_rpow, mul_one]
      have hRt_nonpos : R t ≤ 0 := by
        dsimp [R]
        have ht_rpow_pos : 0 < t ^ (1 - (n : ℝ)) :=
          Real.rpow_pos_of_pos (zero_lt_one.trans_le ht1) _
        have hcoef_neg : -(C ^ 2 / ((n : ℝ) - 1)) < 0 :=
          neg_neg_of_pos (div_pos (sq_pos_of_pos hC_pos) hn1_pos)
        exact mul_nonpos_of_nonpos_of_nonneg hcoef_neg.le ht_rpow_pos.le
      linarith
    linarith
  -- Step 2 (lines 649-657): there cannot exist C₀ > 0 and T₀ ≥ 1 such that
  -- t^(b+1) F(u(t)) ≥ C₀ for all t ≥ T₀
  have hclaim_liminf :
      ∀ C₀ > 0, ∀ T₀ ≥ 1, ∃ t ≥ T₀, t ^ (b + 1) * nonlinearityPrimitive f (u t) < C₀ := by
    intro C₀ hC₀ T₀ hT₀
    by_contra hge
    push Not at hge
    have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀
    set T := T₀ * Real.exp (max M_inf 0 / C₀ + 1)
    have hexp_arg_pos : 0 < max M_inf 0 / C₀ + 1 := by
      have : 0 ≤ max M_inf 0 / C₀ := div_nonneg (le_max_right _ _) hC₀.le
      linarith
    have hT_ge_T₀ : T₀ ≤ T := by
      have : 1 ≤ Real.exp (max M_inf 0 / C₀ + 1) := Real.one_le_exp hexp_arg_pos.le
      nlinarith
    have hT_ge_one : 1 ≤ T := hT₀.trans hT_ge_T₀
    have hT_pos : 0 < T := hT₀_pos.trans_le hT_ge_T₀
    -- Integrate C₀ / s ≤ q₂(s) on [T₀, T] (equation (3.15) \eqref{l11})
    have hinv_cont : ContinuousOn (fun s : ℝ ↦ C₀ * s⁻¹) (Icc T₀ T) :=
      continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun s hs ↦
        (hT₀_pos.trans_le hs.1).ne')
    have hinv_int : IntervalIntegrable (fun s : ℝ ↦ C₀ * s⁻¹) volume T₀ T := by
      have : ContinuousOn (fun s : ℝ ↦ C₀ * s⁻¹) (uIcc T₀ T) := by rwa [uIcc_of_le hT_ge_T₀]
      exact this.intervalIntegrable
    have hlog_cont : ContinuousOn (fun s : ℝ ↦ C₀ * Real.log s) (Icc T₀ T) :=
      continuousOn_const.mul (ContinuousOn.log continuousOn_id fun s hs ↦
        (hT₀_pos.trans_le hs.1).ne')
    have hlog_deriv :
        ∀ s ∈ Ioo T₀ T, HasDerivAt (fun x : ℝ ↦ C₀ * Real.log x) (C₀ * s⁻¹) s := by
      intro s hs
      exact (Real.hasDerivAt_log (hT₀_pos.trans hs.1).ne').const_mul C₀
    have hq₂_int_T₀_T : IntervalIntegrable q₂ volume T₀ T := by
      refine (hq₂_cont.mono ?_).intervalIntegrable
      rw [uIcc_of_le hT_ge_T₀]
      exact fun s hs ↦ hT₀_pos.le.trans hs.1
    have hq₂_int_0_T₀ : IntervalIntegrable q₂ volume 0 T₀ := by
      refine (hq₂_cont.mono ?_).intervalIntegrable
      rw [uIcc_of_le hT₀_pos.le]
      exact Icc_subset_Ici_self
    have hinv_le_q₂ : ∀ s ∈ Icc T₀ T, C₀ * s⁻¹ ≤ q₂ s := by
      intro s hs
      have hs_pos : 0 < s := hT₀_pos.trans_le hs.1
      have hge_s := hge s hs.1
      rw [Real.rpow_add_one hs_pos.ne' b] at hge_s
      have hmul_inv := mul_le_mul_of_nonneg_right hge_s (inv_nonneg.mpr hs_pos.le)
      have hcancel :
          s ^ b * s * nonlinearityPrimitive f (u s) * s⁻¹ =
            s ^ b * nonlinearityPrimitive f (u s) := by
        calc
          s ^ b * s * nonlinearityPrimitive f (u s) * s⁻¹
            = s ^ b * nonlinearityPrimitive f (u s) * (s * s⁻¹) := by ring
          _ = s ^ b * nonlinearityPrimitive f (u s) := by
            rw [mul_inv_cancel₀ hs_pos.ne', mul_one]
      rw [hcancel] at hmul_inv
      have hus_pos : 0 < u s := pos_of_isAnisotropicODESolution hu hs_pos.le
      have hF_upper := (nonlinearityPrimitive_bounds hn hb hf hus_pos).2.1
      have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs_pos b
      calc
        C₀ * s⁻¹ ≤ s ^ b * nonlinearityPrimitive f (u s) := hmul_inv
        _ ≤ s ^ b * (f (u s) * u s) := mul_le_mul_of_nonneg_left hF_upper hsb_pos.le
        _ = q₂ s := by dsimp [q₂]; ring
    have hint_inv_le :=
      intervalIntegral.integral_mono_on hT_ge_T₀ hinv_int
        hq₂_int_T₀_T hinv_le_q₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_ge_T₀ hlog_cont hlog_deriv
      hinv_int] at hint_inv_le
    have hlog_diff :
        C₀ * Real.log T - C₀ * Real.log T₀ = max M_inf 0 + C₀ := by
      have hdiv : T / T₀ = Real.exp (max M_inf 0 / C₀ + 1) := by
        dsimp [T]
        rw [mul_div_cancel_left₀ _ hT₀_pos.ne']
      calc
        C₀ * Real.log T - C₀ * Real.log T₀
          = C₀ * (Real.log T - Real.log T₀) := by ring
        _ = C₀ * Real.log (T / T₀) := by rw [← Real.log_div hT_pos.ne' hT₀_pos.ne']
        _ = C₀ * (max M_inf 0 / C₀ + 1) := by rw [hdiv, Real.log_exp]
        _ = max M_inf 0 + C₀ := by
          rw [mul_add, mul_div_cancel₀ _ hC₀.ne', mul_one]
    rw [hlog_diff] at hint_inv_le
    have hsplit_q₂ :=
      intervalIntegral.integral_add_adjacent_intervals hq₂_int_0_T₀ hq₂_int_T₀_T
    have h0_T₀_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T₀, q₂ s :=
      intervalIntegral.integral_nonneg hT₀_pos.le fun s hs ↦ hq₂_nonneg s hs.1
    have h0_T_le : ∫ s in (0 : ℝ)..T, q₂ s ≤ M_inf := hint_q₂_upper T hT_ge_one
    have hM_le : M_inf ≤ max M_inf 0 := le_max_left _ _
    linarith
  -- Step 3 (lines 661-672): combine with strict positivity of ∫_0^1 s^b f(u(s)) u(s) ds
  set I₀ := ∫ s in (0 : ℝ)..1, q₂ s
  have hI₀_pos : 0 < I₀ := by
    refine intervalIntegral.integral_pos zero_lt_one (hq₂_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hq₂_nonneg s hs.1.le) ?_
    refine ⟨1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
    dsimp [q₂]
    have hu1_pos : 0 < u 1 := pos_of_isAnisotropicODESolution hu zero_le_one
    have hfu1_pos : 0 < f (u 1) := hf_pos (u 1) hu1_pos
    rw [Real.one_rpow, one_mul]
    exact mul_pos hfu1_pos hu1_pos
  set α := ((n : ℝ) - 1) / ((n : ℝ) + b)
  have hα_pos : 0 < α := div_pos hn1_pos hnb_pos
  set δ := α * I₀
  have hδ_pos : 0 < δ := mul_pos hα_pos hI₀_pos
  set T₀ := max 1 (C ^ 2 / δ + 1)
  have hT₀_ge_one : 1 ≤ T₀ := le_max_left _ _
  obtain ⟨t, ht_ge_T₀, hFt_lt⟩ := hclaim_liminf (δ / 2) (half_pos hδ_pos) T₀ hT₀_ge_one
  have ht_ge_one : 1 ≤ t := hT₀_ge_one.trans ht_ge_T₀
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge_one
  -- Lower bound on LHS of combined Pohozaev inequality at t ≥ 1
  have hq₂_int_0_1 : IntervalIntegrable q₂ volume 0 1 := by
    refine (hq₂_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact Icc_subset_Ici_self
  have hq₂_int_1_t : IntervalIntegrable q₂ volume 1 t := by
    refine (hq₂_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht_ge_one]
    exact fun s hs ↦ zero_le_one.trans hs.1
  have hI₀_le : I₀ ≤ ∫ s in (0 : ℝ)..t, q₂ s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hq₂_int_0_1 hq₂_int_1_t]
    have h1_t_nonneg : 0 ≤ ∫ s in (1 : ℝ)..t, q₂ s :=
      intervalIntegral.integral_nonneg ht_ge_one fun s hs ↦
        hq₂_nonneg s (zero_le_one.trans hs.1)
    linarith
  have hδ_le_lhs : δ ≤ α * (∫ s in (0 : ℝ)..t, q₂ s) :=
    mul_le_mul_of_nonneg_left hI₀_le hα_pos.le
  -- Upper bound on (1/2) t^(b+1) (u'(t))^2 at t ≥ T₀
  have hdu_t := (hdecay t ht_pos).2
  have hsq_t : (deriv u t) ^ 2 ≤ (C * t ^ (-(((n : ℝ) + b) / 2))) ^ 2 := by
    rw [← sq_abs (deriv u t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdu_t 2
  have htb1_pos : 0 < t ^ (b + 1) := Real.rpow_pos_of_pos ht_pos (b + 1)
  have hkin_le1 :
      (1 / 2 : ℝ) * t ^ (b + 1) * (deriv u t) ^ 2 ≤
        (1 / 2 : ℝ) * C ^ 2 * t ^ (1 - (n : ℝ)) := by
    calc
      (1 / 2 : ℝ) * t ^ (b + 1) * (deriv u t) ^ 2
        ≤ (1 / 2 : ℝ) * t ^ (b + 1) * (C * t ^ (-(((n : ℝ) + b) / 2))) ^ 2 := by
        refine mul_le_mul_of_nonneg_left hsq_t ?_
        positivity
      _ = (1 / 2 : ℝ) * C ^ 2 *
          (t ^ (b + 1) * (t ^ (-(((n : ℝ) + b) / 2))) ^ (2 : ℕ)) := by ring
      _ = (1 / 2 : ℝ) * C ^ 2 * t ^ (1 - (n : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ (-(((n : ℝ) + b) / 2))) 2,
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
        congr 2
        push_cast
        ring
  have hrpow_le_inv : t ^ (1 - (n : ℝ)) ≤ t⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
  have ht_gt_C2 : C ^ 2 / δ < t := by
    have : C ^ 2 / δ + 1 ≤ T₀ := le_max_right _ _
    linarith
  have hkin_lt : (1 / 2 : ℝ) * t ^ (b + 1) * (deriv u t) ^ 2 < δ / 2 := by
    have hle2 :
        (1 / 2 : ℝ) * C ^ 2 * t ^ (1 - (n : ℝ)) ≤ (1 / 2 : ℝ) * C ^ 2 * t⁻¹ := by
      refine mul_le_mul_of_nonneg_left hrpow_le_inv ?_
      positivity
    have hlt3 : (1 / 2 : ℝ) * C ^ 2 * t⁻¹ < δ / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ ht_pos]
      have hmul := mul_lt_mul_of_pos_right ht_gt_C2 hδ_pos
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
      linarith
    exact (hkin_le1.trans hle2).trans_lt hlt3
  have hpoh := pohozaev_combined_inequality hn hb hf hu ht_pos.le
  dsimp [α, q₂] at hδ_le_lhs
  linarith

end Papers.arxiv_2107_03902
