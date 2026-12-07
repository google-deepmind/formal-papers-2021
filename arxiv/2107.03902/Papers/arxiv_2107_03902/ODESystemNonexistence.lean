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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2107_03902.Defs

/-!
# Nonexistence of Positive $C^2$ Solutions to the Anisotropic 1D ODE System

This module formalizes Section 4 Case 2 (lines 834–920) of Yating Niu, *Liouville type theorem of
integral equation with anisotropic structure* (`arXiv:2107.03902v2`), proving monotonicity
estimates (4.12)–(4.13) (`\eqref{o3}`, `\eqref{o4}`), coupled differential inequalities, a priori
decay bounds (4.14)–(4.15) (`\eqref{o5}`, `\eqref{o6}`), coupled Pohozaev–Rellich identities
(4.16)–(4.24) (`\eqref{o7}`–`\eqref{o9}`, `\eqref{l13}`–`\eqref{l15}`), and the nonexistence of
positive $C^2$ solutions to the coupled 1D ODE system (4.10)–(4.11) (`\eqref{o1}`, `\eqref{o2}`)
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter intervalIntegral MeasureTheory Metric Set Topology

variable {n : ℕ} {b : ℝ} {f g u v : ℝ → ℝ}

/-- Smoothness helpers for a $C^2$ function on $\mathbb{R}$. -/
private theorem differentiable_of_contDiff_two {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    Differentiable ℝ w :=
  hw.differentiable (by decide)

private theorem contDiff_one_deriv_of_contDiff_two {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (deriv w) :=
  ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hw).2.2

private theorem differentiable_deriv_of_contDiff_two {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    Differentiable ℝ (deriv w) :=
  (contDiff_one_deriv_of_contDiff_two hw).differentiable (by decide)

private theorem continuous_deriv_deriv_of_contDiff_two {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (deriv (deriv w)) :=
  (contDiff_one_deriv_of_contDiff_two hw).continuous_deriv le_rfl

/-- Derivative of the weighted flux $t \mapsto t^b w'(t)$ for $t > 0$ when
$t^b w''(t) + b t^{b-1} w'(t) + t^b s(t) = 0$. -/
private theorem hasDerivAt_rpow_mul_deriv_of_ode {w s : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_ode : ∀ t ≥ 0, t ^ b * deriv (deriv w) t + b * t ^ (b - 1) * deriv w t + t ^ b * s t = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ x ^ b * deriv w x) (-(t ^ b * s t)) t := by
  have hdw_diff : Differentiable ℝ (deriv w) := differentiable_deriv_of_contDiff_two hw
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ b) (b * t ^ (b - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (deriv w) (deriv (deriv w) t) t :=
    hdw_diff.differentiableAt.hasDerivAt
  have hode := hw_ode t ht.le
  convert h1.mul h2 using 1
  linarith

private theorem continuousOn_rpow_Ici_zero {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) (Ici 0) :=
  continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp

/-- Single-component monotonicity estimate underlying equations (4.12)–(4.13) (`\eqref{o3}`,
`\eqref{o4}`, lines 849–855) and Lemma 3.3 (`\label{lem9}`, lines 546–572). -/
private theorem ode_component_monotonicity (hb : 1 < b) {w s : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_pos : ∀ t ≥ 0, 0 < w t) (hs_nonneg : ∀ t > 0, 0 ≤ s t)
    (hw_ode : ∀ t ≥ 0, t ^ b * deriv (deriv w) t + b * t ^ (b - 1) * deriv w t + t ^ b * s t = 0)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ t * deriv w t + (b - 1) * w t := by
  have hw_diff : Differentiable ℝ w := differentiable_of_contDiff_two hw
  have hdw_diff : Differentiable ℝ (deriv w) := differentiable_deriv_of_contDiff_two hw
  let M : ℝ → ℝ := fun x ↦ x * deriv w x + (b - 1) * w x
  have hM_deriv : ∀ x, HasDerivAt M (x * deriv (deriv w) x + b * deriv w x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ y * deriv w y)
        (1 * deriv w x + x * deriv (deriv w) x) x :=
      (hasDerivAt_id x).mul (hdw_diff.differentiableAt.hasDerivAt)
    have h2 : HasDerivAt (fun y : ℝ ↦ (b - 1) * w y) ((b - 1) * deriv w x) x :=
      (hw_diff.differentiableAt.hasDerivAt).const_mul (b - 1)
    convert h1.add h2 using 1
    ring
  have hM_diff : Differentiable ℝ M := fun x ↦ (hM_deriv x).differentiableAt
  have hM_nonpos : ∀ x > 0, deriv M x ≤ 0 := by
    intro x hx
    rw [(hM_deriv x).deriv]
    have hode := hw_ode x hx.le
    have hpow : x ^ b = x ^ (b - 1) * x := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    have hfac : x ^ (b - 1) * (x * deriv (deriv w) x + b * deriv w x + x * s x) = 0 := by
      calc x ^ (b - 1) * (x * deriv (deriv w) x + b * deriv w x + x * s x)
          = (x ^ (b - 1) * x) * deriv (deriv w) x + b * x ^ (b - 1) * deriv w x +
              (x ^ (b - 1) * x) * s x := by ring
        _ = x ^ b * deriv (deriv w) x + b * x ^ (b - 1) * deriv w x + x ^ b * s x := by
              rw [← hpow]
        _ = 0 := hode
    have hxpow : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx _
    have hlin : x * deriv (deriv w) x + b * deriv w x + x * s x = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hxpow.ne'
    have hxs : 0 ≤ x * s x := mul_nonneg hx.le (hs_nonneg x hx)
    linarith
  have hM_anti : AntitoneOn M (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) hM_diff.continuous.continuousOn
      hM_diff.differentiableOn
    intro x hx
    rw [interior_Ioi] at hx
    exact hM_nonpos x hx
  by_contra hlt
  push Not at hlt
  let c : ℝ := M t
  have hc : c < 0 := hlt
  have hdw_le : ∀ x ≥ t, deriv w x ≤ c / x := by
    intro x hx
    have hx_pos : 0 < x := ht.trans_le hx
    have hMx : M x ≤ c := hM_anti ht hx_pos hx
    have hwx : 0 < (b - 1) * w x := mul_pos (sub_pos.mpr hb) (hw_pos x hx_pos.le)
    have hxdw : deriv w x * x ≤ c := by
      dsimp [M] at hMx
      linarith
    exact (le_div_iff₀ hx_pos).mpr hxdw
  let H : ℝ → ℝ := fun x ↦ w x - c * Real.log x
  have hH_deriv : ∀ x > 0, HasDerivAt H (deriv w x - c / x) x := by
    intro x hx
    have h1 : HasDerivAt w (deriv w x) x := hw_diff.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun y ↦ c * Real.log y) (c * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul c
    convert h1.sub h2 using 1
    rw [div_eq_mul_inv]
  have hH_cont : ContinuousOn H (Ici t) := by
    refine hw_diff.continuous.continuousOn.sub (continuousOn_const.mul ?_)
    exact Real.continuousOn_log.mono fun x (hx : t ≤ x) ↦ (ht.trans_le hx).ne'
  have hH_diff : DifferentiableOn ℝ H (interior (Ici t)) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hH_deriv x (ht.trans hx)).differentiableAt.differentiableWithinAt
  have hH_anti : AntitoneOn H (Ici t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t) hH_cont hH_diff
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := ht.trans hx
    rw [(hH_deriv x hx_pos).deriv]
    linarith [hdw_le x hx.le]
  let t₂ : ℝ := t * Real.exp (-w t / c + 1)
  have hexp_ge : 1 ≤ Real.exp (-w t / c + 1) := by
    rw [Real.one_le_exp_iff]
    have hwt : 0 < w t := hw_pos t ht.le
    have hdiv : 0 < -w t / c := div_pos_of_neg_of_neg (neg_neg_of_pos hwt) hc
    linarith
  have ht₂_ge : t ≤ t₂ := le_mul_of_one_le_right ht.le hexp_ge
  have ht₂_pos : 0 < t₂ := ht.trans_le ht₂_ge
  have hH_le : H t₂ ≤ H t := hH_anti (le_refl t) ht₂_ge ht₂_ge
  have hlog : Real.log t₂ - Real.log t = -w t / c + 1 := by
    dsimp [t₂]
    rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hwt₂_le : w t₂ ≤ c := by
    have h1 : w t₂ - w t ≤ c * (Real.log t₂ - Real.log t) := by
      dsimp [H] at hH_le
      linarith
    rw [hlog] at h1
    have h2 : c * (-w t / c + 1) = -w t + c := by
      field_simp [hc.ne]
    linarith
  have hwt₂_pos : 0 < w t₂ := hw_pos t₂ ht₂_pos.le
  linarith

/-- **Equations (4.12)–(4.13)** (`\eqref{o3}` and `\eqref{o4}`, lines 849–855):
For any positive $C^2$ solution $(u, v)$ of the anisotropic 1D ODE system (4.10)–(4.11) with
admissible nonlinearities $f, g$, for every $t > 0$,
$$t u'(t) + (b - 1) u(t) \ge 0 \quad \text{and} \quad t v'(t) + (b - 1) v(t) \ge 0.$$

*Source correspondence*: Equations (4.12)–(4.13) (`\eqref{o3}`, `\eqref{o4}`), lines 849–855 of
`arXiv:2107.03902v2`. -/
theorem ode_system_monotonicity (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (huv : IsAnisotropicODESystemSolution b f g u v) {t : ℝ} (ht : 0 < t) :
    0 ≤ t * deriv u t + (b - 1) * u t ∧ 0 ≤ t * deriv v t + (b - 1) * v t := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [isAnisotropicODESystemSolution_iff] at huv
  refine ⟨ode_component_monotonicity hb huv.1 (fun s hs ↦ (huv.2.2.1 s hs).1)
    (fun s hs ↦ remark_1_1_nonneg hn hb0 hf (huv.2.2.1 s hs.le).2.le) huv.2.2.2.1 ht,
    ode_component_monotonicity hb huv.2.1 (fun s hs ↦ (huv.2.2.1 s hs).2)
    (fun s hs ↦ remark_1_1_nonneg hn hb0 hg (huv.2.2.1 s hs.le).1.le) huv.2.2.2.2.1 ht⟩

/-- Helper showing that $f(0) = 0$ whenever a positive $C^2$ function $w$ satisfies
$(t^b w'(t))' = -t^b f(z(t))$ with $w'(0) = 0$ and $z(t) > 0$. -/
private theorem nonlinearity_zero_at_zero_of_component (hn : 3 ≤ n) (hb : 1 < b)
    {hfn w z : ℝ → ℝ} (hhfn : IsAdmissibleNonlinearity n b hfn)
    (hw : ContDiff ℝ 2 w) (hw_pos : ∀ t ≥ 0, 0 < w t) (hz_pos : ∀ t ≥ 0, 0 < z t)
    (hw_ode : ∀ t ≥ 0,
      t ^ b * deriv (deriv w) t + b * t ^ (b - 1) * deriv w t + t ^ b * hfn (z t) = 0) :
    hfn 0 = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  have hw_diff : Differentiable ℝ w := differentiable_of_contDiff_two hw
  have hdw_diff : Differentiable ℝ (deriv w) := differentiable_deriv_of_contDiff_two hw
  have hf0_nonneg : 0 ≤ hfn 0 := remark_1_1_nonneg hn hb0 hhfn le_rfl
  by_contra hne
  have hf0_pos : 0 < hfn 0 := lt_of_le_of_ne hf0_nonneg (Ne.symm hne)
  let φ : ℝ → ℝ := fun t ↦ t ^ b * deriv w t + (hfn 0 / (b + 1)) * t ^ (b + 1)
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    refine ((continuousOn_rpow_Ici_zero hb0.le).mul hdw_diff.continuous.continuousOn).add ?_
    exact continuousOn_const.mul (continuousOn_rpow_Ici_zero hb1.le)
  have hφ_deriv : ∀ t > 0, HasDerivAt φ (t ^ b * (hfn 0 - hfn (z t))) t := by
    intro t ht
    have h1 := hasDerivAt_rpow_mul_deriv_of_ode hw hw_ode ht
    have h2 : HasDerivAt (fun x : ℝ ↦ (hfn 0 / (b + 1)) * x ^ (b + 1))
        ((hfn 0 / (b + 1)) * ((b + 1) * t ^ (b + 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (hfn 0 / (b + 1))
    convert h1.add h2 using 1
    rw [add_sub_cancel_right]
    field_simp [hb1.ne']
    ring
  have hφ_anti : AntitoneOn φ (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ_cont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hφ_deriv t ht).deriv]
      have hzt : 0 ≤ z t := (hz_pos t ht.le).le
      have hmono : hfn 0 ≤ hfn (z t) := (isAdmissibleNonlinearity_iff n b hfn).mp hhfn |>.2.1
        le_rfl hzt hzt
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht _).le (sub_nonpos.mpr hmono)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]
    rw [Real.zero_rpow hb0.ne', Real.zero_rpow hb1.ne']
    ring
  have hdw_le : ∀ t > 0, deriv w t ≤ -(hfn 0 / (b + 1)) * t := by
    intro t ht
    have hle : φ t ≤ 0 := by
      rw [← hφ0]
      exact hφ_anti le_rfl ht.le ht.le
    dsimp [φ] at hle
    have hpow : t ^ (b + 1) = t ^ b * t := Real.rpow_add_one ht.ne' b
    have hfac : t ^ b * (deriv w t + (hfn 0 / (b + 1)) * t) ≤ 0 := by
      calc t ^ b * (deriv w t + (hfn 0 / (b + 1)) * t)
          = t ^ b * deriv w t + (hfn 0 / (b + 1)) * (t ^ b * t) := by ring
        _ = t ^ b * deriv w t + (hfn 0 / (b + 1)) * t ^ (b + 1) := by rw [← hpow]
        _ ≤ 0 := hle
    have htpow : 0 < t ^ b := Real.rpow_pos_of_pos ht _
    have hsum : deriv w t + (hfn 0 / (b + 1)) * t ≤ 0 :=
      nonpos_of_mul_nonpos_right hfac htpow
    linarith
  let ψ : ℝ → ℝ := fun t ↦ w t + (hfn 0 / (2 * (b + 1))) * t ^ 2
  have hψ_deriv : ∀ t, HasDerivAt ψ (deriv w t + (hfn 0 / (b + 1)) * t) t := by
    intro t
    have h1 : HasDerivAt w (deriv w t) t := hw_diff.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ (hfn 0 / (2 * (b + 1))) * x ^ 2)
        ((hfn 0 / (2 * (b + 1))) * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (hfn 0 / (2 * (b + 1)))
    convert h1.add h2 using 1
    field_simp [hb1.ne']
    ring
  have hψ_anti : AntitoneOn ψ (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hψ_deriv x).differentiableAt.continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hψ_deriv t).deriv]
    linarith [hdw_le t ht]
  let c₁ : ℝ := hfn 0 / (2 * (b + 1))
  have hc₁ : 0 < c₁ := by positivity
  let T : ℝ := w 0 / c₁ + 1
  have hT_gt_one : 1 < T := by
    dsimp [T]
    have hw0 : 0 < w 0 := hw_pos 0 le_rfl
    have : 0 < w 0 / c₁ := div_pos hw0 hc₁
    linarith
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt_one
  have hψT : ψ T ≤ ψ 0 := hψ_anti le_rfl hT_pos.le hT_pos.le
  have hT_sq : T ≤ T ^ 2 := by nlinarith
  have hc₁T : w 0 + c₁ ≤ c₁ * T ^ 2 := by
    have h1 : c₁ * T = w 0 + c₁ := by
      dsimp [T]
      field_simp [hc₁.ne']
    nlinarith
  have hwT_pos : 0 < w T := hw_pos T hT_pos.le
  dsimp [ψ, c₁] at hψT hc₁T
  linarith

/-- For any positive $C^2$ solution of the anisotropic 1D ODE system (4.10)–(4.11) with admissible
nonlinearities $f, g$, both $f(0) = 0$ and $g(0) = 0$ (paralleling Lemma 3.4, lines 585–598).

*Source correspondence*: Section 4 Case 2 (line 856) and Lemma 3.4 (`\label{lem10}`,
lines 585–598) of `arXiv:2107.03902v2`. -/
theorem ode_system_nonlinearity_zero_at_zero (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (huv : IsAnisotropicODESystemSolution b f g u v) :
    f 0 = 0 ∧ g 0 = 0 := by
  rw [isAnisotropicODESystemSolution_iff] at huv
  exact ⟨nonlinearity_zero_at_zero_of_component hn hb hf huv.1
      (fun t ht ↦ (huv.2.2.1 t ht).1) (fun t ht ↦ (huv.2.2.1 t ht).2) huv.2.2.2.1,
    nonlinearity_zero_at_zero_of_component hn hb hg huv.2.1
      (fun t ht ↦ (huv.2.2.1 t ht).2) (fun t ht ↦ (huv.2.2.1 t ht).1) huv.2.2.2.2.1⟩

/-- Helper showing that $w'(t) \le 0$ for all $t \ge 0$ when $(t^b w'(t))' = -t^b s(t) \le 0$ and
$w'(0) = 0$. -/
private theorem deriv_nonpos_of_ode_component (hb : 1 < b) {w s : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hs_nonneg : ∀ t > 0, 0 ≤ s t)
    (hw_ode : ∀ t ≥ 0, t ^ b * deriv (deriv w) t + b * t ^ (b - 1) * deriv w t + t ^ b * s t = 0)
    (hw0 : deriv w 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    deriv w t ≤ 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hw0.le
  · have hb0 : 0 < b := zero_lt_one.trans hb
    have hdw_diff : Differentiable ℝ (deriv w) := differentiable_deriv_of_contDiff_two hw
    let φ : ℝ → ℝ := fun x ↦ x ^ b * deriv w x
    have hφ_cont : ContinuousOn φ (Ici 0) :=
      (continuousOn_rpow_Ici_zero hb0.le).mul hdw_diff.continuous.continuousOn
    have hφ_anti : AntitoneOn φ (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ_cont
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_rpow_mul_deriv_of_ode hw hw_ode
          hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hasDerivAt_rpow_mul_deriv_of_ode hw hw_ode hx).deriv]
        exact neg_nonpos.mpr (mul_nonneg (Real.rpow_pos_of_pos hx _).le (hs_nonneg x hx))
    have hφt : φ t ≤ φ 0 := hφ_anti le_rfl ht_pos.le ht_pos.le
    dsimp [φ] at hφt
    rw [Real.zero_rpow hb0.ne', zero_mul] at hφt
    exact nonpos_of_mul_nonpos_right hφt (Real.rpow_pos_of_pos ht_pos _)

/-- For any positive $C^2$ solution $(u, v)$ of the anisotropic 1D ODE system (4.10)–(4.11) with
admissible nonlinearities $f, g$, $u'(t) \le 0$ and $v'(t) \le 0$ for all $t \ge 0$.

*Source correspondence*: Section 4 Case 2 (line 856) and Lemma 3.4 (`\label{lem10}`,
lines 601–605) of `arXiv:2107.03902v2`. -/
theorem deriv_nonpos_of_isAnisotropicODESystemSolution (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (huv : IsAnisotropicODESystemSolution b f g u v) {t : ℝ} (ht : 0 ≤ t) :
    deriv u t ≤ 0 ∧ deriv v t ≤ 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [isAnisotropicODESystemSolution_iff] at huv
  exact ⟨deriv_nonpos_of_ode_component hb huv.1
      (fun s hs ↦ remark_1_1_nonneg hn hb0 hf (huv.2.2.1 s hs.le).2.le)
      huv.2.2.2.1 huv.2.2.2.2.2.1 ht,
    deriv_nonpos_of_ode_component hb huv.2.1
      (fun s hs ↦ remark_1_1_nonneg hn hb0 hg (huv.2.2.1 s hs.le).1.le)
      huv.2.2.2.2.1 huv.2.2.2.2.2.2 ht⟩

private theorem antitoneOn_of_isAnisotropicODESystemSolution (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (huv : IsAnisotropicODESystemSolution b f g u v) :
    AntitoneOn u (Ici 0) ∧ AntitoneOn v (Ici 0) := by
  have h1 := huv
  rw [isAnisotropicODESystemSolution_iff] at h1
  have hu_diff : Differentiable ℝ u := differentiable_of_contDiff_two h1.1
  have hv_diff : Differentiable ℝ v := differentiable_of_contDiff_two h1.2.1
  refine ⟨?_, ?_⟩
  · apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_diff.continuous.continuousOn
      hu_diff.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    exact (deriv_nonpos_of_isAnisotropicODESystemSolution hn hb hf hg huv hx.le).1
  · apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hv_diff.continuous.continuousOn
      hv_diff.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    exact (deriv_nonpos_of_isAnisotropicODESystemSolution hn hb hf hg huv hx.le).2

/-- Single-component lower bound $-t w'(t) \ge C_0 t^2 z(t)^{\tilde{\tau}}$ for $t > 0$ from lines
613–620 and 856–862. -/
private theorem neg_mul_deriv_ge_of_ode_component (hn : 3 ≤ n) (hb : 1 < b)
    {hfn w z : ℝ → ℝ} (hhfn : IsAdmissibleNonlinearity n b hfn)
    (hhfn_pos : ∀ s > 0, 0 < hfn s) (hw : ContDiff ℝ 2 w)
    (hz_pos : ∀ t ≥ 0, 0 < z t) (hz_anti : AntitoneOn z (Ici 0))
    (hw_ode : ∀ t ≥ 0,
      t ^ b * deriv (deriv w) t + b * t ^ (b - 1) * deriv w t + t ^ b * hfn (z t) = 0) :
    ∃ C₀ > 0, ∀ t > 0, C₀ * t ^ 2 * (z t) ^ critExp n b ≤ -t * deriv w t := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  have hτ : 0 < critExp n b := critExp_pos hn hb0
  have hz0 : 0 < z 0 := hz_pos 0 le_rfl
  let c₀ : ℝ := quotientNonlinearity n b hfn (z 0)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    rw [quotientNonlinearity_apply]
    exact div_pos (hhfn_pos (z 0) hz0) (Real.rpow_pos_of_pos hz0 _)
  refine ⟨c₀ / (b + 1), div_pos hc₀ hb1, fun t ht ↦ ?_⟩
  have hdw_diff : Differentiable ℝ (deriv w) := differentiable_deriv_of_contDiff_two hw
  let a : ℝ := c₀ * (z t) ^ critExp n b
  let η : ℝ → ℝ := fun s ↦ s ^ b * deriv w s + (a / (b + 1)) * s ^ (b + 1)
  have hη_cont : ContinuousOn η (Icc 0 t) := by
    refine (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul
      hdw_diff.continuous.continuousOn).add ?_
    exact continuousOn_const.mul ((continuousOn_rpow_Ici_zero hb1.le).mono Icc_subset_Ici_self)
  have hη_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt η (s ^ b * (a - hfn (z s))) s := by
    intro s hs
    have h1 := hasDerivAt_rpow_mul_deriv_of_ode hw hw_ode hs.1
    have h2 : HasDerivAt (fun x : ℝ ↦ (a / (b + 1)) * x ^ (b + 1))
        ((a / (b + 1)) * ((b + 1) * s ^ (b + 1 - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).const_mul (a / (b + 1))
    convert h1.add h2 using 1
    rw [add_sub_cancel_right]
    field_simp [hb1.ne']
    ring
  have hη_anti : AntitoneOn η (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hη_cont
    · intro s hs
      rw [interior_Icc] at hs
      exact (hη_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hη_deriv s hs).deriv]
      have hzs_pos : 0 < z s := hz_pos s hs.1.le
      have hzt_pos : 0 < z t := hz_pos t ht.le
      have hzs_le_z0 : z s ≤ z 0 := hz_anti le_rfl hs.1.le hs.1.le
      have hzt_le_zs : z t ≤ z s := hz_anti hs.1.le ht.le hs.2.le
      have hq_ge : c₀ ≤ quotientNonlinearity n b hfn (z s) :=
        ((isAdmissibleNonlinearity_iff n b hfn).mp hhfn).2.2 hzs_pos hz0 hzs_le_z0
      have hhfn_ge : c₀ * (z s) ^ critExp n b ≤ hfn (z s) := by
        have hmul := mul_le_mul_of_nonneg_right hq_ge
          (Real.rpow_pos_of_pos hzs_pos (critExp n b)).le
        rwa [quotientNonlinearity_mul_rpow hfn hzs_pos] at hmul
      have hrpow_ge : (z t) ^ critExp n b ≤ (z s) ^ critExp n b :=
        Real.rpow_le_rpow hzt_pos.le hzt_le_zs hτ.le
      have ha_le : a ≤ hfn (z s) := by
        dsimp [a]
        exact (mul_le_mul_of_nonneg_left hrpow_ge hc₀.le).trans hhfn_ge
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hs.1 _).le (sub_nonpos.mpr ha_le)
  have hηt : η t ≤ η 0 := hη_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  dsimp [η] at hηt
  rw [Real.zero_rpow hb0.ne', Real.zero_rpow hb1.ne'] at hηt
  have hpow1 : t ^ (b + 1) = t ^ (b - 1) * t ^ 2 := by
    calc t ^ (b + 1) = t ^ ((b - 1) + (2 : ℝ)) := by ring_nf
      _ = t ^ (b - 1) * t ^ (2 : ℝ) := Real.rpow_add ht (b - 1) 2
      _ = t ^ (b - 1) * t ^ 2 := by rw [Real.rpow_two]
  have hpow2 : t ^ b = t ^ (b - 1) * t := by
    rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
  have hfac : t ^ (b - 1) * (t * deriv w t + (a / (b + 1)) * t ^ 2) ≤ 0 := by
    calc t ^ (b - 1) * (t * deriv w t + (a / (b + 1)) * t ^ 2)
        = (t ^ (b - 1) * t) * deriv w t + (a / (b + 1)) * (t ^ (b - 1) * t ^ 2) := by ring
      _ = t ^ b * deriv w t + (a / (b + 1)) * t ^ (b + 1) := by rw [← hpow1, ← hpow2]
      _ ≤ 0 := by linarith
  have hsum : t * deriv w t + (a / (b + 1)) * t ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hfac (Real.rpow_pos_of_pos ht _)
  have ha_eq : (a / (b + 1)) * t ^ 2 = (c₀ / (b + 1)) * t ^ 2 * (z t) ^ critExp n b := by
    dsimp [a]
    ring
  linarith

/-- **Coupled differential inequalities** (Section 4 Case 2, lines 856–862):
If $(u, v)$ is a positive $C^2$ solution of the anisotropic 1D ODE system (4.10)–(4.11) and $f, g$
are non-trivial admissible nonlinearities, then there exists $C_0 > 0$ such that for all $t > 0$,
$$C_0 t^2 v(t)^{\tilde{\tau}} \le -t u'(t) \le (b - 1) u(t)
  \quad \text{and} \quad
  C_0 t^2 u(t)^{\tilde{\tau}} \le -t v'(t) \le (b - 1) v(t).$$

*Source correspondence*: Section 4 Case 2, lines 856–862 of `arXiv:2107.03902v2`. -/
theorem ode_system_coupled_diff_ineq (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0) (hg_ne : ∃ t₀ ≥ 0, g t₀ ≠ 0)
    (huv : IsAnisotropicODESystemSolution b f g u v) :
    ∃ C₀ > 0, ∀ t > 0,
      (C₀ * t ^ 2 * (v t) ^ critExp n b ≤ -t * deriv u t ∧ -t * deriv u t ≤ (b - 1) * u t) ∧
      (C₀ * t ^ 2 * (u t) ^ critExp n b ≤ -t * deriv v t ∧ -t * deriv v t ≤ (b - 1) * v t) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hf_pos : ∀ s > 0, 0 < f s := by
    rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb0 hf with h0 | hpos
    · rcases hf_ne with ⟨t₀, ht₀, hne⟩
      exact False.elim (hne (h0 t₀ ht₀))
    · exact hpos
  have hg_pos : ∀ s > 0, 0 < g s := by
    rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb0 hg with h0 | hpos
    · rcases hg_ne with ⟨t₀, ht₀, hne⟩
      exact False.elim (hne (h0 t₀ ht₀))
    · exact hpos
  have hanti := antitoneOn_of_isAnisotropicODESystemSolution hn hb hf hg huv
  have huv' := huv
  rw [isAnisotropicODESystemSolution_iff] at huv'
  obtain ⟨C₁, hC₁, h1⟩ := neg_mul_deriv_ge_of_ode_component hn hb hf hf_pos huv'.1
    (fun t ht ↦ (huv'.2.2.1 t ht).2) hanti.2 huv'.2.2.2.1
  obtain ⟨C₂, hC₂, h2⟩ := neg_mul_deriv_ge_of_ode_component hn hb hg hg_pos huv'.2.1
    (fun t ht ↦ (huv'.2.2.1 t ht).1) hanti.1 huv'.2.2.2.2.1
  refine ⟨min C₁ C₂, lt_min hC₁ hC₂, fun t ht ↦ ?_⟩
  have hmono := ode_system_monotonicity hn hb hf hg huv ht
  have ht_pos_u : 0 ≤ t ^ 2 * (v t) ^ critExp n b :=
    mul_nonneg (sq_nonneg t) (Real.rpow_pos_of_pos (huv'.2.2.1 t ht.le).2 _).le
  have ht_pos_v : 0 ≤ t ^ 2 * (u t) ^ critExp n b :=
    mul_nonneg (sq_nonneg t) (Real.rpow_pos_of_pos (huv'.2.2.1 t ht.le).1 _).le
  have hmin1 : min C₁ C₂ * t ^ 2 * (v t) ^ critExp n b ≤ C₁ * t ^ 2 * (v t) ^ critExp n b := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) ht_pos_u
  have hmin2 : min C₁ C₂ * t ^ 2 * (u t) ^ critExp n b ≤ C₂ * t ^ 2 * (u t) ^ critExp n b := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) ht_pos_v
  exact ⟨⟨hmin1.trans (h1 t ht), by linarith [hmono.1]⟩,
    ⟨hmin2.trans (h2 t ht), by linarith [hmono.2]⟩⟩

/-- **Equations (4.14)–(4.15)** (`\eqref{o5}` and `\eqref{o6}`, lines 863–870):
For any positive $C^2$ solution $(u, v)$ of the anisotropic 1D ODE system (4.10)–(4.11) with
non-trivial admissible nonlinearities $f, g$, there exists $C > 0$ such that for all $t > 0$,
$$u(t) \le C t^{-\frac{n+b-2}{2}}, \quad v(t) \le C t^{-\frac{n+b-2}{2}}, \quad
  |u'(t)| \le C t^{-\frac{n+b}{2}}, \quad |v'(t)| \le C t^{-\frac{n+b}{2}}.$$

*Source correspondence*: Equations (4.14)–(4.15) (`\eqref{o5}`, `\eqref{o6}`), lines 863–870 of
`arXiv:2107.03902v2`. -/
theorem ode_system_decay_bounds (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0) (hg_ne : ∃ t₀ ≥ 0, g t₀ ≠ 0)
    (huv : IsAnisotropicODESystemSolution b f g u v) :
    ∃ C > 0, ∀ t > 0,
      u t ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) ∧
      v t ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) ∧
      |deriv u t| ≤ C * t ^ (-(((n : ℝ) + b) / 2)) ∧
      |deriv v t| ≤ C * t ^ (-(((n : ℝ) + b) / 2)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnb2 : 0 < (n : ℝ) + b - 2 := by linarith
  have hτ : 0 < critExp n b := critExp_pos hn hb0
  let α : ℝ := critExp n b - 1
  have hα_eq : α = 4 / ((n : ℝ) + b - 2) := critExp_sub_one hn hb0
  have hα_pos : 0 < α := by
    rw [hα_eq]
    positivity
  obtain ⟨C₀, hC₀, hcoupled⟩ := ode_system_coupled_diff_ineq hn hb hf hg hf_ne hg_ne huv
  have huv' := huv
  rw [isAnisotropicODESystemSolution_iff] at huv'
  have hu_diff : Differentiable ℝ u := differentiable_of_contDiff_two huv'.1
  have hv_diff : Differentiable ℝ v := differentiable_of_contDiff_two huv'.2.1
  let S : ℝ → ℝ := fun t ↦ u t + v t
  have hS_pos : ∀ t ≥ 0, 0 < S t := fun t ht ↦
    add_pos (huv'.2.2.1 t ht).1 (huv'.2.2.1 t ht).2
  let C₁ : ℝ := C₀ * (2 : ℝ) ^ (-critExp n b)
  have hC₁ : 0 < C₁ := mul_pos hC₀ (Real.rpow_pos_of_pos two_pos _)
  let A : ℝ := α * C₁ / 2
  have hA : 0 < A := by positivity
  let Φ : ℝ → ℝ := fun t ↦ (S t) ^ (-α) - A * t ^ 2
  have hΦ_deriv : ∀ t ≥ 0,
      HasDerivAt Φ (-α * (S t) ^ (-critExp n b) * (deriv u t + deriv v t) - α * C₁ * t) t := by
    intro t ht
    have hS_d : HasDerivAt S (deriv u t + deriv v t) t :=
      (hu_diff.differentiableAt.hasDerivAt).add (hv_diff.differentiableAt.hasDerivAt)
    have h1 := hS_d.rpow_const (p := -α) (Or.inl (hS_pos t ht).ne')
    have h2 : HasDerivAt (fun x ↦ A * x ^ 2) (A * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul A
    have hexp : -α - 1 = -critExp n b := by
      dsimp [α]
      ring
    rw [hexp] at h1
    convert h1.sub h2 using 1
    dsimp [A]
    ring
  have hΦ_mono : MonotoneOn Φ (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΦ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hΦ_deriv t ht.le).deriv]
    have hsum_rpow : (2 : ℝ) ^ (-critExp n b) * (S t) ^ critExp n b ≤
        (u t) ^ critExp n b + (v t) ^ critExp n b := by
      have hhalf : (2 : ℝ) ^ (-critExp n b) * (S t) ^ critExp n b = (S t / 2) ^ critExp n b := by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (hS_pos t ht.le).le,
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul two_pos.le, neg_one_mul]
      rw [hhalf]
      have hut_nn : 0 ≤ (u t) ^ critExp n b :=
        (Real.rpow_pos_of_pos (huv'.2.2.1 t ht.le).1 _).le
      have hvt_nn : 0 ≤ (v t) ^ critExp n b :=
        (Real.rpow_pos_of_pos (huv'.2.2.1 t ht.le).2 _).le
      have hS2 : 0 ≤ S t / 2 := (half_pos (hS_pos t ht.le)).le
      rcases le_total (S t / 2) (u t) with hle | hle
      · have hr := Real.rpow_le_rpow hS2 hle hτ.le
        linarith
      · have hv_ge : S t / 2 ≤ v t := by
          dsimp [S] at hle ⊢
          linarith
        have hr := Real.rpow_le_rpow hS2 hv_ge hτ.le
        linarith
    have hc := hcoupled t ht
    have hdu : C₀ * t * (v t) ^ critExp n b ≤ -deriv u t := by
      have h := hc.1.1
      have hfac : t * (C₀ * t * (v t) ^ critExp n b) ≤ t * (-deriv u t) := by
        calc t * (C₀ * t * (v t) ^ critExp n b)
            = C₀ * t ^ 2 * (v t) ^ critExp n b := by ring
          _ ≤ -t * deriv u t := h
          _ = t * (-deriv u t) := by ring
      exact le_of_mul_le_mul_left hfac ht
    have hdv : C₀ * t * (u t) ^ critExp n b ≤ -deriv v t := by
      have h := hc.2.1
      have hfac : t * (C₀ * t * (u t) ^ critExp n b) ≤ t * (-deriv v t) := by
        calc t * (C₀ * t * (u t) ^ critExp n b)
            = C₀ * t ^ 2 * (u t) ^ critExp n b := by ring
          _ ≤ -t * deriv v t := h
          _ = t * (-deriv v t) := by ring
      exact le_of_mul_le_mul_left hfac ht
    have hS_deriv_ge : C₁ * t * (S t) ^ critExp n b ≤ -(deriv u t + deriv v t) := by
      calc C₁ * t * (S t) ^ critExp n b
          = C₀ * t * ((2 : ℝ) ^ (-critExp n b) * (S t) ^ critExp n b) := by
            dsimp [C₁]; ring
        _ ≤ C₀ * t * ((u t) ^ critExp n b + (v t) ^ critExp n b) :=
            mul_le_mul_of_nonneg_left hsum_rpow (mul_pos hC₀ ht).le
        _ = C₀ * t * (u t) ^ critExp n b + C₀ * t * (v t) ^ critExp n b := by ring
        _ ≤ -(deriv u t + deriv v t) := by linarith
    have hSt_pos : 0 < S t := hS_pos t ht.le
    have hmul := mul_le_mul_of_nonneg_left hS_deriv_ge
      (mul_pos hα_pos (Real.rpow_pos_of_pos hSt_pos (-critExp n b))).le
    have hcancel : α * (S t) ^ (-critExp n b) * (C₁ * t * (S t) ^ critExp n b) = α * C₁ * t := by
      calc α * (S t) ^ (-critExp n b) * (C₁ * t * (S t) ^ critExp n b)
          = α * C₁ * t * ((S t) ^ (-critExp n b) * (S t) ^ critExp n b) := by ring
        _ = α * C₁ * t * 1 := by
            rw [← Real.rpow_add hSt_pos, neg_add_cancel, Real.rpow_zero]
        _ = α * C₁ * t := mul_one _
    rw [hcancel] at hmul
    linarith
  let C₂ : ℝ := A ^ (-(((n : ℝ) + b - 2) / 4))
  have hC₂ : 0 < C₂ := Real.rpow_pos_of_pos hA _
  let C : ℝ := max C₂ ((b - 1) * C₂)
  have hC : 0 < C := lt_of_lt_of_le hC₂ (le_max_left _ _)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hΦt : Φ 0 ≤ Φ t := hΦ_mono le_rfl ht.le ht.le
  have hΦ0 : 0 < Φ 0 := by
    dsimp [Φ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact Real.rpow_pos_of_pos (hS_pos 0 le_rfl) _
  have hAt : A * t ^ 2 ≤ (S t) ^ (-α) := by
    dsimp [Φ] at hΦt
    linarith
  have hSt_pos : 0 < S t := hS_pos t ht.le
  have hS_bound : S t ≤ C₂ * t ^ (-(((n : ℝ) + b - 2) / 2)) := by
    have hAt_pos : 0 < A * t ^ 2 := by positivity
    have hpow := Real.rpow_le_rpow hAt_pos.le hAt (div_pos hnb2 four_pos).le
    have h1 : ((S t) ^ (-α)) ^ (((n : ℝ) + b - 2) / 4) = (S t) ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul hSt_pos.le, hα_eq]
      congr 1
      field_simp [hnb2.ne']
    have h2 : (A * t ^ 2) ^ (((n : ℝ) + b - 2) / 4) =
        A ^ (((n : ℝ) + b - 2) / 4) * t ^ (((n : ℝ) + b - 2) / 2) := by
      rw [Real.mul_rpow hA.le (sq_nonneg t), ← Real.rpow_two t, ← Real.rpow_mul ht.le]
      congr 2
      ring
    rw [h1, h2] at hpow
    have hinv := inv_anti₀ (by positivity) hpow
    rw [Real.rpow_neg_one, inv_inv, mul_inv, ← Real.rpow_neg hA.le, ← Real.rpow_neg ht.le] at hinv
    exact hinv
  have hu_le : u t ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) := by
    have h1 : u t ≤ S t := by
      dsimp [S]
      linarith [(huv'.2.2.1 t ht.le).2]
    refine h1.trans (hS_bound.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht _).le
  have hv_le : v t ≤ C * t ^ (-(((n : ℝ) + b - 2) / 2)) := by
    have h1 : v t ≤ S t := by
      dsimp [S]
      linarith [(huv'.2.2.1 t ht.le).1]
    refine h1.trans (hS_bound.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht _).le
  have hd_nonpos := deriv_nonpos_of_isAnisotropicODESystemSolution hn hb hf hg huv ht.le
  have hc := hcoupled t ht
  have hexp_shift : -(((n : ℝ) + b - 2) / 2) + (-1 : ℝ) = -(((n : ℝ) + b) / 2) := by ring
  have hdu_abs : |deriv u t| ≤ C * t ^ (-(((n : ℝ) + b) / 2)) := by
    rw [abs_of_nonpos hd_nonpos.1]
    have h1 : -deriv u t ≤ (b - 1) * u t * t⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ht]
      linarith [hc.1.2]
    have h2 : (b - 1) * u t * t⁻¹ ≤
        (b - 1) * (C₂ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      have hu_C₂ : u t ≤ C₂ * t ^ (-(((n : ℝ) + b - 2) / 2)) :=
        (by dsimp [S] at hS_bound; linarith [(huv'.2.2.1 t ht.le).2])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu_C₂ (sub_pos.mpr hb).le) (inv_pos.mpr ht).le
    have h3 : (b - 1) * (C₂ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ) =
        ((b - 1) * C₂) * t ^ (-(((n : ℝ) + b) / 2)) := by
      calc (b - 1) * (C₂ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ)
          = ((b - 1) * C₂) * (t ^ (-(((n : ℝ) + b - 2) / 2)) * t ^ (-1 : ℝ)) := by ring
        _ = ((b - 1) * C₂) * t ^ (-(((n : ℝ) + b) / 2)) := by
            rw [← Real.rpow_add ht, hexp_shift]
    refine (h1.trans (h2.trans (le_of_eq h3))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos ht _).le
  have hdv_abs : |deriv v t| ≤ C * t ^ (-(((n : ℝ) + b) / 2)) := by
    rw [abs_of_nonpos hd_nonpos.2]
    have h1 : -deriv v t ≤ (b - 1) * v t * t⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ht]
      linarith [hc.2.2]
    have h2 : (b - 1) * v t * t⁻¹ ≤
        (b - 1) * (C₂ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      have hv_C₂ : v t ≤ C₂ * t ^ (-(((n : ℝ) + b - 2) / 2)) :=
        (by dsimp [S] at hS_bound; linarith [(huv'.2.2.1 t ht.le).1])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_C₂ (sub_pos.mpr hb).le) (inv_pos.mpr ht).le
    have h3 : (b - 1) * (C₂ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ) =
        ((b - 1) * C₂) * t ^ (-(((n : ℝ) + b) / 2)) := by
      calc (b - 1) * (C₂ * t ^ (-(((n : ℝ) + b - 2) / 2))) * t ^ (-1 : ℝ)
          = ((b - 1) * C₂) * (t ^ (-(((n : ℝ) + b - 2) / 2)) * t ^ (-1 : ℝ)) := by ring
        _ = ((b - 1) * C₂) * t ^ (-(((n : ℝ) + b) / 2)) := by
            rw [← Real.rpow_add ht, hexp_shift]
    refine (h1.trans (h2.trans (le_of_eq h3))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos ht _).le
  exact ⟨hu_le, hv_le, hdu_abs, hdv_abs⟩

/-- Single-component integration-by-parts identity underlying equations (4.16)–(4.17) (`\eqref{o7}`,
`\eqref{o8}`, lines 871–877). -/
private theorem pohozaev_component_identity (hb : 1 < b) {hfn w z : ℝ → ℝ}
    (hhfn_cont : ContinuousOn hfn (Ici 0)) (hw : ContDiff ℝ 2 w) (hz : ContDiff ℝ 2 z)
    (hz_pos : ∀ s ≥ 0, 0 < z s)
    (hw_ode : ∀ s ≥ 0,
      s ^ b * deriv (deriv w) s + b * s ^ (b - 1) * deriv w s + s ^ b * hfn (z s) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ b * deriv w t * z t - ∫ s in (0 : ℝ)..t, s ^ b * deriv w s * deriv z s =
      -∫ s in (0 : ℝ)..t, s ^ b * hfn (z s) * z s := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hdw_diff : Differentiable ℝ (deriv w) := differentiable_deriv_of_contDiff_two hw
  have hz_diff : Differentiable ℝ z := differentiable_of_contDiff_two hz
  have hdz_diff : Differentiable ℝ (deriv z) := differentiable_deriv_of_contDiff_two hz
  let Φ : ℝ → ℝ := fun s ↦ s ^ b * deriv w s * z s
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
    (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul
      hdw_diff.continuous.continuousOn).mul hz_diff.continuous.continuousOn
  have hΦ_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt Φ (s ^ b * deriv w s * deriv z s - s ^ b * hfn (z s) * z s) s := by
    intro s hs
    have h1 := hasDerivAt_rpow_mul_deriv_of_ode hw hw_ode hs.1
    have h2 : HasDerivAt z (deriv z s) s := hz_diff.differentiableAt.hasDerivAt
    convert h1.mul h2 using 1
    ring
  have hint1 : IntervalIntegrable (fun s ↦ s ^ b * deriv w s * deriv z s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul
      hdw_diff.continuous.continuousOn).mul hdz_diff.continuous.continuousOn
  have hint2 : IntervalIntegrable (fun s ↦ s ^ b * hfn (z s) * z s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    have hcomp : ContinuousOn (fun s ↦ hfn (z s)) (Icc 0 t) :=
      hhfn_cont.comp hz_diff.continuous.continuousOn fun s hs ↦ (hz_pos s hs.1).le
    exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul hcomp).mul
      hz_diff.continuous.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hΦ_cont hΦ_deriv
    (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ]
    rw [Real.zero_rpow hb0.ne', zero_mul, zero_mul]
  dsimp [Φ] at hftc hΦ0
  linarith

/-- **Equations (4.16)–(4.17)** (`\eqref{o7}` and `\eqref{o8}`, lines 871–877):
For any positive $C^2$ solution $(u, v)$ of the anisotropic 1D ODE system (4.10)–(4.11) with
admissible nonlinearities $f, g$ and $t \ge 0$,
$$t^b u'(t) v(t) - \int_0^t s^b u'(s) v'(s) \, ds = -\int_0^t s^b f(v(s)) v(s) \, ds$$
and
$$t^b u(t) v'(t) - \int_0^t s^b u'(s) v'(s) \, ds = -\int_0^t s^b g(u(s)) u(s) \, ds.$$

*Source correspondence*: Equations (4.16)–(4.17) (`\eqref{o7}`, `\eqref{o8}`), lines 871–877 of
`arXiv:2107.03902v2`. -/
theorem ode_system_pohozaev_identities (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (huv : IsAnisotropicODESystemSolution b f g u v) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ b * deriv u t * v t - ∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s =
      -∫ s in (0 : ℝ)..t, s ^ b * f (v s) * v s) ∧
    (t ^ b * u t * deriv v t - ∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s =
      -∫ s in (0 : ℝ)..t, s ^ b * g (u s) * u s) := by
  rw [isAnisotropicODESystemSolution_iff] at huv
  have hf_cont := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hg_cont := ((isAdmissibleNonlinearity_iff n b g).mp hg).1
  refine ⟨pohozaev_component_identity hb hf_cont huv.1 huv.2.1
    (fun s hs ↦ (huv.2.2.1 s hs).2) huv.2.2.2.1 ht, ?_⟩
  have h2 := pohozaev_component_identity hb hg_cont huv.2.1 huv.1
    (fun s hs ↦ (huv.2.2.1 s hs).1) huv.2.2.2.2.1 ht
  have hcomm1 : t ^ b * deriv v t * u t = t ^ b * u t * deriv v t := by ring
  have hcomm2 : (∫ s in (0 : ℝ)..t, s ^ b * deriv v s * deriv u s) =
      ∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  linarith

/-- Primitive function $F(t) = \int_0^t f(s) \, ds$ from Section 3 (line 629) and Section 4 Case 2
(line 889). -/
noncomputable def primitiveNonlinearity (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

theorem primitiveNonlinearity_def (f : ℝ → ℝ) (t : ℝ) :
    primitiveNonlinearity f t = ∫ s in (0 : ℝ)..t, f s := by rfl

@[simp]
theorem primitiveNonlinearity_apply (f : ℝ → ℝ) (t : ℝ) :
    primitiveNonlinearity f t = ∫ s in (0 : ℝ)..t, f s := by rfl

private theorem hasDerivAt_primitiveNonlinearity {hfn : ℝ → ℝ}
    (hhfn_cont : ContinuousOn hfn (Ici 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitiveNonlinearity hfn) (hfn x) x := by
  have hint : IntervalIntegrable hfn volume 0 x :=
    (hhfn_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.le
  have hca : ∀ y ∈ Ioi (0 : ℝ), ContinuousAt hfn y := fun y hy ↦
    hhfn_cont.continuousAt (Ici_mem_nhds hy)
  have hmeas : StronglyMeasurableAtFilter hfn (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hca x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hca x hx)

/-- **Equation (4.22)** (`\eqref{l14}`, lines 909–911, and `\eqref{l11}`–`\eqref{l12}`,
lines 650–660):
For any admissible nonlinearity $f$ and any $x \ge 0$,
$$\frac{1}{\tilde{\tau} + 1} f(x) x \le F(x) \le f(x) x.$$

*Source correspondence*: Equation (4.22) (`\eqref{l14}`), lines 909–911 of `arXiv:2107.03902v2`. -/
theorem primitiveNonlinearity_bounds (hn : 3 ≤ n) (hb : 0 < b)
    (hf : IsAdmissibleNonlinearity n b f) {x : ℝ} (hx : 0 ≤ x) :
    1 / (critExp n b + 1) * f x * x ≤ primitiveNonlinearity f x ∧
      primitiveNonlinearity f x ≤ f x * x := by
  rw [primitiveNonlinearity_apply]
  have hf' := (isAdmissibleNonlinearity_iff n b f).mp hf
  have hτ : 0 < critExp n b := critExp_pos hn hb
  have hτ1 : 0 < critExp n b + 1 := by linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hint_f : IntervalIntegrable f volume 0 x :=
      (hf'.1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx_pos.le
    have hupper : (∫ s in (0 : ℝ)..x, f s) ≤ f x * x := by
      have h1 : (∫ s in (0 : ℝ)..x, f s) ≤ ∫ _ in (0 : ℝ)..x, f x :=
        intervalIntegral.integral_mono_on hx_pos.le hint_f intervalIntegrable_const
          fun s hs ↦ hf'.2.1 hs.1 hx_pos.le hs.2
      simpa [mul_comm] using h1
    let c : ℝ := quotientNonlinearity n b f x
    let γ : ℝ → ℝ := fun s ↦ (c / (critExp n b + 1)) * s ^ (critExp n b + 1)
    have hγ_cont : ContinuousOn γ (Icc 0 x) :=
      continuousOn_const.mul ((continuousOn_rpow_Ici_zero hτ1.le).mono Icc_subset_Ici_self)
    have hγ_deriv : ∀ s ∈ Ioo 0 x, HasDerivAt γ (c * s ^ critExp n b) s := by
      intro s hs
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (critExp n b + 1))
          ((critExp n b + 1) * s ^ (critExp n b + 1 - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
      convert h1.const_mul (c / (critExp n b + 1)) using 1
      rw [add_sub_cancel_right]
      field_simp [hτ1.ne']
    have hint_pow : IntervalIntegrable (fun s : ℝ ↦ c * s ^ critExp n b) volume 0 x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hx_pos.le
      exact continuousOn_const.mul ((continuousOn_rpow_Ici_zero hτ.le).mono Icc_subset_Ici_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le hγ_cont
      hγ_deriv hint_pow
    have hγ0 : γ 0 = 0 := by
      dsimp [γ]
      rw [Real.zero_rpow hτ1.ne', mul_zero]
    have hγx : γ x = 1 / (critExp n b + 1) * f x * x := by
      dsimp [γ, c]
      rw [Real.rpow_add_one hx_pos.ne' (critExp n b)]
      have hmul := quotientNonlinearity_mul_rpow (n := n) (b := b) f hx_pos
      calc (quotientNonlinearity n b f x / (critExp n b + 1)) * (x ^ critExp n b * x)
          = 1 / (critExp n b + 1) * (quotientNonlinearity n b f x * x ^ critExp n b) * x := by ring
        _ = 1 / (critExp n b + 1) * f x * x := by rw [hmul]
    have hlower_int : (∫ s in (0 : ℝ)..x, c * s ^ critExp n b) ≤ ∫ s in (0 : ℝ)..x, f s := by
      refine intervalIntegral.integral_mono_on hx_pos.le hint_pow hint_f fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [Real.zero_rpow hτ.ne', mul_zero]
        exact remark_1_1_nonneg hn hb hf le_rfl
      · have hq : c ≤ quotientNonlinearity n b f s := hf'.2.2 hs_pos hx_pos hs.2
        have hmul := mul_le_mul_of_nonneg_right hq
          (Real.rpow_pos_of_pos hs_pos (critExp n b)).le
        rwa [quotientNonlinearity_mul_rpow (n := n) (b := b) f hs_pos] at hmul
    rw [hftc, hγ0, sub_zero, hγx] at hlower_int
    exact ⟨hlower_int, hupper⟩

/-- **Coupled Rellich–Pohozaev identity** (Section 4 Case 2, line 898):
For any positive $C^2$ solution $(u, v)$ of the anisotropic 1D ODE system (4.10)–(4.11) with
admissible nonlinearities $f, g$ and primitives $F = \text{primitiveNonlinearity } f$,
$G = \text{primitiveNonlinearity } g$, for all $t \ge 0$,
$$t^{b+1} u'(t) v'(t) + (b - 1) \int_0^t s^b u'(s) v'(s) \, ds
  + t^{b+1} (F(v(t)) + G(u(t)))
  - (b + 1) \int_0^t s^b (F(v(s)) + G(u(s))) \, ds = 0.$$

*Source correspondence*: Section 4 Case 2, lines 889–899 of `arXiv:2107.03902v2`. -/
theorem ode_system_rellich_identity (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (huv : IsAnisotropicODESystemSolution b f g u v) {t : ℝ} (ht : 0 ≤ t) :
    t ^ (b + 1) * deriv u t * deriv v t +
      (b - 1) * (∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s) +
      t ^ (b + 1) * (primitiveNonlinearity f (v t) + primitiveNonlinearity g (u t)) -
      (b + 1) * (∫ s in (0 : ℝ)..t,
        s ^ b * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s))) = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b + 1 := by linarith
  rw [isAnisotropicODESystemSolution_iff] at huv
  have hf_cont := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hg_cont := ((isAdmissibleNonlinearity_iff n b g).mp hg).1
  have hu_diff : Differentiable ℝ u := differentiable_of_contDiff_two huv.1
  have hv_diff : Differentiable ℝ v := differentiable_of_contDiff_two huv.2.1
  have hdu_diff : Differentiable ℝ (deriv u) := differentiable_deriv_of_contDiff_two huv.1
  have hdv_diff : Differentiable ℝ (deriv v) := differentiable_deriv_of_contDiff_two huv.2.1
  let Fv : ℝ → ℝ := fun s ↦ primitiveNonlinearity f (v s)
  let Gu : ℝ → ℝ := fun s ↦ primitiveNonlinearity g (u s)
  have hFv_deriv : ∀ s ≥ 0, HasDerivAt Fv (f (v s) * deriv v s) s := fun s hs ↦
    (hasDerivAt_primitiveNonlinearity hf_cont (huv.2.2.1 s hs).2).comp s
      hv_diff.differentiableAt.hasDerivAt
  have hGu_deriv : ∀ s ≥ 0, HasDerivAt Gu (g (u s) * deriv u s) s := fun s hs ↦
    (hasDerivAt_primitiveNonlinearity hg_cont (huv.2.2.1 s hs).1).comp s
      hu_diff.differentiableAt.hasDerivAt
  have hFv_cont : ContinuousOn Fv (Icc 0 t) := fun s hs ↦
    (hFv_deriv s hs.1).differentiableAt.continuousAt.continuousWithinAt
  have hGu_cont : ContinuousOn Gu (Icc 0 t) := fun s hs ↦
    (hGu_deriv s hs.1).differentiableAt.continuousAt.continuousWithinAt
  let Ψ : ℝ → ℝ := fun s ↦
    s ^ (b + 1) * (deriv u s * deriv v s) + s ^ (b + 1) * (Fv s + Gu s)
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) := by
    have hpow_c : ContinuousOn (fun s : ℝ ↦ s ^ (b + 1)) (Icc 0 t) :=
      (continuousOn_rpow_Ici_zero hb1.le).mono Icc_subset_Ici_self
    exact (hpow_c.mul (hdu_diff.continuous.continuousOn.mul
      hdv_diff.continuous.continuousOn)).add (hpow_c.mul (hFv_cont.add hGu_cont))
  have hΨ_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt Ψ
        ((b + 1) * (s ^ b * (Fv s + Gu s)) - (b - 1) * (s ^ b * deriv u s * deriv v s)) s := by
    intro s hs
    have hpow_d : HasDerivAt (fun x : ℝ ↦ x ^ (b + 1)) ((b + 1) * s ^ b) s := by
      have h := Real.hasDerivAt_rpow_const (x := s) (p := b + 1) (Or.inl hs.1.ne')
      rwa [add_sub_cancel_right] at h
    have hdudv_d : HasDerivAt (fun x ↦ deriv u x * deriv v x)
        (deriv (deriv u) s * deriv v s + deriv u s * deriv (deriv v) s) s :=
      (hdu_diff.differentiableAt.hasDerivAt).mul (hdv_diff.differentiableAt.hasDerivAt)
    have hFG_d : HasDerivAt (fun x ↦ Fv x + Gu x)
        (f (v s) * deriv v s + g (u s) * deriv u s) s :=
      (hFv_deriv s hs.1.le).add (hGu_deriv s hs.1.le)
    have h1 := hpow_d.mul hdudv_d
    have h2 := hpow_d.mul hFG_d
    have hode_u := huv.2.2.2.1 s hs.1.le
    have hode_v := huv.2.2.2.2.1 s hs.1.le
    have hpow1 : s ^ (b + 1) = s * s ^ b := by
      rw [Real.rpow_add_one hs.1.ne' b, mul_comm]
    have hpow2 : s * s ^ (b - 1) = s ^ b := by
      rw [mul_comm, ← Real.rpow_add_one hs.1.ne' (b - 1), sub_add_cancel]
    have hrel : ((b + 1) * s ^ b * (deriv u s * deriv v s) +
        s ^ (b + 1) * (deriv (deriv u) s * deriv v s + deriv u s * deriv (deriv v) s)) +
        ((b + 1) * s ^ b * (Fv s + Gu s) +
        s ^ (b + 1) * (f (v s) * deriv v s + g (u s) * deriv u s)) =
        (b + 1) * (s ^ b * (Fv s + Gu s)) - (b - 1) * (s ^ b * deriv u s * deriv v s) := by
      calc ((b + 1) * s ^ b * (deriv u s * deriv v s) +
            s ^ (b + 1) * (deriv (deriv u) s * deriv v s + deriv u s * deriv (deriv v) s)) +
            ((b + 1) * s ^ b * (Fv s + Gu s) +
            s ^ (b + 1) * (f (v s) * deriv v s + g (u s) * deriv u s))
          = s * deriv v s * (s ^ b * deriv (deriv u) s + b * s ^ (b - 1) * deriv u s +
              s ^ b * f (v s)) +
            b * deriv v s * (s ^ b - s * s ^ (b - 1)) * deriv u s +
            s * deriv u s * (s ^ b * deriv (deriv v) s + b * s ^ (b - 1) * deriv v s +
              s ^ b * g (u s)) +
            b * deriv u s * (s ^ b - s * s ^ (b - 1)) * deriv v s +
            (s ^ (b + 1) - s * s ^ b) *
              (deriv (deriv u) s * deriv v s + deriv u s * deriv (deriv v) s +
                f (v s) * deriv v s + g (u s) * deriv u s) +
            (b + 1) * (s ^ b * (Fv s + Gu s)) -
            (b - 1) * (s ^ b * deriv u s * deriv v s) := by ring
        _ = (b + 1) * (s ^ b * (Fv s + Gu s)) - (b - 1) * (s ^ b * deriv u s * deriv v s) := by
            rw [hode_u, hode_v, hpow1, hpow2]
            ring
    convert h1.add h2 using 1
    exact hrel.symm
  have hint_dudv : IntervalIntegrable (fun s ↦ s ^ b * deriv u s * deriv v s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul
      hdu_diff.continuous.continuousOn).mul hdv_diff.continuous.continuousOn
  have hint_FG : IntervalIntegrable (fun s ↦ s ^ b * (Fv s + Gu s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact ((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul
      (hFv_cont.add hGu_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hΨ_cont hΨ_deriv
    ((hint_FG.const_mul (b + 1)).sub (hint_dudv.const_mul (b - 1)))
  rw [intervalIntegral.integral_sub (hint_FG.const_mul (b + 1)) (hint_dudv.const_mul (b - 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hΨ0 : Ψ 0 = 0 := by
    dsimp [Ψ]
    rw [Real.zero_rpow hb1.ne', zero_mul, zero_mul, zero_add]
  dsimp [Ψ, Fv, Gu] at hftc hΨ0
  linarith

/-- **Theorem (`no_positive_ode_system_solution`, Section 4 Case 2, line 920)**:
For $n \ge 3$, $b > 1$, and non-trivial admissible nonlinearities $f, g$, the coupled 1D
anisotropic ODE system (4.10)–(4.11) (`\eqref{o1}`, `\eqref{o2}`) has no positive $C^2$ solution
$(u, v)$.

*Source correspondence*: Section 4 Case 2, lines 834–920 of `arXiv:2107.03902v2`. -/
theorem no_positive_ode_system_solution (hn : 3 ≤ n) (hb : 1 < b)
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    (hf_ne : ∃ t₀ ≥ 0, f t₀ ≠ 0) (hg_ne : ∃ t₀ ≥ 0, g t₀ ≠ 0) :
    ¬ ∃ u v : ℝ → ℝ, IsAnisotropicODESystemSolution b f g u v := by
  rintro ⟨u, v, huv⟩
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hf_pos : ∀ s > 0, 0 < f s := by
    rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb0 hf with h0 | hpos
    · rcases hf_ne with ⟨t₀, ht₀, hne⟩
      exact False.elim (hne (h0 t₀ ht₀))
    · exact hpos
  obtain ⟨C, hC, hdecay⟩ := ode_system_decay_bounds hn hb hf hg hf_ne hg_ne huv
  have huv' := huv
  rw [isAnisotropicODESystemSolution_iff] at huv'
  have hf_cont := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hg_cont := ((isAdmissibleNonlinearity_iff n b g).mp hg).1
  have hu_diff : Differentiable ℝ u := differentiable_of_contDiff_two huv'.1
  have hv_diff : Differentiable ℝ v := differentiable_of_contDiff_two huv'.2.1
  have hdu_diff : Differentiable ℝ (deriv u) := differentiable_deriv_of_contDiff_two huv'.1
  have hdv_diff : Differentiable ℝ (deriv v) := differentiable_deriv_of_contDiff_two huv'.2.1
  -- Step 1: Uniform upper bound on the nonlinear integrals I(t)
  let J : ℝ → ℝ := fun s ↦ s ^ b * (f (v s) * v s + g (u s) * u s)
  have hJ_cont : ContinuousOn J (Ici 0) := by
    have hcomp_f : ContinuousOn (fun s ↦ f (v s)) (Ici 0) :=
      hf_cont.comp hv_diff.continuous.continuousOn fun s hs ↦ (huv'.2.2.1 s hs).2.le
    have hcomp_g : ContinuousOn (fun s ↦ g (u s)) (Ici 0) :=
      hg_cont.comp hu_diff.continuous.continuousOn fun s hs ↦ (huv'.2.2.1 s hs).1.le
    exact (continuousOn_rpow_Ici_zero hb0.le).mul
      ((hcomp_f.mul hv_diff.continuous.continuousOn).add
        (hcomp_g.mul hu_diff.continuous.continuousOn))
  have hJ_nonneg : ∀ s ≥ 0, 0 ≤ J s := by
    intro s hs
    dsimp [J]
    have h1 : 0 ≤ f (v s) * v s := mul_nonneg
      (remark_1_1_nonneg hn hb0 hf (huv'.2.2.1 s hs).2.le) (huv'.2.2.1 s hs).2.le
    have h2 : 0 ≤ g (u s) * u s := mul_nonneg
      (remark_1_1_nonneg hn hb0 hg (huv'.2.2.1 s hs).1.le) (huv'.2.2.1 s hs).1.le
    exact mul_nonneg (Real.rpow_nonneg hs b) (add_nonneg h1 h2)
  have hdudv_cont : ContinuousOn (fun s ↦ s ^ b * deriv u s * deriv v s) (Ici 0) :=
    ((continuousOn_rpow_Ici_zero hb0.le).mul hdu_diff.continuous.continuousOn).mul
      hdv_diff.continuous.continuousOn
  have hdudv_decay : ∀ s ≥ 1, s ^ b * deriv u s * deriv v s ≤ C ^ 2 * s ^ (-2 : ℝ) := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hd := hdecay s hs_pos
    have hds := deriv_nonpos_of_isAnisotropicODESystemSolution hn hb hf hg huv hs_pos.le
    have hprod : deriv u s * deriv v s = |deriv u s| * |deriv v s| := by
      rw [abs_of_nonpos hds.1, abs_of_nonpos hds.2, neg_mul_neg]
    calc s ^ b * deriv u s * deriv v s
        = s ^ b * (|deriv u s| * |deriv v s|) := by rw [← hprod]; ring
      _ ≤ s ^ b * ((C * s ^ (-(((n : ℝ) + b) / 2))) * (C * s ^ (-(((n : ℝ) + b) / 2)))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hs_pos _).le
          exact mul_le_mul hd.2.2.1 hd.2.2.2 (abs_nonneg _) (by positivity)
      _ = C ^ 2 * (s ^ b * (s ^ (-(((n : ℝ) + b) / 2)) * s ^ (-(((n : ℝ) + b) / 2)))) := by ring
      _ = C ^ 2 * s ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
          congr 2
          ring
      _ ≤ C ^ 2 * s ^ (-2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
          exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have hbd_prod : ∀ t ≥ 1,
      -(t ^ b * (deriv u t * v t + u t * deriv v t)) ≤ 2 * C ^ 2 * t ^ (-1 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hd := hdecay t ht_pos
    have hds := deriv_nonpos_of_isAnisotropicODESystemSolution hn hb hf hg huv ht_pos.le
    have h1 : t ^ b * (-deriv u t * v t) ≤ C ^ 2 * t ^ (-1 : ℝ) := by
      have habs : -deriv u t = |deriv u t| := (abs_of_nonpos hds.1).symm
      calc t ^ b * (-deriv u t * v t)
          = t ^ b * (|deriv u t| * v t) := by rw [habs]
        _ ≤ t ^ b * ((C * t ^ (-(((n : ℝ) + b) / 2))) *
              (C * t ^ (-(((n : ℝ) + b - 2) / 2)))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos ht_pos _).le
            exact mul_le_mul hd.2.2.1 hd.2.1 (huv'.2.2.1 t ht_pos.le).2.le (by positivity)
        _ = C ^ 2 * (t ^ b * (t ^ (-(((n : ℝ) + b) / 2)) *
              t ^ (-(((n : ℝ) + b - 2) / 2)))) := by ring
        _ = C ^ 2 * t ^ (1 - (n : ℝ)) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 2
            ring
        _ ≤ C ^ 2 * t ^ (-1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
            exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have h2 : t ^ b * (u t * (-deriv v t)) ≤ C ^ 2 * t ^ (-1 : ℝ) := by
      have habs : -deriv v t = |deriv v t| := (abs_of_nonpos hds.2).symm
      calc t ^ b * (u t * (-deriv v t))
          = t ^ b * (u t * |deriv v t|) := by rw [habs]
        _ ≤ t ^ b * ((C * t ^ (-(((n : ℝ) + b - 2) / 2))) *
              (C * t ^ (-(((n : ℝ) + b) / 2)))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos ht_pos _).le
            exact mul_le_mul hd.1 hd.2.2.2 (abs_nonneg _) (by positivity)
        _ = C ^ 2 * (t ^ b * (t ^ (-(((n : ℝ) + b - 2) / 2)) *
              t ^ (-(((n : ℝ) + b) / 2)))) := by ring
        _ = C ^ 2 * t ^ (1 - (n : ℝ)) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 2
            ring
        _ ≤ C ^ 2 * t ^ (-1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
            exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    linarith
  let M₀ : ℝ := 2 * (∫ s in (0 : ℝ)..1, s ^ b * deriv u s * deriv v s) + 4 * C ^ 2
  have hJ_int_le : ∀ t ≥ 1, (∫ s in (0 : ℝ)..t, J s) ≤ M₀ := by
    intro t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hpoh := ode_system_pohozaev_identities hb hf hg huv ht0
    have hint_f : IntervalIntegrable (fun s ↦ s ^ b * f (v s) * v s) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht0
      have hcomp : ContinuousOn (fun s ↦ f (v s)) (Icc 0 t) :=
        hf_cont.comp hv_diff.continuous.continuousOn fun s hs ↦ (huv'.2.2.1 s hs.1).2.le
      exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul hcomp).mul
        hv_diff.continuous.continuousOn
    have hint_g : IntervalIntegrable (fun s ↦ s ^ b * g (u s) * u s) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht0
      have hcomp : ContinuousOn (fun s ↦ g (u s)) (Icc 0 t) :=
        hg_cont.comp hu_diff.continuous.continuousOn fun s hs ↦ (huv'.2.2.1 s hs.1).1.le
      exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul hcomp).mul
        hu_diff.continuous.continuousOn
    have hJ_split : (∫ s in (0 : ℝ)..t, J s) =
        (∫ s in (0 : ℝ)..t, s ^ b * f (v s) * v s) +
        (∫ s in (0 : ℝ)..t, s ^ b * g (u s) * u s) := by
      rw [← intervalIntegral.integral_add hint_f hint_g]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [J]
      ring
    have hdudv_split : (∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s) =
        (∫ s in (0 : ℝ)..1, s ^ b * deriv u s * deriv v s) +
        (∫ s in (1 : ℝ)..t, s ^ b * deriv u s * deriv v s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hdudv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one)
        ((hdudv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
          |>.intervalIntegrable_of_Icc ht)).symm
    have htail_le : (∫ s in (1 : ℝ)..t, s ^ b * deriv u s * deriv v s) ≤ C ^ 2 := by
      have hint_lhs : IntervalIntegrable (fun s ↦ s ^ b * deriv u s * deriv v s) volume 1 t :=
        (hdudv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
          |>.intervalIntegrable_of_Icc ht
      have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ C ^ 2 * s ^ (-2 : ℝ)) volume 1 t := by
        apply ContinuousOn.intervalIntegrable_of_Icc ht
        refine continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl ?_)
        exact (zero_lt_one.trans_le hs.1).ne'
      have hmono := intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦
        hdudv_decay s hs.1
      have hprim_cont : ContinuousOn (fun s : ℝ ↦ -C ^ 2 * s⁻¹) (Icc 1 t) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun s hs ↦ (zero_lt_one.trans_le hs.1).ne')
      have hprim_deriv : ∀ s ∈ Ioo 1 t,
          HasDerivAt (fun x : ℝ ↦ -C ^ 2 * x⁻¹) (C ^ 2 * s ^ (-2 : ℝ)) s := by
        intro s hs
        have hs_pos : 0 < s := zero_lt_one.trans hs.1
        have h1 := (hasDerivAt_inv hs_pos.ne').const_mul (-C ^ 2)
        convert h1 using 1
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hprim_cont
        hprim_deriv hint_rhs
      have hinv_nn : 0 ≤ C ^ 2 * t⁻¹ := by positivity
      have hinv1 : (1 : ℝ)⁻¹ = 1 := inv_one
      linarith
    have hbd_le : -(t ^ b * (deriv u t * v t + u t * deriv v t)) ≤ 2 * C ^ 2 := by
      have h1 := hbd_prod t ht
      have ht_inv : t ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]
        exact inv_le_one_of_one_le₀ ht
      have h2 : 2 * C ^ 2 * t ^ (-1 : ℝ) ≤ 2 * C ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left ht_inv (by positivity)
      linarith
    dsimp [M₀]
    linarith [hpoh.1, hpoh.2, hJ_split, hdudv_split, htail_le, hbd_le]
  -- Step 2: Positivity of I₁ = ∫_0^1 J(s) ds > 0
  let I₁ : ℝ := ∫ s in (0 : ℝ)..1, J s
  have hI₁_pos : 0 < I₁ := by
    have hint_01 : IntervalIntegrable J volume 0 1 :=
      (hJ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one
    have hint_12 : IntervalIntegrable J volume 0 (1 / 2) :=
      (hJ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by norm_num)
    have hint_21 : IntervalIntegrable J volume (1 / 2) 1 :=
      (hJ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))
        |>.intervalIntegrable_of_Icc (by norm_num)
    have hsplit : I₁ = (∫ s in (0 : ℝ)..(1 / 2), J s) + (∫ s in (1 / 2 : ℝ)..1, J s) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_12 hint_21).symm
    have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2), J s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦ hJ_nonneg s hs.1
    have hanti := antitoneOn_of_isAnisotropicODESystemSolution hn hb hf hg huv
    have hv1_pos : 0 < v 1 := (huv'.2.2.1 1 zero_le_one).2
    let δ : ℝ := (1 / 2 : ℝ) ^ b * (f (v 1) * v 1)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (mul_pos (hf_pos (v 1) hv1_pos) hv1_pos)
    have h2_ge : (1 / 2 : ℝ) * δ ≤ ∫ s in (1 / 2 : ℝ)..1, J s := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint_21
        fun s hs ↦ by
          dsimp [J, δ]
          have hs_pos : 0 < s := by linarith [hs.1]
          have hv_ge : v 1 ≤ v s := hanti.2 hs_pos.le zero_le_one hs.2
          have hvs_pos : 0 < v s := hv1_pos.trans_le hv_ge
          have hf_ge : f (v 1) ≤ f (v s) :=
            ((isAdmissibleNonlinearity_iff n b f).mp hf).2.1 hv1_pos.le hvs_pos.le hv_ge
          have hpow_ge : (1 / 2 : ℝ) ^ b ≤ s ^ b :=
            Real.rpow_le_rpow (by norm_num) hs.1 hb0.le
          have hfv_ge : f (v 1) * v 1 ≤ f (v s) * v s :=
            mul_le_mul hf_ge hv_ge hv1_pos.le (hf_pos (v s) hvs_pos).le
          have hgu_nn : 0 ≤ g (u s) * u s := mul_nonneg
            (remark_1_1_nonneg hn hb0 hg (huv'.2.2.1 s hs_pos.le).1.le)
            (huv'.2.2.1 s hs_pos.le).1.le
          have hsum_ge : f (v 1) * v 1 ≤ f (v s) * v s + g (u s) * u s := by linarith
          have hfv_nn : 0 ≤ f (v s) * v s + g (u s) * u s :=
            add_nonneg (mul_nonneg (hf_pos (v s) hvs_pos).le hvs_pos.le) hgu_nn
          exact mul_le_mul hpow_ge hsum_ge
            (mul_nonneg (hf_pos (v 1) hv1_pos).le hv1_pos.le)
            (Real.rpow_pos_of_pos hs_pos _).le
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) hδ_pos]
  -- Step 3: Lower bound from the coupled Rellich identity
  let κ : ℝ := (b + 1) / (critExp n b + 1) - (b - 1) / 2
  have hκ_pos : 0 < κ := by
    have hτ1 : critExp n b + 1 = 2 * ((n : ℝ) + b) / ((n : ℝ) + b - 2) :=
      critExp_add_one hn hb0
    have hnb : 0 < (n : ℝ) + b := by linarith
    have hnb2 : 0 < (n : ℝ) + b - 2 := by linarith
    have hκ_eq : κ = ((n : ℝ) - 1) / ((n : ℝ) + b) := by
      dsimp [κ]
      rw [hτ1]
      field_simp [hnb.ne', hnb2.ne']
      ring
    rw [hκ_eq]
    exact div_pos (by linarith) hnb
  have hrellich_ineq : ∀ t ≥ 1,
      κ * I₁ ≤ t ^ (b + 1) * deriv u t * deriv v t +
        t ^ (b + 1) * (primitiveNonlinearity f (v t) + primitiveNonlinearity g (u t)) := by
    intro t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hrel := ode_system_rellich_identity hb hf hg huv ht0
    have hpoh := ode_system_pohozaev_identities hb hf hg huv ht0
    have hint_J01 : IntervalIntegrable J volume 0 1 :=
      (hJ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one
    have hint_J1t : IntervalIntegrable J volume 1 t :=
      (hJ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
        |>.intervalIntegrable_of_Icc ht
    have hint_J0t : IntervalIntegrable J volume 0 t :=
      (hJ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0
    have hI₁_le_It : I₁ ≤ ∫ s in (0 : ℝ)..t, J s := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_J01 hint_J1t).symm
      have hnn : 0 ≤ ∫ s in (1 : ℝ)..t, J s :=
        intervalIntegral.integral_nonneg ht fun s hs ↦
          hJ_nonneg s (zero_le_one.trans hs.1)
      dsimp [I₁]
      linarith
    have hint_f : IntervalIntegrable (fun s ↦ s ^ b * f (v s) * v s) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht0
      have hcomp : ContinuousOn (fun s ↦ f (v s)) (Icc 0 t) :=
        hf_cont.comp hv_diff.continuous.continuousOn fun s hs ↦ (huv'.2.2.1 s hs.1).2.le
      exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul hcomp).mul
        hv_diff.continuous.continuousOn
    have hint_g : IntervalIntegrable (fun s ↦ s ^ b * g (u s) * u s) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht0
      have hcomp : ContinuousOn (fun s ↦ g (u s)) (Icc 0 t) :=
        hg_cont.comp hu_diff.continuous.continuousOn fun s hs ↦ (huv'.2.2.1 s hs.1).1.le
      exact (((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul hcomp).mul
        hu_diff.continuous.continuousOn
    have hJ_split : (∫ s in (0 : ℝ)..t, J s) =
        (∫ s in (0 : ℝ)..t, s ^ b * f (v s) * v s) +
        (∫ s in (0 : ℝ)..t, s ^ b * g (u s) * u s) := by
      rw [← intervalIntegral.integral_add hint_f hint_g]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [J]
      ring
    have hFv_cont : ContinuousOn (fun s ↦ primitiveNonlinearity f (v s)) (Icc 0 t) :=
      fun s hs ↦ ((hasDerivAt_primitiveNonlinearity hf_cont (huv'.2.2.1 s hs.1).2).comp s
        hv_diff.differentiableAt.hasDerivAt).differentiableAt.continuousAt.continuousWithinAt
    have hGu_cont : ContinuousOn (fun s ↦ primitiveNonlinearity g (u s)) (Icc 0 t) :=
      fun s hs ↦ ((hasDerivAt_primitiveNonlinearity hg_cont (huv'.2.2.1 s hs.1).1).comp s
        hu_diff.differentiableAt.hasDerivAt).differentiableAt.continuousAt.continuousWithinAt
    have hint_FG : IntervalIntegrable
        (fun s ↦ s ^ b * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s)))
        volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht0
      exact ((continuousOn_rpow_Ici_zero hb0.le).mono Icc_subset_Ici_self).mul
        (hFv_cont.add hGu_cont)
    have hFG_ge : 1 / (critExp n b + 1) * (∫ s in (0 : ℝ)..t, J s) ≤
        ∫ s in (0 : ℝ)..t,
          s ^ b * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht0
        (hint_J0t.const_mul (1 / (critExp n b + 1))) hint_FG fun s hs ↦ ?_
      have hbf := (primitiveNonlinearity_bounds hn hb0 hf (huv'.2.2.1 s hs.1).2.le).1
      have hbg := (primitiveNonlinearity_bounds hn hb0 hg (huv'.2.2.1 s hs.1).1.le).1
      have hsum : 1 / (critExp n b + 1) * (f (v s) * v s + g (u s) * u s) ≤
          primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s) := by linarith
      calc 1 / (critExp n b + 1) * J s
          = s ^ b * (1 / (critExp n b + 1) * (f (v s) * v s + g (u s) * u s)) := by
            dsimp [J]; ring
        _ ≤ s ^ b * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s)) :=
            mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hs.1 b)
    have hds := deriv_nonpos_of_isAnisotropicODESystemSolution hn hb hf hg huv ht0
    have hbd_nonpos : t ^ b * deriv u t * v t + t ^ b * u t * deriv v t ≤ 0 := by
      have h1 : t ^ b * deriv u t * v t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht0 b) hds.1)
          (huv'.2.2.1 t ht0).2.le
      have h2 : t ^ b * u t * deriv v t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.rpow_nonneg ht0 b) (huv'.2.2.1 t ht0).1.le) hds.2
      linarith
    have hdudv_le : (∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s) ≤
        (1 / 2) * (∫ s in (0 : ℝ)..t, J s) := by
      linarith [hpoh.1, hpoh.2, hJ_split, hbd_nonpos]
    have hmul1 : (b - 1) * (∫ s in (0 : ℝ)..t, s ^ b * deriv u s * deriv v s) ≤
        ((b - 1) / 2) * (∫ s in (0 : ℝ)..t, J s) := by
      have h := mul_le_mul_of_nonneg_left hdudv_le (sub_pos.mpr hb).le
      have h_eq : (b - 1) * ((1 / 2) * (∫ s in (0 : ℝ)..t, J s)) =
          ((b - 1) / 2) * (∫ s in (0 : ℝ)..t, J s) := by ring
      linarith
    have hmul2 : ((b + 1) / (critExp n b + 1)) * (∫ s in (0 : ℝ)..t, J s) ≤
        (b + 1) * (∫ s in (0 : ℝ)..t,
          s ^ b * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s))) := by
      have h := mul_le_mul_of_nonneg_left hFG_ge (by positivity : 0 ≤ b + 1)
      have h_eq : (b + 1) * (1 / (critExp n b + 1) * (∫ s in (0 : ℝ)..t, J s)) =
          ((b + 1) / (critExp n b + 1)) * (∫ s in (0 : ℝ)..t, J s) := by ring
      linarith
    have hκIt : κ * I₁ ≤ κ * (∫ s in (0 : ℝ)..t, J s) :=
      mul_le_mul_of_nonneg_left hI₁_le_It hκ_pos.le
    have hκ_expand : κ * (∫ s in (0 : ℝ)..t, J s) =
        ((b + 1) / (critExp n b + 1)) * (∫ s in (0 : ℝ)..t, J s) -
          ((b - 1) / 2) * (∫ s in (0 : ℝ)..t, J s) := by
      dsimp [κ]
      ring
    linarith
  -- Step 4: Choose T >= 1 so that t^(b+1) u'(t) v'(t) <= κ I₁ / 3 for t >= T
  let ε : ℝ := κ * I₁ / 3
  have hε_pos : 0 < ε := by positivity
  let T : ℝ := max 1 (C ^ 2 / ε + 1)
  have hT_ge_one : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge_one
  have hdudv_small : ∀ t ≥ T, t ^ (b + 1) * deriv u t * deriv v t ≤ ε := by
    intro t ht
    have ht1 : 1 ≤ t := hT_ge_one.trans ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have h1 := hdudv_decay t ht1
    have hpow : t ^ (b + 1) = t * t ^ b := by
      rw [Real.rpow_add_one ht_pos.ne' b, mul_comm]
    have h2 : t ^ (b + 1) * deriv u t * deriv v t ≤ C ^ 2 * t⁻¹ := by
      calc t ^ (b + 1) * deriv u t * deriv v t
          = t * (t ^ b * deriv u t * deriv v t) := by rw [hpow]; ring
        _ ≤ t * (C ^ 2 * t ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h1 ht_pos.le
        _ = C ^ 2 * (t ^ (1 : ℝ) * t ^ (-2 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = C ^ 2 * t⁻¹ := by
            rw [← Real.rpow_add ht_pos, show (1 : ℝ) + (-2 : ℝ) = -1 by ring,
              Real.rpow_neg_one]
    have hT_gt : C ^ 2 / ε < t := by
      have : C ^ 2 / ε + 1 ≤ T := le_max_right _ _
      linarith
    have h3 : C ^ 2 * t⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht_pos]
      have := (div_lt_iff₀ hε_pos).mp hT_gt
      linarith
    exact h2.trans h3
  have hJ_ge_inv : ∀ s ≥ T, (2 * ε) * s⁻¹ ≤ J s := by
    intro s hs
    have hs1 : 1 ≤ s := hT_ge_one.trans hs
    have hs_pos : 0 < s := zero_lt_one.trans_le hs1
    have hrel_s := hrellich_ineq s hs1
    have hsmall_s := hdudv_small s hs
    have hFG_low : 2 * ε ≤
        s ^ (b + 1) * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s)) := by
      dsimp [ε] at hsmall_s ⊢
      linarith
    have hbf := (primitiveNonlinearity_bounds hn hb0 hf (huv'.2.2.1 s hs_pos.le).2.le).2
    have hbg := (primitiveNonlinearity_bounds hn hb0 hg (huv'.2.2.1 s hs_pos.le).1.le).2
    have hpow : s ^ (b + 1) = s * s ^ b := by
      rw [Real.rpow_add_one hs_pos.ne' b, mul_comm]
    have hsJ : 2 * ε ≤ s * J s := by
      calc 2 * ε
          ≤ s ^ (b + 1) * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s)) :=
            hFG_low
        _ = s * (s ^ b * (primitiveNonlinearity f (v s) + primitiveNonlinearity g (u s))) := by
            rw [hpow]; ring
        _ ≤ s * J s := by
            apply mul_le_mul_of_nonneg_left _ hs_pos.le
            dsimp [J]
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hs_pos b).le
    rw [← div_eq_mul_inv, div_le_iff₀ hs_pos]
    linarith
  let M₁ : ℝ := max M₀ 0 + 1
  have hM₁_pos : 0 < M₁ := by
    have h0 : 0 ≤ max M₀ 0 := le_max_right M₀ 0
    dsimp [M₁]
    linarith
  let T₁ : ℝ := T * Real.exp (M₁ / (2 * ε))
  have hexp_ge : 1 ≤ Real.exp (M₁ / (2 * ε)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hT₁_ge_T : T ≤ T₁ := le_mul_of_one_le_right hT_pos.le hexp_ge
  have hT₁_ge_one : 1 ≤ T₁ := hT_ge_one.trans hT₁_ge_T
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_ge_one
  have hint_J0T : IntervalIntegrable J volume 0 T :=
    (hJ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT_pos.le
  have hint_JTT₁ : IntervalIntegrable J volume T T₁ :=
    (hJ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_pos.le)))
      |>.intervalIntegrable_of_Icc hT₁_ge_T
  have hint_inv : IntervalIntegrable (fun s : ℝ ↦ (2 * ε) * s⁻¹) volume T T₁ := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT₁_ge_T
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun s hs ↦ (hT_pos.trans_le hs.1).ne')
  have hmono_log := intervalIntegral.integral_mono_on hT₁_ge_T hint_inv hint_JTT₁
    fun s hs ↦ hJ_ge_inv s hs.1
  have hlog_cont : ContinuousOn (fun s : ℝ ↦ (2 * ε) * Real.log s) (Icc T T₁) :=
    continuousOn_const.mul (Real.continuousOn_log.mono fun s hs ↦ (hT_pos.trans_le hs.1).ne')
  have hlog_deriv : ∀ s ∈ Ioo T T₁,
      HasDerivAt (fun x : ℝ ↦ (2 * ε) * Real.log x) ((2 * ε) * s⁻¹) s :=
    fun s hs ↦ (Real.hasDerivAt_log (hT_pos.trans hs.1).ne').const_mul (2 * ε)
  have hftc_log := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₁_ge_T hlog_cont
    hlog_deriv hint_inv
  have hlog_eval : (2 * ε) * Real.log T₁ - (2 * ε) * Real.log T = M₁ := by
    dsimp [T₁]
    rw [Real.log_mul hT_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h2ε : 2 * ε ≠ 0 := by positivity
    field_simp [h2ε]
    ring
  have hJ0T_nn : 0 ≤ ∫ s in (0 : ℝ)..T, J s :=
    intervalIntegral.integral_nonneg hT_pos.le fun s hs ↦ hJ_nonneg s hs.1
  have hsplit_T₁ : (∫ s in (0 : ℝ)..T₁, J s) =
      (∫ s in (0 : ℝ)..T, J s) + (∫ s in T..T₁, J s) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_J0T hint_JTT₁).symm
  have hupper_T₁ := hJ_int_le T₁ hT₁_ge_one
  have hM₀_le : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
  dsimp [M₁] at hlog_eval
  linarith

end Papers.arxiv_2107_03902
