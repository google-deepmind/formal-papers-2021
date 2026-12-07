module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Yahya H. Ezzeldin,
   Christina Fragouli, "On optimal relay placement in directional networks", arXiv:2102.01174
   (v1), https://arxiv.org/abs/2102.01174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_01174.Model
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Optimal Schedule Properties, Path-Based LP Duality, and Reduction to P4

Formalizes Section IV.A Step 3 (Lemma 2 and the equivalence between LP P3 and LP P4),
Remark 2 (optimality of routing for `1 / 3 ≤ β < 1 / 2`), and Appendix B (primal path LP P6,
dual LP D1, weak duality, KKT optimality, direct-link rerouting, and the analytic optimality
condition) of Dogan, Ezzeldin, and Fragouli, *On optimal relay placement in directional
networks* (`arXiv:2102.01174v2`), proved under standard Lean axioms.

## Main definitions
- `IsFeasibleP6`, `objP6`: primal path-activation LP P6 for symmetric topologies with
  `ℓ₃ < ℓ₁`.
- `IsFeasibleD1`, `objD1`: dual LP D1 of P6.

## Main results
- `weak_duality_P6_D1`, `kkt_optimal_P6`: weak duality and KKT optimality of the zero
  direct-path solution for P6/D1.
- `eq50_optimality_cond`: analytic verification of the dual feasibility inequality under
  `3 ^ a < γ / d ^ a` and `0 < β < 1 / 3`.
- `reroute_direct_link_of_ell1_le_ell3`: direct-link rerouting for `ℓ₁ ≤ ℓ₃` in LP P1.
- `remark2_routing_optimal`: optimality of the line-network routing schedule for
  `1 / 3 ≤ β < 1 / 2`.
- `approxCapP3_symm_lt_third`: exact closed-form capacity of symmetric topologies for
  `0 < β < 1 / 3`.
- `lemma2_properties`: existence of an optimal symmetric zero-direct-link P3 schedule for
  `0 < β < 1 / 2`.
- `approxCapP3_symm_eq_approxCapP4`: exact equivalence of LP P3 and LP P4 on symmetric
  topologies.
-/

public section

namespace Papers.arxiv_2102_01174

/-! ### 1. Primal Path LP P6 and Dual LP D1 -/

/-- Primal feasibility of path activation fractions `(x₁, x₂, x₄)` in the symmetric path LP. -/
def IsFeasibleP6 (ℓ₁ ℓ₂ ℓ₃ x₁ x₂ x₄ : ℝ) : Prop :=
  x₁ + x₂ * (ℓ₂ / ℓ₁ + 1) + x₄ * (ℓ₃ / ℓ₁) ≤ 1 ∧
  x₂ + x₄ ≤ 1 ∧
  0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₄

lemma isFeasibleP6_iff (ℓ₁ ℓ₂ ℓ₃ x₁ x₂ x₄ : ℝ) :
    IsFeasibleP6 ℓ₁ ℓ₂ ℓ₃ x₁ x₂ x₄ ↔
      x₁ + x₂ * (ℓ₂ / ℓ₁ + 1) + x₄ * (ℓ₃ / ℓ₁) ≤ 1 ∧
      x₂ + x₄ ≤ 1 ∧
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₄ := Iff.rfl

/-- Objective value of the symmetric path LP. -/
def objP6 (ℓ₂ ℓ₃ ℓ₄ x₁ x₂ x₄ : ℝ) : ℝ :=
  x₁ * ℓ₄ + 2 * x₂ * ℓ₂ + x₄ * ℓ₃

lemma objP6_def (ℓ₂ ℓ₃ ℓ₄ x₁ x₂ x₄ : ℝ) :
    objP6 ℓ₂ ℓ₃ ℓ₄ x₁ x₂ x₄ = x₁ * ℓ₄ + 2 * x₂ * ℓ₂ + x₄ * ℓ₃ := by rfl

/-- Dual feasibility of multipliers `(v₁, v₂, s₁, s₂, s₃)` for the symmetric path LP. -/
def IsFeasibleD1 (ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₁ v₂ s₁ s₂ s₃ : ℝ) : Prop :=
  -ℓ₄ + v₁ - s₁ = 0 ∧
  -2 * ℓ₂ + v₁ * ℓ₂ / ℓ₁ + v₁ + v₂ - s₂ = 0 ∧
  -ℓ₃ + v₁ * ℓ₃ / ℓ₁ + v₂ - s₃ = 0 ∧
  0 ≤ v₁ ∧ 0 ≤ v₂ ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₃

lemma isFeasibleD1_iff (ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₁ v₂ s₁ s₂ s₃ : ℝ) :
    IsFeasibleD1 ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₁ v₂ s₁ s₂ s₃ ↔
      -ℓ₄ + v₁ - s₁ = 0 ∧
      -2 * ℓ₂ + v₁ * ℓ₂ / ℓ₁ + v₁ + v₂ - s₂ = 0 ∧
      -ℓ₃ + v₁ * ℓ₃ / ℓ₁ + v₂ - s₃ = 0 ∧
      0 ≤ v₁ ∧ 0 ≤ v₂ ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₃ := Iff.rfl

/-- Objective value of the dual symmetric path LP. -/
def objD1 (v₁ v₂ : ℝ) : ℝ := v₁ + v₂

lemma objD1_def (v₁ v₂ : ℝ) : objD1 v₁ v₂ = v₁ + v₂ := by rfl

/-- Weak duality between the primal path LP and its dual. -/
theorem weak_duality_P6_D1 {ℓ₁ ℓ₂ ℓ₃ ℓ₄ x₁ x₂ x₄ v₁ v₂ s₁ s₂ s₃ : ℝ}
    (hP : IsFeasibleP6 ℓ₁ ℓ₂ ℓ₃ x₁ x₂ x₄)
    (hD : IsFeasibleD1 ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₁ v₂ s₁ s₂ s₃) :
    objP6 ℓ₂ ℓ₃ ℓ₄ x₁ x₂ x₄ ≤ objD1 v₁ v₂ := by
  rw [isFeasibleP6_iff] at hP
  rw [isFeasibleD1_iff] at hD
  rw [objP6_def, objD1_def]
  rcases hP with ⟨hP1, hP2, hx₁, hx₂, hx₄⟩
  rcases hD with ⟨hD1, hD2, hD3, hv₁, hv₂, hs₁, hs₂, hs₃⟩
  have hident :
      x₁ * ℓ₄ + 2 * x₂ * ℓ₂ + x₄ * ℓ₃ =
        v₁ * (x₁ + x₂ * (ℓ₂ / ℓ₁ + 1) + x₄ * (ℓ₃ / ℓ₁)) +
        v₂ * (x₂ + x₄) - (s₁ * x₁ + s₂ * x₂ + s₃ * x₄) := by
    have h0 :
        (x₁ * ℓ₄ + 2 * x₂ * ℓ₂ + x₄ * ℓ₃) -
          (v₁ * (x₁ + x₂ * (ℓ₂ / ℓ₁ + 1) + x₄ * (ℓ₃ / ℓ₁)) +
            v₂ * (x₂ + x₄) - (s₁ * x₁ + s₂ * x₂ + s₃ * x₄)) =
        -x₁ * (-ℓ₄ + v₁ - s₁) -
          x₂ * (-2 * ℓ₂ + v₁ * ℓ₂ / ℓ₁ + v₁ + v₂ - s₂) -
          x₄ * (-ℓ₃ + v₁ * ℓ₃ / ℓ₁ + v₂ - s₃) := by ring
    rw [hD1, hD2, hD3] at h0
    linarith
  rw [hident]
  nlinarith

/-- KKT optimality for the symmetric path LP: under the dual feasibility bound on `ℓ₄`,
the zero direct-path point `(0, (ℓ₁ - ℓ₃)/(ℓ₁ + ℓ₂ - ℓ₃), ℓ₂/(ℓ₁ + ℓ₂ - ℓ₃))` is primal
feasible, admits a matching dual feasible point satisfying complementary slackness, and
maximizes the primal objective. -/
theorem kkt_optimal_P6 {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ}
    (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (hℓ₄ : 0 ≤ ℓ₄)
    (h21 : ℓ₂ < ℓ₁) (h31 : ℓ₃ < ℓ₁) (hDpos : 0 < ℓ₁ + ℓ₂ - ℓ₃)
    (hcond : ℓ₄ ≤ ℓ₁ * (2 * ℓ₂ - ℓ₃) / (ℓ₁ + ℓ₂ - ℓ₃)) :
    let D := ℓ₁ + ℓ₂ - ℓ₃
    let x₂ := (ℓ₁ - ℓ₃) / D
    let x₄ := ℓ₂ / D
    let v₁ := ℓ₁ * (2 * ℓ₂ - ℓ₃) / D
    let v₂ := ℓ₃ * (ℓ₁ - ℓ₂) / D
    let s₁ := v₁ - ℓ₄
    IsFeasibleP6 ℓ₁ ℓ₂ ℓ₃ 0 x₂ x₄ ∧
    IsFeasibleD1 ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₁ v₂ s₁ 0 0 ∧
    v₁ * (0 + x₂ * (ℓ₂ / ℓ₁ + 1) + x₄ * (ℓ₃ / ℓ₁) - 1) = 0 ∧
    v₂ * (x₂ + x₄ - 1) = 0 ∧
    s₁ * 0 = 0 ∧
    objP6 ℓ₂ ℓ₃ ℓ₄ 0 x₂ x₄ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D ∧
    objD1 v₁ v₂ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D ∧
    (∀ x₁' x₂' x₄', IsFeasibleP6 ℓ₁ ℓ₂ ℓ₃ x₁' x₂' x₄' →
      objP6 ℓ₂ ℓ₃ ℓ₄ x₁' x₂' x₄' ≤ objP6 ℓ₂ ℓ₃ ℓ₄ 0 x₂ x₄) := by
  intro D x₂ x₄ v₁ v₂ s₁
  have hDne : D ≠ 0 := hDpos.ne'
  have hℓ₁ne : ℓ₁ ≠ 0 := hℓ₁.ne'
  have hcon1 : 0 + x₂ * (ℓ₂ / ℓ₁ + 1) + x₄ * (ℓ₃ / ℓ₁) = 1 := by
    simp only [x₂, x₄, D]
    field_simp
    ring
  have hcon2 : x₂ + x₄ = 1 := by
    simp only [x₂, x₄, D]
    field_simp
    ring
  have hP : IsFeasibleP6 ℓ₁ ℓ₂ ℓ₃ 0 x₂ x₄ := by
    rw [isFeasibleP6_iff]
    refine ⟨by linarith, by linarith, le_rfl, ?_, ?_⟩
    · exact div_nonneg (by linarith) hDpos.le
    · exact div_nonneg hℓ₂.le hDpos.le
  have hD : IsFeasibleD1 ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₁ v₂ s₁ 0 0 := by
    rw [isFeasibleD1_iff]
    refine ⟨by simp only [s₁]; ring, ?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl⟩
    · simp only [v₁, v₂, D]
      field_simp
      ring
    · simp only [v₁, v₂, D]
      field_simp
      ring
    · exact le_trans hℓ₄ hcond
    · exact div_nonneg (mul_nonneg hℓ₃.le (by linarith)) hDpos.le
    · simp only [s₁]; linarith
  have hobjP : objP6 ℓ₂ ℓ₃ ℓ₄ 0 x₂ x₄ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
    rw [objP6_def]
    simp only [x₂, x₄, D]
    field_simp
    ring
  have hobjD : objD1 v₁ v₂ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
    rw [objD1_def]
    simp only [v₁, v₂, D]
    field_simp
    ring
  refine ⟨hP, hD, ?_, ?_, mul_zero _, hobjP, hobjD, ?_⟩
  · rw [hcon1, sub_self, mul_zero]
  · rw [hcon2, sub_self, mul_zero]
  · intro x₁' x₂' x₄' hP'
    rw [hobjP, ← hobjD]
    exact weak_duality_P6_D1 hP' hD

/-! ### 2. Analytic Optimality Condition for `0 < β < 1 / 3` -/

private lemma linkCap_scale {γ a d c : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hc : 0 < c) :
    linkCap γ a (c * d) = linkCap γ a d - a * Real.logb 2 c := by
  rw [linkCap_def, linkCap_def, Real.logb, Real.logb, Real.logb]
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hca : 0 < c ^ a := Real.rpow_pos_of_pos hc a
  have hmul : (c * d) ^ a = c ^ a * d ^ a := Real.mul_rpow hc.le hd.le
  rw [hmul, ← div_div, Real.log_div (div_pos hγ hca).ne' hda.ne',
    Real.log_div hγ.ne' hca.ne', Real.log_div hγ.ne' hda.ne', Real.log_rpow hc]
  ring

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp

/-- Helper calculus inequality: `β * (-log β) ≤ (log 3) * (1 - 2 * β)` for `0 < β ≤ 1 / 3`. -/
private lemma mul_neg_log_le_log_three_mul {β : ℝ} (hβ0 : 0 < β) (hβ3 : β ≤ 1 / 3) :
    β * (-Real.log β) ≤ Real.log 3 * (1 - 2 * β) := by
  let h : ℝ → ℝ := fun x => Real.log 3 * (1 - 2 * x) + x * Real.log x
  have hderiv : ∀ x ∈ Set.Icc β (1 / 3),
      HasDerivAt h (-2 * Real.log 3 + (Real.log x + 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hβ0 hx.1
    have h1 : HasDerivAt (fun t : ℝ => Real.log 3 * (1 - 2 * t)) (-2 * Real.log 3) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (0 - 2 * 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)
      convert hlin.const_mul (Real.log 3) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hmul : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hxpos.ne')
      convert hmul using 1
      rw [one_mul, mul_inv_cancel₀ hxpos.ne']
    exact h1.fun_add h2
  have hcont : ContinuousOn h (Set.Icc β (1 / 3)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc β (1 / 3))) := fun x hx =>
    (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ x ∈ interior (Set.Icc β (1 / 3)), deriv h x ≤ 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc β (1 / 3) := interior_subset hx
    have hxpos : 0 < x := lt_of_lt_of_le hβ0 hxIcc.1
    rw [(hderiv x hxIcc).deriv]
    have hlogx : Real.log x ≤ -Real.log 3 := by
      calc Real.log x ≤ Real.log (1 / 3) := Real.log_le_log hxpos hxIcc.2
        _ = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith [log_three_gt_one]
  have hanti : AntitoneOn h (Set.Icc β (1 / 3)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc β (1 / 3)) hcont hdiff hnonpos
  have hle : h (1 / 3) ≤ h β := hanti ⟨le_rfl, hβ3⟩ ⟨hβ3, le_rfl⟩ hβ3
  have hthird : h (1 / 3) = 0 := by
    simp only [h]
    rw [one_div, Real.log_inv]
    ring
  rw [hthird] at hle
  simp only [h] at hle
  linarith

/-- Denominator positivity for the symmetric capacity formula on `0 < β < 1 / 3`. -/
theorem symmEll1_add_symmEll2_sub_symmEll3_pos {γ a d β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ0 : 0 < β) (hβ3 : β < 1 / 3) :
    0 < symmEll1 γ a d β + symmEll2 γ a d β - symmEll3 γ a d β := by
  have h1m : 0 < 1 - β := by linarith
  have h12 : 0 < 1 - 2 * β := by linarith
  rw [symmEll1_def, symmEll2_def, symmEll3_def,
    linkCap_scale hd hγ hβ0, linkCap_scale hd hγ h1m, linkCap_scale hd hγ h12]
  have hL : 0 < linkCap γ a d := linkCap_pos hγd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_lt : β * (1 - β) < 1 - 2 * β := by nlinarith
  have hlog_pos : 0 < Real.log (1 - 2 * β) - Real.log β - Real.log (1 - β) := by
    have hmul : Real.log (β * (1 - β)) = Real.log β + Real.log (1 - β) :=
      Real.log_mul hβ0.ne' h1m.ne'
    have hlt : Real.log (β * (1 - β)) < Real.log (1 - 2 * β) :=
      Real.log_lt_log (mul_pos hβ0 h1m) hprod_lt
    linarith
  have hdiff :
      -a * Real.logb 2 β - a * Real.logb 2 (1 - β) + a * Real.logb 2 (1 - 2 * β) =
        a * ((Real.log (1 - 2 * β) - Real.log β - Real.log (1 - β)) / Real.log 2) := by
    simp only [Real.logb]
    ring
  have hterm : 0 < a * ((Real.log (1 - 2 * β) - Real.log β - Real.log (1 - β)) / Real.log 2) :=
    mul_pos ha (div_pos hlog_pos hlog2)
  linarith

/-- Analytic verification of the dual feasibility inequality on `0 < β < 1 / 3` under the
high-SNR threshold `3 ^ a < γ / d ^ a`. -/
theorem eq50_optimality_cond {γ a d β : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hβ0 : 0 < β) (hβ3 : β < 1 / 3) :
    symmEll4 γ a d ≤
      symmEll1 γ a d β * (2 * symmEll2 γ a d β - symmEll3 γ a d β) /
        (symmEll1 γ a d β + symmEll2 γ a d β - symmEll3 γ a d β) := by
  have ha0 : 0 < a := by linarith
  have h3a_gt1 : (1 : ℝ) < 3 ^ a := Real.one_lt_rpow (by norm_num) ha0
  have hγd1 : 1 < γ / d ^ a := lt_trans h3a_gt1 hγd
  have hDpos : 0 < symmEll1 γ a d β + symmEll2 γ a d β - symmEll3 γ a d β :=
    symmEll1_add_symmEll2_sub_symmEll3_pos hd ha0 hγ hγd1 hβ0 hβ3
  rw [le_div_iff₀ hDpos]
  have h1m : 0 < 1 - β := by linarith
  have h12 : 0 < 1 - 2 * β := by linarith
  rw [symmEll1_def, symmEll2_def, symmEll3_def, symmEll4_def,
    linkCap_scale hd hγ hβ0, linkCap_scale hd hγ h1m, linkCap_scale hd hγ h12]
  set L := linkCap γ a d
  set u₁ := -a * Real.logb 2 β
  set u₂ := -a * Real.logb 2 (1 - β)
  set u₃ := -a * Real.logb 2 (1 - 2 * β)
  have hident :
      (L - a * Real.logb 2 β) * (2 * (L - a * Real.logb 2 (1 - β)) -
        (L - a * Real.logb 2 (1 - 2 * β))) -
      L * ((L - a * Real.logb 2 β) + (L - a * Real.logb 2 (1 - β)) -
        (L - a * Real.logb 2 (1 - 2 * β))) =
      L * u₂ + u₁ * (2 * u₂ - u₃) := by
    simp only [u₁, u₂, u₃]
    ring
  suffices hnonneg : 0 ≤ L * u₂ + u₁ * (2 * u₂ - u₃) by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLgt : a * Real.logb 2 3 < L := by
    simp only [L, linkCap_def, Real.logb]
    have hlog : Real.log (3 ^ a) < Real.log (γ / d ^ a) :=
      Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) a) hγd
    rw [Real.log_rpow (by norm_num)] at hlog
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hlog hlog2
  have hu2_pos : 0 < u₂ := by
    simp only [u₂, Real.logb]
    have hlog_neg : Real.log (1 - β) < 0 := Real.log_neg h1m (by linarith)
    have : Real.log (1 - β) / Real.log 2 < 0 := div_neg_of_neg_of_pos hlog_neg hlog2
    nlinarith
  have hstep1 : a * Real.logb 2 3 * u₂ ≤ L * u₂ :=
    mul_le_mul_of_nonneg_right hLgt.le hu2_pos.le
  -- Reduce to natural logs: (-log β) * log ((1 - β)^2 / (1 - 2β)) ≤ log 3 * (-log (1 - β))
  have hratio_pos : 0 < (1 - β) ^ 2 / (1 - 2 * β) := by positivity
  have hlog_ratio :
      Real.log ((1 - β) ^ 2 / (1 - 2 * β)) = 2 * Real.log (1 - β) - Real.log (1 - 2 * β) := by
    rw [Real.log_div (by positivity) h12.ne', Real.log_pow]
    push_cast
    ring
  have hA : Real.log ((1 - β) ^ 2 / (1 - 2 * β)) ≤ β ^ 2 / (1 - 2 * β) := by
    have hle := Real.log_le_sub_one_of_pos hratio_pos
    have hsub : (1 - β) ^ 2 / (1 - 2 * β) - 1 = β ^ 2 / (1 - 2 * β) := by
      rw [div_sub_one h12.ne']
      congr 1
      ring
    linarith
  have hB : β * (-Real.log β) ≤ Real.log 3 * (1 - 2 * β) :=
    mul_neg_log_le_log_three_mul hβ0 hβ3.le
  have hC : β ≤ -Real.log (1 - β) := by
    have hle := Real.log_le_sub_one_of_pos h1m
    linarith
  have hneg_logβ : 0 ≤ -Real.log β := by
    linarith [Real.log_neg hβ0 (by linarith : β < 1)]
  have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hkey :
      (-Real.log β) * Real.log ((1 - β) ^ 2 / (1 - 2 * β)) ≤
        Real.log 3 * (-Real.log (1 - β)) := by
    calc (-Real.log β) * Real.log ((1 - β) ^ 2 / (1 - 2 * β))
        ≤ (-Real.log β) * (β ^ 2 / (1 - 2 * β)) :=
          mul_le_mul_of_nonneg_left hA hneg_logβ
      _ = (β * (-Real.log β)) * (β / (1 - 2 * β)) := by ring
      _ ≤ (Real.log 3 * (1 - 2 * β)) * (β / (1 - 2 * β)) :=
          mul_le_mul_of_nonneg_right hB (div_nonneg hβ0.le h12.le)
      _ = Real.log 3 * β := by field_simp [h12.ne']
      _ ≤ Real.log 3 * (-Real.log (1 - β)) :=
          mul_le_mul_of_nonneg_left hC hlog3_pos
  have hscale : 0 ≤ (a / Real.log 2) ^ 2 := sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hkey hscale
  have hlhs :
      (a / Real.log 2) ^ 2 * ((-Real.log β) * Real.log ((1 - β) ^ 2 / (1 - 2 * β))) =
        -(u₁ * (2 * u₂ - u₃)) := by
    rw [hlog_ratio]
    simp only [u₁, u₂, u₃, Real.logb]
    ring
  have hrhs :
      (a / Real.log 2) ^ 2 * (Real.log 3 * (-Real.log (1 - β))) =
        a * Real.logb 2 3 * u₂ := by
    simp only [u₂, Real.logb]
    ring
  rw [hlhs, hrhs] at hscaled
  linarith

/-! ### 3. Direct-Link Rerouting for `ℓ₁ ≤ ℓ₃` in LP P1 -/

/-- Direct-link rerouting in LP P1 when `ℓ₁ ≤ ℓ₃`: any symmetric zero-backward-link P1
solution with saturated source and relay-2 constraints can be modified to zero out the direct
source-destination link `(3, 0)` while preserving feasibility and total flow. -/
theorem reroute_direct_link_of_ell1_le_ell3 {ℓ lam F : Fin 4 → Fin 4 → ℝ} {ℓ₁ ℓ₃ : ℝ}
    (hℓ10 : ℓ 1 0 = ℓ₁) (hℓ32 : ℓ 3 2 = ℓ₁) (hℓ21 : ℓ 2 1 = ℓ₃)
    (hℓ30 : ℓ 3 0 ≤ ℓ₁) (h13 : ℓ₁ ≤ ℓ₃)
    (hF : IsFeasibleP1 2 ℓ lam F)
    (hsym1 : lam 1 0 = lam 3 2) (hsym2 : lam 2 0 = lam 3 1)
    (h12 : lam 1 2 = 0)
    (hsum1 : lam 1 0 + lam 2 0 + lam 3 0 = 1)
    (hsum2 : lam 2 0 + lam 2 1 = 1) :
    ∃ lam' F', IsFeasibleP1 2 ℓ lam' F' ∧
      objP1 2 F' = objP1 2 F ∧
      lam' 1 0 = lam' 3 2 ∧
      lam' 2 0 = lam' 3 1 ∧
      lam' 1 2 = 0 ∧
      lam' 2 0 + lam' 2 1 = 1 ∧
      lam' 3 0 = 0 ∧
      lam' 1 0 + lam' 2 0 = 1 := by
  rw [isFeasibleP1_two_iff] at hF
  rcases hF with ⟨hlam, hF10, hF20, hF30, hF21, hF31, hF12, hF32, hc1, hc2⟩
  rw [isFeasibleSchedule3_iff] at hlam
  rcases hlam with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
    ha10, ha20, ha30, ha21, ha31, ha12, ha32⟩
  have hF12_zero : F 1 2 = 0 := by
    rw [h12, zero_mul] at hF12
    linarith
  let lam' : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with
    | 1, 0 => lam 1 0 + lam 3 0
    | 3, 2 => lam 3 2 + lam 3 0
    | 3, 0 => 0
    | j, i => lam j i
  let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with
    | 1, 0 => F 1 0 + F 3 0
    | 2, 1 => F 2 1 + F 3 0
    | 3, 2 => F 3 2 + F 3 0
    | 3, 0 => 0
    | j, i => F j i
  refine ⟨lam', F', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFeasibleP1_two_iff, isFeasibleSchedule3_iff]
    simp only [lam', F']
    have hlam21_eq : lam 2 1 = lam 1 0 + lam 3 0 := by linarith
    have h10_cap : F 1 0 + F 3 0 ≤ (lam 1 0 + lam 3 0) * ℓ 1 0 := by
      rw [hℓ10] at hF10 ⊢
      have h30' : lam 3 0 * ℓ 3 0 ≤ lam 3 0 * ℓ₁ :=
        mul_le_mul_of_nonneg_left hℓ30 ha30
      linarith
    have h32_cap : F 3 2 + F 3 0 ≤ (lam 3 2 + lam 3 0) * ℓ 3 2 := by
      rw [hℓ32] at hF32 ⊢
      have h30' : lam 3 0 * ℓ 3 0 ≤ lam 3 0 * ℓ₁ :=
        mul_le_mul_of_nonneg_left hℓ30 ha30
      linarith
    have h21_cap : F 2 1 + F 3 0 ≤ lam 2 1 * ℓ 2 1 := by
      rw [hℓ21]
      have hF21_le_F10 : F 2 1 ≤ F 1 0 := by linarith
      have hmul : lam 2 1 * ℓ₁ ≤ lam 2 1 * ℓ₃ :=
        mul_le_mul_of_nonneg_left h13 ha21
      rw [hℓ10, ← hlam21_eq] at h10_cap
      linarith
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, ha20, le_rfl, ha21, ha31, ha12, by linarith⟩,
      ⟨by linarith, h10_cap⟩, hF20, ⟨le_rfl, by simp⟩,
      ⟨by linarith, h21_cap⟩, hF31, hF12, ⟨by linarith, h32_cap⟩,
      by linarith, by linarith⟩
  · simp only [objP1_two, F']
    ring
  · simp only [lam']; linarith
  · simp only [lam']; exact hsym2
  · simp only [lam']; exact h12
  · simp only [lam']; exact hsum2
  · simp only [lam']
  · simp only [lam']; linarith

/-! ### 4. Symmetrization of P3 Schedules and Reduction to P4 -/

/-- Reversal of a 2-relay schedule swapping source-relay and relay-destination links. -/
private def revSchedule (lam : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := fun j i =>
  match j, i with
  | 1, 0 => lam 3 2
  | 3, 2 => lam 1 0
  | 2, 0 => lam 3 1
  | 3, 1 => lam 2 0
  | 2, 1 => lam 2 1
  | 1, 2 => lam 1 2
  | 3, 0 => lam 3 0
  | _, _ => 0

/-- Symmetrized average of a schedule and its reversal. -/
private noncomputable def symmSchedule (lam : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun j i => (lam j i + revSchedule lam j i) / 2

private lemma isFeasibleSchedule3_rev {lam : Fin 4 → Fin 4 → ℝ}
    (hlam : IsFeasibleSchedule3 lam) : IsFeasibleSchedule3 (revSchedule lam) := by
  rw [isFeasibleSchedule3_iff] at hlam ⊢
  rcases hlam with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
    ha10, ha20, ha30, ha21, ha31, ha12, ha32⟩
  simp only [revSchedule]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    ha32, ha31, ha30, ha21, ha20, ha12, ha10⟩

private lemma isFeasibleSchedule3_symm {lam : Fin 4 → Fin 4 → ℝ}
    (hlam : IsFeasibleSchedule3 lam) : IsFeasibleSchedule3 (symmSchedule lam) := by
  have hrev := isFeasibleSchedule3_rev hlam
  rw [isFeasibleSchedule3_iff] at hlam hrev ⊢
  rcases hlam with ⟨h1, h2, h3, h4, h5, h6, a1, a2, a3, a4, a5, a6, a7⟩
  rcases hrev with ⟨r1, r2, r3, r4, r5, r6, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [symmSchedule]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma minCut3_le_symmSchedule {ℓ lam : Fin 4 → Fin 4 → ℝ}
    (h10 : ℓ 1 0 = ℓ 3 2) (h20 : ℓ 2 0 = ℓ 3 1) :
    minCut3 ℓ lam ≤ minCut3 ℓ (symmSchedule lam) := by
  have hDrev : cutD ℓ (revSchedule lam) = cutE ℓ lam := by
    simp only [cutD_def, cutE_def, revSchedule, h10, h20]
    ring
  have hErev : cutE ℓ (revSchedule lam) = cutD ℓ lam := by
    simp only [cutD_def, cutE_def, revSchedule, h10, h20]
    ring
  have hFrev : cutF ℓ (revSchedule lam) = cutF ℓ lam := by
    simp only [cutF_def, revSchedule, h20]
    ring
  have hGrev : cutG ℓ (revSchedule lam) = cutG ℓ lam := by
    simp only [cutG_def, revSchedule, h10]
    ring
  have hDsym : cutD ℓ (symmSchedule lam) = (cutD ℓ lam + cutE ℓ lam) / 2 := by
    rw [← hDrev]
    simp only [cutD_def, symmSchedule]
    ring
  have hEsym : cutE ℓ (symmSchedule lam) = (cutE ℓ lam + cutD ℓ lam) / 2 := by
    rw [← hErev]
    simp only [cutE_def, symmSchedule]
    ring
  have hFsym : cutF ℓ (symmSchedule lam) = cutF ℓ lam := by
    have : cutF ℓ (symmSchedule lam) = (cutF ℓ lam + cutF ℓ (revSchedule lam)) / 2 := by
      simp only [cutF_def, symmSchedule]
      ring
    rw [this, hFrev]
    ring
  have hGsym : cutG ℓ (symmSchedule lam) = cutG ℓ lam := by
    have : cutG ℓ (symmSchedule lam) = (cutG ℓ lam + cutG ℓ (revSchedule lam)) / 2 := by
      simp only [cutG_def, symmSchedule]
      ring
    rw [this, hGrev]
    ring
  rw [minCut3_def ℓ (symmSchedule lam)]
  simp only [le_min_iff]
  have hleD : minCut3 ℓ lam ≤ cutD ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hleE : minCut3 ℓ lam ≤ cutE ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hleF : minCut3 ℓ lam ≤ cutF ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hleG : minCut3 ℓ lam ≤ cutG ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  rw [hDsym, hEsym, hFsym, hGsym]
  exact ⟨⟨by linarith, by linarith⟩, ⟨hleF, hleG⟩⟩

/-- Every feasible point of LP P4 embeds into a feasible point of LP P3 with the same value
for any symmetric link-capacity matrix. -/
private lemma approxCapP4_le_approxCapP3_of_symm {ℓ : Fin 4 → Fin 4 → ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h10 : ℓ 1 0 = ℓ₁) (h32 : ℓ 3 2 = ℓ₁)
    (h20 : ℓ 2 0 = ℓ₂) (h31 : ℓ 3 1 = ℓ₂) (h21 : ℓ 2 1 = ℓ₃) :
    BddAbove {α : ℝ | ∃ lam₁ lam₂ lam₃, IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α} ∧
      approxCapP4 ℓ₁ ℓ₂ ℓ₃ ≤ approxCapP3 ℓ := by
  have hmem_le : ∀ α ∈ {α : ℝ | ∃ lam₁ lam₂ lam₃, IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α},
      α ≤ approxCapP3 ℓ := by
    rintro α ⟨lam₁, lam₂, lam₃, hP4⟩
    rw [isFeasibleP4_iff] at hP4
    rcases hP4 with ⟨hs1, hs2, h1, h2, h3, hd, hf, hg⟩
    let lam : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => lam₁
      | 3, 2 => lam₁
      | 2, 0 => lam₂
      | 3, 1 => lam₂
      | 2, 1 => lam₃
      | _, _ => 0
    have hP3 : IsFeasibleP3 ℓ lam α := by
      rw [isFeasibleP3_iff, isFeasibleSchedule3_iff, cutD_def, cutE_def, cutF_def, cutG_def]
      rw [rhsP4d_def] at hd
      rw [rhsP4f_def] at hf
      rw [rhsP4g_def] at hg
      simp only [lam, h10, h32, h20, h31, h21]
      have hlam1_eq : lam₁ = 1 - lam₂ := by linarith
      have hlam3_eq : lam₃ = 1 - lam₂ := by linarith
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          h1, h2, le_rfl, h3, h2, le_rfl, h1⟩, ?_, ?_, ?_, ?_⟩
      · rw [hlam1_eq]; linarith
      · rw [hlam1_eq]; linarith
      · rw [hlam3_eq]; linarith
      · rw [hlam1_eq]; linarith
    exact le_approxCapP3 hP3
  have hne : {α : ℝ | ∃ lam₁ lam₂ lam₃, IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α}.Nonempty := by
    refine ⟨min (rhsP4d ℓ₁ ℓ₂ 0) (min (rhsP4f ℓ₂ ℓ₃ 0) (rhsP4g ℓ₁ 0)), 1, 0, 1, ?_⟩
    rw [isFeasibleP4_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
      min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  exact ⟨⟨approxCapP3 ℓ, hmem_le⟩, by rw [approxCapP4_def]; exact csSup_le hne hmem_le⟩

/-! ### 5. Pure Routing Regime (`1 / 3 ≤ β < 1 / 2`) and Remark 2 -/

/-- Pure line-network routing schedule activating links `(1, 0)`, `(2, 1)`, and `(3, 2)`. -/
private def routingSchedule : Fin 4 → Fin 4 → ℝ := fun j i =>
  match j, i with
  | 1, 0 => 1
  | 2, 1 => 1
  | 3, 2 => 1
  | _, _ => 0

private lemma isFeasibleSchedule3_routing : IsFeasibleSchedule3 routingSchedule := by
  rw [isFeasibleSchedule3_iff]
  simp only [routingSchedule]
  norm_num

private lemma symmPos_linkCaps {γ a d β : ℝ} (hd : 0 < d) (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    topoLinkCap γ a (symmPos d β) 1 0 = symmEll1 γ a d β ∧
    topoLinkCap γ a (symmPos d β) 3 2 = symmEll1 γ a d β ∧
    topoLinkCap γ a (symmPos d β) 2 0 = symmEll2 γ a d β ∧
    topoLinkCap γ a (symmPos d β) 3 1 = symmEll2 γ a d β ∧
    topoLinkCap γ a (symmPos d β) 2 1 = symmEll3 γ a d β ∧
    topoLinkCap γ a (symmPos d β) 3 0 = symmEll4 γ a d :=
  ⟨topoLinkCap_symmPos_10 hd hβ0, topoLinkCap_symmPos_32 hd hβ0,
    topoLinkCap_symmPos_20 hd hβhalf, topoLinkCap_symmPos_31 hd hβhalf,
    topoLinkCap_symmPos_21 hd hβhalf, topoLinkCap_symmPos_30 hd⟩

private lemma symmEll_order_ge_third {γ a d β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ3 : 1 / 3 ≤ β) (hβhalf : β < 1 / 2) :
    0 < symmEll4 γ a d ∧ symmEll4 γ a d < symmEll2 γ a d β ∧
      symmEll2 γ a d β < symmEll1 γ a d β ∧ symmEll1 γ a d β ≤ symmEll3 γ a d β := by
  rw [symmEll1_def, symmEll2_def, symmEll3_def, symmEll4_def]
  exact ⟨linkCap_pos hγd,
    linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith),
    linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith),
    linkCap_antitone hγ ha (by nlinarith) (by nlinarith)⟩

private lemma symmEll_order_lt_third {γ a d β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ0 : 0 < β) (hβ3 : β < 1 / 3) :
    0 < symmEll4 γ a d ∧ symmEll4 γ a d < symmEll2 γ a d β ∧
      symmEll2 γ a d β < symmEll3 γ a d β ∧ symmEll3 γ a d β < symmEll1 γ a d β := by
  rw [symmEll1_def, symmEll2_def, symmEll3_def, symmEll4_def]
  exact ⟨linkCap_pos hγd,
    linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith),
    linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith),
    linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)⟩

private lemma routingSchedule_minCut3 {ℓ : Fin 4 → Fin 4 → ℝ} {ℓ₁ ℓ₃ : ℝ}
    (h10 : ℓ 1 0 = ℓ₁) (h32 : ℓ 3 2 = ℓ₁) (h21 : ℓ 2 1 = ℓ₃)
    (hℓ₁pos : 0 < ℓ₁) (h13 : ℓ₁ ≤ ℓ₃) :
    minCut3 ℓ routingSchedule = ℓ₁ := by
  rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
  simp only [routingSchedule, h10, h32, h21, zero_mul, one_mul, zero_add, add_zero]
  rw [min_self]
  exact min_eq_left (le_min h13 (by linarith))

/-- In the regime `1 / 3 ≤ β < 1 / 2`, the pure routing schedule `(0 → 1 → 2 → 3)` is
optimal for both LP P3 and LP P4, achieving approximate capacity `ℓ₁`. -/
theorem remark2_routing_optimal {γ a d β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ3 : 1 / 3 ≤ β) (hβhalf : β < 1 / 2) :
    approxCapP3 (topoLinkCap γ a (symmPos d β)) = symmEll1 γ a d β ∧
    approxCapP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β) =
      symmEll1 γ a d β ∧
    IsFeasibleP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β)
      1 0 1 (symmEll1 γ a d β) := by
  obtain ⟨h10, h32, h20, h31, h21, h30⟩ :=
    symmPos_linkCaps (γ := γ) (a := a) hd (by linarith) hβhalf
  obtain ⟨hℓ₄pos, h42, h21_lt, h13⟩ := symmEll_order_ge_third hd ha hγ hγd hβ3 hβhalf
  set ℓ := topoLinkCap γ a (symmPos d β)
  set ℓ₁ := symmEll1 γ a d β
  set ℓ₂ := symmEll2 γ a d β
  set ℓ₃ := symmEll3 γ a d β
  set ℓ₄ := symmEll4 γ a d
  have hℓ₁pos : 0 < ℓ₁ := by linarith
  have hP3_le : approxCapP3 ℓ ≤ ℓ₁ := by
    apply approxCapP3_le_of_forall
    intro lam hlam
    have hs := (isFeasibleSchedule3_iff lam).1 hlam
    rcases hs with ⟨-, -, -, -, -, hRx3, -, -, h30n, -, h31n, -, h32n⟩
    have hDle : cutD ℓ lam ≤ ℓ₁ := by
      rw [cutD_def, h31, h32, h30]
      nlinarith
    exact le_trans (by rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)) hDle
  have hroute_val : minCut3 ℓ routingSchedule = ℓ₁ :=
    routingSchedule_minCut3 h10 h32 h21 hℓ₁pos h13
  have hP3_eq : approxCapP3 ℓ = ℓ₁ :=
    le_antisymm hP3_le (hroute_val ▸ minCut3_le_approxCapP3 isFeasibleSchedule3_routing)
  have hP4_feas : IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ 1 0 1 ℓ₁ := by
    rw [isFeasibleP4_iff, rhsP4d_def, rhsP4f_def, rhsP4g_def]
    exact ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
      by linarith, by linarith, by linarith⟩
  obtain ⟨hbdd4, hP4_le_P3⟩ := approxCapP4_le_approxCapP3_of_symm h10 h32 h20 h31 h21
  have hP4_eq : approxCapP4 ℓ₁ ℓ₂ ℓ₃ = ℓ₁ := by
    apply le_antisymm
    · exact le_trans hP4_le_P3 hP3_eq.le
    · rw [approxCapP4_def]
      exact le_csSup hbdd4 ⟨1, 0, 1, hP4_feas⟩
  exact ⟨hP3_eq, hP4_eq, hP4_feas⟩

/-! ### 6. Exact Capacity for `0 < β < 1 / 3`, Lemma 2, and LP P3 ↔ LP P4 -/

/-- Explicit optimal schedule for symmetric topologies with `0 < β < 1 / 3`. -/
private noncomputable def optScheduleLtThird (ℓ₁ ℓ₂ ℓ₃ : ℝ) : Fin 4 → Fin 4 → ℝ := fun j i =>
  let D := ℓ₁ + ℓ₂ - ℓ₃
  match j, i with
  | 1, 0 => ℓ₂ / D
  | 3, 2 => ℓ₂ / D
  | 2, 0 => (ℓ₁ - ℓ₃) / D
  | 3, 1 => (ℓ₁ - ℓ₃) / D
  | 2, 1 => ℓ₂ / D
  | _, _ => 0

private lemma optScheduleLtThird_spec {ℓ : Fin 4 → Fin 4 → ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h10 : ℓ 1 0 = ℓ₁) (h32 : ℓ 3 2 = ℓ₁)
    (h20 : ℓ 2 0 = ℓ₂) (h31 : ℓ 3 1 = ℓ₂) (h21 : ℓ 2 1 = ℓ₃)
    (hℓ₂pos : 0 < ℓ₂) (hℓ₃pos : 0 < ℓ₃) (h31_lt : ℓ₃ < ℓ₁)
    (hDpos : 0 < ℓ₁ + ℓ₂ - ℓ₃) :
    IsFeasibleSchedule3 (optScheduleLtThird ℓ₁ ℓ₂ ℓ₃) ∧
      minCut3 ℓ (optScheduleLtThird ℓ₁ ℓ₂ ℓ₃) =
        ℓ₂ * (2 * ℓ₁ - ℓ₃) / (ℓ₁ + ℓ₂ - ℓ₃) := by
  set D := ℓ₁ + ℓ₂ - ℓ₃
  have hsum : ℓ₂ / D + (ℓ₁ - ℓ₃) / D = 1 := by
    rw [← add_div, show ℓ₂ + (ℓ₁ - ℓ₃) = D by simp only [D]; ring, div_self hDpos.ne']
  constructor
  · rw [isFeasibleSchedule3_iff]
    simp only [optScheduleLtThird]
    have h1 : 0 ≤ ℓ₂ / D := div_nonneg hℓ₂pos.le hDpos.le
    have h2 : 0 ≤ (ℓ₁ - ℓ₃) / D := div_nonneg (by linarith) hDpos.le
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      h1, h2, le_rfl, h1, h2, le_rfl, h1⟩
  · rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
    simp only [optScheduleLtThird, h10, h32, h20, h31, h21, zero_mul, add_zero]
    have hDval : (ℓ₁ - ℓ₃) / D * ℓ₂ + ℓ₂ / D * ℓ₁ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
      field_simp [hDpos.ne']; ring
    have hEval : ℓ₂ / D * ℓ₁ + (ℓ₁ - ℓ₃) / D * ℓ₂ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
      field_simp [hDpos.ne']; ring
    have hFval : ℓ₂ / D * ℓ₃ + (ℓ₁ - ℓ₃) / D * ℓ₂ + (ℓ₁ - ℓ₃) / D * ℓ₂ =
        ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
      field_simp [hDpos.ne']; ring
    have hGle : ℓ₂ * (2 * ℓ₁ - ℓ₃) / D ≤ ℓ₂ / D * ℓ₁ + ℓ₂ / D * ℓ₁ := by
      have hdiff :
          (ℓ₂ / D * ℓ₁ + ℓ₂ / D * ℓ₁) - ℓ₂ * (2 * ℓ₁ - ℓ₃) / D = ℓ₂ * ℓ₃ / D := by
        field_simp [hDpos.ne']; ring
      have hpos : 0 ≤ ℓ₂ * ℓ₃ / D := div_nonneg (mul_nonneg hℓ₂pos.le hℓ₃pos.le) hDpos.le
      linarith
    rw [hDval, hEval, hFval, min_self, min_eq_left hGle, min_self]

/-- Exact closed-form approximate capacity of the symmetric topology for `0 < β < 1 / 3`
under `3 ^ a < γ / d ^ a`. -/
theorem approxCapP3_symm_lt_third {γ a d β : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hβ0 : 0 < β) (hβ3 : β < 1 / 3) :
    approxCapP3 (topoLinkCap γ a (symmPos d β)) =
      symmEll2 γ a d β * (2 * symmEll1 γ a d β - symmEll3 γ a d β) /
        (symmEll1 γ a d β + symmEll2 γ a d β - symmEll3 γ a d β) := by
  have ha0 : 0 < a := by linarith
  have hγd1 : 1 < γ / d ^ a := lt_trans (Real.one_lt_rpow (by norm_num) ha0) hγd
  obtain ⟨h10, h32, h20, h31, h21, h30⟩ :=
    symmPos_linkCaps (γ := γ) (a := a) hd hβ0 (by linarith)
  obtain ⟨hℓ₄pos, h42, h23, h31_lt⟩ := symmEll_order_lt_third hd ha0 hγ hγd1 hβ0 hβ3
  set ℓ := topoLinkCap γ a (symmPos d β)
  set ℓ₁ := symmEll1 γ a d β
  set ℓ₂ := symmEll2 γ a d β
  set ℓ₃ := symmEll3 γ a d β
  set ℓ₄ := symmEll4 γ a d
  set D := ℓ₁ + ℓ₂ - ℓ₃
  have hDpos : 0 < D := symmEll1_add_symmEll2_sub_symmEll3_pos hd ha0 hγ hγd1 hβ0 hβ3
  have hℓ₁pos : 0 < ℓ₁ := by linarith
  have hℓ₂pos : 0 < ℓ₂ := by linarith
  have hℓ₃pos : 0 < ℓ₃ := by linarith
  have hcond : ℓ₄ ≤ ℓ₁ * (2 * ℓ₂ - ℓ₃) / D := eq50_optimality_cond hd ha hγ hγd hβ0 hβ3
  have hupper : approxCapP3 ℓ ≤ ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
    apply approxCapP3_le_of_forall
    intro lam hlam
    set μ := symmSchedule lam
    have hμ : IsFeasibleSchedule3 μ := isFeasibleSchedule3_symm hlam
    have hmin_le : minCut3 ℓ lam ≤ minCut3 ℓ μ :=
      minCut3_le_symmSchedule (by rw [h10, h32]) (by rw [h20, h31])
    have hsym1 : μ 1 0 = μ 3 2 := by
      simp only [μ, symmSchedule, revSchedule]; ring
    have hsym2 : μ 2 0 = μ 3 1 := by
      simp only [μ, symmSchedule, revSchedule]; ring
    rw [isFeasibleSchedule3_iff] at hμ
    rcases hμ with ⟨hTx0, -, -, -, hRx2, -, _, _, h30n, _, _, _, _⟩
    set v₁ := ℓ₁ * (2 * ℓ₂ - ℓ₃) / D
    set v₂ := ℓ₃ * (ℓ₁ - ℓ₂) / D
    set θ := v₁ / ℓ₁
    have hv₁pos : 0 ≤ v₁ := le_trans hℓ₄pos.le hcond
    have hv₂pos : 0 ≤ v₂ := div_nonneg (mul_nonneg hℓ₃pos.le (by linarith)) hDpos.le
    have hθ_nonneg : 0 ≤ θ := div_nonneg hv₁pos hℓ₁pos.le
    have hθ_eq : θ = (2 * ℓ₂ - ℓ₃) / D := by
      simp only [θ, v₁]
      field_simp [hℓ₁pos.ne', hDpos.ne']
    have h1mθ_eq : 1 - θ = (ℓ₁ - ℓ₂) / D := by
      rw [hθ_eq]
      field_simp [hDpos.ne']
      ring
    have h1mθ_nonneg : 0 ≤ 1 - θ := by
      rw [h1mθ_eq]
      exact div_nonneg (by linarith) hDpos.le
    have hminD : minCut3 ℓ μ ≤ cutD ℓ μ := by
      rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    have hminF : minCut3 ℓ μ ≤ cutF ℓ μ := by
      rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hconv : minCut3 ℓ μ ≤ θ * cutD ℓ μ + (1 - θ) * cutF ℓ μ := by nlinarith
    have hcomb :
        θ * cutD ℓ μ + (1 - θ) * cutF ℓ μ =
          v₁ * (μ 1 0 + μ 2 0 + μ 3 0) + v₂ * (μ 2 0 + μ 2 1) - (v₁ - ℓ₄) * μ 3 0 := by
      rw [cutD_def, cutF_def, h31, h32, h30, h21, h20, ← hsym1, ← hsym2, h1mθ_eq, hθ_eq]
      simp only [v₁, v₂]
      field_simp [hDpos.ne']
      ring
    have hvsum : v₁ + v₂ = ℓ₂ * (2 * ℓ₁ - ℓ₃) / D := by
      simp only [v₁, v₂]
      field_simp [hDpos.ne']
      ring
    have hbound :
        v₁ * (μ 1 0 + μ 2 0 + μ 3 0) + v₂ * (μ 2 0 + μ 2 1) - (v₁ - ℓ₄) * μ 3 0 ≤
          v₁ + v₂ := by
      have h1 : v₁ * (μ 1 0 + μ 2 0 + μ 3 0) ≤ v₁ * 1 :=
        mul_le_mul_of_nonneg_left hTx0 hv₁pos
      have h2 : v₂ * (μ 2 0 + μ 2 1) ≤ v₂ * 1 :=
        mul_le_mul_of_nonneg_left hRx2 hv₂pos
      have h3 : 0 ≤ (v₁ - ℓ₄) * μ 3 0 := mul_nonneg (by linarith) h30n
      linarith
    linarith
  obtain ⟨hfeas, hval⟩ :=
    optScheduleLtThird_spec h10 h32 h20 h31 h21 hℓ₂pos hℓ₃pos h31_lt hDpos
  exact le_antisymm hupper (hval ▸ minCut3_le_approxCapP3 hfeas)

/-- For any symmetric 2-relay topology with `0 < β < 1 / 2` under `3 ^ a < γ / d ^ a`,
there exists an optimal schedule of LP P3 that is symmetric, drops the backward link
`(1, 2)` and direct link `(3, 0)`, and saturates `λ_{1,0} + λ_{2,0} = 1` and
`λ_{2,0} + λ_{2,1} = 1`. -/
theorem lemma2_properties {γ a d β : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ∃ lam, IsFeasibleSchedule3 lam ∧
      minCut3 (topoLinkCap γ a (symmPos d β)) lam =
        approxCapP3 (topoLinkCap γ a (symmPos d β)) ∧
      lam 1 0 = lam 3 2 ∧
      lam 2 0 = lam 3 1 ∧
      lam 1 2 = 0 ∧
      lam 2 0 + lam 2 1 = 1 ∧
      lam 3 0 = 0 ∧
      lam 1 0 + lam 2 0 = 1 := by
  have ha0 : 0 < a := by linarith
  have hγd1 : 1 < γ / d ^ a := lt_trans (Real.one_lt_rpow (by norm_num) ha0) hγd
  set ℓ := topoLinkCap γ a (symmPos d β)
  set ℓ₁ := symmEll1 γ a d β
  set ℓ₂ := symmEll2 γ a d β
  set ℓ₃ := symmEll3 γ a d β
  obtain ⟨h10, h32, h20, h31, h21, _⟩ := symmPos_linkCaps (γ := γ) (a := a) hd hβ0 hβhalf
  by_cases hβ3 : β < 1 / 3
  · set D := ℓ₁ + ℓ₂ - ℓ₃
    have hDpos : 0 < D := symmEll1_add_symmEll2_sub_symmEll3_pos hd ha0 hγ hγd1 hβ0 hβ3
    obtain ⟨hℓ₄pos, h42, h23, h31_lt⟩ := symmEll_order_lt_third hd ha0 hγ hγd1 hβ0 hβ3
    obtain ⟨hfeas, hval⟩ :=
      optScheduleLtThird_spec h10 h32 h20 h31 h21 (by linarith) (by linarith) h31_lt hDpos
    have hsum : ℓ₂ / D + (ℓ₁ - ℓ₃) / D = 1 := by
      rw [← add_div, show ℓ₂ + (ℓ₁ - ℓ₃) = D by simp only [D]; ring, div_self hDpos.ne']
    refine ⟨optScheduleLtThird ℓ₁ ℓ₂ ℓ₃, hfeas, ?_, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · rw [approxCapP3_symm_lt_third hd ha hγ hγd hβ0 hβ3]
      exact hval
    · simp only [optScheduleLtThird]; linarith
    · simp only [optScheduleLtThird]; exact hsum
  · push Not at hβ3
    have hrem := (remark2_routing_optimal hd ha0 hγ hγd1 hβ3 hβhalf).1
    obtain ⟨hℓ₄pos, h42, h21_lt, h13⟩ := symmEll_order_ge_third hd ha0 hγ hγd1 hβ3 hβhalf
    refine ⟨routingSchedule, isFeasibleSchedule3_routing, ?_, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · rw [hrem]
      exact routingSchedule_minCut3 h10 h32 h21 (by linarith) h13
    · simp only [routingSchedule]; norm_num
    · simp only [routingSchedule]; norm_num

/-- Exact equivalence between LP P3 and the reduced symmetric LP P4 on symmetric topologies
with `0 < β < 1 / 2` under `3 ^ a < γ / d ^ a`. -/
theorem approxCapP3_symm_eq_approxCapP4 {γ a d β : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    approxCapP3 (topoLinkCap γ a (symmPos d β)) =
      approxCapP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β) := by
  obtain ⟨h10, h32, h20, h31, h21, _⟩ := symmPos_linkCaps (γ := γ) (a := a) hd hβ0 hβhalf
  set ℓ := topoLinkCap γ a (symmPos d β)
  set ℓ₁ := symmEll1 γ a d β
  set ℓ₂ := symmEll2 γ a d β
  set ℓ₃ := symmEll3 γ a d β
  obtain ⟨hbdd4, hP4_le_P3⟩ := approxCapP4_le_approxCapP3_of_symm h10 h32 h20 h31 h21
  apply le_antisymm _ hP4_le_P3
  obtain ⟨lam, hlam, hopt, hsym1, hsym2, h12, hsum2, h30, hsum1⟩ :=
    lemma2_properties hd ha hγ hγd hβ0 hβhalf
  have hs := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hs with ⟨-, -, -, -, -, -, ha10, ha20, -, ha21, -, -, -⟩
  have hminD : minCut3 ℓ lam ≤ cutD ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hminF : minCut3 ℓ lam ≤ cutF ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hminG : minCut3 ℓ lam ≤ cutG ℓ lam := by
    rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hP4 : IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ (lam 1 0) (lam 2 0) (lam 2 1) (approxCapP3 ℓ) := by
    rw [isFeasibleP4_iff, rhsP4d_def, rhsP4f_def, rhsP4g_def]
    rw [← hopt]
    rw [cutD_def, h31, h32, h30, ← hsym1, ← hsym2, zero_mul, add_zero] at hminD
    rw [cutF_def, h21, h31, h20, h30, ← hsym2, zero_mul, add_zero] at hminF
    rw [cutG_def, h10, h32, h12, h30, ← hsym1, zero_mul, zero_mul, add_zero, add_zero] at hminG
    have hlam1 : lam 1 0 = 1 - lam 2 0 := by linarith
    have hlam3 : lam 2 1 = 1 - lam 2 0 := by linarith
    refine ⟨hsum1, hsum2, ha10, ha20, ha21, ?_, ?_, ?_⟩
    · rw [← hlam1]; exact hminD
    · rw [← hlam3]; linarith
    · rw [← hlam1]; linarith
  rw [approxCapP4_def]
  exact le_csSup hbdd4 ⟨lam 1 0, lam 2 0, lam 2 1, hP4⟩

end Papers.arxiv_2102_01174
