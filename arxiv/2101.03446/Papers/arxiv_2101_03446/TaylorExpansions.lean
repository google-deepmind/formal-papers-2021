module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.IntegralExpansions

/-!
# High-Order Stochastic and CDE Taylor Expansions (`thm:ULD_Taylor`, `thm:CDE_Taylor`)

Formalizes the fourth/third-order pathwise Taylor expansions of `(x_t, v_t)` solving `eq:ULD` and
`(x̄_t, v̄_t)` solving the underdamped Langevin CDE `eq:CDE`, repairing the `L536` `v_{r_2} - σ W`
double-counting in `R^v` and the `L576` `\overline{x}_s h` typo in `thm:CDE_Taylor`:

* `uldTaylorMainV`, `uldTaylorRemV`, `uldTaylorMainX`, `uldTaylorRemX`
* `uld_taylor_expansion` (`thm:ULD_Taylor`)
* `cde_taylor_expansion` (`thm:CDE_Taylor`)
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2101_03446

section HighOrderTaylorDefs

/-- Remainder `R^v(h, x_s, v_s)` (`eq:complex_v_remainder`, repaired `v_{r_2} - σ W_{s,r_2}`
in `L536`). -/
noncomputable def uldTaylorRemV {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (s t : ℝ) : Euc d :=
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      γ • (u • hessianOperator f xs (v r₃ - vs - σ • (W r₃ - W s)) -
        γ ^ 2 • (v r₃ - vs - σ • (W r₃ - W s)))) +
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      u • (u • hessianOperator f xs (gradient f (x r₃) - gradient f xs) -
        γ ^ 2 • (gradient f (x r₃) - gradient f xs))) +
    (u * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (hessianOperator f (x r₃) (v r₃) - hessianOperator f xs vs)) -
    u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • (W r₂ - W s)) -
        thirdDerivMap f xs vs vs)) -
    (σ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (thirdDerivMap f (x r₃) (v r₃) (W r₂ - W s) -
        thirdDerivMap f xs vs (W r₂ - W s)))

/-- Remainder `R^x(h, x_s, v_s)` (`eq:complex_x_remainder`). -/
noncomputable def uldTaylorRemX {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (s t : ℝ) : Euc d :=
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let xs := x s
  let vs := v s
  (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
      γ • (u • hessianOperator f xs (v r₄ - vs) - γ ^ 2 • (v r₄ - vs))) +
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
      u • (u • hessianOperator f xs (gradient f (x r₄) - gradient f xs) -
        γ ^ 2 • (gradient f (x r₄) - gradient f xs))) +
    (u * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
      (hessianOperator f (x r₄) (v r₄) - hessianOperator f xs vs)) -
    u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
      (thirdDerivMap f (x r₄) (v r₄) (v r₃) - thirdDerivMap f xs vs vs))

/-- Leading polynomial + Wiener-integral terms of `v_t` (`eq:complex_v_expand`). -/
noncomputable def uldTaylorMainV {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (s t : ℝ) : Euc d :=
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  let h := t - s
  vs - h • (γ • vs + u • gradient f xs) + σ • (W t - W s) -
    (σ * γ) • (∫ r in s..t, (W r - W s)) +
    ((1 / 2 : ℝ) * h ^ 2) • (γ ^ 2 • vs + (u * γ) • gradient f xs - u • hessianOperator f xs vs) +
    σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁,
      (γ ^ 2 • (W r₂ - W s) - u • hessianOperator f xs (W r₂ - W s))) -
    ((1 / 6 : ℝ) * h ^ 3) •
      (γ ^ 2 • (γ • vs + u • gradient f xs) -
        u • hessianOperator f xs (γ • vs + u • gradient f xs) -
        (u * γ) • hessianOperator f xs vs + u • thirdDerivMap f xs vs vs) -
    (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (γ ^ 2 • (W r₃ - W s) - u • hessianOperator f xs (W r₃ - W s))) -
    (σ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁,
      thirdDerivMap f xs vs ((r₂ - s) • (W r₂ - W s)))

/-- Leading polynomial + Wiener-integral terms of `x_t` (`eq:complex_x_expand`). -/
noncomputable def uldTaylorMainX {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (s t : ℝ) : Euc d :=
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  let h := t - s
  xs + h • vs - ((1 / 2 : ℝ) * h ^ 2) • (γ • vs + u • gradient f xs) +
    σ • (∫ r in s..t, (W r - W s)) -
    (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, (W r₂ - W s)) +
    ((1 / 6 : ℝ) * h ^ 3) •
      (γ ^ 2 • vs + (γ * u) • gradient f xs - u • hessianOperator f xs vs) +
    σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (γ ^ 2 • (W r₃ - W s) - u • hessianOperator f xs (W r₃ - W s))) -
    ((1 / 24 : ℝ) * h ^ 4) •
      (γ ^ 2 • (γ • vs + u • gradient f xs) -
        u • hessianOperator f xs (γ • vs + u • gradient f xs) -
        (u * γ) • hessianOperator f xs vs + u • thirdDerivMap f xs vs vs)

end HighOrderTaylorDefs

section HighOrderTaylorProofs

private lemma neg_smul_lin_sub3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (γ u c : ℝ) (H₀ : E →L[ℝ] E) {g : ℝ → E} (hg : Continuous g) (s t : ℝ) :
    let L : E →L[ℝ] E := (γ ^ 2) • ContinuousLinearMap.id ℝ E - u • H₀
    c • L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, g r₃) =
      -(∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, c • (u • H₀ (g r₃) - γ ^ 2 • g r₃)) := by
  intro L
  rw [clm_integral_iterated3 L hg s t, ← iterated3_smul c _ s t, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₁ _ ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₂ _ ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₃ _ ↦ ?_
  simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  module

private lemma neg_smul_lin_sub4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (γ u c : ℝ) (H₀ : E →L[ℝ] E) {g : ℝ → E} (hg : Continuous g) (s t : ℝ) :
    let L : E →L[ℝ] E := (γ ^ 2) • ContinuousLinearMap.id ℝ E - u • H₀
    c • L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, g r₄) =
      -(∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
        c • (u • H₀ (g r₄) - γ ^ 2 • g r₄)) := by
  intro L
  rw [clm_integral_iterated4 L hg s t, ← iterated4_smul c _ s t, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₁ _ ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₂ _ ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₃ _ ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r₄ _ ↦ ?_
  simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  module

private lemma uld_curve_cont {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) :
    HasC1ULDBounds m M f ∧ Continuous (uldV γ u f W z₀) ∧ Continuous (uldX γ u f W z₀) ∧
      Continuous (fun r ↦ gradient f (uldX γ u f W z₀ r)) ∧
      Continuous (fun r ↦ hessianOperator f (uldX γ u f W z₀ r) (uldV γ u f W z₀ r)) := by
  have hf1 := hf.toHasC1ULDBounds
  have hv_c := continuous_uldV hf1 γ u hW z₀
  have hx_c := continuous_uldX hf1 γ u hW z₀
  exact ⟨hf1, hv_c, hx_c, hf.continuous_gradient.comp hx_c,
    (hf.continuous_hessianOperator.comp hx_c).clm_apply hv_c⟩

private lemma uldV_sub_step2 {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W)
    (z₀ : Euc2 d) (s r₁ : ℝ) :
    let x := uldX γ u f W z₀
    let v := uldV γ u f W z₀
    let σ := sigmaVal γ u
    let xs := x s
    let vs := v s
    v r₁ =
      vs - (r₁ - s) • (γ • vs + u • gradient f xs) + σ • (W r₁ - W s) -
        (σ * γ) • (∫ r₂ in s..r₁, (W r₂ - W s)) +
        γ ^ 2 • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) +
        (γ * u) • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        u • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, hessianOperator f (x r₃) (v r₃)) := by
  intro x v σ xs vs
  obtain ⟨hf1, hv_c, hx_c, hg_c, h2_c⟩ := uld_curve_cont hf γ u hW z₀
  have hv_eq : ∀ r₂, v r₂ =
      vs - γ • (∫ r₃ in s..r₂, v r₃) - u • (∫ r₃ in s..r₂, gradient f (x r₃)) +
        σ • (W r₂ - W s) := fun r₂ ↦ by
    have h := eq_add_of_sub_eq' (uldV_sub_eq_integral hf1 γ u hW z₀ s r₂)
    dsimp only [v, vs, x, σ]
    rw [h]
    module
  have hg_eq : ∀ r₂, gradient f (x r₂) =
      gradient f xs + ∫ r₃ in s..r₂, hessianOperator f (x r₃) (v r₃) := fun r₂ ↦
    eq_add_of_sub_eq' (grad_curve_sub_eq_integral hf (hasDerivAt_uldX hf1 γ u hW z₀) hv_c s r₂)
  have hstep1 := hv_eq r₁
  have hiv : ∫ r₂ in s..r₁, v r₂ =
      (r₁ - s) • vs - γ • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) -
        u • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) +
        σ • (∫ r₂ in s..r₁, (W r₂ - W s)) := by
    have ha : IntervalIntegrable (fun _ ↦ vs) volume s r₁ := intervalIntegrable_const
    have hb : IntervalIntegrable (fun r₂ ↦ γ • ∫ r₃ in s..r₂, v r₃) volume s r₁ :=
      ((continuous_iterated_one hv_c s).const_smul γ).intervalIntegrable s r₁
    have hc : IntervalIntegrable (fun r₂ ↦ u • ∫ r₃ in s..r₂, gradient f (x r₃)) volume s r₁ :=
      ((continuous_iterated_one hg_c s).const_smul u).intervalIntegrable s r₁
    have hd : IntervalIntegrable (fun r₂ ↦ σ • (W r₂ - W s)) volume s r₁ :=
      ((hW.sub continuous_const).const_smul σ).intervalIntegrable s r₁
    rw [intervalIntegral.integral_congr fun r₂ _ ↦ hv_eq r₂,
      intervalIntegral.integral_add ((ha.sub hb).sub hc) hd,
      intervalIntegral.integral_sub (ha.sub hb) hc,
      intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hig : ∫ r₂ in s..r₁, gradient f (x r₂) =
      (r₁ - s) • gradient f xs +
        ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, hessianOperator f (x r₃) (v r₃) := by
    rw [intervalIntegral.integral_congr fun r₂ _ ↦ hg_eq r₂,
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_iterated_one h2_c s).intervalIntegrable s r₁),
      intervalIntegral.integral_const]
  rw [hstep1, hiv, hig]
  set Iw := ∫ r₂ in s..r₁, (W r₂ - W s)
  simp only [smul_add, smul_sub, smul_smul]
  rw [show γ * γ = γ ^ 2 by ring, show γ * σ = σ * γ by ring]
  module

private lemma uldV_taylor_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldV γ u f W z₀ t = uldTaylorMainV γ u f W z₀ s t + uldTaylorRemV γ u f W z₀ s t := by
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  let H₀ := hessianOperator f xs
  let T₀ := thirdDerivMap f xs
  let dw : ℝ → Euc d := fun r ↦ W r - W s
  let dv : ℝ → Euc d := fun r ↦ v r - vs - σ • dw r
  let dg : ℝ → Euc d := fun r ↦ gradient f (x r) - gradient f xs
  let L : Euc d →L[ℝ] Euc d := (γ ^ 2) • ContinuousLinearMap.id ℝ (Euc d) - u • H₀
  let h := t - s
  obtain ⟨hf1, hv_c, hx_c, hg_c, h2_c⟩ := uld_curve_cont hf γ u hW z₀
  have h3_c : Continuous (thirdDerivMap f) := continuous_thirdDerivMap_of_three hf3
  have hdw_c : Continuous dw := hW.sub continuous_const
  have hdv_c : Continuous dv := (hv_c.sub continuous_const).sub (hdw_c.const_smul σ)
  have hdg_c : Continuous dg := hg_c.sub continuous_const
  have hV₂ : ∫ r₁ in s..t, ∫ r₂ in s..r₁, v r₂ =
      ((1 / 2 : ℝ) * h ^ 2) • vs + σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, dw r₂) -
        ((1 / 6 : ℝ) * h ^ 3) • (γ • vs + u • gradient f xs) -
        (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dw r₃) -
        γ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dv r₃) -
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dg r₃) := by
    have hpt : v = fun r₂ ↦ vs + σ • dw r₂ -
        γ • (∫ r₃ in s..r₂, (vs + σ • dw r₃ + dv r₃)) -
        u • (∫ r₃ in s..r₂, (gradient f xs + dg r₃)) := by
      funext r₂
      have hsub := eq_add_of_sub_eq' (uldV_sub_eq_integral hf1 γ u hW z₀ s r₂)
      have hv_sp : (fun r₃ ↦ uldV γ u f W z₀ r₃) = fun r₃ ↦ vs + σ • dw r₃ + dv r₃ := by
        funext r₃; dsimp [v, vs, σ, dw, dv]; abel
      have hg_sp : (fun r₃ ↦ gradient f (uldX γ u f W z₀ r₃)) =
          fun r₃ ↦ gradient f xs + dg r₃ := by
        funext r₃; dsimp [x, xs, dg]; abel
      dsimp only [v, vs, x, σ, dw]
      rw [hsub, hv_sp, hg_sp]
      module
    have hc_vs : Continuous (fun _ : ℝ ↦ vs) := continuous_const
    have hc_sdw : Continuous fun r ↦ σ • dw r := hdw_c.const_smul σ
    have hc_vssdw : Continuous fun r ↦ vs + σ • dw r := hc_vs.add hc_sdw
    have hc_gxs : Continuous (fun _ : ℝ ↦ gradient f xs) := continuous_const
    have hB : Continuous fun r₂ ↦ γ • ∫ r₃ in s..r₂, (vs + σ • dw r₃ + dv r₃) :=
      (continuous_iterated_one (hc_vssdw.add hdv_c) s).const_smul γ
    have hC : Continuous fun r₂ ↦ u • ∫ r₃ in s..r₂, (gradient f xs + dg r₃) :=
      (continuous_iterated_one (hc_gxs.add hdg_c) s).const_smul u
    have hAB : Continuous fun r₂ ↦
        (vs + σ • dw r₂) - γ • ∫ r₃ in s..r₂, (vs + σ • dw r₃ + dv r₃) := hc_vssdw.sub hB
    conv_lhs => rw [hpt]
    rw [iterated2_sub hAB hC s t, iterated2_sub hc_vssdw hB s t,
      iterated2_add hc_vs hc_sdw s t,
      iterated2_const s t vs, iterated2_smul σ dw s t,
      iterated2_smul γ _ s t, iterated2_smul u _ s t,
      iterated3_add hc_vssdw hdv_c s t,
      iterated3_add hc_vs hc_sdw s t,
      iterated3_const s t vs, iterated3_smul σ dw s t,
      iterated3_add hc_gxs hdg_c s t, iterated3_const s t (gradient f xs)]
    dsimp only [h]
    set Idw2 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, dw r₂
    set Idw3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dw r₃
    set Idv3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dv r₃
    set Idg3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dg r₃
    simp only [smul_add, smul_smul]
    rw [show γ * ((1 / 6 : ℝ) * (t - s) ^ 3) = (1 / 6 : ℝ) * (t - s) ^ 3 * γ by ring,
      show u * ((1 / 6 : ℝ) * (t - s) ^ 3) = (1 / 6 : ℝ) * (t - s) ^ 3 * u by ring,
      show γ * σ = σ * γ by ring]
    module
  have hLV₂ : γ ^ 2 • (∫ r₁ in s..t, ∫ r₂ in s..r₁, v r₂) -
      u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, H₀ (v r₂)) =
      L (∫ r₁ in s..t, ∫ r₂ in s..r₁, v r₂) := by
    rw [← clm_integral_iterated2 H₀ hv_c s t]
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rfl
  have hL_split : L (∫ r₁ in s..t, ∫ r₂ in s..r₁, v r₂) =
      ((1 / 2 : ℝ) * h ^ 2) • (γ ^ 2 • vs - u • H₀ vs) +
        σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, (γ ^ 2 • dw r₂ - u • H₀ (dw r₂))) -
        ((1 / 6 : ℝ) * h ^ 3) •
          (γ ^ 2 • (γ • vs + u • gradient f xs) - u • H₀ (γ • vs + u • gradient f xs)) -
        (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (γ ^ 2 • dw r₃ - u • H₀ (dw r₃))) +
        (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          γ • (u • H₀ (dv r₃) - γ ^ 2 • dv r₃)) +
        (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          u • (u • H₀ (dg r₃) - γ ^ 2 • dg r₃)) := by
    rw [hV₂, map_sub, map_sub, map_sub, map_sub, map_add,
      map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
    have hLw2 : L (∫ r₁ in s..t, ∫ r₂ in s..r₁, dw r₂) =
        ∫ r₁ in s..t, ∫ r₂ in s..r₁, (γ ^ 2 • dw r₂ - u • H₀ (dw r₂)) := by
      rw [clm_integral_iterated2 L hdw_c s t]
      refine intervalIntegral.integral_congr fun r₁ _ ↦ intervalIntegral.integral_congr
        fun r₂ _ ↦ ?_
      simp [L]
    have hLw3 : L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dw r₃) =
        ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (γ ^ 2 • dw r₃ - u • H₀ (dw r₃)) := by
      rw [clm_integral_iterated3 L hdw_c s t]
      refine intervalIntegral.integral_congr fun r₁ _ ↦ intervalIntegral.integral_congr
        fun r₂ _ ↦ intervalIntegral.integral_congr fun r₃ _ ↦ ?_
      simp [L]
    rw [hLw2, hLw3, neg_smul_lin_sub3 γ u γ H₀ hdv_c s t, neg_smul_lin_sub3 γ u u H₀ hdg_c s t]
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    abel
  have hG₂ : (γ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, gradient f (x r₂)) =
      ((1 / 2 : ℝ) * h ^ 2) • ((u * γ) • gradient f xs) +
        ((1 / 6 : ℝ) * h ^ 3) • ((u * γ) • H₀ vs) +
        (u * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (hessianOperator f (x r₃) (v r₃) - H₀ vs)) := by
    have hpt : (fun r₂ ↦ gradient f (x r₂)) = fun r₂ ↦
        gradient f xs + ∫ r₃ in s..r₂, (H₀ vs + (hessianOperator f (x r₃) (v r₃) - H₀ vs)) := by
      funext r₂
      have hsub := eq_add_of_sub_eq'
        (grad_curve_sub_eq_integral hf (hasDerivAt_uldX hf1 γ u hW z₀) hv_c s r₂)
      rw [hsub]
      congr 1
      exact intervalIntegral.integral_congr fun r₃ _ ↦ by abel
    have hc_gxs : Continuous (fun _ : ℝ ↦ gradient f xs) := continuous_const
    have hc_H0vs : Continuous (fun _ : ℝ ↦ H₀ vs) := continuous_const
    have hc_dh2 : Continuous fun r₃ ↦ hessianOperator f (x r₃) (v r₃) - H₀ vs :=
      h2_c.sub continuous_const
    have hc_in : Continuous fun r₂ ↦
        ∫ r₃ in s..r₂, (H₀ vs + (hessianOperator f (x r₃) (v r₃) - H₀ vs)) :=
      continuous_iterated_one (hc_H0vs.add hc_dh2) s
    rw [hpt, iterated2_add hc_gxs hc_in s t, iterated2_const s t (gradient f xs),
      iterated3_add hc_H0vs hc_dh2 s t, iterated3_const s t (H₀ vs),
      smul_add, smul_add, smul_smul, smul_smul, mul_comm γ u]
    rw [show u * γ * ((1 / 2 : ℝ) * h ^ 2) = (1 / 2 : ℝ) * h ^ 2 * (u * γ) by ring,
      show u * γ * ((1 / 6 : ℝ) * h ^ 3) = (1 / 6 : ℝ) * h ^ 3 * (u * γ) by ring,
      ← smul_smul ((1 / 2 : ℝ) * h ^ 2), ← smul_smul ((1 / 6 : ℝ) * h ^ 3)]
    abel
  have hH_diff : ∫ r₁ in s..t, ∫ r₂ in s..r₁, (hessianOperator f (x r₂) - H₀) (v r₂) =
      ((1 / 6 : ℝ) * h ^ 3) • T₀ vs vs +
        σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, T₀ vs ((r₂ - s) • dw r₂)) +
        (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs)) +
        σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂))) := by
    have h3_c' : Continuous fun r₃ ↦ thirdDerivMap f (x r₃) (v r₃) :=
      (h3_c.comp hx_c).clm_apply hv_c
    have h_in2 : ∀ r₂, (hessianOperator f (x r₂) - H₀) (v r₂) =
        (r₂ - s) • T₀ vs vs + σ • T₀ vs ((r₂ - s) • dw r₂) +
          (∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs)) +
          σ • (∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂))) :=
      fun r₂ ↦ by
        rw [hessian_curve_sub_eq_integral hf3 (hasDerivAt_uldX hf1 γ u hW z₀) hv_c s r₂]
        have h_ev1 : (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃)) (v r₂ - σ • dw r₂) =
            ∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) := by
          simpa only [ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ (Euc d) (v r₂ - σ • dw r₂)).intervalIntegral_comp_comm
              (h3_c'.intervalIntegrable s r₂)).symm
        have h_ev2 : (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃)) (dw r₂) =
            ∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃) (dw r₂) := by
          simpa only [ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ (Euc d) (dw r₂)).intervalIntegral_comp_comm
              (h3_c'.intervalIntegrable s r₂)).symm
        have hv_sp : v r₂ = (v r₂ - σ • dw r₂) + σ • dw r₂ := by abel
        have happ : (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃)) (v r₂) =
            (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂)) +
              σ • (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃) (dw r₂)) := by
          conv_lhs => rw [hv_sp]
          rw [map_add, map_smul]
          rw [h_ev1, h_ev2]
        have h_1 : ∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) =
            (r₂ - s) • T₀ vs vs +
              ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs) := by
          have hc_d : Continuous fun r₃ ↦
              thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs :=
            (h3_c'.clm_apply continuous_const).sub continuous_const
          rw [show (fun r₃ ↦ thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂)) = fun r₃ ↦
              T₀ vs vs + (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs) by
            funext r₃; abel]
          rw [intervalIntegral.integral_add intervalIntegrable_const (hc_d.intervalIntegrable s r₂),
            intervalIntegral.integral_const]
        have h_2 : ∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃) (dw r₂) =
            T₀ vs ((r₂ - s) • dw r₂) +
              ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂)) := by
          have hc_d : Continuous fun r₃ ↦ thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂) :=
            (h3_c'.clm_apply continuous_const).sub continuous_const
          rw [show (fun r₃ ↦ thirdDerivMap f (x r₃) (v r₃) (dw r₂)) = fun r₃ ↦
              T₀ vs (dw r₂) + (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂)) by
            funext r₃; abel]
          rw [intervalIntegral.integral_add intervalIntegrable_const (hc_d.intervalIntegrable s r₂),
            intervalIntegral.integral_const, map_smul]
        change (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃)) (v r₂) = _
        rw [happ, h_1, h_2, smul_add]
        abel
    have hc_t1 : Continuous fun r₂ ↦ (r₂ - s) • T₀ vs vs :=
      (continuous_id.sub continuous_const).smul continuous_const
    have hc_t2 : Continuous fun r₂ ↦ σ • T₀ vs ((r₂ - s) • dw r₂) :=
      (continuous_const.clm_apply ((continuous_id.sub continuous_const).smul hdw_c)).const_smul σ
    have hc_t3 : Continuous fun r₂ ↦
        ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs) := by
      have hpt : (fun r₂ ↦
            ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs)) =
          fun r₂ ↦ (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃)) (v r₂ - σ • dw r₂) -
            (r₂ - s) • T₀ vs vs := by
        funext r₂
        have h_ev1 := (ContinuousLinearMap.apply ℝ (Euc d)
          (v r₂ - σ • dw r₂)).intervalIntegral_comp_comm
          (h3_c'.intervalIntegrable (μ := volume) s r₂)
        dsimp only [ContinuousLinearMap.apply_apply] at h_ev1
        rw [intervalIntegral.integral_sub
            ((h3_c'.clm_apply continuous_const).intervalIntegrable s r₂) intervalIntegrable_const,
          intervalIntegral.integral_const, h_ev1]
      rw [hpt]
      exact ((continuous_iterated_one h3_c' s).clm_apply (hv_c.sub (hdw_c.const_smul σ))).sub hc_t1
    have hc_t4 : Continuous fun r₂ ↦
        ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂)) := by
      have hpt : (fun r₂ ↦
            ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂))) =
          fun r₂ ↦ (∫ r₃ in s..r₂, thirdDerivMap f (x r₃) (v r₃)) (dw r₂) -
            (r₂ - s) • T₀ vs (dw r₂) := by
        funext r₂
        have h_ev2 := (ContinuousLinearMap.apply ℝ (Euc d) (dw r₂)).intervalIntegral_comp_comm
          (h3_c'.intervalIntegrable (μ := volume) s r₂)
        dsimp only [ContinuousLinearMap.apply_apply] at h_ev2
        rw [intervalIntegral.integral_sub
            ((h3_c'.clm_apply continuous_const).intervalIntegrable s r₂) intervalIntegrable_const,
          intervalIntegral.integral_const, h_ev2]
      rw [hpt]
      exact ((continuous_iterated_one h3_c' s).clm_apply hdw_c).sub
        ((continuous_id.sub continuous_const).smul (continuous_const.clm_apply hdw_c))
    have hc_t12 : Continuous fun r₂ ↦ (r₂ - s) • T₀ vs vs + σ • T₀ vs ((r₂ - s) • dw r₂) :=
      hc_t1.add hc_t2
    have hc_t123 : Continuous fun r₂ ↦
        (r₂ - s) • T₀ vs vs + σ • T₀ vs ((r₂ - s) • dw r₂) +
          ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs) :=
      hc_t12.add hc_t3
    have hc_st4 : Continuous fun r₂ ↦
        σ • ∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂)) :=
      hc_t4.const_smul σ
    have hpt_all : (fun r₂ ↦ (hessianOperator f (x r₂) - H₀) (v r₂)) = fun r₂ ↦
        (r₂ - s) • T₀ vs vs + σ • T₀ vs ((r₂ - s) • dw r₂) +
          (∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (v r₂ - σ • dw r₂) - T₀ vs vs)) +
          σ • (∫ r₃ in s..r₂, (thirdDerivMap f (x r₃) (v r₃) (dw r₂) - T₀ vs (dw r₂))) :=
      funext h_in2
    rw [hpt_all, iterated2_add hc_t123 hc_st4 s t, iterated2_add hc_t12 hc_t3 s t,
      iterated2_add hc_t1 hc_t2 s t]
    have ht1 : ∫ r₁ in s..t, ∫ r₂ in s..r₁, (r₂ - s) • T₀ vs vs =
        ((1 / 6 : ℝ) * h ^ 3) • T₀ vs vs := by
      simp_rw [integral_sub_one_smul s _ (T₀ vs vs)]
      exact integral_sub_two_half_smul s t (T₀ vs vs)
    rw [ht1, iterated2_smul σ _ s t, iterated2_smul σ _ s t]
  have hH_all : u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, hessianOperator f (x r₂) (v r₂)) =
      u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, H₀ (v r₂)) +
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, (hessianOperator f (x r₂) - H₀) (v r₂)) := by
    have hpt : (fun r₂ ↦ hessianOperator f (x r₂) (v r₂)) = fun r₂ ↦
        H₀ (v r₂) + (hessianOperator f (x r₂) - H₀) (v r₂) := by funext r₂; simp
    have hc_H0v : Continuous fun r₂ ↦ H₀ (v r₂) := continuous_const.clm_apply hv_c
    have hc_dHv : Continuous fun r₂ ↦ (hessianOperator f (x r₂) - H₀) (v r₂) :=
      ((hf.continuous_hessianOperator.comp hx_c).sub continuous_const).clm_apply hv_c
    rw [hpt, iterated2_add hc_H0v hc_dHv s t, smul_add]
  have hstep : v t =
      vs - h • (γ • vs + u • gradient f xs) + σ • (W t - W s) -
        (σ * γ) • (∫ r₂ in s..t, (W r₂ - W s)) +
        γ ^ 2 • (∫ r₂ in s..t, ∫ r₃ in s..r₂, v r₃) +
        (γ * u) • (∫ r₂ in s..t, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        u • (∫ r₂ in s..t, ∫ r₃ in s..r₂, hessianOperator f (x r₃) (v r₃)) :=
    uldV_sub_step2 hf γ u hW z₀ s t
  change v t = uldTaylorMainV γ u f W z₀ s t + uldTaylorRemV γ u f W z₀ s t
  rw [hstep, hH_all]
  have hrearr : vs - h • (γ • vs + u • gradient f xs) + σ • (W t - W s) -
        (σ * γ) • (∫ r₂ in s..t, (W r₂ - W s)) +
        γ ^ 2 • (∫ r₂ in s..t, ∫ r₃ in s..r₂, v r₃) +
        (γ * u) • (∫ r₂ in s..t, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        (u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, H₀ (v r₂)) +
          u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, (hessianOperator f (x r₂) - H₀) (v r₂))) =
      vs - h • (γ • vs + u • gradient f xs) + σ • (W t - W s) -
        (σ * γ) • (∫ r₂ in s..t, (W r₂ - W s)) +
        (γ ^ 2 • (∫ r₂ in s..t, ∫ r₃ in s..r₂, v r₃) -
          u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, H₀ (v r₂))) +
        (γ * u) • (∫ r₂ in s..t, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, (hessianOperator f (x r₂) - H₀) (v r₂)) := by
    abel
  rw [hrearr, hLV₂, hL_split, hG₂, hH_diff]
  dsimp only [uldTaylorMainV, uldTaylorRemV, x, v, σ, xs, vs, H₀, T₀, dw, dv, dg, L, h]
  set Iw1 := ∫ r in s..t, (W r - W s)
  set ILw2 := ∫ r₁ in s..t, ∫ r₂ in s..r₁,
    (γ ^ 2 • (W r₂ - W s) - u • hessianOperator f (uldX γ u f W z₀ s) (W r₂ - W s))
  set ILw3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    (γ ^ 2 • (W r₃ - W s) - u • hessianOperator f (uldX γ u f W z₀ s) (W r₃ - W s))
  set ITw := ∫ r₁ in s..t, ∫ r₂ in s..r₁,
    thirdDerivMap f (uldX γ u f W z₀ s) (uldV γ u f W z₀ s) ((r₂ - s) • (W r₂ - W s))
  set IR1 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    γ • (u • hessianOperator f (uldX γ u f W z₀ s)
        (uldV γ u f W z₀ r₃ - uldV γ u f W z₀ s - sigmaVal γ u • (W r₃ - W s)) -
      γ ^ 2 • (uldV γ u f W z₀ r₃ - uldV γ u f W z₀ s - sigmaVal γ u • (W r₃ - W s)))
  set IR2 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    u • (u • hessianOperator f (uldX γ u f W z₀ s)
        (gradient f (uldX γ u f W z₀ r₃) - gradient f (uldX γ u f W z₀ s)) -
      γ ^ 2 • (gradient f (uldX γ u f W z₀ r₃) - gradient f (uldX γ u f W z₀ s)))
  set IR3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    (hessianOperator f (uldX γ u f W z₀ r₃) (uldV γ u f W z₀ r₃) -
      hessianOperator f (uldX γ u f W z₀ s) (uldV γ u f W z₀ s))
  set IR4 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    (thirdDerivMap f (uldX γ u f W z₀ r₃) (uldV γ u f W z₀ r₃)
        (uldV γ u f W z₀ r₂ - sigmaVal γ u • (W r₂ - W s)) -
      thirdDerivMap f (uldX γ u f W z₀ s) (uldV γ u f W z₀ s) (uldV γ u f W z₀ s))
  set IR5 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    (thirdDerivMap f (uldX γ u f W z₀ r₃) (uldV γ u f W z₀ r₃) (W r₂ - W s) -
      thirdDerivMap f (uldX γ u f W z₀ s) (uldV γ u f W z₀ s) (W r₂ - W s))
  simp only [smul_add, smul_sub, smul_smul]
  rw [show u * γ = γ * u by ring, show u * sigmaVal γ u = sigmaVal γ u * u by ring]
  module

private lemma uldX_taylor_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldX γ u f W z₀ t = uldTaylorMainX γ u f W z₀ s t + uldTaylorRemX γ u f W z₀ s t := by
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  let H₀ := hessianOperator f xs
  let T₀ := thirdDerivMap f xs
  let dw : ℝ → Euc d := fun r ↦ W r - W s
  let dvx : ℝ → Euc d := fun r ↦ v r - vs
  let dg : ℝ → Euc d := fun r ↦ gradient f (x r) - gradient f xs
  let L : Euc d →L[ℝ] Euc d := (γ ^ 2) • ContinuousLinearMap.id ℝ (Euc d) - u • H₀
  let h := t - s
  obtain ⟨hf1, hv_c, hx_c, hg_c, h2_c⟩ := uld_curve_cont hf γ u hW z₀
  have h3_c : Continuous (thirdDerivMap f) := continuous_thirdDerivMap_of_three hf3
  have hdw_c : Continuous dw := hW.sub continuous_const
  have hdvx_c : Continuous dvx := hv_c.sub continuous_const
  have hdg_c : Continuous dg := hg_c.sub continuous_const
  have hV₃ : ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃ =
      ((1 / 6 : ℝ) * h ^ 3) • vs + σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dw r₃) -
        ((1 / 24 : ℝ) * h ^ 4) • (γ • vs + u • gradient f xs) -
        γ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, dvx r₄) -
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, dg r₄) := by
    have hpt : v = fun r₃ ↦ vs + σ • dw r₃ - γ • (∫ r₄ in s..r₃, (vs + dvx r₄)) -
        u • (∫ r₄ in s..r₃, (gradient f xs + dg r₄)) := by
      funext r₃
      have hsub := eq_add_of_sub_eq' (uldV_sub_eq_integral hf1 γ u hW z₀ s r₃)
      have hv_sp : (fun r₄ ↦ uldV γ u f W z₀ r₄) = fun r₄ ↦ vs + dvx r₄ := by
        funext r₄; dsimp [v, vs, dvx]; abel
      have hg_sp : (fun r₄ ↦ gradient f (uldX γ u f W z₀ r₄)) =
          fun r₄ ↦ gradient f xs + dg r₄ := by
        funext r₄; dsimp [x, xs, dg]; abel
      dsimp only [v, vs, x, σ, dw]
      rw [hsub, hv_sp, hg_sp]
      module
    have hc_vs : Continuous (fun _ : ℝ ↦ vs) := continuous_const
    have hc_sdw : Continuous fun r ↦ σ • dw r := hdw_c.const_smul σ
    have hc_vssdw : Continuous fun r ↦ vs + σ • dw r := hc_vs.add hc_sdw
    have hc_gxs : Continuous (fun _ : ℝ ↦ gradient f xs) := continuous_const
    have hB : Continuous fun r₃ ↦ γ • ∫ r₄ in s..r₃, (vs + dvx r₄) :=
      (continuous_iterated_one (hc_vs.add hdvx_c) s).const_smul γ
    have hC : Continuous fun r₃ ↦ u • ∫ r₄ in s..r₃, (gradient f xs + dg r₄) :=
      (continuous_iterated_one (hc_gxs.add hdg_c) s).const_smul u
    have hAB : Continuous fun r₃ ↦ (vs + σ • dw r₃) - γ • ∫ r₄ in s..r₃, (vs + dvx r₄) :=
      hc_vssdw.sub hB
    conv_lhs => rw [hpt]
    rw [iterated3_sub hAB hC s t, iterated3_sub hc_vssdw hB s t,
      iterated3_add hc_vs hc_sdw s t,
      iterated3_const s t vs, iterated3_smul σ dw s t,
      iterated3_smul γ _ s t, iterated3_smul u _ s t,
      iterated4_add hc_vs hdvx_c s t, iterated4_const s t vs,
      iterated4_add hc_gxs hdg_c s t, iterated4_const s t (gradient f xs)]
    dsimp only [h]
    set Idw3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dw r₃
    set Idvx4 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, dvx r₄
    set Idg4 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, dg r₄
    simp only [smul_add, smul_smul]
    rw [show γ * ((1 / 24 : ℝ) * (t - s) ^ 4) = (1 / 24 : ℝ) * (t - s) ^ 4 * γ by ring,
      show u * ((1 / 24 : ℝ) * (t - s) ^ 4) = (1 / 24 : ℝ) * (t - s) ^ 4 * u by ring]
    module
  have hLV₃ : γ ^ 2 • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) -
      u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, H₀ (v r₃)) =
      L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) := by
    rw [← clm_integral_iterated3 H₀ hv_c s t]
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rfl
  have hL_split : L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) =
      ((1 / 6 : ℝ) * h ^ 3) • (γ ^ 2 • vs - u • H₀ vs) +
        σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (γ ^ 2 • dw r₃ - u • H₀ (dw r₃))) -
        ((1 / 24 : ℝ) * h ^ 4) •
          (γ ^ 2 • (γ • vs + u • gradient f xs) - u • H₀ (γ • vs + u • gradient f xs)) +
        (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
          γ • (u • H₀ (dvx r₄) - γ ^ 2 • dvx r₄)) +
        (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
          u • (u • H₀ (dg r₄) - γ ^ 2 • dg r₄)) := by
    rw [hV₃, map_sub, map_sub, map_sub, map_add,
      map_smul, map_smul, map_smul, map_smul, map_smul]
    have hLw3 : L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, dw r₃) =
        ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (γ ^ 2 • dw r₃ - u • H₀ (dw r₃)) := by
      rw [clm_integral_iterated3 L hdw_c s t]
      refine intervalIntegral.integral_congr fun r₁ _ ↦ intervalIntegral.integral_congr
        fun r₂ _ ↦ intervalIntegral.integral_congr fun r₃ _ ↦ ?_
      simp [L]
    rw [hLw3, neg_smul_lin_sub4 γ u γ H₀ hdvx_c s t, neg_smul_lin_sub4 γ u u H₀ hdg_c s t]
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    abel
  have hG₃ : (γ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) =
      ((1 / 6 : ℝ) * h ^ 3) • ((γ * u) • gradient f xs) +
        ((1 / 24 : ℝ) * h ^ 4) • ((u * γ) • H₀ vs) +
        (u * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
          (hessianOperator f (x r₄) (v r₄) - H₀ vs)) := by
    have hpt : (fun r₃ ↦ gradient f (x r₃)) = fun r₃ ↦
        gradient f xs + ∫ r₄ in s..r₃, (H₀ vs + (hessianOperator f (x r₄) (v r₄) - H₀ vs)) := by
      funext r₃
      have hsub := eq_add_of_sub_eq'
        (grad_curve_sub_eq_integral hf (hasDerivAt_uldX hf1 γ u hW z₀) hv_c s r₃)
      rw [hsub]
      congr 1
      exact intervalIntegral.integral_congr fun r₄ _ ↦ by abel
    have hc_gxs : Continuous (fun _ : ℝ ↦ gradient f xs) := continuous_const
    have hc_H0vs : Continuous (fun _ : ℝ ↦ H₀ vs) := continuous_const
    have hc_dh2 : Continuous fun r₄ ↦ hessianOperator f (x r₄) (v r₄) - H₀ vs :=
      h2_c.sub continuous_const
    have hc_in : Continuous fun r₃ ↦
        ∫ r₄ in s..r₃, (H₀ vs + (hessianOperator f (x r₄) (v r₄) - H₀ vs)) :=
      continuous_iterated_one (hc_H0vs.add hc_dh2) s
    rw [hpt, iterated3_add hc_gxs hc_in s t, iterated3_const s t (gradient f xs),
      iterated4_add hc_H0vs hc_dh2 s t, iterated4_const s t (H₀ vs),
      smul_add, smul_add, smul_smul, smul_smul]
    rw [show γ * u * ((1 / 6 : ℝ) * h ^ 3) = (1 / 6 : ℝ) * h ^ 3 * (γ * u) by ring,
      show γ * u * ((1 / 24 : ℝ) * h ^ 4) = (1 / 24 : ℝ) * h ^ 4 * (u * γ) by ring,
      show γ * u = u * γ by ring,
      ← smul_smul ((1 / 6 : ℝ) * h ^ 3), ← smul_smul ((1 / 24 : ℝ) * h ^ 4)]
    rw [show u * γ = γ * u by ring]
    abel
  have hH_diff : ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
        (hessianOperator f (x r₃) - H₀) (v r₃) =
      ((1 / 24 : ℝ) * h ^ 4) • T₀ vs vs +
        ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
          (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs) := by
    have h3_c' : Continuous fun r₄ ↦ thirdDerivMap f (x r₄) (v r₄) :=
      (h3_c.comp hx_c).clm_apply hv_c
    have h_in3 : ∀ r₃, (hessianOperator f (x r₃) - H₀) (v r₃) =
        (r₃ - s) • T₀ vs vs +
          ∫ r₄ in s..r₃, (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs) := fun r₃ ↦ by
      rw [hessian_curve_sub_eq_integral hf3 (hasDerivAt_uldX hf1 γ u hW z₀) hv_c s r₃]
      have h_ev : (∫ r₄ in s..r₃, thirdDerivMap f (x r₄) (v r₄)) (v r₃) =
          ∫ r₄ in s..r₃, thirdDerivMap f (x r₄) (v r₄) (v r₃) := by
        simpa only [ContinuousLinearMap.apply_apply] using
          ((ContinuousLinearMap.apply ℝ (Euc d) (v r₃)).intervalIntegral_comp_comm
            (h3_c'.intervalIntegrable s r₃)).symm
      change (∫ r₄ in s..r₃, thirdDerivMap f (x r₄) (v r₄)) (v r₃) =
        (r₃ - s) • T₀ vs vs +
          ∫ r₄ in s..r₃, (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs)
      have hpt : (fun r₄ ↦ thirdDerivMap f (x r₄) (v r₄) (v r₃)) = fun r₄ ↦
          T₀ vs vs + (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs) := by
        funext r₄; abel
      have hc_d : Continuous fun r₄ ↦ thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs :=
        (h3_c'.clm_apply continuous_const).sub continuous_const
      rw [h_ev, hpt, intervalIntegral.integral_add intervalIntegrable_const
          (hc_d.intervalIntegrable s r₃),
        intervalIntegral.integral_const]
    have hc_lin : Continuous fun r₃ ↦ (r₃ - s) • T₀ vs vs :=
      (continuous_id.sub continuous_const).smul continuous_const
    have hc_t4 : Continuous fun r₃ ↦
        ∫ r₄ in s..r₃, (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs) := by
      have hpt : (fun r₃ ↦
            ∫ r₄ in s..r₃, (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs)) =
          fun r₃ ↦ (∫ r₄ in s..r₃, thirdDerivMap f (x r₄) (v r₄)) (v r₃) -
            (r₃ - s) • T₀ vs vs := by
        funext r₃
        have h_ev := (ContinuousLinearMap.apply ℝ (Euc d) (v r₃)).intervalIntegral_comp_comm
          (h3_c'.intervalIntegrable (μ := volume) s r₃)
        dsimp only [ContinuousLinearMap.apply_apply] at h_ev
        rw [intervalIntegral.integral_sub
            ((h3_c'.clm_apply continuous_const).intervalIntegrable s r₃) intervalIntegrable_const,
          intervalIntegral.integral_const, h_ev]
      rw [hpt]
      exact ((continuous_iterated_one h3_c' s).clm_apply hv_c).sub hc_lin
    have hpt_all : (fun r₃ ↦ (hessianOperator f (x r₃) - H₀) (v r₃)) = fun r₃ ↦
        (r₃ - s) • T₀ vs vs +
          ∫ r₄ in s..r₃, (thirdDerivMap f (x r₄) (v r₄) (v r₃) - T₀ vs vs) :=
      funext h_in3
    rw [hpt_all, iterated3_add hc_lin hc_t4 s t]
    have ht1 : ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (r₃ - s) • T₀ vs vs =
        ((1 / 24 : ℝ) * h ^ 4) • T₀ vs vs := by
      have hm : ∀ r₁, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (r₃ - s) • T₀ vs vs =
          ((1 / 6 : ℝ) * (r₁ - s) ^ 3) • T₀ vs vs := fun r₁ ↦ by
        simp_rw [integral_sub_one_smul s _ (T₀ vs vs)]
        exact integral_sub_two_half_smul s r₁ (T₀ vs vs)
      simp_rw [hm]
      exact integral_sub_three_sixth_smul s t (T₀ vs vs)
    rw [ht1]
  have hH_all : u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
        hessianOperator f (x r₃) (v r₃)) =
      u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, H₀ (v r₃)) +
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (hessianOperator f (x r₃) - H₀) (v r₃)) := by
    have hpt : (fun r₃ ↦ hessianOperator f (x r₃) (v r₃)) = fun r₃ ↦
        H₀ (v r₃) + (hessianOperator f (x r₃) - H₀) (v r₃) := by funext r₃; simp
    have hc_H0v : Continuous fun r₃ ↦ H₀ (v r₃) := continuous_const.clm_apply hv_c
    have hc_dHv : Continuous fun r₃ ↦ (hessianOperator f (x r₃) - H₀) (v r₃) :=
      ((hf.continuous_hessianOperator.comp hx_c).sub continuous_const).clm_apply hv_c
    rw [hpt, iterated3_add hc_H0v hc_dHv s t, smul_add]
  have hx_eq := eq_add_of_sub_eq' (uldX_sub_eq_integral hf1 γ u hW z₀ s t)
  change x t = xs + ∫ r₁ in s..t, v r₁ at hx_eq
  have hv_int : ∫ r₁ in s..t, v r₁ =
      h • vs - ((1 / 2 : ℝ) * h ^ 2) • (γ • vs + u • gradient f xs) +
        σ • (∫ r₁ in s..t, dw r₁) - (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, dw r₂) +
        γ ^ 2 • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) +
        (γ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          hessianOperator f (x r₃) (v r₃)) := by
    have h1 : IntervalIntegrable (fun _ ↦ vs) volume s t := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun r₁ ↦ (r₁ - s) • (γ • vs + u • gradient f xs))
        volume s t :=
      ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable s t
    have h3 : IntervalIntegrable (fun r₁ ↦ σ • dw r₁) volume s t :=
      (hdw_c.const_smul σ).intervalIntegrable s t
    have h4 : IntervalIntegrable (fun r₁ ↦ (σ * γ) • ∫ r₂ in s..r₁, dw r₂) volume s t :=
      ((continuous_iterated_one hdw_c s).const_smul (σ * γ)).intervalIntegrable s t
    have h5 : IntervalIntegrable
        (fun r₁ ↦ γ ^ 2 • ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) volume s t :=
      ((continuous_iterated_two hv_c s).const_smul (γ ^ 2)).intervalIntegrable s t
    have h6 : IntervalIntegrable
        (fun r₁ ↦ (γ * u) • ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) volume s t :=
      ((continuous_iterated_two hg_c s).const_smul (γ * u)).intervalIntegrable s t
    have h7 : IntervalIntegrable
        (fun r₁ ↦ u • ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, hessianOperator f (x r₃) (v r₃))
        volume s t :=
      ((continuous_iterated_two h2_c s).const_smul u).intervalIntegrable s t
    rw [intervalIntegral.integral_congr fun r₁ _ ↦
        show v r₁ = (((vs - (r₁ - s) • (γ • vs + u • gradient f xs) + σ • dw r₁ -
          (σ * γ) • (∫ r₂ in s..r₁, dw r₂)) +
          γ ^ 2 • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃)) +
          (γ * u) • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃))) -
          u • (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, hessianOperator f (x r₃) (v r₃)) by
          simpa only [] using uldV_sub_step2 hf γ u hW z₀ s r₁]
    rw [intervalIntegral.integral_sub (((((h1.sub h2).add h3).sub h4).add h5).add h6) h7,
      intervalIntegral.integral_add ((((h1.sub h2).add h3).sub h4).add h5) h6,
      intervalIntegral.integral_add (((h1.sub h2).add h3).sub h4) h5,
      intervalIntegral.integral_sub ((h1.sub h2).add h3) h4,
      intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, integral_sub_one_smul,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul]
  change x t = uldTaylorMainX γ u f W z₀ s t + uldTaylorRemX γ u f W z₀ s t
  rw [hx_eq, hv_int, hH_all]
  have hrearr : xs + (h • vs - ((1 / 2 : ℝ) * h ^ 2) • (γ • vs + u • gradient f xs) +
        σ • (∫ r₁ in s..t, dw r₁) - (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, dw r₂) +
        γ ^ 2 • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) +
        (γ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        (u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, H₀ (v r₃)) +
          u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
            (hessianOperator f (x r₃) - H₀) (v r₃)))) =
      xs + h • vs - ((1 / 2 : ℝ) * h ^ 2) • (γ • vs + u • gradient f xs) +
        σ • (∫ r₁ in s..t, dw r₁) - (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, dw r₂) +
        (γ ^ 2 • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, v r₃) -
          u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, H₀ (v r₃))) +
        (γ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, gradient f (x r₃)) -
        u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (hessianOperator f (x r₃) - H₀) (v r₃)) := by
    abel
  rw [hrearr, hLV₃, hL_split, hG₃, hH_diff]
  dsimp only [uldTaylorMainX, uldTaylorRemX, x, v, σ, xs, vs, H₀, T₀, dw, dvx, dg, L, h]
  set Iw1 := ∫ r in s..t, (W r - W s)
  set Iw2 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, (W r₂ - W s)
  set ILw3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
    (γ ^ 2 • (W r₃ - W s) - u • hessianOperator f (uldX γ u f W z₀ s) (W r₃ - W s))
  set IR1 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
    γ • (u • hessianOperator f (uldX γ u f W z₀ s) (uldV γ u f W z₀ r₄ - uldV γ u f W z₀ s) -
      γ ^ 2 • (uldV γ u f W z₀ r₄ - uldV γ u f W z₀ s))
  set IR2 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
    u • (u • hessianOperator f (uldX γ u f W z₀ s)
        (gradient f (uldX γ u f W z₀ r₄) - gradient f (uldX γ u f W z₀ s)) -
      γ ^ 2 • (gradient f (uldX γ u f W z₀ r₄) - gradient f (uldX γ u f W z₀ s)))
  set IR3 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
    (hessianOperator f (uldX γ u f W z₀ r₄) (uldV γ u f W z₀ r₄) -
      hessianOperator f (uldX γ u f W z₀ s) (uldV γ u f W z₀ s))
  set IR4 := ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃,
    (thirdDerivMap f (uldX γ u f W z₀ r₄) (uldV γ u f W z₀ r₄) (uldV γ u f W z₀ r₃) -
      thirdDerivMap f (uldX γ u f W z₀ s) (uldV γ u f W z₀ s) (uldV γ u f W z₀ s))
  simp only [smul_add, smul_sub, smul_smul]
  rw [show u * γ = γ * u by ring]
  module

/-- **Theorem (`thm:ULD_Taylor`, `eq:complex_x_expand`–`eq:complex_v_remainder`, repaired `L536`)**:
Pathwise fourth/third-order Taylor expansion of `(x_t, v_t)` solving `eq:ULD` when `f` is `C^3`
(`ContDiff ℝ 3 f`) with ULD bounds (`HasULDBounds m M f`). -/
theorem uld_taylor_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldX γ u f W z₀ t = uldTaylorMainX γ u f W z₀ s t + uldTaylorRemX γ u f W z₀ s t ∧
      uldV γ u f W z₀ t = uldTaylorMainV γ u f W z₀ s t + uldTaylorRemV γ u f W z₀ s t :=
  ⟨uldX_taylor_expansion hf hf3 γ u hW z₀ s t, uldV_taylor_expansion hf hf3 γ u hW z₀ s t⟩

/-- **Theorem (`thm:CDE_Taylor`, repaired `L576` & `L536`)**:
Controlled differential equation Taylor expansion for `(x̄_t, v̄_t)` driven by a continuous
bounded-variation path `X : ℝ → Euc d` (coinciding with `uldFlow γ u f X z₀` in integral form).
Repairs the `L576` `\overline{x}_s h` typo to `\overline{v}_s h`. -/
theorem cde_taylor_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    {X : ℝ → Euc d} (hX : Continuous X) (z₀ : Euc2 d) (s t : ℝ) :
    uldX γ u f X z₀ t = uldTaylorMainX γ u f X z₀ s t + uldTaylorRemX γ u f X z₀ s t ∧
      uldV γ u f X z₀ t = uldTaylorMainV γ u f X z₀ s t + uldTaylorRemV γ u f X z₀ s t :=
  uld_taylor_expansion hf hf3 γ u hX z₀ s t

end HighOrderTaylorProofs

end Papers.arxiv_2101_03446
