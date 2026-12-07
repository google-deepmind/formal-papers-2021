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

public import Papers.arxiv_2101_03446.ThirdOrderTaylor

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Conditional Mean Deviation Estimate for the Gradient (Appendix D.2)

Formalizes the **conditional mean gradient deviation estimate** (`thm:fx_third_estimate`, `.tex`
lines 2129–2173) of Foster–Lyons–Oberhauser (`arXiv:2101.03446`) with repaired constant
`constC9Rep`: `lpNorm_condExp_grad_arcX_sub_uldX_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ConditionalGradientThirdEstimate

/-- Pathwise bilinear four-term decomposition (`L2146–2150`). -/
private lemma bilinear_four_term_decomp {d : ℕ} (B : Euc d →L[ℝ] (Euc d →L[ℝ] Euc d))
    (u₁ u₂ w₁ w₂ v₀ : Euc d) :
    B u₁ u₂ - B w₁ w₂ =
      B (u₁ - v₀) (u₂ - v₀) + B v₀ (u₂ - w₂) + B (u₁ - w₁) v₀ - B (w₁ - v₀) (w₂ - v₀) := by
  simp only [map_sub, sub_apply]
  abel

private lemma norm_euc_single_one {d : ℕ} (j : Fin d) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro i _ hij; simp [EuclideanSpace.single, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h

lemma lpNorm_condExp_neg {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) (p : ℝ) (f : Ω → E) :
    lpNorm P p (P[-f | m]) = lpNorm P p (P[f | m]) :=
  (lpNorm_congr_ae p (condExp_neg f m)).trans (lpNorm_neg P p (P[f | m]))

lemma lpNorm_condExp_add6_le {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T₁ T₂ T₃ T₄ T₅ T₆ : Ω → E}
    (h1 : MemLp T₁ (ENNReal.ofReal 2) P) (h2 : MemLp T₂ (ENNReal.ofReal 2) P)
    (h3 : MemLp T₃ (ENNReal.ofReal 2) P) (h4 : MemLp T₄ (ENNReal.ofReal 2) P)
    (h5 : MemLp T₅ (ENNReal.ofReal 2) P) (h6 : MemLp T₆ (ENNReal.ofReal 2) P) :
    lpNorm P 2 (P[fun ω ↦ T₁ ω + (T₂ ω + (T₃ ω + (T₄ ω + (T₅ ω + T₆ ω)))) | m]) ≤
      lpNorm P 2 (P[T₁ | m]) + (lpNorm P 2 (P[T₂ | m]) + (lpNorm P 2 (P[T₃ | m]) +
        (lpNorm P 2 (P[T₄ | m]) + (lpNorm P 2 (P[T₅ | m]) + lpNorm P 2 (P[T₆ | m]))))) := by
  have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
  have i1 := h1.integrable h12
  have i2 := h2.integrable h12
  have i3 := h3.integrable h12
  have i4 := h4.integrable h12
  have i5 := h5.integrable h12
  have i6 := h6.integrable h12
  have hce : P[T₁ + (T₂ + (T₃ + (T₄ + (T₅ + T₆)))) | m] =ᵐ[P]
      P[T₁ | m] + (P[T₂ | m] + (P[T₃ | m] + (P[T₄ | m] + (P[T₅ | m] + P[T₆ | m])))) := by
    filter_upwards [
      condExp_add i1 (i2.add (i3.add (i4.add (i5.add i6)))) m,
      condExp_add i2 (i3.add (i4.add (i5.add i6))) m,
      condExp_add i3 (i4.add (i5.add i6)) m,
      condExp_add i4 (i5.add i6) m,
      condExp_add i5 i6 m] with ω c1 c2 c3 c4 c5
    simp only [Pi.add_apply] at c1 c2 c3 c4 c5 ⊢
    rw [c1, c2, c3, c4, c5]
  change lpNorm P 2 (P[T₁ + (T₂ + (T₃ + (T₄ + (T₅ + T₆)))) | m]) ≤ _
  rw [lpNorm_congr_ae 2 hce]
  have m1 := h1.condExp (m := m) h12
  have m2 := h2.condExp (m := m) h12
  have m3 := h3.condExp (m := m) h12
  have m4 := h4.condExp (m := m) h12
  have m5 := h5.condExp (m := m) h12
  have m6 := h6.condExp (m := m) h12
  have t1 := lpNorm_add_le one_le_two m1 (m2.add (m3.add (m4.add (m5.add m6))))
  have t2 := lpNorm_add_le one_le_two m2 (m3.add (m4.add (m5.add m6)))
  have t3 := lpNorm_add_le one_le_two m3 (m4.add (m5.add m6))
  have t4 := lpNorm_add_le one_le_two m4 (m5.add m6)
  have t5 := lpNorm_add_le one_le_two m5 m6
  exact t1.trans (add_le_add_right (t2.trans (add_le_add_right (t3.trans (add_le_add_right
    (t4.trans (add_le_add_right t5 _)) _)) _)) _)

lemma lpNorm_condExp_smul5_zero3_le {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (k₁ k₂ k₃ k₄ k₅ : ℝ) {U₁ U₂ U₃ U₄ U₅ : Ω → E}
    (h1 : MemLp U₁ (ENNReal.ofReal 2) P) (h2 : MemLp U₂ (ENNReal.ofReal 2) P)
    (h3 : MemLp U₃ (ENNReal.ofReal 2) P) (h4 : MemLp U₄ (ENNReal.ofReal 2) P)
    (h5 : MemLp U₅ (ENNReal.ofReal 2) P) (hce3 : P[U₃ | m] =ᵐ[P] 0) :
    lpNorm P 2 (P[fun ω ↦ k₁ • U₁ ω + (k₂ • U₂ ω + (k₃ • U₃ ω + (k₄ • U₄ ω + k₅ • U₅ ω))) | m]) ≤
      |k₁| * lpNorm P 2 (P[U₁ | m]) + (|k₂| * lpNorm P 2 (P[U₂ | m]) +
        (|k₄| * lpNorm P 2 (P[U₄ | m]) + |k₅| * lpNorm P 2 (P[U₅ | m]))) := by
  have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
  have i1 := (h1.const_smul k₁).integrable h12
  have i2 := (h2.const_smul k₂).integrable h12
  have i3 := (h3.const_smul k₃).integrable h12
  have i4 := (h4.const_smul k₄).integrable h12
  have i5 := (h5.const_smul k₅).integrable h12
  have hce : P[k₁ • U₁ + (k₂ • U₂ + (k₃ • U₃ + (k₄ • U₄ + k₅ • U₅))) | m] =ᵐ[P]
      k₁ • P[U₁ | m] + (k₂ • P[U₂ | m] + (k₄ • P[U₄ | m] + k₅ • P[U₅ | m])) := by
    filter_upwards [
      condExp_add i1 (i2.add (i3.add (i4.add i5))) m,
      condExp_add i2 (i3.add (i4.add i5)) m,
      condExp_add i3 (i4.add i5) m,
      condExp_add i4 i5 m,
      condExp_smul k₁ U₁ m, condExp_smul k₂ U₂ m, condExp_smul k₃ U₃ m,
      condExp_smul k₄ U₄ m, condExp_smul k₅ U₅ m, hce3]
      with ω c1 c2 c3 c4 s1 s2 s3 s4 s5 z3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at c1 c2 c3 c4 s1 s2 s3 s4 s5 z3 ⊢
    rw [c1, c2, c3, c4, s1, s2, s3, s4, s5, z3, smul_zero, zero_add]
  change lpNorm P 2 (P[k₁ • U₁ + (k₂ • U₂ + (k₃ • U₃ + (k₄ • U₄ + k₅ • U₅))) | m]) ≤ _
  rw [lpNorm_congr_ae 2 hce]
  have m1 := (h1.condExp (m := m) h12).const_smul k₁
  have m2 := (h2.condExp (m := m) h12).const_smul k₂
  have m4 := (h4.condExp (m := m) h12).const_smul k₄
  have m5 := (h5.condExp (m := m) h12).const_smul k₅
  have t1 := lpNorm_add_le one_le_two m1 (m2.add (m4.add m5))
  have t2 := lpNorm_add_le one_le_two m2 (m4.add m5)
  have t3 := lpNorm_add_le one_le_two m4 m5
  have s1 : lpNorm P 2 (k₁ • P[U₁ | m]) = |k₁| * lpNorm P 2 (P[U₁ | m]) :=
    lpNorm_smul P zero_lt_two k₁ _
  have s2 : lpNorm P 2 (k₂ • P[U₂ | m]) = |k₂| * lpNorm P 2 (P[U₂ | m]) :=
    lpNorm_smul P zero_lt_two k₂ _
  have s4 : lpNorm P 2 (k₄ • P[U₄ | m]) = |k₄| * lpNorm P 2 (P[U₄ | m]) :=
    lpNorm_smul P zero_lt_two k₄ _
  have s5 : lpNorm P 2 (k₅ • P[U₅ | m]) = |k₅| * lpNorm P 2 (P[U₅ | m]) :=
    lpNorm_smul P zero_lt_two k₅ _
  exact (t1.trans (add_le_add_right (t2.trans (add_le_add_right t3 _)) _)).trans_eq
    (by rw [s1, s2, s4, s5])

/-- Pathwise decomposition of `∇f(\wx_r) - ∇f(x_r)` (`L2142–2150`). -/
private lemma grad_arcX_sub_uldX_third_decomp {d : ℕ} {m M M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f) (γ u : ℝ)
    (t : ℕ → ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) :
    let hf1 := hf.toHasC1ULDBounds
    let a := t n
    let wv' : ℝ → Euc d := fun τ ↦
      arcV hf1 γ u t W z₀ n τ +
        sigmaVal γ u • (brownianH W (t n) (t (n + 1)) + (6 : ℝ) • brownianK W (t n) (t (n + 1)))
    let x_a := uldX γ u f W z₀ a
    let v_a := uldV γ u f W z₀ a
    let B := thirdDerivMap f x_a
    gradient f (arcX hf1 γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r) =
      (∫ s in a..r, ∫ q in a..s, B (wv' q - v_a) (wv' s - v_a)) +
      ((∫ s in a..r, ∫ _q in a..s, B v_a (wv' s - uldV γ u f W z₀ s)) +
      ((∫ s in a..r, ∫ q in a..s, B v_a (wv' q - uldV γ u f W z₀ q)) +
      (-(∫ s in a..r, ∫ q in a..s, B (uldV γ u f W z₀ q - v_a) (uldV γ u f W z₀ s - v_a)) +
      (hessianOperator f x_a (arcX hf1 γ u t W z₀ n r - uldX γ u f W z₀ r) +
      (gradRemArc hf1 γ u t W z₀ n r - gradRemUld γ u f t W z₀ n r))))) := by
  intro hf1 a wv' x_a v_a B
  have hexp_arc := grad_arcX_high_order_taylor hf hf3 γ u t W z₀ n r
  have hexp_uld := grad_uldX_high_order_taylor hf hf3 γ u t hW z₀ n r
  dsimp only at hexp_arc
  have hwv'_c : Continuous wv' := (continuous_arcV hf1 γ u t W z₀ n).add continuous_const
  have hv_c : Continuous (uldV γ u f W z₀) := continuous_uldV hf1 γ u hW z₀
  have harc_int : ∀ s : ℝ, arcX hf1 γ u t W z₀ n s - x_a = ∫ q in a..s, wv' q := fun s ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_arcX hf1 γ u t W z₀ n τ) (hwv'_c.intervalIntegrable a s)
    simpa only [x_a, a, arcX_start] using hftc.symm
  have huld_int : ∀ s : ℝ, uldX γ u f W z₀ s - x_a = ∫ q in a..s, uldV γ u f W z₀ q :=
    fun s ↦ uldX_sub_eq_integral hf1 γ u hW z₀ a s
  have hpull_arc : ∀ s : ℝ, B (arcX hf1 γ u t W z₀ n s - x_a) (wv' s) =
      ∫ q in a..s, B (wv' q) (wv' s) := fun s ↦ by
    let Ly : Euc d →L[ℝ] Euc d := (ContinuousLinearMap.apply ℝ (Euc d) (wv' s)).comp B
    rw [harc_int s]
    exact (Ly.intervalIntegral_comp_comm (hwv'_c.intervalIntegrable a s)).symm
  have hpull_uld : ∀ s : ℝ, B (uldX γ u f W z₀ s - x_a) (uldV γ u f W z₀ s) =
      ∫ q in a..s, B (uldV γ u f W z₀ q) (uldV γ u f W z₀ s) := fun s ↦ by
    let Ly : Euc d →L[ℝ] Euc d :=
      (ContinuousLinearMap.apply ℝ (Euc d) (uldV γ u f W z₀ s)).comp B
    rw [huld_int s]
    exact (Ly.intervalIntegral_comp_comm (hv_c.intervalIntegrable a s)).symm
  have hc_arc_inner : Continuous fun s ↦ ∫ q in a..s, B (wv' q) (wv' s) := by
    simp_rw [← hpull_arc]
    exact ((B.continuous.comp ((continuous_arcX hf1 γ u t W z₀ n).sub continuous_const)).clm_apply
      hwv'_c)
  have hc_uld_inner :
      Continuous fun s ↦ ∫ q in a..s, B (uldV γ u f W z₀ q) (uldV γ u f W z₀ s) := by
    simp_rw [← hpull_uld]
    exact ((B.continuous.comp ((continuous_uldX hf1 γ u hW z₀).sub continuous_const)).clm_apply
      hv_c)
  have hbil_cont : ∀ (f₁ f₂ : ℝ → Euc d), Continuous f₁ → Continuous f₂ →
      Continuous fun s ↦ ∫ q in a..s, B (f₁ q) (f₂ s) := fun f₁ f₂ hc1 hc2 ↦ by
    have hcomm : ∀ s : ℝ, (∫ q in a..s, B (f₁ q) (f₂ s)) =
        B (∫ q in a..s, f₁ q) (f₂ s) := fun s ↦ by
      let Ly : Euc d →L[ℝ] Euc d := (ContinuousLinearMap.apply ℝ (Euc d) (f₂ s)).comp B
      exact Ly.intervalIntegral_comp_comm (hc1.intervalIntegrable a s)
    simp_rw [hcomm]
    exact (B.continuous.comp (continuous_iterated_one hc1 a)).clm_apply hc2
  have hc1 := hbil_cont (fun q ↦ wv' q - v_a) (fun s ↦ wv' s - v_a)
    (hwv'_c.sub continuous_const) (hwv'_c.sub continuous_const)
  have hc2 := hbil_cont (fun _ ↦ v_a) (fun s ↦ wv' s - uldV γ u f W z₀ s)
    continuous_const (hwv'_c.sub hv_c)
  have hc3 := hbil_cont (fun q ↦ wv' q - uldV γ u f W z₀ q) (fun _ ↦ v_a)
    (hwv'_c.sub hv_c) continuous_const
  have hc4 := hbil_cont (fun q ↦ uldV γ u f W z₀ q - v_a) (fun s ↦ uldV γ u f W z₀ s - v_a)
    (hv_c.sub continuous_const) (hv_c.sub continuous_const)
  have hsym3 : (∫ s in a..r, ∫ q in a..s, B (wv' q - uldV γ u f W z₀ q) v_a) =
      ∫ s in a..r, ∫ q in a..s, B v_a (wv' q - uldV γ u f W z₀ q) := by
    refine intervalIntegral.integral_congr fun s _ ↦
      intervalIntegral.integral_congr fun q _ ↦ hf3.thirdDerivMap_symm x_a _ _
  have hdiff3 : (∫ s in a..r, B (arcX hf1 γ u t W z₀ n s - x_a) (wv' s)) -
      (∫ s in a..r, B (uldX γ u f W z₀ s - x_a) (uldV γ u f W z₀ s)) =
      (∫ s in a..r, ∫ q in a..s, B (wv' q - v_a) (wv' s - v_a)) +
      (∫ s in a..r, ∫ q in a..s, B v_a (wv' s - uldV γ u f W z₀ s)) +
      (∫ s in a..r, ∫ q in a..s, B v_a (wv' q - uldV γ u f W z₀ q)) -
      (∫ s in a..r, ∫ q in a..s, B (uldV γ u f W z₀ q - v_a) (uldV γ u f W z₀ s - v_a)) := by
    simp_rw [hpull_arc, hpull_uld]
    rw [← intervalIntegral.integral_sub (hc_arc_inner.intervalIntegrable a r)
      (hc_uld_inner.intervalIntegrable a r)]
    have hinner : ∀ s : ℝ,
        (∫ q in a..s, B (wv' q) (wv' s)) -
          (∫ q in a..s, B (uldV γ u f W z₀ q) (uldV γ u f W z₀ s)) =
        (∫ q in a..s, B (wv' q - v_a) (wv' s - v_a)) +
        (∫ q in a..s, B v_a (wv' s - uldV γ u f W z₀ s)) +
        (∫ q in a..s, B (wv' q - uldV γ u f W z₀ q) v_a) -
        (∫ q in a..s, B (uldV γ u f W z₀ q - v_a) (uldV γ u f W z₀ s - v_a)) := fun s ↦ by
      have hi_arc : IntervalIntegrable (fun q ↦ B (wv' q) (wv' s)) volume a s :=
        (((B.continuous.comp hwv'_c).clm_apply continuous_const)).intervalIntegrable a s
      have hi_uld : IntervalIntegrable
          (fun q ↦ B (uldV γ u f W z₀ q) (uldV γ u f W z₀ s)) volume a s :=
        (((B.continuous.comp hv_c).clm_apply continuous_const)).intervalIntegrable a s
      have hi1 : IntervalIntegrable (fun q ↦ B (wv' q - v_a) (wv' s - v_a)) volume a s :=
        (((B.continuous.comp (hwv'_c.sub continuous_const)).clm_apply
          continuous_const)).intervalIntegrable a s
      have hi2 : IntervalIntegrable
          (fun _ ↦ B v_a (wv' s - uldV γ u f W z₀ s)) volume a s := intervalIntegrable_const
      have hi3 : IntervalIntegrable
          (fun q ↦ B (wv' q - uldV γ u f W z₀ q) v_a) volume a s :=
        (((B.continuous.comp (hwv'_c.sub hv_c)).clm_apply continuous_const)).intervalIntegrable a s
      have hi4 : IntervalIntegrable
          (fun q ↦ B (uldV γ u f W z₀ q - v_a) (uldV γ u f W z₀ s - v_a)) volume a s :=
        (((B.continuous.comp (hv_c.sub continuous_const)).clm_apply
          continuous_const)).intervalIntegrable a s
      rw [← intervalIntegral.integral_sub hi_arc hi_uld,
        ← intervalIntegral.integral_add hi1 hi2,
        ← intervalIntegral.integral_add (hi1.add hi2) hi3,
        ← intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4]
      exact intervalIntegral.integral_congr fun q _ ↦ bilinear_four_term_decomp B _ _ _ _ v_a
    have h12 : IntervalIntegrable
        (fun s ↦ (∫ q in a..s, B (wv' q - v_a) (wv' s - v_a)) +
          (∫ q in a..s, B v_a (wv' s - uldV γ u f W z₀ s))) volume a r :=
      (hc1.add hc2).intervalIntegrable a r
    have h123 : IntervalIntegrable
        (fun s ↦ ((∫ q in a..s, B (wv' q - v_a) (wv' s - v_a)) +
            (∫ q in a..s, B v_a (wv' s - uldV γ u f W z₀ s))) +
          (∫ q in a..s, B (wv' q - uldV γ u f W z₀ q) v_a)) volume a r :=
      ((hc1.add hc2).add hc3).intervalIntegrable a r
    rw [← hsym3,
      ← intervalIntegral.integral_add (hc1.intervalIntegrable a r) (hc2.intervalIntegrable a r),
      ← intervalIntegral.integral_add h12 (hc3.intervalIntegrable a r),
      ← intervalIntegral.integral_sub h123 (hc4.intervalIntegrable a r)]
    exact intervalIntegral.integral_congr fun s _ ↦ hinner s
  rw [hexp_arc, hexp_uld]
  have hhess_sub : hessianOperator f x_a (arcX hf1 γ u t W z₀ n r - x_a) -
      hessianOperator f x_a (uldX γ u f W z₀ r - x_a) =
      hessianOperator f x_a (arcX hf1 γ u t W z₀ n r - uldX γ u f W z₀ r) := by
    rw [← map_sub]; congr 1; abel
  have hsub_all : (gradient f x_a +
        hessianOperator f x_a (arcX hf1 γ u t W z₀ n r - x_a) +
        (∫ s in a..r, B (arcX hf1 γ u t W z₀ n s - x_a) (wv' s)) +
        gradRemArc hf1 γ u t W z₀ n r) -
      (gradient f x_a +
        hessianOperator f x_a (uldX γ u f W z₀ r - x_a) +
        (∫ s in a..r, B (uldX γ u f W z₀ s - x_a) (uldV γ u f W z₀ s)) +
        gradRemUld γ u f t W z₀ n r) =
      ((∫ s in a..r, B (arcX hf1 γ u t W z₀ n s - x_a) (wv' s)) -
        (∫ s in a..r, B (uldX γ u f W z₀ s - x_a) (uldV γ u f W z₀ s))) +
      (hessianOperator f x_a (arcX hf1 γ u t W z₀ n r - x_a) -
        hessianOperator f x_a (uldX γ u f W z₀ r - x_a)) +
      (gradRemArc hf1 γ u t W z₀ n r - gradRemUld γ u f t W z₀ n r) := by abel
  dsimp only [x_a, B, wv', a] at hsub_all hdiff3 hhess_sub ⊢
  rw [hsub_all, hdiff3, hhess_sub]
  abel

/-- Auxiliary `L_2` membership and conditional-expectation bounds on the Hessian linear term
`∇²f(x_{t_n})(\wx_r - x_r)` and third-order remainder difference `\wideparen{R}_n(r) - R_n(r)`. -/
private lemma memLp_and_lpNorm_condExp_hessian_and_rem_le {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₃ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    let H₅ : Ω → Euc d := fun ω ↦
      hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n))
        (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r)
    let R_diff : Ω → Euc d := fun ω ↦
      gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
        gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r
    MemLp H₅ (ENNReal.ofReal 2) P ∧
      MemLp R_diff (ENNReal.ofReal 2) P ∧
      lpNorm P 2 (P[H₅ | ℱ (t n).toNNReal]) ≤
        (1 / 3) * M * constC5 d 2 γ u M h_n * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h_n *
          (d : ℝ) * h_n * (r - t n) ^ 2 ∧
      lpNorm P 2 (P[R_diff | ℱ (t n).toNNReal]) ≤
        constC8Third d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - t n) ^ 3 := by
  intro hf1 h_n H₅ R_diff
  have hP := hW.isProbabilityMeasure
  let a := t n
  let tn : ℝ≥0 := (t n).toNNReal
  have hmn : ℱ tn ≤ mΩ := ℱ.le tn
  have h12_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
  have hM : 0 ≤ M := hf.hM
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hτ_le : r - a ≤ h_n := sub_le_sub_right hr.2 a
  have hz₀_m2 := memLp_of_hasLaw_uldGibbs (p := 2) hu hf1 hz₀_law
  obtain ⟨_, hc5_x2⟩ := lpNorm_condExp_inside_estimate hW hf1 hγ.le hu.le ht hz₀
    (Or.inl rfl) hz₀_m2 n
  have hxa_mn : StronglyMeasurable[ℱ tn] (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) := by
    have h := stronglyMeasurable_uldX hW hf1 γ u hz₀ (t n).toNNReal
    simpa [a, tn, Real.coe_toNNReal (t n) (ht.nonneg n)] using h
  have hxa_sm : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) :=
    hxa_mn.mono hmn
  let Δx : Ω → Euc d := fun ω ↦
    arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r
  have hΔx_m2 : MemLp Δx (ENNReal.ofReal 2) P :=
    (memLp_arcX hW hf1 γ u ht hz₀ one_le_two hz₀_m2 n r).sub
      (memLp_uldX_of_memLp_init hW hf1 γ u hz₀ one_le_two (ht.nonneg (n + 1))
        ⟨(ht.nonneg n).trans hr.1, hr.2⟩ hz₀_m2)
  have hH₅_m2 : MemLp H₅ (ENNReal.ofReal 2) P :=
    (hΔx_m2.norm.const_mul M).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hf.continuous_hessianOperator.comp_stronglyMeasurable hxa_sm).aestronglyMeasurable.prodMk
          hΔx_m2.aestronglyMeasurable))
      (ae_of_all P fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.norm_hessianOperator_le _) (norm_nonneg _)))
  have hH₅_bd : lpNorm P 2 (P[H₅ | ℱ tn]) ≤
      (1 / 3) * M * constC5 d 2 γ u M h_n * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h_n *
        (d : ℝ) * h_n * (r - a) ^ 2 := by
    let L₅ : Ω → (Euc d →L[ℝ] Euc d) := fun ω ↦
      hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
    have hL₅_sm : ∀ j k : Fin d,
        StronglyMeasurable[ℱ tn] (fun ω ↦ L₅ ω (EuclideanSpace.single j 1) k) := fun j k ↦
      ((EuclideanSpace.proj k).continuous.comp
        ((hf.continuous_hessianOperator.clm_apply continuous_const))).comp_stronglyMeasurable hxa_mn
    have hΔx_int : Integrable Δx P := hΔx_m2.integrable h12_enn
    have hL₅_int : ∀ j k : Fin d,
        Integrable (fun ω ↦ (L₅ ω (EuclideanSpace.single j 1) k) * (Δx ω j)) P := fun j k ↦ by
      refine (hΔx_int.norm.const_mul M).mono'
        ((((hL₅_sm j k).mono hmn).aestronglyMeasurable).mul
          ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
            hΔx_int.aestronglyMeasurable))
        (ae_of_all P fun ω ↦ ?_)
      rw [norm_mul]
      have hl : ‖L₅ ω (EuclideanSpace.single j 1) k‖ ≤ M := by
        calc ‖L₅ ω (EuclideanSpace.single j 1) k‖
            ≤ ‖L₅ ω (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ k
          _ ≤ ‖L₅ ω‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * 1 := by
              rw [norm_euc_single_one]
              exact mul_le_mul_of_nonneg_right (hf.norm_hessianOperator_le _) zero_le_one
          _ = M := mul_one M
      exact mul_le_mul hl (PiLp.norm_apply_le (Δx ω) j) (norm_nonneg _) hM
    have hpull := condExp_clm_apply_of_stronglyMeasurable hmn hL₅_sm hΔx_int hL₅_int
    rw [lpNorm_congr_ae 2 hpull]
    have hce_m2 : MemLp (P[Δx | ℱ tn]) (ENNReal.ofReal 2) P := hΔx_m2.condExp h12_enn
    have hYi : Integrable (fun ω ↦ ‖(M • P[Δx | ℱ tn]) ω‖ ^ (2 : ℝ)) P := by
      simpa [ENNReal.toReal_ofReal zero_le_two] using
        (hce_m2.const_smul M).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    have hae_m : AEStronglyMeasurable (fun ω ↦ L₅ ω (P[Δx | ℱ tn] ω)) P :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hf.continuous_hessianOperator.comp_stronglyMeasurable hxa_sm).aestronglyMeasurable.prodMk
          hce_m2.aestronglyMeasurable)
    have hle := lpNorm_le_of_norm_le_ae (by norm_num : (0 : ℝ) < 2)
      (Y := fun ω ↦ M • P[Δx | ℱ tn] ω)
      (ae_of_all P fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg hM]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf.norm_hessianOperator_le _) (norm_nonneg _)))
      hYi hae_m
    rw [lpNorm_smul P (by norm_num) M, abs_of_nonneg hM] at hle
    have hneg_ce : lpNorm P 2 (P[Δx | ℱ tn]) =
        lpNorm P 2 (P[fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r | ℱ tn]) := by
      have hneg_fn : Δx = -fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r := by funext ω; simp [Δx]
      rw [hneg_fn, lpNorm_condExp_neg]
    have hc5_r := hc5_x2 r hr
    have hτ3 : (r - a) ^ 3 ≤ h_n * (r - a) ^ 2 := by
      calc (r - a) ^ 3 = (r - a) * (r - a) ^ 2 := by ring
        _ ≤ h_n * (r - a) ^ 2 := mul_le_mul_of_nonneg_right hτ_le (sq_nonneg _)
    calc lpNorm P 2 (fun ω ↦ L₅ ω (P[Δx | ℱ tn] ω))
        ≤ M * ((1 / 3) * constC5 d 2 γ u M h_n * √(d : ℝ) * √h_n * (r - a) ^ 3) :=
          hle.trans (mul_le_mul_of_nonneg_left (hneg_ce ▸ hc5_r) hM)
      _ ≤ M * ((1 / 3) * constC5 d 2 γ u M h_n * √(d : ℝ) * √h_n * (h_n * (r - a) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hτ3
              (by have := constC5_nonneg d 2 hγ.le hu.le hM hh_nn; positivity)) hM
      _ = (1 / 3) * M * constC5 d 2 γ u M h_n * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h_n *
            (d : ℝ) * h_n * (r - a) ^ 2 := by
          rw [← natCast_rpow_neg_half_mul_self d]; ring
  obtain ⟨hR_arc_m2, hR_arc_bd⟩ := memLp_and_lpNorm_gradRemArc_le hW hγ hu hf hf3 ht hz₀ hz₀_law
    n hr
  obtain ⟨hR_uld_m2, hR_uld_bd⟩ := memLp_and_lpNorm_gradRemUld_le hW hγ hu hf hf3 ht hz₀ hz₀_law
    n hr
  have hR_diff_m2 : MemLp R_diff (ENNReal.ofReal 2) P := hR_arc_m2.sub hR_uld_m2
  have hR_diff_bd : lpNorm P 2 (P[R_diff | ℱ tn]) ≤
      constC8Third d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - a) ^ 3 := by
    have hce := lpNorm_condExp_le hmn one_le_two hR_diff_m2
    have htri := lpNorm_add_le one_le_two hR_arc_m2 hR_uld_m2.neg
    have heq_sub : R_diff = fun ω ↦
        gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r +
          (-gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) := by
      funext ω; simp [R_diff, sub_eq_add_neg]
    have hneg_r : lpNorm P 2 (-fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) =
        lpNorm P 2 (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) :=
      lpNorm_neg P 2 (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r)
    calc lpNorm P 2 (P[R_diff | ℱ tn])
        ≤ lpNorm P 2 R_diff := hce
      _ ≤ lpNorm P 2 (fun ω ↦ gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) +
            lpNorm P 2 (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) := by
          rw [heq_sub]; exact htri.trans_eq (by rw [hneg_r])
      _ ≤ constC8_2 d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - a) ^ 3 +
            constC8_1 d u M₃ * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - a) ^ 3 :=
          add_le_add hR_arc_bd hR_uld_bd
      _ = constC8Third d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - a) ^ 3 := by
          rw [constC8Third_def]; ring
  exact ⟨hH₅_m2, hR_diff_m2, hH₅_bd, hR_diff_bd⟩

/-- **Conditional mean gradient deviation estimate (`thm:fx_third_estimate`, repaired with
`constC9Rep`)**:
For stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `f` satisfying `HasULDBounds m M f`,
`HasLipschitzHessian M₂ f`, and `HasLipschitzThirdDeriv M₃ f`, step `n ≥ 0`, and
`r ∈ [t_n, t_{n+1}]`,
`‖𝔼_n[∇f(\wx_r) - ∇f(x_r)]‖_{L_2} ≤ constC8Third d γ u M M₃ h_n * d^{3/2} * (r - t_n)^3 +`
`constC9Rep d γ u M M₂ h_n * d * h_n * (r - t_n)^2`. -/
theorem lpNorm_condExp_grad_arcX_sub_uldX_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    (hf3 : HasLipschitzThirdDeriv M₃ f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (P[fun ω ↦
        gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r) | ℱ (t n).toNNReal]) ≤
      constC8Third d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - t n) ^ 3 +
        constC9Rep d γ u M M₂ h_n * (d : ℝ) * h_n * (r - t n) ^ 2 := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  let a := t n
  let b := t (n + 1)
  let σ := sigmaVal γ u
  let tn : ℝ≥0 := (t n).toNNReal
  have hmn : ℱ tn ≤ mΩ := ℱ.le tn
  have h12_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
  have h14_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hab : a ≤ b := ht.le_succ n
  have hM : 0 ≤ M := hf.hM
  have hM₂ : 0 ≤ M₂ := hf2.hM₂
  have hσ : 0 ≤ σ := sigmaVal_nonneg γ u
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hτ_nn : 0 ≤ r - a := sub_nonneg.mpr hr.1
  have hτ_le : r - a ≤ h_n := sub_le_sub_right hr.2 a
  have hz₀_m2 := memLp_of_hasLaw_uldGibbs (p := 2) hu hf1 hz₀_law
  have hz₀_m4 := memLp_of_hasLaw_uldGibbs (p := 4) hu hf1 hz₀_law
  obtain ⟨B_env, hB_mem4, hB_bd⟩ :=
    exists_step_lp_envelope hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) a b + (6 : ℝ) • brownianK (fun τ ↦ W τ ω) a b
  have hHK_sm : StronglyMeasurable HK := stronglyMeasurable_brownianHK_step hW ht n
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_m4 : MemLp HK (ENNReal.ofReal 4) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 4) (by simp)
  have hHK_le4 : lpNorm P 4 HK ≤ constCK d 4 * √(d : ℝ) * √h_n :=
    (lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
      (Or.inr (Or.inl rfl))).le
  obtain ⟨_, _, hHK_ce0, _⟩ := condExp_brownian_increments_zero hW ht n
  let E_env : Ω → ℝ := fun ω ↦ B_env ω + σ * ‖HK ω‖
  have hE_m4 : MemLp E_env (ENNReal.ofReal 4) P := hB_mem4.add (hHK_m4.norm.const_mul σ)
  have hE2_mem : MemLp (fun ω ↦ 4 * M₂ * E_env ω ^ 2) (ENNReal.ofReal 2) P := by
    have hE2 : MemLp (fun ω ↦ E_env ω ^ 2) (ENNReal.ofReal 2) P := by
      refine memLp_iff_lpNorm_lt_top (by norm_num) (hE_m4.aestronglyMeasurable.pow 2) ?_
      have hE_nn : ∀ ω, 0 ≤ E_env ω := fun ω ↦
        add_nonneg ((norm_nonneg _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1) (by positivity)
      have hi : Integrable (fun ω ↦ ‖E_env ω‖ ^ (4 : ℝ)) P := by
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] using
          hE_m4.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      refine hi.congr (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg (E_env ω)), Real.norm_of_nonneg (hE_nn ω),
        ← Real.rpow_natCast (E_env ω) 2, ← Real.rpow_mul (hE_nn ω)]
      congr 1; norm_num
    exact hE2.const_mul (4 * M₂)
  have hu_uld := stronglyMeasurable_uncurry_uldFlow hW hf1 γ u hz₀
  have hu_arc := stronglyMeasurable_uncurry_arcFlow hW hf1 γ u ht hz₀ n
  have hu_v : StronglyMeasurable
      (Function.uncurry fun s ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_uld
  have hu_wv : StronglyMeasurable
      (Function.uncurry fun s ω ↦ arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_arc
  have hxa_mn :
      StronglyMeasurable[ℱ tn] (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) := by
    have h := stronglyMeasurable_uldX hW hf1 γ u hz₀ (t n).toNNReal
    simpa [a, Real.coe_toNNReal (t n) (ht.nonneg n)] using h
  have hva_mn :
      StronglyMeasurable[ℱ tn] (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a) := by
    have h := stronglyMeasurable_uldV hW hf1 γ u hz₀ (t n).toNNReal
    simpa [a, Real.coe_toNNReal (t n) (ht.nonneg n)] using h
  have hxa_sm : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) :=
    hxa_mn.mono hmn
  have hva_sm : StronglyMeasurable (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a) :=
    hva_mn.mono hmn
  have hd3_cont := hf3.continuous_thirdDerivMap
  let wv' : ℝ → Ω → Euc d := fun s ω ↦
    arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s + σ • HK ω
  have hu_wv' : StronglyMeasurable (Function.uncurry wv') :=
    hu_wv.add ((hHK_sm.const_smul σ).comp_measurable measurable_snd)
  let G₁ : ℝ → ℝ → Ω → Euc d := fun q s ω ↦
    thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (wv' q ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (wv' s ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
  let G₂ : ℝ → ℝ → Ω → Euc d := fun _q s ω ↦
    thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (wv' s ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  let G₃ : ℝ → ℝ → Ω → Euc d := fun q _s ω ↦
    thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (wv' q ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q))
  let G₄ : ℝ → ℝ → Ω → Euc d := fun q s ω ↦
    thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q) - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
  have hB_unc : StronglyMeasurable
      (fun p : ℝ × Ω ↦ thirdDerivMap f (uldX γ u f (fun τ ↦ W τ p.2) (z₀ p.2) a)) :=
    (hd3_cont.comp_stronglyMeasurable hxa_sm).comp_measurable measurable_snd
  have hva_unc : StronglyMeasurable
      (fun p : ℝ × Ω ↦ uldV γ u f (fun τ ↦ W τ p.2) (z₀ p.2) a) :=
    hva_sm.comp_measurable measurable_snd
  have hbil_unc : ∀ {U V : ℝ × Ω → Euc d}, StronglyMeasurable U → StronglyMeasurable V →
      StronglyMeasurable
        (fun p : ℝ × Ω ↦ thirdDerivMap f (uldX γ u f (fun τ ↦ W τ p.2) (z₀ p.2) a) (U p) (V p)) :=
    fun hU hV ↦
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
          (hB_unc.prodMk hU)).prodMk hV)
  have hG₁_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G₁ q s ω) :=
    fun s _ ↦ hbil_unc (hu_wv'.sub hva_unc)
      (((hu_wv'.comp_measurable (measurable_const.prodMk measurable_id)).sub hva_sm).comp_measurable
        measurable_snd)
  have hG₂_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G₂ q s ω) :=
    fun s _ ↦ hbil_unc hva_unc
      (((hu_wv'.comp_measurable (measurable_const.prodMk measurable_id)).sub
        (hu_v.comp_measurable (measurable_const.prodMk measurable_id))).comp_measurable
        measurable_snd)
  have hG₃_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G₃ q s ω) :=
    fun _ _ ↦ hbil_unc hva_unc (hu_wv'.sub hu_v)
  have hG₄_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G₄ q s ω) :=
    fun s _ ↦ hbil_unc (hu_v.sub hva_unc)
      (((hu_v.comp_measurable (measurable_const.prodMk measurable_id)).sub hva_sm).comp_measurable
        measurable_snd)
  have hwv'_c : ∀ ω, Continuous (fun s ↦ wv' s ω) := fun ω ↦
    (continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n).add continuous_const
  have hv_max_c : ∀ ω, Continuous (fun s ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) := fun ω ↦
    (continuous_uldV hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)
  have hG₁_cq : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G₁ q s ω) (Icc a b) := fun ω s _ ↦
    (((continuous_const.clm_apply ((hwv'_c ω).sub continuous_const)).clm_apply
      continuous_const)).continuousOn
  have hG₁_cs : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G₁ q s ω) (Icc a b) := fun ω q _ ↦
    (continuous_const.clm_apply ((hwv'_c ω).sub continuous_const)).continuousOn
  have hG₂_cq : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G₂ q s ω) (Icc a b) := fun _ _ _ ↦
    continuousOn_const
  have hG₂_cs : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G₂ q s ω) (Icc a b) := fun ω _ _ ↦
    (continuous_const.clm_apply ((hwv'_c ω).sub (hv_max_c ω))).continuousOn
  have hG₃_cq : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G₃ q s ω) (Icc a b) := fun ω _ _ ↦
    (continuous_const.clm_apply ((hwv'_c ω).sub (hv_max_c ω))).continuousOn
  have hG₃_cs : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G₃ q s ω) (Icc a b) := fun _ _ _ ↦
    continuousOn_const
  have hG₄_cq : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G₄ q s ω) (Icc a b) := fun ω s _ ↦
    (((continuous_const.clm_apply ((hv_max_c ω).sub continuous_const)).clm_apply
      continuous_const)).continuousOn
  have hG₄_cs : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G₄ q s ω) (Icc a b) := fun ω q _ ↦
    (continuous_const.clm_apply ((hv_max_c ω).sub continuous_const)).continuousOn
  have hnorm_bil : ∀ (x u₁ u₂ : Euc d), ‖thirdDerivMap f x u₁ u₂‖ ≤ M₂ * ‖u₁‖ * ‖u₂‖ :=
    fun x u₁ u₂ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf2.norm_thirdDerivMap_le x) (norm_nonneg _)))
        (norm_nonneg _))
  have hv_le_E : ∀ s ∈ Icc a b, ∀ ω,
      ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)‖ ≤ E_env ω := fun s hs ω ↦ by
    rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    have h1 : ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ ≤ B_env ω :=
      (norm_snd_le_vec2 _).trans (hB_bd s hs ω).1
    have : 0 ≤ σ * ‖HK ω‖ := by positivity
    dsimp [E_env]; linarith
  have hva_le_E : ∀ ω, ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ E_env ω := fun ω ↦ by
    have hma : max 0 a = a := max_eq_right (ht.nonneg n)
    simpa only [hma] using hv_le_E a ⟨le_rfl, hab⟩ ω
  have hwv'_le_E : ∀ s ∈ Icc a b, ∀ ω, ‖wv' s ω‖ ≤ E_env ω := fun s hs ω ↦ by
    dsimp [wv', E_env]
    have h1 : ‖arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ ≤ B_env ω :=
      (norm_snd_le_vec2 _).trans (hB_bd s hs ω).2
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hσ]; linarith)
  have hG₁_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G₁ q s ω‖ ≤ 4 * M₂ * E_env ω ^ 2 :=
    fun q hq s hs ω ↦ by
      have h1 : ‖wv' q ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ 2 * E_env ω :=
        (norm_sub_le _ _).trans (by linarith [hwv'_le_E q hq ω, hva_le_E ω])
      have h2 : ‖wv' s ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ 2 * E_env ω :=
        (norm_sub_le _ _).trans (by linarith [hwv'_le_E s hs ω, hva_le_E ω])
      have hE_nn : 0 ≤ E_env ω := (norm_nonneg _).trans (hva_le_E ω)
      exact (hnorm_bil _ _ _).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hM₂) h2 (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
  have hG₂_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G₂ q s ω‖ ≤ 4 * M₂ * E_env ω ^ 2 :=
    fun _ _ s hs ω ↦ by
      have h1 := hva_le_E ω
      have h2 : ‖wv' s ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)‖ ≤ 2 * E_env ω :=
        (norm_sub_le _ _).trans (by linarith [hwv'_le_E s hs ω, hv_le_E s hs ω])
      have hE_nn : 0 ≤ E_env ω := (norm_nonneg _).trans h1
      calc ‖G₂ a s ω‖ ≤ (M₂ * E_env ω) * (2 * E_env ω) :=
            (hnorm_bil _ _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left h1 hM₂) h2 (norm_nonneg _) (by positivity))
        _ ≤ 4 * M₂ * E_env ω ^ 2 := by nlinarith [sq_nonneg (E_env ω)]
  have hG₃_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G₃ q s ω‖ ≤ 4 * M₂ * E_env ω ^ 2 :=
    fun q hq _ _ ω ↦ hG₂_bd a ⟨le_rfl, hab⟩ q hq ω
  have hG₄_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G₄ q s ω‖ ≤ 4 * M₂ * E_env ω ^ 2 :=
    fun q hq s hs ω ↦ by
      have h1 : ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q) -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ 2 * E_env ω :=
        (norm_sub_le _ _).trans (by linarith [hv_le_E q hq ω, hva_le_E ω])
      have h2 : ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ 2 * E_env ω :=
        (norm_sub_le _ _).trans (by linarith [hv_le_E s hs ω, hva_le_E ω])
      have hE_nn : 0 ≤ E_env ω := (norm_nonneg _).trans (hva_le_E ω)
      exact (hnorm_bil _ _ _).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hM₂) h2 (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
  -- Bound 1: Term G₁
  let cWV := constCWVRep d 4 γ u M h_n
  let cK := σ * constCK d 4
  have hcWV_nn : 0 ≤ cWV := constCWVRep_nonneg d 4 hγ.le hu.le hM hh_nn
  have hcK_nn : 0 ≤ cK := mul_nonneg hσ (constCK_nonneg d 4)
  have hΔw_lp : ∀ τ ∈ Icc a b,
      lpNorm P 4 (fun ω ↦ wv' τ ω - uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a) ≤
        (cWV * √(τ - a) + cK * √h_n) * √(d : ℝ) := fun τ hτ ↦ by
    have hwv_m4 := memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n τ
    have hva_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
      ⟨ht.nonneg n, hab⟩ hz₀_m4
    have heq : (fun ω ↦ wv' τ ω - uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a) =
        fun ω ↦ (arcV hf1 γ u t (fun τ' ↦ W τ' ω) (z₀ ω) n τ -
          uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a) + σ • HK ω := by
      funext ω; dsimp [wv']; abel
    rw [heq]
    have htri := lpNorm_add_le (by norm_num : (1 : ℝ) ≤ 4) (hwv_m4.sub hva_m4)
      (hHK_m4.const_smul σ)
    have hb1 := lpNorm_arcV_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law (Or.inr rfl) n hτ
    dsimp only at hb1
    have hb2 : lpNorm P 4 (fun ω ↦ σ • HK ω) ≤ cK * √(d : ℝ) * √h_n := by
      rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 4) σ HK, abs_of_nonneg hσ]
      exact (mul_le_mul_of_nonneg_left hHK_le4 hσ).trans_eq (by dsimp [cK]; ring)
    exact htri.trans ((add_le_add hb1 hb2).trans_eq (by dsimp [cWV]; ring))
  let φ₁ : ℝ → ℝ := fun τ ↦ cWV * √(τ - a) + cK * √h_n
  let ψ₁ : ℝ → ℝ → ℝ := fun q s ↦ (M₂ * (d : ℝ)) * (φ₁ q * φ₁ s)
  have hφ₁_cont : ContinuousOn φ₁ (Icc a r) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).sqrt).add continuousOn_const
  have hψ₁_int_s : ∀ s ∈ Icc a r, ∫ q in a..s, ψ₁ q s =
      (M₂ * (d : ℝ)) *
        (((2 / 3) * cWV * (s - a) ^ ((3 : ℝ) / 2) + cK * √h_n * (s - a)) * φ₁ s) :=
    fun s hs ↦ by
      have hi1 : IntervalIntegrable (fun q ↦ cWV * (q - a) ^ ((1 : ℝ) / 2)) volume a s :=
        (continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).rpow_const
            fun _ _ ↦ Or.inr (by norm_num))).intervalIntegrable_of_Icc hs.1
      have heq_q : (fun q ↦ ψ₁ q s) =
          fun q ↦ ((M₂ * (d : ℝ)) * φ₁ s) * (cWV * (q - a) ^ ((1 : ℝ) / 2) + cK * √h_n) := by
        funext q; dsimp [ψ₁, φ₁]; rw [Real.sqrt_eq_rpow]; ring
      rw [heq_q, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_sub_half hs.1,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
  have hψ₁_cont_s : ContinuousOn (fun s ↦ ∫ q in a..s, ψ₁ q s) (Icc a r) := by
    refine ContinuousOn.congr ?_ fun s hs ↦ hψ₁_int_s s hs
    exact continuousOn_const.mul
      (((continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).rpow_const
            fun _ _ ↦ Or.inr (by norm_num))).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul hφ₁_cont)
  obtain ⟨hI₁_mem, hI₁_le⟩ := memLp_and_lpNorm_triIntegral_le (ψ := ψ₁) hab hr hG₁_unc
    hG₁_cq hG₁_cs hE2_mem hG₁_bd
    (fun s _ ↦ continuousOn_const.mul
      (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const).sqrt).add
        continuousOn_const).mul continuousOn_const))
    hψ₁_cont_s fun s hs q hq ↦ by
      have hq_ab : q ∈ Icc a b := ⟨hq.1, (hq.2.trans hs.2).trans hr.2⟩
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
      have hxa_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_m4
      have hva_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_m4
      have hq_m4 : MemLp (fun ω ↦ wv' q ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (ENNReal.ofReal (2 * 2)) P := by
        rw [show (2 : ℝ) * 2 = 4 by norm_num]
        exact ((memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n q).add
          (hHK_m4.const_smul σ)).sub hva_m4
      have hs_m4 : MemLp (fun ω ↦ wv' s ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (ENNReal.ofReal (2 * 2)) P := by
        rw [show (2 : ℝ) * 2 = 4 by norm_num]
        exact ((memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n s).add
          (hHK_m4.const_smul σ)).sub hva_m4
      have hlip := lpNorm_thirdDeriv_apply_le (P := P) (p := 2) (by norm_num) hf2
        hxa_m4.aestronglyMeasurable hq_m4 hs_m4 hd3_cont
      rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num] at hlip
      have hmul := mul_le_mul (hΔw_lp q hq_ab) (hΔw_lp s hs_ab) (lpNorm_nonneg _ _ _)
        (mul_nonneg (add_nonneg (mul_nonneg hcWV_nn (Real.sqrt_nonneg _))
          (mul_nonneg hcK_nn (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
      calc lpNorm P 2 (G₁ q s)
          ≤ M₂ * ((φ₁ q * √(d : ℝ)) * (φ₁ s * √(d : ℝ))) :=
            hlip.trans ((mul_assoc M₂ _ _).le.trans (mul_le_mul_of_nonneg_left hmul hM₂))
        _ = (M₂ * (√(d : ℝ) * √(d : ℝ))) * (φ₁ q * φ₁ s) := by ring
        _ = ψ₁ q s := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hI₁_bd : lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₁ q s ω | ℱ tn]) ≤
      M₂ * ((2 / 9) * cWV ^ 2 + (2 / 3) * cWV * cK + (1 / 2) * cK ^ 2) *
        (d : ℝ) * h_n * (r - a) ^ 2 := by
    have hce := (lpNorm_condExp_le hmn one_le_two hI₁_mem).trans hI₁_le
    have hpoly : ∀ s ∈ Icc a r, ∫ q in a..s, ψ₁ q s =
        (M₂ * (d : ℝ)) * ((2 / 3) * cWV ^ 2 * (s - a) ^ 2 +
          (5 / 3) * cWV * cK * √h_n * (s - a) ^ ((3 : ℝ) / 2) +
          cK ^ 2 * h_n * (s - a)) := fun s hs ↦ by
      rw [hψ₁_int_s s hs]
      dsimp [φ₁]
      have h32_12 : (s - a) ^ ((3 : ℝ) / 2) * √(s - a) = (s - a) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg (sub_nonneg.mpr hs.1) (by norm_num)
          (by norm_num)]
        norm_num
      have h1_12 : (s - a) * √(s - a) = (s - a) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (sub_nonneg.mpr hs.1) (by norm_num)]
        congr 1; norm_num
      have hh_sq : √h_n * √h_n = h_n := Real.mul_self_sqrt hh_nn
      linear_combination
        (M₂ * (d : ℝ) * ((2 / 3) * cWV ^ 2)) * h32_12 +
        (M₂ * (d : ℝ) * (cWV * cK * √h_n)) * h1_12 +
        (M₂ * (d : ℝ) * cK ^ 2 * (s - a)) * hh_sq
    have hint_eq : (∫ s in a..r, ∫ q in a..s, ψ₁ q s) =
        (M₂ * (d : ℝ)) * ((2 / 9) * cWV ^ 2 * (r - a) ^ 3 +
          (2 / 3) * cWV * cK * √h_n * (r - a) ^ ((5 : ℝ) / 2) +
          (1 / 2) * cK ^ 2 * h_n * (r - a) ^ 2) := by
      have hcgr : (∫ s in a..r, ∫ q in a..s, ψ₁ q s) =
          ∫ s in a..r, (M₂ * (d : ℝ)) * ((2 / 3) * cWV ^ 2 * (s - a) ^ 2 +
            (5 / 3) * cWV * cK * √h_n * (s - a) ^ ((3 : ℝ) / 2) +
            cK ^ 2 * h_n * (s - a)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr.1] at hs; exact hpoly s hs
      rw [hcgr]
      have hi_a : IntervalIntegrable (fun s ↦ (2 / 3) * cWV ^ 2 * (s - a) ^ 2) volume a r :=
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
          ).intervalIntegrable_of_Icc hr.1
      have hi_b : IntervalIntegrable
          (fun s ↦ (5 / 3) * cWV * cK * √h_n * (s - a) ^ ((3 : ℝ) / 2)) volume a r :=
        (continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
          ).intervalIntegrable_of_Icc hr.1
      have hi_c : IntervalIntegrable (fun s ↦ cK ^ 2 * h_n * (s - a)) volume a r :=
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
          ).intervalIntegrable_of_Icc hr.1
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hi_a.add hi_b) hi_c,
        intervalIntegral.integral_add hi_a hi_b,
        intervalIntegral.integral_const_mul, integral_sub_const_two,
        intervalIntegral.integral_const_mul, integral_sub_three_halves hr.1,
        intervalIntegral.integral_const_mul, integral_sub_const_one]
      ring
    rw [hint_eq] at hce
    have hτ3 : (r - a) ^ 3 ≤ h_n * (r - a) ^ 2 := by
      calc (r - a) ^ 3 = (r - a) * (r - a) ^ 2 := by ring
        _ ≤ h_n * (r - a) ^ 2 := mul_le_mul_of_nonneg_right hτ_le (sq_nonneg _)
    have hτ52 : √h_n * (r - a) ^ ((5 : ℝ) / 2) ≤ h_n * (r - a) ^ 2 := by
      have hsplit : (r - a) ^ ((5 : ℝ) / 2) = √(r - a) * (r - a) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r - a) 2,
          ← Real.rpow_add_of_nonneg hτ_nn (by norm_num) (by norm_num)]
        congr 1; norm_num
      rw [hsplit]
      calc √h_n * (√(r - a) * (r - a) ^ 2)
          = (√h_n * √(r - a)) * (r - a) ^ 2 := by ring
        _ ≤ (√h_n * √h_n) * (r - a) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ_le) (Real.sqrt_nonneg _))
              (sq_nonneg _)
        _ = h_n * (r - a) ^ 2 := by rw [Real.mul_self_sqrt hh_nn]
    refine hce.trans ?_
    have hc1_nn : 0 ≤ (M₂ * (d : ℝ)) * ((2 / 9) * cWV ^ 2) := by positivity
    have hc2_nn : 0 ≤ (M₂ * (d : ℝ)) * ((2 / 3) * cWV * cK) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ3 hc1_nn, mul_le_mul_of_nonneg_left hτ52 hc2_nn]
  -- Bounds 2 & 3: Conditional expectation of G₂ and G₃
  obtain ⟨hc5_v4, _⟩ := lpNorm_condExp_inside_estimate hW hf1 hγ.le hu.le ht hz₀
    (Or.inr (Or.inl rfl)) hz₀_m4 n
  obtain ⟨_, hc5_x2⟩ := lpNorm_condExp_inside_estimate hW hf1 hγ.le hu.le ht hz₀
    (Or.inl rfl) hz₀_m2 n
  let K₂₃ : ℝ := M₂ * constC5 d 4 γ u M h_n * constCAbsV d 4 u * (d : ℝ) * √h_n
  have hG₂_ce_lp : ∀ τ ∈ Icc a b,
      lpNorm P 2 (P[fun ω ↦ thirdDerivMap f (uldX γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a)
          (uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a)
          (wv' τ ω - uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) (max 0 τ)) | ℱ tn]) ≤
        K₂₃ * (τ - a) ^ 2 := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := (ht.nonneg n).trans hτ.1
    let L₂ : Ω → (Euc d →L[ℝ] Euc d) := fun ω ↦
      thirdDerivMap f (uldX γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a)
        (uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a)
    let Zτ : Ω → Euc d := fun ω ↦
      wv' τ ω - uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) (max 0 τ)
    have hL₂_sm : ∀ j k : Fin d,
        StronglyMeasurable[ℱ tn] (fun ω ↦ L₂ ω (EuclideanSpace.single j 1) k) := fun j k ↦ by
      have hc : Continuous (fun p : Euc d × Euc d ↦
          thirdDerivMap f p.1 p.2 (EuclideanSpace.single j 1) k) :=
        (EuclideanSpace.proj k).continuous.comp
          (((hd3_cont.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_const)
      exact hc.comp_stronglyMeasurable (hxa_mn.prodMk hva_mn)
    have hva_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
      ⟨ht.nonneg n, hab⟩ hz₀_m4
    have hva_m2 : MemLp (fun ω ↦ uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a) (ENNReal.ofReal 2) P :=
      hva_m4.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 4))
    have hZτ_m4 : MemLp Zτ (ENNReal.ofReal 4) P := by
      have hvτ_m4 : MemLp (fun ω ↦ uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) (max 0 τ))
          (ENNReal.ofReal 4) P :=
        (memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
          ⟨hτ0, hτ.2⟩ hz₀_m4).ae_eq (ae_of_all P fun ω ↦ by rw [max_eq_right hτ0])
      exact ((memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n τ).add
        (hHK_m4.const_smul σ)).sub hvτ_m4
    have hZτ_m2 : MemLp Zτ (ENNReal.ofReal 2) P :=
      hZτ_m4.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 4))
    have hZτ_int : Integrable Zτ P := hZτ_m2.integrable h12_enn
    have hLZ_int : ∀ j k : Fin d,
        Integrable (fun ω ↦ (L₂ ω (EuclideanSpace.single j 1) k) * (Zτ ω j)) P := fun j k ↦ by
      have hdom : Integrable (fun ω ↦ (M₂ * ‖uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a‖) *
          ‖Zτ ω‖) P := by
        have : ENNReal.HolderTriple (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 :=
          ⟨by rw [← ENNReal.ofReal_inv_of_pos (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]; norm_num⟩
        exact (hva_m2.norm.const_mul M₂).integrable_mul hZτ_m2.norm
      have hm1 : AEStronglyMeasurable (fun ω ↦ L₂ ω (EuclideanSpace.single j 1) k) P :=
        ((hL₂_sm j k).mono hmn).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun ω ↦ Zτ ω j) P :=
        (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hZτ_int.aestronglyMeasurable
      refine hdom.mono' (hm1.mul hm2) (ae_of_all P fun ω ↦ ?_)
      rw [norm_mul]
      have hl1 : ‖L₂ ω (EuclideanSpace.single j 1) k‖ ≤
          M₂ * ‖uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a‖ := by
        calc ‖L₂ ω (EuclideanSpace.single j 1) k‖
            ≤ ‖L₂ ω (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ k
          _ ≤ ‖L₂ ω‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M₂ * ‖uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a‖) * 1 := by
              rw [norm_euc_single_one]
              exact mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hf2.norm_thirdDerivMap_le _) (norm_nonneg _)))
                zero_le_one
          _ = M₂ * ‖uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) a‖ := mul_one _
      exact mul_le_mul hl1 (PiLp.norm_apply_le (Zτ ω) j) (norm_nonneg _) (by positivity)
    have hpull := condExp_clm_apply_of_stronglyMeasurable hmn hL₂_sm hZτ_int hLZ_int
    let Δv : Ω → Euc d := fun ω ↦
      arcV hf1 γ u t (fun τ' ↦ W τ' ω) (z₀ ω) n τ - uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) τ
    have hΔv_m4 : MemLp Δv (ENNReal.ofReal 4) P :=
      (memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n τ).sub
        (memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
          ⟨hτ0, hτ.2⟩ hz₀_m4)
    have hΔv_int : Integrable Δv P := hΔv_m4.integrable h14_enn
    have hHK_smul_int : Integrable (fun ω ↦ σ • HK ω) P := (hHK_m4.integrable h14_enn).smul σ
    have hZ_split : Zτ = Δv + fun ω ↦ σ • HK ω := by
      funext ω; simp only [Pi.add_apply, Zτ, Δv, wv']; rw [max_eq_right hτ0]; abel
    have hce_Z : P[Zτ | ℱ tn] =ᵐ[P] P[Δv | ℱ tn] := by
      rw [hZ_split]
      filter_upwards [condExp_add hΔv_int hHK_smul_int (ℱ tn),
        condExp_smul σ HK (ℱ tn), hHK_ce0] with ω h1 h2 h3
      change P[Δv + fun ω' ↦ σ • HK ω' | ℱ tn] ω = _ at h1
      rw [Pi.add_apply] at h1
      change P[σ • HK | ℱ tn] ω = σ • P[HK | ℱ tn] ω at h2
      change P[HK | ℱ tn] ω = 0 at h3
      rw [h1, show (fun ω' ↦ σ • HK ω') = σ • HK from rfl, h2, h3, smul_zero, add_zero]
    have hce_ae : P[fun ω ↦ L₂ ω (Zτ ω) | ℱ tn] =ᵐ[P] fun ω ↦ L₂ ω (P[Δv | ℱ tn] ω) := by
      filter_upwards [hpull, hce_Z] with ω h1 h2
      rw [h1, h2]
    rw [lpNorm_congr_ae 2 hce_ae]
    have hce_Δv_m4 : MemLp (P[Δv | ℱ tn]) (ENNReal.ofReal (2 * 2)) P := by
      rw [show (2 : ℝ) * 2 = 4 by norm_num]
      exact hΔv_m4.condExp
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    have hxa_m2 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ one_le_two (ht.nonneg (n + 1))
      ⟨ht.nonneg n, hab⟩ hz₀_m2
    have hlip := lpNorm_thirdDeriv_apply_le (P := P) (p := 2) (by norm_num) hf2
      hxa_m2.aestronglyMeasurable
      (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hva_m4)
      hce_Δv_m4 hd3_cont
    rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num] at hlip
    have hva_eq := lpNorm_uldV_eq_filtered hγ hu hf1 hW hz₀ hz₀_law (ht.nonneg n)
      (Or.inr (Or.inl rfl))
    have hneg_ce : lpNorm P (4 : ℕ) (P[Δv | ℱ tn]) =
        lpNorm P (4 : ℕ) (P[fun ω ↦ uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) τ -
          arcV hf1 γ u t (fun τ' ↦ W τ' ω) (z₀ ω) n τ | ℱ tn]) := by
      have hneg_fn : Δv = -fun ω ↦ uldV γ u f (fun τ' ↦ W τ' ω) (z₀ ω) τ -
          arcV hf1 γ u t (fun τ' ↦ W τ' ω) (z₀ ω) n τ := by funext ω; simp [Δv]
      rw [hneg_fn, lpNorm_condExp_neg]
    rw [hva_eq, hneg_ce] at hlip
    have hc5_bd := hc5_v4 τ hτ
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc5_bd
        (mul_nonneg (constCAbsV_nonneg d 4 (u := u)) (Real.sqrt_nonneg (d : ℝ)))) hM₂
    calc lpNorm P 2 (fun ω ↦ L₂ ω (P[Δv | ℱ tn] ω))
        ≤ M₂ * ((constCAbsV d 4 u * √(d : ℝ)) *
            (constC5 d 4 γ u M h_n * √(d : ℝ) * √h_n * (τ - a) ^ 2)) :=
          hlip.trans ((mul_assoc M₂ _ _).le.trans hmul)
      _ = M₂ * constC5 d 4 γ u M h_n * constCAbsV d 4 u *
            (√(d : ℝ) * √(d : ℝ)) * √h_n * (τ - a) ^ 2 := by ring
      _ = K₂₃ * (τ - a) ^ 2 := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hI₂_bd : lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₂ q s ω | ℱ tn]) ≤
      (1 / 4) * K₂₃ * (r - a) ^ 4 := by
    have hint_s : ∀ s : ℝ, ∫ _q in a..s, K₂₃ * (s - a) ^ 2 = K₂₃ * (s - a) ^ 3 := fun s ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hc_s : ContinuousOn (fun s ↦ ∫ _q in a..s, K₂₃ * (s - a) ^ 2) (Icc a r) := by
      simp_rw [hint_s]
      exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3)
    have hle := lpNorm_condExp_triIntegral_le (ψ := fun _ s ↦ K₂₃ * (s - a) ^ 2)
      hmn hab hr hG₂_unc hG₂_cq hG₂_cs hE2_mem hG₂_bd
      (fun _ _ ↦ continuousOn_const) hc_s
      fun s hs _ _ ↦ hG₂_ce_lp s ⟨hs.1, hs.2.trans hr.2⟩
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_congr fun s _ ↦ hint_s s]
    rw [intervalIntegral.integral_const_mul, integral_sub_const_three]; ring
  have hI₃_bd : lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₃ q s ω | ℱ tn]) ≤
      (1 / 12) * K₂₃ * (r - a) ^ 4 := by
    have hint_s : ∀ s : ℝ, ∫ q in a..s, K₂₃ * (q - a) ^ 2 = ((1 / 3) * K₂₃) * (s - a) ^ 3 :=
      fun s ↦ by rw [intervalIntegral.integral_const_mul, integral_sub_const_two]; ring
    have hc_s : ContinuousOn (fun s ↦ ∫ q in a..s, K₂₃ * (q - a) ^ 2) (Icc a r) := by
      simp_rw [hint_s]
      exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3)
    have hle := lpNorm_condExp_triIntegral_le (ψ := fun q _ ↦ K₂₃ * (q - a) ^ 2)
      hmn hab hr hG₃_unc hG₃_cq hG₃_cs hE2_mem hG₃_bd
      (fun _ _ ↦ continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)) hc_s
      fun s hs q hq ↦ hG₂_ce_lp q ⟨hq.1, (hq.2.trans hs.2).trans hr.2⟩
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_congr fun s _ ↦ hint_s s]
    rw [intervalIntegral.integral_const_mul, integral_sub_const_three]; ring
  have hI₂₃_bd : lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₂ q s ω | ℱ tn]) +
      lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₃ q s ω | ℱ tn]) ≤
      (1 / 3) * M₂ * constC5 d 4 γ u M h_n * constCAbsV d 4 u * h_n ^ ((3 : ℝ) / 2) *
        (d : ℝ) * h_n * (r - a) ^ 2 := by
    have hsum : (1 / 4) * K₂₃ * (r - a) ^ 4 + (1 / 12) * K₂₃ * (r - a) ^ 4 =
        (1 / 3) * K₂₃ * (r - a) ^ 4 := by ring
    have hK₂₃_nn : 0 ≤ K₂₃ := by
      dsimp [K₂₃]
      have := constC5_nonneg d 4 hγ.le hu.le hM hh_nn
      have := constCAbsV_nonneg d 4 (u := u)
      positivity
    have hτ4 : (r - a) ^ 4 ≤ h_n ^ 2 * (r - a) ^ 2 := by
      have hsq : (r - a) ^ 2 ≤ h_n ^ 2 := pow_le_pow_left₀ hτ_nn hτ_le 2
      calc (r - a) ^ 4 = (r - a) ^ 2 * (r - a) ^ 2 := by ring
        _ ≤ h_n ^ 2 * (r - a) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hh_pow : √h_n * h_n ^ 2 = h_n ^ ((3 : ℝ) / 2) * h_n := by
      have hl : √h_n * h_n ^ 2 = h_n ^ ((5 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 2,
          ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
        congr 1; norm_num
      have hr' : h_n ^ ((3 : ℝ) / 2) * h_n = h_n ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_add_one' hh_nn (by norm_num)]
        congr 1; norm_num
      rw [hl, hr']
    calc lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₂ q s ω | ℱ tn]) +
            lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₃ q s ω | ℱ tn])
        ≤ (1 / 3) * K₂₃ * (r - a) ^ 4 := by linarith [hI₂_bd, hI₃_bd]
      _ ≤ (1 / 3) * K₂₃ * (h_n ^ 2 * (r - a) ^ 2) :=
          mul_le_mul_of_nonneg_left hτ4 (by positivity)
      _ = (1 / 3) * M₂ * constC5 d 4 γ u M h_n * constCAbsV d 4 u * (√h_n * h_n ^ 2) *
            (d : ℝ) * (r - a) ^ 2 := by dsimp [K₂₃]; ring
      _ = (1 / 3) * M₂ * constC5 d 4 γ u M h_n * constCAbsV d 4 u * h_n ^ ((3 : ℝ) / 2) *
            (d : ℝ) * h_n * (r - a) ^ 2 := by rw [hh_pow]; ring
  -- Bound 4: Term G₄
  let K₄ : ℝ := M₂ * constCV d 4 γ u M h_n ^ 2 * (d : ℝ)
  let ψ₄ : ℝ → ℝ → ℝ := fun q s ↦ K₄ * (√(q - a) * √(s - a))
  have hψ₄_int_s : ∀ s ∈ Icc a r, ∫ q in a..s, ψ₄ q s = ((2 / 3) * K₄) * (s - a) ^ 2 :=
    fun s hs ↦ by
      have heq_q : (fun q ↦ ψ₄ q s) =
          fun q ↦ (K₄ * √(s - a)) * (q - a) ^ ((1 : ℝ) / 2) := by
        funext q; dsimp [ψ₄]; rw [Real.sqrt_eq_rpow]; ring
      rw [heq_q, intervalIntegral.integral_const_mul, integral_sub_half hs.1]
      have h32 : √(s - a) * (s - a) ^ ((3 : ℝ) / 2) = (s - a) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg (sub_nonneg.mpr hs.1) (by norm_num)
          (by norm_num)]
        norm_num
      linear_combination (2 / 3) * K₄ * h32
  have hψ₄_cont_s : ContinuousOn (fun s ↦ ∫ q in a..s, ψ₄ q s) (Icc a r) := by
    refine ContinuousOn.congr ?_ fun s hs ↦ hψ₄_int_s s hs
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
  obtain ⟨hI₄_mem, hI₄_le⟩ := memLp_and_lpNorm_triIntegral_le (ψ := ψ₄) hab hr hG₄_unc hG₄_cq
    hG₄_cs hE2_mem hG₄_bd
    (fun _ _ ↦ continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).sqrt.mul continuousOn_const))
    hψ₄_cont_s fun s hs q hq ↦ by
      have hq_ab : q ∈ Icc a b := ⟨hq.1, (hq.2.trans hs.2).trans hr.2⟩
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
      have hq0 : 0 ≤ q := (ht.nonneg n).trans hq.1
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
      have hpt : G₄ q s = fun ω ↦
          thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
            (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
            (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a) := by
        funext ω; dsimp [G₄]; rw [max_eq_right hq0, max_eq_right hs0]
      rw [hpt]
      have hxa_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_m4
      have hva_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_m4
      have hvq_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨hq0, hq_ab.2⟩ hz₀_m4
      have hvs_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨hs0, hs_ab.2⟩ hz₀_m4
      have hlip := lpNorm_thirdDeriv_apply_le (P := P) (p := 2) (by norm_num) hf2
        hxa_m4.aestronglyMeasurable
        (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hvq_m4.sub hva_m4)
        (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hvs_m4.sub hva_m4) hd3_cont
      rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num] at hlip
      have hq_bd := lpNorm_uldV_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law (Or.inr rfl) n hq_ab
      have hs_bd := lpNorm_uldV_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law (Or.inr rfl) n hs_ab
      dsimp only at hq_bd hs_bd
      have hmul := mul_le_mul hq_bd hs_bd (lpNorm_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (constCV_nonneg d 4 hγ.le hu.le hM hh_nn) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
      calc lpNorm P 2 _
          ≤ M₂ * ((constCV d 4 γ u M h_n * √(d : ℝ) * √(q - a)) *
              (constCV d 4 γ u M h_n * √(d : ℝ) * √(s - a))) :=
            hlip.trans ((mul_assoc M₂ _ _).le.trans (mul_le_mul_of_nonneg_left hmul hM₂))
        _ = M₂ * constCV d 4 γ u M h_n ^ 2 * (√(d : ℝ) * √(d : ℝ)) *
              (√(q - a) * √(s - a)) := by ring
        _ = ψ₄ q s := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hI₄_bd : lpNorm P 2 (P[fun ω ↦ -(∫ s in a..r, ∫ q in a..s, G₄ q s ω) | ℱ tn]) ≤
      (2 / 9) * M₂ * constCV d 4 γ u M h_n ^ 2 * (d : ℝ) * h_n * (r - a) ^ 2 := by
    have hce := (lpNorm_condExp_le hmn one_le_two hI₄_mem.neg).trans
      ((lpNorm_neg P 2 _).le.trans hI₄_le)
    have hcgr4 : (∫ s in a..r, ∫ q in a..s, ψ₄ q s) =
        ∫ s in a..r, ((2 / 3) * K₄) * (s - a) ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs; exact hψ₄_int_s s hs
    rw [hcgr4, intervalIntegral.integral_const_mul, integral_sub_const_two] at hce
    have hτ3 : (r - a) ^ 3 ≤ h_n * (r - a) ^ 2 := by
      calc (r - a) ^ 3 = (r - a) * (r - a) ^ 2 := by ring
        _ ≤ h_n * (r - a) ^ 2 := mul_le_mul_of_nonneg_right hτ_le (sq_nonneg _)
    have hK₄_nn : 0 ≤ (2 / 9) * K₄ := by dsimp [K₄]; positivity
    exact hce.trans (by
      have hm := mul_le_mul_of_nonneg_left hτ3 hK₄_nn
      dsimp [K₄] at hm ⊢; linarith)
  -- Bounds 5, 6 & 7: Hessian term H₅ and remainders
  obtain ⟨hH₅_m2, hR_diff_m2, hH₅_bd, hR_diff_bd⟩ :=
    memLp_and_lpNorm_condExp_hessian_and_rem_le hW hγ hu hf hf3 ht hz₀ hz₀_law n hr
  let H₅ : Ω → Euc d := fun ω ↦
    hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
      (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r)
  let R_diff : Ω → Euc d := fun ω ↦
    gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
      gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r
  -- Assemble all pieces via `grad_arcX_sub_uldX_third_decomp`
  obtain ⟨hI₂_mem, _⟩ := memLp_and_lpNorm_triIntegral_le
    (ψ := fun _ s ↦ lpNorm P 2 (G₂ a s)) hab hr hG₂_unc hG₂_cq hG₂_cs
    hE2_mem hG₂_bd (fun _ _ ↦ continuousOn_const)
    (by
      have hc_lp : ContinuousOn (fun s ↦ lpNorm P 2 (G₂ a s)) (Icc a r) :=
        (continuousOn_lpNorm_of_dominated hab one_le_two (fun ω ↦ hG₂_cs ω a ⟨le_rfl, hab⟩)
          (fun s hs ↦ (hE2_mem.mono'
            ((hG₂_unc s hs).comp_measurable
              ((measurable_const : Measurable fun _ : Ω ↦ a).prodMk
                measurable_id)).aestronglyMeasurable
            (ae_of_all P fun ω ↦ hG₂_bd a ⟨le_rfl, hab⟩ s hs ω)).aestronglyMeasurable)
          hE2_mem (fun s hs ω ↦ hG₂_bd a ⟨le_rfl, hab⟩ s hs ω)).mono
          (Icc_subset_Icc_right hr.2)
      have hc_a : ContinuousOn (fun _ : ℝ ↦ a) (Icc a r) := continuousOn_const
      refine ((continuousOn_id.sub hc_a).mul hc_lp).congr fun s _ ↦ ?_
      simp [intervalIntegral.integral_const, smul_eq_mul])
    fun _ _ _ _ ↦ le_rfl
  obtain ⟨hI₃_mem, _⟩ := memLp_and_lpNorm_triIntegral_le
    (ψ := fun q _ ↦ lpNorm P 2 (G₃ q a)) hab hr hG₃_unc hG₃_cq hG₃_cs
    hE2_mem hG₃_bd
    (fun s hs ↦ by
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
      exact (continuousOn_lpNorm_of_dominated hab one_le_two (fun ω ↦ hG₃_cq ω s hs_ab)
        (fun q hq ↦ (hE2_mem.mono'
          ((hG₃_unc s hs_ab).comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all P fun ω ↦ hG₃_bd q hq s hs_ab ω)).aestronglyMeasurable)
        hE2_mem (fun q hq ω ↦ hG₃_bd q hq s hs_ab ω)).mono (Icc_subset_Icc_right hr.2))
    (by
      let fext : ℝ → ℝ := fun q ↦ lpNorm P 2 (G₃ (projIcc a b hab q) a)
      have hc : Continuous fext :=
        (continuousOn_lpNorm_of_dominated hab one_le_two (fun ω ↦ hG₃_cq ω a ⟨le_rfl, hab⟩)
          (fun q hq ↦ (hE2_mem.mono'
            ((hG₃_unc a ⟨le_rfl, hab⟩).comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (ae_of_all P fun ω ↦ hG₃_bd q hq a ⟨le_rfl, hab⟩ ω)).aestronglyMeasurable)
          hE2_mem (fun q hq ω ↦ hG₃_bd q hq a ⟨le_rfl, hab⟩ ω)).comp_continuous
          (continuous_subtype_val.comp continuous_projIcc) fun q ↦ (projIcc a b hab q).2
      refine (continuous_iterated_one hc a).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hs.1] at hq
      simp [fext, G₃, projIcc_of_mem hab ⟨hq.1, (hq.2.trans hs.2).trans hr.2⟩])
    fun _ _ _ _ ↦ le_rfl
  let T₁ : Ω → Euc d := fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₁ q s ω
  let T₂ : Ω → Euc d := fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₂ q s ω
  let T₃ : Ω → Euc d := fun ω ↦ ∫ s in a..r, ∫ q in a..s, G₃ q s ω
  let T₄ : Ω → Euc d := fun ω ↦ -(∫ s in a..r, ∫ q in a..s, G₄ q s ω)
  have hT₄_mem : MemLp T₄ (ENNReal.ofReal 2) P := hI₄_mem.neg
  have heq_main : (fun ω ↦
        gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r)) =
      fun ω ↦ T₁ ω + (T₂ ω + (T₃ ω + (T₄ ω + (H₅ ω + R_diff ω)))) := by
    funext ω
    have hdec := grad_arcX_sub_uldX_third_decomp hf hf3 γ u t (hW.continuous_path ω) (z₀ ω) n r
    dsimp only at hdec
    have h2_eq : (∫ s in a..r, ∫ _q in a..s,
        thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (wv' s ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) = T₂ ω := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      dsimp [G₂]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    have h3_eq : (∫ s in a..r, ∫ q in a..s,
        thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (wv' q ω - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q)) = T₃ ω := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hs.1] at hq
      dsimp [G₃]; rw [max_eq_right ((ht.nonneg n).trans hq.1)]
    have h4_eq : -(∫ s in a..r, ∫ q in a..s,
        thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) a)) = T₄ ω := by
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hs.1] at hq
      dsimp [G₄]
      rw [max_eq_right ((ht.nonneg n).trans hq.1), max_eq_right ((ht.nonneg n).trans hs.1)]
    dsimp only [T₁, G₁, wv', σ, HK, a, b, H₅, R_diff] at hdec h2_eq h3_eq h4_eq ⊢
    rw [hdec, h2_eq, h3_eq, h4_eq]
  rw [heq_main]
  have hsum_tri := lpNorm_condExp_add6_le (m := ℱ tn) hI₁_mem hI₂_mem hI₃_mem hT₄_mem hH₅_m2
    hR_diff_m2
  calc lpNorm P 2 _
      ≤ M₂ * ((2 / 9) * cWV ^ 2 + (2 / 3) * cWV * cK + (1 / 2) * cK ^ 2) *
            (d : ℝ) * h_n * (r - a) ^ 2 +
          ((1 / 3) * M₂ * constC5 d 4 γ u M h_n * constCAbsV d 4 u * h_n ^ ((3 : ℝ) / 2) *
            (d : ℝ) * h_n * (r - a) ^ 2 +
          ((2 / 9) * M₂ * constCV d 4 γ u M h_n ^ 2 * (d : ℝ) * h_n * (r - a) ^ 2 +
          ((1 / 3) * M * constC5 d 2 γ u M h_n * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h_n *
            (d : ℝ) * h_n * (r - a) ^ 2 +
          constC8Third d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - a) ^ 3))) := by
        linarith [hsum_tri, hI₁_bd, hI₂₃_bd, hI₄_bd, hH₅_bd, hR_diff_bd]
    _ = constC8Third d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - a) ^ 3 +
          constC9Rep d γ u M M₂ h_n * (d : ℝ) * h_n * (r - a) ^ 2 := by
        rw [constC9Rep_def]
        dsimp only [cWV, cK, σ, a]; ring

end ConditionalGradientThirdEstimate

end Papers.arxiv_2101_03446
