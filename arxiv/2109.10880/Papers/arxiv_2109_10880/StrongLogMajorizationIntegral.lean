module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.WeakLogMajorizationEquiv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2109_10880.LogMajorizationApprox

/-!
# Strong Log-Majorization with Integral Average

Formalizes Lemma 15 and Theorem 10 of
`arXiv:2109.10880v2` over any `[RCLike 𝕜]`:

1. **Lemma 15**: `integrable_log_re_tDet_of_inv_integrable` and
   `tendsto_inv_mul_log_integral_schatten_one_tRpow_neg`, proved without L'Hôpital via
   two-level Jensen convexity and dominated convergence on `(0, 1]`.
2. **Bounded positive vector and tensor forward implications**:
   `strongLogMaj_vector_rho_le_of_pos_bdd`, `strongLogMaj_vector_rho_add_le_of_pos_bdd`,
   `strongLogMajorized_integral_tUINorm_le_of_pos_bdd`, and
   `strongLogMajorized_integral_tUINorm_add_le_of_pos_bdd` (requiring no monotonicity on `f, g`).
3. **Full `(0, ∞)` and `[0, ∞)` Theorem 10 forward implications**:
   `strongLogMajorized_integral_tUINorm_le_of_pos`,
   `strongLogMajorized_integral_tUINorm_add_le_of_pos`,
   `isTPD_of_strongLogMajorizedBy_of_inv_integrable`, `strongLogMajorized_integral_tUINorm_le`, and
   `strongLogMajorized_integral_tUINorm_add_le` (converses and equivalences live in
   `StrongLogMajorizationEquiv`).

## Formalization Notes

* `\label{thm:int log average thm 10}` and `\label{lma:15}` require `D_τ` to be TPD almost
  everywhere (under Lean's `0 ^ (-q) = 0` totalization, a singular slice could otherwise make
  `∫ ‖D_τ^{-q}‖_1 dν < ∞` hold vacuously). Line 1303 prints `1 / p` for `1 / ϱ`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Filter Finset Function MeasureTheory Topology
open scoped Matrix.Norms.L2Operator

section Helpers

private lemma finset_integrable_sum_s {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} {s : Finset ι} {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma finset_integral_sum_s {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ τ, (∑ i ∈ s, f i τ) ∂ν = ∑ i ∈ s, ∫ τ, f i τ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    rw [integral_add (hf j (mem_insert_self j t))
      (finset_integrable_sum_s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma finset_tendsto_sum_s {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma aestronglyMeasurable_rho_comp_Ioi_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ)) {w : Ω → Fin r → ℝ}
    (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν) {M : ℝ} (hM : 1 ≤ M)
    (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, 0 < w τ j ∧ w τ j ≤ M) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) :
    AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (w τ j))) ν :=
  aestronglyMeasurable_rho_comp_Ioi ρ hw_meas hM hw_bdd hf

private lemma symmetricGauge_le_const_mul_ones_s {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {v : Fin r → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ C) : ρ v ≤ C * ρ (fun _ ↦ 1) := by
  have habs : |v| ≤ |C • (fun _ : Fin r ↦ (1 : ℝ))| := fun j ↦ by
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      abs_of_nonneg (hv j).1, abs_of_nonneg hC, (hv j).2]
  have hle := hρ.apply_le_of_abs_le habs
  rwa [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_nonneg hC] at hle

private lemma const_mul_ones_le_symmetricGauge {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {v : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : ∀ j, c ≤ v j) :
    c * ρ (fun _ ↦ 1) ≤ ρ v := by
  have habs : |c • (fun _ : Fin r ↦ (1 : ℝ))| ≤ |v| := fun j ↦ by
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      abs_of_nonneg hc, abs_of_nonneg (hc.trans (hv j)), hv j]
  have hle := hρ.apply_le_of_abs_le habs
  rwa [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_nonneg hc] at hle

private lemma continuous_on_Ioi_bounds {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∃ K ≥ 0, ∀ x ∈ Set.Icc a b, f x ≤ K) ∧
      ((∀ x > 0, 0 < f x) → ∃ c > 0, ∀ x ∈ Set.Icc a b, c ≤ f x) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ ha.trans_le hx.1
  have hf_icc : ContinuousOn f (Set.Icc a b) := hf_cont.mono hsub
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨xMax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf_icc
  obtain ⟨xMin, hxMin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf_icc
  refine ⟨⟨max (f xMax) 0, le_max_right _ _, fun x hx ↦ (hmax hx).trans (le_max_left _ _)⟩,
    fun hf_pos ↦ ⟨f xMin, hf_pos xMin (hsub hxMin), fun x hx ↦ hmin hx⟩⟩

private lemma abs_exp_mul_sub_one_div_le {q y : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    |(Real.exp (q * y) - 1) / q| ≤ |y| + Real.exp y := by
  rcases le_total 0 y with hy | hy
  · have hqy0 : 0 ≤ q * y := mul_nonneg hq0.le hy
    have h1 : 1 ≤ Real.exp (q * y) := Real.one_le_exp hqy0
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
      (sub_nonneg.mpr hq1) hq0.le (sub_add_cancel 1 q)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hle : Real.exp (q * y) - 1 ≤ q * Real.exp y := by
      have : 0 < Real.exp y := Real.exp_pos y
      linarith
    rw [abs_div, abs_of_pos hq0, abs_of_nonneg (sub_nonneg.mpr h1), div_le_iff₀ hq0]
    nlinarith [abs_nonneg y, mul_comm q (Real.exp y)]
  · have hqy0 : q * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le hy
    have h1 : Real.exp (q * y) ≤ 1 := Real.exp_le_one_iff.mpr hqy0
    have h2 : q * y + 1 ≤ Real.exp (q * y) := Real.add_one_le_exp (q * y)
    rw [abs_div, abs_of_pos hq0, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub, div_le_iff₀ hq0]
    have hneg : 1 - Real.exp (q * y) ≤ q * (-y) := by linarith
    rw [← abs_of_nonpos hy] at hneg
    linarith [mul_pos hq0 (Real.exp_pos y)]

private lemma hasDerivAt_inv_mean_rpow_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    HasDerivAt (fun q : ℝ ↦ Real.log ((∑ i ∈ s, (a i) ^ (-q)) / (s.card : ℝ)))
      (-((∑ i ∈ s, Real.log (a i)) / (s.card : ℝ))) 0 := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ i ∈ s, HasDerivAt (fun q : ℝ ↦ (a i) ^ (-q)) (-Real.log (a i)) 0 := fun i hi ↦
    (((Real.hasDerivAt_exp (Real.log (a i) * (-0))).comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).neg).const_mul (Real.log (a i)))).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [Real.rpow_def_of_pos (ha i hi), mul_comm])).congr_deriv
      (by simp)
  have hsum0 : HasDerivAt (fun q : ℝ ↦ ∑ i ∈ s, (a i) ^ (-q)) (-∑ i ∈ s, Real.log (a i)) 0 :=
    ((HasDerivAt.sum fun i hi ↦ hterm i hi).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
      (Finset.sum_neg_distrib (f := fun i ↦ Real.log (a i)))
  have hsum := hsum0.div_const (s.card : ℝ)
  have hval : (∑ i ∈ s, (a i) ^ (-(0 : ℝ))) / (s.card : ℝ) = 1 := by
    simp [hsc_pos.ne']
  have hlog := hsum.log (by rw [hval]; exact one_ne_zero)
  simpa only [hval, div_one, neg_div] using hlog

end Helpers

/-! ### 1. Lemma 15: Determinant-Log Limit of Trace Norm -/

section Lemma15

/-- Log-singularity integrability from inverse Schatten `1`-norm integrability: if `D τ` are a.e.
TPD, bounded in operator norm, and `‖D τ ^ (-1)‖₁` is integrable, then every `τ ↦ log (σ_j (D τ))`
and `τ ↦ log (re (tDet (D τ)))` are integrable. -/
theorem integrable_log_re_tDet_of_inv_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv1 : Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-1))) ν) :
    (∀ j : Fin (p * m), Integrable (fun τ ↦ Real.log (tSingVec (D τ) j)) ν) ∧
      Integrable (fun τ ↦ Real.log (RCLike.re (tDet (D τ)))) ν ∧
      ∫ τ, Real.log (RCLike.re (tDet (D τ))) ∂ν =
        ∑ j : Fin (p * m), ∫ τ, Real.log (tSingVec (D τ) j) ∂ν := by
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  let M₀ : ℝ := max M 1
  have hM₀_ge : 1 ≤ M₀ := le_max_right M 1
  have hlog_coord : ∀ j : Fin (p * m), Integrable (fun τ ↦ Real.log (tSingVec (D τ) j)) ν :=
    fun j ↦ by
      have hmeas : AEStronglyMeasurable (fun τ ↦ Real.log (tSingVec (D τ) j)) ν :=
        (Real.measurable_log.comp_aemeasurable (hw_meas j).aemeasurable).aestronglyMeasurable
      have hdom : Integrable (fun τ ↦ Real.log M₀ + tSchattenNorm 1 le_rfl (tRpow (D τ) (-1))) ν :=
        (integrable_const (Real.log M₀)).add hD_inv1
      refine hdom.mono' hmeas ?_
      filter_upwards [hD_tpd, hw_bdd] with τ hτ_tpd hτ_bdd
      have hpos_j : 0 < tSingVec (D τ) j := (isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j
      have hle_M₀ : tSingVec (D τ) j ≤ M₀ := (hτ_bdd j).2.trans (le_max_left M 1)
      have hup : Real.log (tSingVec (D τ) j) ≤ Real.log M₀ := Real.log_le_log hpos_j hle_M₀
      have hlo : -(tSingVec (D τ) j)⁻¹ ≤ Real.log (tSingVec (D τ) j) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_j)
        rw [Real.log_inv] at h1
        linarith
      have hsum_le : (tSingVec (D τ) j)⁻¹ ≤ tSchattenNorm 1 le_rfl (tRpow (D τ) (-1)) := by
        rw [tSchattenNorm_one_tRpow_eq_sum_of_isTPSD (hD τ) 1]
        have heval : (tSingVec (D τ) j) ^ (-(1 : ℝ)) = (tSingVec (D τ) j)⁻¹ :=
          Real.rpow_neg_one (tSingVec (D τ) j)
        rw [← heval]
        exact single_le_sum (fun i _ ↦ Real.rpow_nonneg (tSingVec_nonneg (D τ) i) (-1)) (mem_univ j)
      have hlog_nonneg : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀_ge
      have hnorm_nonneg : 0 ≤ tSchattenNorm 1 le_rfl (tRpow (D τ) (-1)) :=
        (inv_pos.mpr hpos_j).le.trans hsum_le
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hdet_ae : (fun τ ↦ Real.log (RCLike.re (tDet (D τ)))) =ᵐ[ν]
      fun τ ↦ ∑ j : Fin (p * m), Real.log (tSingVec (D τ) j) := by
    filter_upwards [hD_tpd] with τ hτ_tpd
    rw [re_tDet_eq_prod_tSingVec (hD τ)]
    exact Real.log_prod fun j _ ↦ ((isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j).ne'
  have hint_det : Integrable (fun τ ↦ Real.log (RCLike.re (tDet (D τ)))) ν :=
    (finset_integrable_sum_s fun j _ ↦ hlog_coord j).congr hdet_ae.symm
  refine ⟨hlog_coord, hint_det, ?_⟩
  rw [integral_congr_ae hdet_ae, finset_integral_sum_s fun j _ ↦ hlog_coord j]

/-- **Lemma 15** of `arXiv:2109.10880v2`: for bounded a.e.-TPD tensors `D_τ`
over `[RCLike 𝕜]` with `∀ q > 0`, `‖D_τ ^ (-q)‖₁` integrable,
`q⁻¹ log (∫ ‖D_τ ^ (-q)‖₁ dν / (p * m)) → -(p * m)⁻¹ ∫ log (re (tDet D_τ)) dν` as `q → 0⁺`. -/
theorem tendsto_inv_mul_log_integral_schatten_one_tRpow_neg {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν) :
    Tendsto (fun q : ℝ ↦
        q⁻¹ * Real.log ((∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) / (p * m : ℝ)))
      (𝓝[>] 0) (𝓝 (-((p * m : ℝ)⁻¹ * ∫ τ, Real.log (RCLike.re (tDet (D τ))) ∂ν))) := by
  have hr_pos : 0 < p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
  have hr_real : (0 : ℝ) < (p * m : ℝ) := by exact_mod_cast hr_pos
  obtain ⟨hlog_coord, hint_det, hdet_sum⟩ :=
    integrable_log_re_tDet_of_inv_integrable ν hD hD_tpd hD_meas hD_bdd (hD_inv 1 one_pos)
  let S : ℝ → Ω → ℝ := fun q τ ↦ (∑ j : Fin (p * m), (tSingVec (D τ) j) ^ (-q)) / (p * m : ℝ)
  let Y : Ω → ℝ := fun τ ↦ (∑ j : Fin (p * m), -Real.log (tSingVec (D τ) j)) / (p * m : ℝ)
  let L : ℝ := -((p * m : ℝ)⁻¹ * ∫ τ, Real.log (RCLike.re (tDet (D τ))) ∂ν)
  have hS_eq : ∀ q : ℝ, (fun τ ↦ S q τ) =
      fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) / (p * m : ℝ) := fun q ↦ funext fun τ ↦ by
    dsimp only [S]
    rw [tSchattenNorm_one_tRpow_eq_sum_of_isTPSD (hD τ) q]
  have hS_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ S q τ) ν := fun q hq ↦ by
    rw [hS_eq q]
    exact (hD_inv q hq).div_const (p * m : ℝ)
  have hY_int : Integrable Y ν :=
    ((finset_integrable_sum_s fun j _ ↦ (hlog_coord j).neg)).div_const (p * m : ℝ)
  have hY_lim : ∫ τ, Y τ ∂ν = L := by
    dsimp only [Y, L]
    have hneg_sum : ∫ τ, (∑ j : Fin (p * m), -Real.log (tSingVec (D τ) j)) ∂ν =
        ∑ j : Fin (p * m), ∫ τ, -Real.log (tSingVec (D τ) j) ∂ν :=
      finset_integral_sum_s (f := fun j τ ↦ -Real.log (tSingVec (D τ) j))
        fun j _ ↦ (hlog_coord j).neg
    rw [integral_div, hneg_sum]
    simp_rw [integral_neg]
    rw [sum_neg_distrib, ← hdet_sum]
    ring
  have hlow_pt : ∀ {q : ℝ}, 0 < q → ∀ᵐ τ ∂ν, Real.exp (q * Y τ) ≤ S q τ := fun {q} hq ↦ by
    filter_upwards [hD_tpd] with τ hτ_tpd
    have hpos : ∀ j : Fin (p * m), 0 < tSingVec (D τ) j :=
      (isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd
    have hjen := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin (p * m) ↦ (p * m : ℝ)⁻¹)
      (p := fun j : Fin (p * m) ↦ -q * Real.log (tSingVec (D τ) j))
      (fun _ _ ↦ inv_nonneg.mpr hr_real.le)
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
          exact mul_inv_cancel₀ hr_real.ne')
      (fun _ _ ↦ Set.mem_univ _)
    have hlhs : ∑ j : Fin (p * m), (p * m : ℝ)⁻¹ • (-q * Real.log (tSingVec (D τ) j)) =
        q * Y τ := by
      simp only [smul_eq_mul, Y, ← mul_sum, neg_mul, sum_neg_distrib]
      ring
    have hrhs : ∑ j : Fin (p * m), (p * m : ℝ)⁻¹ • Real.exp (-q * Real.log (tSingVec (D τ) j)) =
        S q τ := by
      simp only [smul_eq_mul, ← mul_sum, S, div_eq_inv_mul]
      refine congrArg ((p * m : ℝ)⁻¹ * ·) (sum_congr rfl fun j _ ↦ ?_)
      rw [Real.rpow_def_of_pos (hpos j), mul_comm]
    rwa [hlhs, hrhs] at hjen
  have hexp_int : ∀ {q : ℝ}, 0 < q → Integrable (fun τ ↦ Real.exp (q * Y τ)) ν := fun {q} hq ↦
    (hS_int q hq).mono' (Real.continuous_exp.comp_aestronglyMeasurable
      (hY_int.const_mul q).aestronglyMeasurable)
      ((hlow_pt hq).mono fun τ hτ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hτ)
  have hlow_int : ∀ {q : ℝ}, 0 < q → Real.exp (q * L) ≤ ∫ τ, S q τ ∂ν := fun {q} hq ↦ by
    have hjen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hY_int.const_mul q) (hexp_int hq)
    rw [integral_const_mul, hY_lim] at hjen
    exact hjen.trans (integral_mono_ae (hexp_int hq) (hS_int q hq) (hlow_pt hq))
  have hS_pos : ∀ {q : ℝ}, 0 < q → 0 < ∫ τ, S q τ ∂ν := fun {q} hq ↦
    (Real.exp_pos (q * L)).trans_le (hlow_int hq)
  have hS_diff_eq : ∀ {q : ℝ} {τ : Ω}, (∀ j : Fin (p * m), 0 < tSingVec (D τ) j) →
      (S q τ - 1) / q =
        (∑ j : Fin (p * m), (Real.exp (q * (-Real.log (tSingVec (D τ) j))) - 1) / q) /
          (p * m : ℝ) := fun {q τ} hpos ↦ by
    have h1 : (p * m : ℝ) = ∑ _j : Fin (p * m), (1 : ℝ) := by simp
    calc (S q τ - 1) / q
        = (((∑ j : Fin (p * m), (tSingVec (D τ) j) ^ (-q)) - (p * m : ℝ)) / (p * m : ℝ)) /
            q := by dsimp only [S]; rw [div_sub_one hr_real.ne']
      _ = ((∑ j : Fin (p * m), ((tSingVec (D τ) j) ^ (-q) - 1)) / q) / (p * m : ℝ) := by
            rw [h1, ← sum_sub_distrib]; ring
      _ = (∑ j : Fin (p * m), (Real.exp (q * (-Real.log (tSingVec (D τ) j))) - 1) / q) /
            (p * m : ℝ) := by
            rw [sum_div]
            refine congrArg (· / (p * m : ℝ)) (sum_congr rfl fun j _ ↦ ?_)
            rw [Real.rpow_def_of_pos (hpos j)]
            ring_nf
  have hlow_bound : ∀ᶠ q in 𝓝[>] (0 : ℝ), L ≤
      q⁻¹ * Real.log ((∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) / (p * m : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hint_eq : (∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) / (p * m : ℝ) =
        ∫ τ, S q τ ∂ν := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ (congrFun (hS_eq q) τ).symm)
    rw [hint_eq]
    have hlog := Real.log_le_log (Real.exp_pos (q * L)) (hlow_int hq)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hq.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at hmul
  have hup_bound : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      q⁻¹ * Real.log ((∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) / (p * m : ℝ)) ≤
        ∫ τ, (S q τ - 1) / q ∂ν := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hint_eq : (∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) / (p * m : ℝ) =
        ∫ τ, S q τ ∂ν := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ (congrFun (hS_eq q) τ).symm)
    rw [hint_eq]
    have h1 := Real.log_le_sub_one_of_pos (hS_pos hq)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq.le)
    have hsub_eq : q⁻¹ * (∫ τ, S q τ ∂ν - 1) = ∫ τ, (S q τ - 1) / q ∂ν := by
      calc q⁻¹ * (∫ τ, S q τ ∂ν - 1)
          = (∫ τ, S q τ ∂ν - ∫ _τ, (1 : ℝ) ∂ν) / q := by
            simp [integral_const, probReal_univ, inv_mul_eq_div]
        _ = (∫ τ, S q τ - 1 ∂ν) / q := by
            rw [integral_sub (hS_int q hq) (integrable_const 1)]
        _ = ∫ τ, (S q τ - 1) / q ∂ν := (integral_div q _).symm
    exact h2.trans_eq hsub_eq
  have hdom_tend : Tendsto (fun q : ℝ ↦ ∫ τ, (S q τ - 1) / q ∂ν) (𝓝[>] 0) (𝓝 L) := by
    rw [← hY_lim]
    let B : Ω → ℝ := fun τ ↦
      ((∑ j : Fin (p * m), |Real.log (tSingVec (D τ) j)|) +
        tSchattenNorm 1 le_rfl (tRpow (D τ) (-1))) / (p * m : ℝ)
    have hB_int : Integrable B ν :=
      ((finset_integrable_sum_s fun j _ ↦ (hlog_coord j).abs).add (hD_inv 1 one_pos)).div_const
        (p * m : ℝ)
    have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [hmem] with q hq
      exact (((hS_int q hq.1).sub (integrable_const 1)).div_const q).aestronglyMeasurable
    · filter_upwards [hmem] with q hq
      filter_upwards [hD_tpd] with τ hτ_tpd
      have hpos : ∀ j : Fin (p * m), 0 < tSingVec (D τ) j :=
        (isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd
      rw [hS_diff_eq hpos, Real.norm_eq_abs, abs_div, abs_of_pos hr_real]
      refine div_le_div_of_nonneg_right ?_ hr_real.le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin (p * m),
          |(Real.exp (q * (-Real.log (tSingVec (D τ) j))) - 1) / q| ≤
            |Real.log (tSingVec (D τ) j)| + (tSingVec (D τ) j)⁻¹ := fun j ↦ by
        have h := abs_exp_mul_sub_one_div_le (y := -Real.log (tSingVec (D τ) j)) hq.1 hq.2
        rwa [abs_neg, Real.exp_neg, Real.exp_log (hpos j)] at h
      refine (sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [tSchattenNorm_one_tRpow_eq_sum_of_isTPSD (hD τ) 1]
      exact le_of_eq (sum_congr rfl fun j _ ↦ (Real.rpow_neg_one (tSingVec (D τ) j)).symm)
    · filter_upwards [hD_tpd] with τ hτ_tpd
      have hpos : ∀ j : Fin (p * m), 0 < tSingVec (D τ) j :=
        (isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd
      have hterm : ∀ j : Fin (p * m),
          Tendsto (fun q : ℝ ↦ (Real.exp (q * (-Real.log (tSingVec (D τ) j))) - 1) / q)
            (𝓝[>] 0) (𝓝 (-Real.log (tSingVec (D τ) j))) := fun j ↦ by
        have hderiv : HasDerivAt (fun q : ℝ ↦ Real.exp (q * (-Real.log (tSingVec (D τ) j))))
            (-Real.log (tSingVec (D τ) j)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const (-Real.log (tSingVec (D τ) j))).exp.congr_deriv
            (by simp)
        simpa only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using
          hderiv.tendsto_slope_zero_right
      have hsum := finset_tendsto_sum_s (univ : Finset (Fin (p * m))) fun j _ ↦ hterm j
      refine (hsum.div_const (p * m : ℝ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (_ : 0 < q)
      exact (hS_diff_eq hpos).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_tend hlow_bound hup_bound

end Lemma15

/-! ### 2. Positive Uniformly Lower-Bounded Vector and Tensor Forward Implications -/

section PositiveBounded

/-- Vector-level log-convex strong log-majorization inequality for uniformly lower-bounded positive
measurable tuples (`\label{thm:int log average thm 10}`, `(1) ⟹ (2)`, requiring no monotonicity
hypothesis on `f`). -/
theorem strongLogMaj_vector_rho_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {x : Fin r → ℝ} (hx_pos : ∀ j, 0 < x j)
    {w : Ω → Fin r → ℝ} (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν)
    {δ M : ℝ} (hδ : 0 < δ) (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, δ ≤ w τ j ∧ w τ j ≤ M)
    (hmaj : StrongLogMajorizedBy x (fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)))
    {f : ℝ → ℝ} (hf_pos : ∀ t > 0, 0 < f t)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    Integrable (fun τ ↦ Real.log (ρ (fun j ↦ f (w τ j)))) ν ∧
      (∀ᵐ τ ∂ν, 0 ≤ ρ (fun j ↦ f (w τ j))) ∧
      ρ (fun j ↦ f (x j)) ≤ expIntegralLog ν (fun τ ↦ ρ (fun j ↦ f (w τ j))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : ∀ v : Fin 0 → ℝ, ρ v = 0 := fun v ↦ by rw [Subsingleton.elim v 0, map_zero]
    simp [h0]
  · rcases symmetricGauge_eq_zero_or_pos hρ with hzero | hρ_pos
    · simp [hzero]
    · have hf_cont : ContinuousOn f (Set.Ioi 0) :=
        continuousOn_Ioi_of_log_convexOn_exp hf_pos hf_conv
      let e : Fin r → ℝ := fun _ ↦ 1
      have hρe_pos : 0 < ρ e := hρ_pos e fun h ↦ one_ne_zero (congr_fun h ⟨0, hr⟩)
      obtain ⟨τ₀, hτ₀⟩ := hw_bdd.exists
      have hδM : δ ≤ M := (hτ₀ ⟨0, hr⟩).1.trans (hτ₀ ⟨0, hr⟩).2
      have hM_pos : 0 < M := hδ.trans_le hδM
      have hw_pos : ∀ᵐ τ ∂ν, ∀ j, 0 < w τ j ∧ w τ j ≤ max M 1 :=
        hw_bdd.mono fun τ hτ j ↦ ⟨hδ.trans_le (hτ j).1, (hτ j).2.trans (le_max_left M 1)⟩
      have hρfw_meas : AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (w τ j))) ν :=
        aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := max M 1) ρ hw_meas (le_max_right M 1)
          hw_pos hf_cont
      obtain ⟨⟨K, _, hK⟩, hcf⟩ := continuous_on_Ioi_bounds hf_cont hδ hδM
      obtain ⟨c₀, hc₀_pos, hc₀⟩ := hcf hf_pos
      have hfw_bdd : ∀ᵐ τ ∂ν, ∀ j, c₀ ≤ f (w τ j) ∧ f (w τ j) ≤ K :=
        hw_bdd.mono fun τ hτ j ↦ ⟨hc₀ _ (hτ j), hK _ (hτ j)⟩
      have hρfw_bdd : ∀ᵐ τ ∂ν, c₀ * ρ e ≤ ρ (fun j ↦ f (w τ j)) ∧
          ρ (fun j ↦ f (w τ j)) ≤ K * ρ e := hfw_bdd.mono fun τ hτ ↦
        ⟨const_mul_ones_le_symmetricGauge hρ hc₀_pos.le fun j ↦ (hτ j).1,
          symmetricGauge_le_const_mul_ones_s hρ (hc₀_pos.le.trans ((hτ ⟨0, hr⟩).1.trans
            (hτ ⟨0, hr⟩).2)) fun j ↦ ⟨hc₀_pos.le.trans (hτ j).1, (hτ j).2⟩⟩
      have hof := expIntegralLog_of_pos_bdd (M := K * ρ e) ν hρfw_meas
        (mul_pos hc₀_pos hρe_pos) hρfw_bdd
      refine ⟨hof.1, Eventually.of_forall fun τ ↦ apply_nonneg ρ _, ?_⟩
      let y : Fin r → ℝ := fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)
      have hy_eq : ∀ j, y j = Real.exp (∫ τ, Real.log (w τ j) ∂ν) ∧
          Integrable (fun τ ↦ Real.log (w τ j)) ν := fun j ↦
        (expIntegralLog_of_pos_bdd (M := M) ν (hw_meas j) hδ
          (hw_bdd.mono fun τ hτ ↦ hτ j)).symm
      have hy_pos : ∀ j, 0 < y j := fun j ↦ by rw [(hy_eq j).1]; exact Real.exp_pos _
      have hlog_maj : TauCeti.MajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
        (strongLogMajorizedBy_iff_majorizedBy_log hmaj.antitone_left hmaj.antitone_right
          hx_pos hy_pos).mp hmaj
      let φ : ℝ → ℝ := fun u ↦ Real.log (f (Real.exp u))
      have hφ_sub : TauCeti.WeaklySubmajorizedBy (φ ∘ (Real.log ∘ x)) (φ ∘ (Real.log ∘ y)) :=
        (majorizedBy_weaklySubmajorizedBy_comp_convex hlog_maj hf_conv
          (fun _ ↦ Set.mem_univ _)).2
      have hexp_sub : TauCeti.WeaklySubmajorizedBy (fun j ↦ f (x j)) (fun j ↦ f (y j)) := by
        have h1 := weaklySubmajorizedBy_comp_convex_monotone hφ_sub convexOn_exp
          (Real.exp_monotone.monotoneOn Set.univ) (fun _ ↦ Set.mem_univ _)
          (fun _ ↦ Set.mem_univ _)
        convert h1 using 1 <;> ext j <;>
          simp only [comp_apply, φ, Real.exp_log (hx_pos j), Real.exp_log (hy_pos j),
            Real.exp_log (hf_pos _ (hx_pos j)), Real.exp_log (hf_pos _ (hy_pos j))]
      have hfw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ f (w τ j)) ν := fun j ↦
        aestronglyMeasurable_comp_Ioi (hw_meas j) (le_max_right M 1)
          (hw_pos.mono fun τ hτ ↦ hτ j) hf_cont
      have hfw_exp : ∀ j, expIntegralLog ν (fun τ ↦ f (w τ j)) =
          Real.exp (∫ τ, Real.log (f (w τ j)) ∂ν) ∧
          Integrable (fun τ ↦ Real.log (f (w τ j))) ν := fun j ↦
        (expIntegralLog_of_pos_bdd (M := K) ν (hfw_meas j) hc₀_pos
          (hfw_bdd.mono fun τ hτ ↦ hτ j)).symm
      have hjensen : ∀ j, f (y j) ≤ expIntegralLog ν (fun τ ↦ f (w τ j)) := fun j ↦ by
        have hφ_int' : Integrable (fun τ ↦ φ (Real.log (w τ j))) ν :=
          (hfw_exp j).2.congr (hw_bdd.mono fun τ hτ ↦ by
            simp only [φ, Real.exp_log (hδ.trans_le (hτ j).1)])
        have hj := hf_conv.map_integral_le (hf_conv.continuousOn isOpen_univ)
          isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hy_eq j).2 hφ_int'
        have hlog_y : Real.log (y j) = ∫ τ, Real.log (w τ j) ∂ν := by
          rw [(hy_eq j).1, Real.log_exp]
        have heq_int : ∫ τ, φ (Real.log (w τ j)) ∂ν = ∫ τ, Real.log (f (w τ j)) ∂ν :=
          integral_congr_ae (hw_bdd.mono fun τ hτ ↦ by
            simp only [φ, Real.exp_log (hδ.trans_le (hτ j).1)])
        rw [← Real.exp_log (hf_pos _ (hy_pos j)), (hfw_exp j).1, Real.exp_le_exp]
        rw [← hlog_y, Real.exp_log (hy_pos j)] at hj
        exact hj.trans_eq heq_int
      have hsub_final : TauCeti.WeaklySubmajorizedBy (fun j ↦ f (x j))
          (fun j ↦ expIntegralLog ν (fun τ ↦ f (w τ j))) :=
        hexp_sub.trans (TauCeti.WeaklySubmajorizedBy.of_le hjensen)
      have hstep1 := symmetricGauge_le_of_weaklySubmajorizedBy hρ (fun j ↦ (hf_pos _ (hx_pos j)).le)
        hsub_final
      have hstep2 := expIntegralLog_symmetricGauge_le ν hρ hfw_meas hc₀_pos hfw_bdd
      exact hstep1.trans hstep2

/-- Vector-level convex-exponential strong log-majorization inequality for uniformly lower-bounded
positive measurable tuples (`\label{thm:int log average thm 10}`, `(1) ⟹ (3)`, requiring no
monotonicity hypothesis on `g`). -/
theorem strongLogMaj_vector_rho_add_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {x : Fin r → ℝ} (hx_pos : ∀ j, 0 < x j)
    {w : Ω → Fin r → ℝ} (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν)
    {δ M : ℝ} (hδ : 0 < δ) (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, δ ≤ w τ j ∧ w τ j ≤ M)
    (hmaj : StrongLogMajorizedBy x (fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)))
    {g : ℝ → ℝ} (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    Integrable (fun τ ↦ ρ (fun j ↦ g (w τ j))) ν ∧
      ρ (fun j ↦ g (x j)) ≤ ∫ τ, ρ (fun j ↦ g (w τ j)) ∂ν := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : ∀ v : Fin 0 → ℝ, ρ v = 0 := fun v ↦ by rw [Subsingleton.elim v 0, map_zero]
    simp [h0]
  · obtain ⟨τ₀, hτ₀⟩ := hw_bdd.exists
    have hδM : δ ≤ M := (hτ₀ ⟨0, hr⟩).1.trans (hτ₀ ⟨0, hr⟩).2
    let y : Fin r → ℝ := fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)
    have hy_eq : ∀ j, y j = Real.exp (∫ τ, Real.log (w τ j) ∂ν) := fun j ↦
      (expIntegralLog_of_pos_bdd (M := M) ν (hw_meas j) hδ (hw_bdd.mono fun τ hτ ↦ hτ j)).2
    have hy_pos : ∀ j, 0 < y j := fun j ↦ by rw [hy_eq j]; exact Real.exp_pos _
    have hlog_maj : TauCeti.MajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
      (strongLogMajorizedBy_iff_majorizedBy_log hmaj.antitone_left hmaj.antitone_right
        hx_pos hy_pos).mp hmaj
    let ψ : ℝ → ℝ := fun u ↦ g (Real.exp u)
    have hψ_nn : ∀ u, 0 ≤ ψ u := fun u ↦ hg_nn _ (Real.exp_pos u)
    have hψ_sub : TauCeti.WeaklySubmajorizedBy (ψ ∘ (Real.log ∘ x))
        (fun j ↦ ψ (∫ τ, Real.log (w τ j) ∂ν)) := by
      have h := (majorizedBy_weaklySubmajorizedBy_comp_convex hlog_maj hg_conv
        (fun _ ↦ Set.mem_univ _)).2
      convert h using 1
      ext j; simp only [comp_apply, ψ, hy_eq, Real.log_exp]
    have hw_log_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ Real.log (w τ j)) ν := fun j ↦
      (Real.measurable_log.comp_aemeasurable (hw_meas j).aemeasurable).aestronglyMeasurable
    have hw_log_bdd : ∀ᵐ τ ∂ν, ∀ j, Real.log (w τ j) ∈ Set.Icc (Real.log δ) (Real.log M) :=
      hw_bdd.mono fun τ hτ j ↦
        ⟨Real.log_le_log hδ (hτ j).1, Real.log_le_log (hδ.trans_le (hτ j).1) (hτ j).2⟩
    have hbridge := vector_integral_submajorized_bridge ν hρ hw_log_meas
      (Real.log_le_log hδ hδM) hw_log_bdd hg_conv hψ_nn hψ_sub
    have heq_ae : (fun τ ↦ ρ (fun j ↦ ψ (Real.log (w τ j)))) =ᵐ[ν]
        fun τ ↦ ρ (fun j ↦ g (w τ j)) :=
      hw_bdd.mono fun τ hτ ↦ congrArg ρ (funext fun j ↦ by
        simp only [ψ, Real.exp_log (hδ.trans_le (hτ j).1)])
    have hlhs : ρ (ψ ∘ (Real.log ∘ x)) = ρ (fun j ↦ g (x j)) :=
      congrArg ρ (funext fun j ↦ by simp only [comp_apply, ψ, Real.exp_log (hx_pos j)])
    exact ⟨hbridge.1.congr heq_ae,
      by rw [← hlhs, ← integral_congr_ae heq_ae]; exact hbridge.2⟩

/-- Forward implication `(1) ⟹ (2)` of Theorem 10 for
TPD `C` and uniformly lower-bounded positive `D_τ`. -/
theorem strongLogMajorized_integral_tUINorm_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ δ M : ℝ, 0 < δ ∧
      ∀ᵐ τ ∂ν, ∀ j : Fin (p * m), δ ≤ tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_pos : ∀ t > 0, 0 < f t)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    Integrable (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) ν ∧
      (∀ᵐ τ ∂ν, 0 ≤ tUINorm ρ (tCfc f (D τ))) ∧
      tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) := by
  obtain ⟨δ, M, hδ, hw_bdd⟩ := hD_bdd
  have hvec := strongLogMaj_vector_rho_le_of_pos_bdd ν hρ
    ((isTPD_iff_tSingVec_pos hC.isTPSD).mp hC)
    (fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas) hδ hw_bdd hmaj hf_pos hf_conv
  simp_rw [fun τ ↦ tUINorm_tCfc_of_isTPSD hρ f (hD τ), tUINorm_tCfc_of_isTPSD hρ f hC.isTPSD]
  exact hvec

/-- Forward implication `(1) ⟹ (3)` of Theorem 10 for
TPD `C` and uniformly lower-bounded positive `D_τ`. -/
theorem strongLogMajorized_integral_tUINorm_add_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ δ M : ℝ, 0 < δ ∧
      ∀ᵐ τ ∂ν, ∀ j : Fin (p * m), δ ≤ tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν ∧
      tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν := by
  obtain ⟨δ, M, hδ, hw_bdd⟩ := hD_bdd
  have hvec := strongLogMaj_vector_rho_add_le_of_pos_bdd ν hρ
    ((isTPD_iff_tSingVec_pos hC.isTPSD).mp hC)
    (fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas) hδ hw_bdd hmaj hg_nn hg_conv
  simp_rw [fun τ ↦ tUINorm_tCfc_of_isTPSD hρ g (hD τ), tUINorm_tCfc_of_isTPSD hρ g hC.isTPSD]
  exact hvec

end PositiveBounded

/-! ### 3. General `(0, ∞)` and `[0, ∞)` Theorem 10 -/

section GeneralTheorem10

private lemma exists_shifted_strongLogMajorized_seq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hw_meas : ∀ j : Fin (p * m), AEStronglyMeasurable (fun τ ↦ tSingVec (D τ) j) ν)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hw_bdd : ∀ᵐ τ ∂ν, ∀ j : Fin (p * m), 0 ≤ tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :
    ∃ (δ' : ℕ → ℝ) (x' : ℕ → Fin (p * m) → ℝ),
      (∀ n, 0 < δ' n) ∧ (∀ n, δ' n ≤ 1) ∧ Tendsto δ' atTop (𝓝 0) ∧
      Tendsto x' atTop (𝓝 (tSingVec C)) ∧
      ∀ n, Antitone (x' n) ∧ (∀ j, 0 < x' n j) ∧
        StrongLogMajorizedBy (x' n)
          (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j + δ' n)) := by
  let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δSeq n := fun n ↦ by positivity
  have hδ_le_one : ∀ n, δSeq n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hδ_lim : Tendsto δSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ySeq : ℕ → Fin (p * m) → ℝ := fun n j ↦
    expIntegralLog ν (fun τ ↦ tSingVec (D τ) j + δSeq n)
  have hySeq_eq : ∀ n j, ySeq n j = Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) :=
    fun n j ↦ (expIntegralLog_of_pos_bdd (M := M + δSeq n) ν ((hw_meas j).add_const _)
      (hδ_pos n) (hw_bdd.mono fun τ hτ ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)).2
  have hy_anti : ∀ n, Antitone (ySeq n) := fun n ↦
    antitone_expIntegralLog_vec ν (M := M + δSeq n)
      (fun τ _ _ h ↦ by linarith [tSingVec_antitone (D τ) h])
      (fun j ↦ (hw_meas j).add_const _)
      (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ_pos n], by linarith [(hτ j).2]⟩)
  have hy_pos : ∀ n j, 0 < ySeq n j := fun n j ↦ by rw [hySeq_eq]; exact Real.exp_pos _
  have hy_lim : Tendsto ySeq atTop (𝓝 (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :=
    tendsto_pi_nhds.mpr fun j ↦ (tendsto_exp_integral_log_add ν (hw_meas j) hM_nn
      (hw_bdd.mono fun τ hτ ↦ hτ j) hδ_pos hδ_lim).congr fun n ↦ (hySeq_eq n j).symm
  obtain ⟨n₀, xSeq, hx_lim, hx_spec⟩ :=
    exists_pos_strongLogMajorized_seq hmaj hy_anti hy_pos hy_lim
  refine ⟨fun n ↦ δSeq (n + n₀), fun n ↦ xSeq (n + n₀),
    fun n ↦ hδ_pos (n + n₀), fun n ↦ hδ_le_one (n + n₀),
    hδ_lim.comp (tendsto_add_atTop_nat n₀), hx_lim.comp (tendsto_add_atTop_nat n₀),
    fun n ↦ hx_spec (n + n₀) (Nat.le_add_left n₀ n)⟩

/-- Forward implication `(1) ⟹ (2)` of Theorem 10 on
`(0, ∞)` when `f` has a finite right limit at `0` (holding without needing integrability
hypotheses on `f(D_τ)`). -/
theorem strongLogMajorized_integral_tUINorm_le_of_pos_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))))
    {L : ℝ} (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) := by
  rcases symmetricGauge_eq_zero_or_pos hρ with hzero | _
  · rw [tUINorm_def, hzero]; exact expIntegralLog_nonneg ν _
  · obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
    have hf_cont : ContinuousOn f (Set.Ioi 0) := continuousOn_Ioi_of_log_convexOn_exp hf_pos hf_conv
    have hmono_u := monotone_of_log_convexOn_exp_tendsto hf_pos hf_conv hf_lim
    have hmono : MonotoneOn f (Set.Ioi 0) := fun x hx y hy hxy ↦ by
      have hlog := hmono_u (Real.log_le_log hx hxy)
      simp only [Real.exp_log hx, Real.exp_log hy] at hlog
      exact (Real.log_le_log_iff (hf_pos x hx) (hf_pos y hy)).mp hlog
    obtain ⟨δ', x', hδ'_pos, hδ'_le, hδ'_lim, hx'_lim, hx'_spec⟩ :=
      exists_shifted_strongLogMajorized_seq ν hw_meas hM_nn hw_bdd hmaj
    have hstep : ∀ n : ℕ, ρ (fun j ↦ f (x' n j)) ≤
        expIntegralLog ν (fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j + δ' n))) := fun n ↦
      (strongLogMaj_vector_rho_le_of_pos_bdd ν hρ (hx'_spec n).2.1
        (fun j ↦ (hw_meas j).add_const _) (hδ'_pos n) (M := M + δ' n)
        (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)
        (hx'_spec n).2.2 hf_pos hf_conv).2.2
    let e : Fin (p * m) → ℝ := fun _ ↦ 1
    let B : ℝ := f (M + 1) * ρ e
    have hM1_pos : (0 : ℝ) < M + 1 := by linarith
    have hB_nn : 0 ≤ B := mul_nonneg (hf_pos _ hM1_pos).le (apply_nonneg ρ e)
    have hw_ae_pos : ∀ᵐ τ ∂ν, ∀ j, 0 < tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M + 1 :=
      (hD_tpd.and hw_bdd).mono fun τ ⟨hτ_tpd, hτ_bdd⟩ j ↦
        ⟨(isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j, by linarith [(hτ_bdd j).2]⟩
    have hh_meas : AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j))) ν :=
      aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := M + 1) ρ hw_meas (by linarith)
        hw_ae_pos hf_cont
    have hn_meas : ∀ n,
        AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j + δ' n))) ν := fun n ↦
      aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := M + 1) ρ
        (fun j ↦ (hw_meas j).add_const _) (by linarith)
        (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ'_pos n],
          by linarith [(hτ j).2, hδ'_le n]⟩) hf_cont
    have hh_bdd : ∀ᵐ τ ∂ν, 0 ≤ ρ (fun j ↦ f (tSingVec (D τ) j)) ∧
        ρ (fun j ↦ f (tSingVec (D τ) j)) ≤ B :=
      hw_ae_pos.mono fun τ hτ ↦ ⟨apply_nonneg ρ _,
        symmetricGauge_le_const_mul_ones_s hρ (hf_pos _ hM1_pos).le fun j ↦
          ⟨(hf_pos _ (hτ j).1).le, hmono (hτ j).1 hM1_pos (hτ j).2⟩⟩
    have hn_bdd : ∀ n, ∀ᵐ τ ∂ν, 0 ≤ ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)) ∧
        ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)) ≤ B := fun n ↦
      hw_bdd.mono fun τ hτ ↦ ⟨apply_nonneg ρ _,
        symmetricGauge_le_const_mul_ones_s hρ (hf_pos _ hM1_pos).le fun j ↦
          ⟨(hf_pos _ (add_pos_of_nonneg_of_pos (hτ j).1 (hδ'_pos n))).le,
            hmono (add_pos_of_nonneg_of_pos (hτ j).1 (hδ'_pos n)) hM1_pos
              (add_le_add (hτ j).2 (hδ'_le n))⟩⟩
    have h_lim : ∀ᵐ τ ∂ν,
        Tendsto (fun n ↦ ρ (fun j ↦ f (tSingVec (D τ) j + δ' n))) atTop
          (𝓝 (ρ (fun j ↦ f (tSingVec (D τ) j)))) :=
      hw_ae_pos.mono fun τ hτ ↦ (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
        tendsto_pi_nhds.mpr fun j ↦
          ((hf_cont.continuousAt (Ioi_mem_nhds (hτ j).1)).tendsto.comp
            (by simpa using tendsto_const_nhds.add hδ'_lim))
    have hC_pos : ∀ j, 0 < tSingVec C j := (isTPD_iff_tSingVec_pos hC.isTPSD).mp hC
    have hL_lim : Tendsto (fun n ↦ ρ (fun j ↦ f (x' n j))) atTop
        (𝓝 (ρ (fun j ↦ f (tSingVec C j)))) :=
      (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun j ↦
        ((hf_cont.continuousAt (Ioi_mem_nhds (hC_pos j))).tendsto.comp
          ((tendsto_pi_nhds.mp hx'_lim) j))
    have heq_D : (fun τ ↦ tUINorm ρ (tCfc f (D τ))) =
        fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j)) :=
      funext fun τ ↦ tUINorm_tCfc_of_isTPSD hρ f (hD τ)
    rw [heq_D, tUINorm_tCfc_of_isTPSD hρ f hC.isTPSD]
    exact le_expIntegralLog_of_tendsto ν hh_meas hn_meas hB_nn hh_bdd hn_bdd h_lim hL_lim hstep

/-- Forward implication `(1) ⟹ (2)` of Theorem 10 on
`(0, ∞)` (`arXiv:2109.10880v2`). -/
theorem strongLogMajorized_integral_tUINorm_le_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))))
    (hf_int : Integrable (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) ν) :
    tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) := by
  by_cases hlim : ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L)
  · obtain ⟨_, hf_lim⟩ := hlim
    exact strongLogMajorized_integral_tUINorm_le_of_pos_of_tendsto ν hC hD hD_tpd hD_meas hD_bdd
      hmaj hρ hf_pos hf_conv hf_lim
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : ∀ v : Fin (p * 0) → ℝ, ρ v = 0 := fun v ↦ by
        have hv : v = 0 := funext fun j ↦ False.elim (by have := j.isLt; omega)
        rw [hv, map_zero]
      rw [tUINorm_def, h0]
      exact expIntegralLog_nonneg ν _
    · rcases symmetricGauge_eq_zero_or_pos hρ with hzero | hρ_pos
      · rw [tUINorm_def, hzero]; exact expIntegralLog_nonneg ν _
      · have hr_pos : 0 < p * m := Nat.mul_pos (NeZero.pos p) hm
        let e : Fin (p * m) → ℝ := fun _ ↦ 1
        have hρe_pos : 0 < ρ e := hρ_pos e fun h ↦ one_ne_zero (congr_fun h ⟨0, hr_pos⟩)
        obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
        have hf_cont : ContinuousOn f (Set.Ioi 0) :=
          continuousOn_Ioi_of_log_convexOn_exp hf_pos hf_conv
        obtain ⟨ε, hε_pos, _, _, hanti, _⟩ :=
          exists_antitoneOn_Ioc_and_slope_of_log_convexOn_exp hf_pos hf_conv hlim
        let ε' : ℝ := min ε 1
        have hε'_pos : 0 < ε' := lt_min hε_pos zero_lt_one
        have hε'_le_M1 : ε' ≤ M + 1 := (min_le_right ε 1).trans (by linarith)
        obtain ⟨⟨K, hK_nn, hK⟩, hcf⟩ :=
          continuous_on_Ioi_bounds hf_cont hε'_pos hε'_le_M1
        obtain ⟨c₀, hc₀_pos, hc₀⟩ := hcf hf_pos
        have hc₀_low : ∀ x ∈ Set.Ioc 0 (M + 1), c₀ ≤ f x := fun x hx ↦ by
          by_cases hxε : x ≤ ε'
          · exact (hc₀ ε' (Set.left_mem_Icc.mpr hε'_le_M1)).trans
              (hanti ⟨hx.1, hxε.trans (min_le_left _ _)⟩ ⟨hε'_pos, min_le_left _ _⟩ hxε)
          · exact hc₀ x ⟨(not_le.mp hxε).le, hx.2⟩
        obtain ⟨δ', x', hδ'_pos, hδ'_le, hδ'_lim, hx'_lim, hx'_spec⟩ :=
          exists_shifted_strongLogMajorized_seq ν hw_meas hM_nn hw_bdd hmaj
        have hstep : ∀ n : ℕ, Real.log (ρ (fun j ↦ f (x' n j))) ≤
            ∫ τ, Real.log (ρ (fun j ↦ f (tSingVec (D τ) j + δ' n))) ∂ν := fun n ↦ by
          have hvec := strongLogMaj_vector_rho_le_of_pos_bdd ν hρ (hx'_spec n).2.1
            (fun j ↦ (hw_meas j).add_const _) (hδ'_pos n) (M := M + δ' n)
            (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)
            (hx'_spec n).2.2 hf_pos hf_conv
          have hlhs_pos : 0 < ρ (fun j ↦ f (x' n j)) := hρ_pos _ fun h0 ↦
            (hf_pos _ ((hx'_spec n).2.1 ⟨0, hr_pos⟩)).ne' (congr_fun h0 ⟨0, hr_pos⟩)
          have hrho_pos : ∀ᵐ τ ∂ν, 0 < ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)) :=
            hw_bdd.mono fun τ hτ ↦ (mul_pos hc₀_pos hρe_pos).trans_le
              (const_mul_ones_le_symmetricGauge hρ hc₀_pos.le fun j ↦
                hc₀_low _ ⟨by linarith [(hτ j).1, hδ'_pos n], by linarith [(hτ j).2, hδ'_le n]⟩)
          have hrhs_eq := expIntegralLog_eq_exp_of_ae_pos_integrable hrho_pos hvec.1
          have hle := hvec.2.2
          rw [hrhs_eq, ← Real.exp_log hlhs_pos, Real.exp_le_exp] at hle
          exact hle
        have hw_ae_pos : ∀ᵐ τ ∂ν, ∀ j, 0 < tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M :=
          (hD_tpd.and hw_bdd).mono fun τ ⟨hτ_tpd, hτ_bdd⟩ j ↦
            ⟨(isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j, (hτ_bdd j).2⟩
        let a : ℝ := c₀ * ρ e
        let b : ℝ := K * ρ e
        have ha_pos : 0 < a := mul_pos hc₀_pos hρe_pos
        have hb_nn : 0 ≤ b := mul_nonneg hK_nn (apply_nonneg ρ e)
        have hf_pt_bound : ∀ n, ∀ᵐ τ ∂ν,
            a ≤ ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)) ∧
            ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)) ≤
              ρ (fun j ↦ f (tSingVec (D τ) j)) + b := fun n ↦
          hw_ae_pos.mono fun τ hτ ↦ by
            refine ⟨const_mul_ones_le_symmetricGauge hρ hc₀_pos.le fun j ↦
              hc₀_low _ ⟨add_pos (hτ j).1 (hδ'_pos n), add_le_add (hτ j).2 (hδ'_le n)⟩, ?_⟩
            have hcoord : ∀ j, 0 ≤ f (tSingVec (D τ) j + δ' n) ∧
                f (tSingVec (D τ) j + δ' n) ≤ f (tSingVec (D τ) j) + K := fun j ↦ by
              refine ⟨(hf_pos _ (add_pos (hτ j).1 (hδ'_pos n))).le, ?_⟩
              by_cases hj : tSingVec (D τ) j + δ' n ≤ ε'
              · have hle_ε : tSingVec (D τ) j + δ' n ≤ ε := hj.trans (min_le_left ε 1)
                exact (hanti ⟨(hτ j).1, by linarith [hδ'_pos n]⟩
                  ⟨add_pos (hτ j).1 (hδ'_pos n), hle_ε⟩
                  (by linarith [hδ'_pos n])).trans (le_add_of_nonneg_right hK_nn)
              · exact (hK _ ⟨(not_le.mp hj).le, add_le_add (hτ j).2 (hδ'_le n)⟩).trans
                  (le_add_of_nonneg_left (hf_pos _ (hτ j).1).le)
            have habs : |fun j ↦ f (tSingVec (D τ) j + δ' n)| ≤
                |(fun j ↦ f (tSingVec (D τ) j)) + K • e| := fun j ↦ by
              simp only [Pi.abs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
                abs_of_nonneg (hcoord j).1, abs_of_nonneg
                  (add_nonneg (hf_pos _ (hτ j).1).le hK_nn), (hcoord j).2]
            have h1 := (hρ.apply_le_of_abs_le habs).trans (map_add_le_add ρ _ (K • e))
            rwa [map_smul_eq_mul ρ, Real.norm_of_nonneg hK_nn] at h1
        have hY_low : ∀ᵐ τ ∂ν, a ≤ ρ (fun j ↦ f (tSingVec (D τ) j)) :=
          hw_ae_pos.mono fun τ hτ ↦ const_mul_ones_le_symmetricGauge hρ hc₀_pos.le fun j ↦
            hc₀_low _ ⟨(hτ j).1, (hτ j).2.trans (by linarith)⟩
        have hlog_int_eq : Integrable (fun τ ↦ Real.log (ρ (fun j ↦ f (tSingVec (D τ) j)))) ν :=
          hf_int.congr (Eventually.of_forall fun τ ↦ congrArg Real.log
            (tUINorm_tCfc_of_isTPSD hρ f (hD τ)))
        let bound : Ω → ℝ := fun τ ↦
          max |Real.log a| (|Real.log (ρ (fun j ↦ f (tSingVec (D τ) j)))| + Real.log (1 + b / a))
        have hbound_int : Integrable bound ν :=
          (integrable_const |Real.log a|).sup (hlog_int_eq.abs.add (integrable_const _))
        have hn_log_meas : ∀ n,
            AEStronglyMeasurable (fun τ ↦ Real.log (ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)))) ν :=
          fun n ↦ (Real.measurable_log.comp_aemeasurable
            (aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := M + 1) ρ
              (fun j ↦ (hw_meas j).add_const _) (by linarith)
              (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ'_pos n],
                by linarith [(hτ j).2, hδ'_le n]⟩) hf_cont).aemeasurable).aestronglyMeasurable
        have hn_log_bound : ∀ n, ∀ᵐ τ ∂ν,
            ‖Real.log (ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)))‖ ≤ bound τ := fun n ↦ by
          filter_upwards [hf_pt_bound n, hY_low] with τ hτ hYτ
          set X := ρ (fun j ↦ f (tSingVec (D τ) j + δ' n))
          set Y := ρ (fun j ↦ f (tSingVec (D τ) j))
          have hY_pos : 0 < Y := ha_pos.trans_le hYτ
          have hYb_pos : 0 < Y + b := by linarith
          have hprod : Y + b ≤ Y * (1 + b / a) := by
            have : b / Y ≤ b / a := div_le_div_of_nonneg_left hb_nn ha_pos hYτ
            calc Y + b = Y * (1 + b / Y) := by field_simp [hY_pos.ne']
              _ ≤ Y * (1 + b / a) := mul_le_mul_of_nonneg_left (by linarith) hY_pos.le
          have hup : Real.log X ≤ Real.log Y + Real.log (1 + b / a) := by
            have h1 := Real.log_le_log (ha_pos.trans_le hτ.1) hτ.2
            have h2 := Real.log_le_log hYb_pos hprod
            rw [Real.log_mul hY_pos.ne' (by positivity)] at h2
            exact h1.trans h2
          have hlo : Real.log a ≤ Real.log X := Real.log_le_log ha_pos hτ.1
          rw [Real.norm_eq_abs, abs_le]
          refine ⟨?_, ?_⟩
          · exact (neg_le_neg (le_max_left |Real.log a|
              (|Real.log Y| + Real.log (1 + b / a)))).trans ((neg_abs_le (Real.log a)).trans hlo)
          · exact (hup.trans (by gcongr; exact le_abs_self _)).trans (le_max_right _ _)
        have h_lim : ∀ᵐ τ ∂ν,
            Tendsto (fun n ↦ Real.log (ρ (fun j ↦ f (tSingVec (D τ) j + δ' n)))) atTop
              (𝓝 (Real.log (ρ (fun j ↦ f (tSingVec (D τ) j))))) := by
          filter_upwards [hw_ae_pos, hY_low] with τ hτ hYτ
          refine (Real.continuousAt_log (ha_pos.trans_le hYτ).ne').tendsto.comp ?_
          exact (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
            tendsto_pi_nhds.mpr fun j ↦
              ((hf_cont.continuousAt (Ioi_mem_nhds (hτ j).1)).tendsto.comp
                (by simpa using tendsto_const_nhds.add hδ'_lim))
        have hint_lim := tendsto_integral_of_dominated_convergence bound hn_log_meas hbound_int
          hn_log_bound h_lim
        have hC_pos : ∀ j, 0 < tSingVec C j := (isTPD_iff_tSingVec_pos hC.isTPSD).mp hC
        have hC_val_pos : 0 < ρ (fun j ↦ f (tSingVec C j)) := hρ_pos _ fun h0 ↦
          (hf_pos _ (hC_pos ⟨0, hr_pos⟩)).ne' (congr_fun h0 ⟨0, hr_pos⟩)
        have hL_lim : Tendsto (fun n ↦ Real.log (ρ (fun j ↦ f (x' n j)))) atTop
            (𝓝 (Real.log (ρ (fun j ↦ f (tSingVec C j))))) :=
          (Real.continuousAt_log hC_val_pos.ne').tendsto.comp <|
            (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
              tendsto_pi_nhds.mpr fun j ↦
                ((hf_cont.continuousAt (Ioi_mem_nhds (hC_pos j))).tendsto.comp
                  ((tendsto_pi_nhds.mp hx'_lim) j))
        have hlim_le := le_of_tendsto_of_tendsto hL_lim hint_lim (Eventually.of_forall hstep)
        have hpos_ae : ∀ᵐ τ ∂ν, 0 < tUINorm ρ (tCfc f (D τ)) := hY_low.mono fun τ hτ ↦ by
          rw [tUINorm_tCfc_of_isTPSD hρ f (hD τ)]; exact ha_pos.trans_le hτ
        have hlog_D : (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) =
            fun τ ↦ Real.log (ρ (fun j ↦ f (tSingVec (D τ) j))) :=
          funext fun τ ↦ congrArg Real.log (tUINorm_tCfc_of_isTPSD hρ f (hD τ))
        rw [tUINorm_tCfc_of_isTPSD hρ f hC.isTPSD,
          expIntegralLog_eq_exp_of_ae_pos_integrable hpos_ae hf_int,
          ← Real.exp_log hC_val_pos, Real.exp_le_exp, hlog_D]
        exact hlim_le

/-- Forward implication `(1) ⟹ (3)` of Theorem 10 on
`(0, ∞)` when `g` has a finite right limit at `0` (including unconditional integrability of
`τ ↦ tUINorm ρ (tCfc g (D τ))`). -/
theorem strongLogMajorized_integral_tUINorm_add_le_of_pos_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)))
    {L : ℝ} (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν ∧
      tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν := by
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  have hg_cont : ContinuousOn g (Set.Ioi 0) := continuousOn_Ioi_of_convexOn_exp hg_conv
  have hmono_u := monotone_of_convexOn_exp_tendsto hg_conv hg_lim
  have hmono : MonotoneOn g (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    simpa only [Real.exp_log hx, Real.exp_log hy] using hmono_u (Real.log_le_log hx hxy)
  let e : Fin (p * m) → ℝ := fun _ ↦ 1
  let B : ℝ := g (M + 1) * ρ e
  have hM1_pos : (0 : ℝ) < M + 1 := by linarith
  have hw_ae_pos : ∀ᵐ τ ∂ν, ∀ j, 0 < tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M + 1 :=
    (hD_tpd.and hw_bdd).mono fun τ ⟨hτ_tpd, hτ_bdd⟩ j ↦
      ⟨(isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j, by linarith [(hτ_bdd j).2]⟩
  have hh_meas : AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j))) ν :=
    aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := M + 1) ρ hw_meas (by linarith)
      hw_ae_pos hg_cont
  have hh_int : Integrable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j))) ν :=
    Integrable.of_bound hh_meas B (hw_ae_pos.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ρ _)]
      exact symmetricGauge_le_const_mul_ones_s hρ (hg_nn _ hM1_pos) fun j ↦
        ⟨hg_nn _ (hτ j).1, hmono (hτ j).1 hM1_pos (hτ j).2⟩)
  obtain ⟨δ', x', hδ'_pos, hδ'_le, hδ'_lim, hx'_lim, hx'_spec⟩ :=
    exists_shifted_strongLogMajorized_seq ν hw_meas hM_nn hw_bdd hmaj
  have hstep : ∀ n : ℕ, ρ (fun j ↦ g (x' n j)) ≤
      ∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j + δ' n)) ∂ν := fun n ↦
    (strongLogMaj_vector_rho_add_le_of_pos_bdd ν hρ (hx'_spec n).2.1
      (fun j ↦ (hw_meas j).add_const _) (hδ'_pos n) (M := M + δ' n)
      (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)
      (hx'_spec n).2.2 hg_nn hg_conv).2
  have hn_meas : ∀ n,
      AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j + δ' n))) ν :=
    fun n ↦ aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := M + 1) ρ
      (fun j ↦ (hw_meas j).add_const _) (by linarith)
      (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ'_pos n],
        by linarith [(hτ j).2, hδ'_le n]⟩) hg_cont
  have hn_bound : ∀ n, ∀ᵐ τ ∂ν, ‖ρ (fun j ↦ g (tSingVec (D τ) j + δ' n))‖ ≤ B := fun n ↦
    hw_bdd.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ρ _)]
      exact symmetricGauge_le_const_mul_ones_s hρ (hg_nn _ hM1_pos) fun j ↦
        ⟨hg_nn _ (add_pos_of_nonneg_of_pos (hτ j).1 (hδ'_pos n)),
          hmono (add_pos_of_nonneg_of_pos (hτ j).1 (hδ'_pos n)) hM1_pos
            (add_le_add (hτ j).2 (hδ'_le n))⟩
  have h_lim : ∀ᵐ τ ∂ν,
      Tendsto (fun n ↦ ρ (fun j ↦ g (tSingVec (D τ) j + δ' n))) atTop
        (𝓝 (ρ (fun j ↦ g (tSingVec (D τ) j)))) :=
    hw_ae_pos.mono fun τ hτ ↦ (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
      tendsto_pi_nhds.mpr fun j ↦
        ((hg_cont.continuousAt (Ioi_mem_nhds (hτ j).1)).tendsto.comp
          (by simpa using tendsto_const_nhds.add hδ'_lim))
  have hint_lim : Tendsto (fun n ↦ ∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j + δ' n)) ∂ν) atTop
      (𝓝 (∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j)) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B) hn_meas (integrable_const B)
      hn_bound h_lim
  have hC_pos : ∀ j, 0 < tSingVec C j := (isTPD_iff_tSingVec_pos hC.isTPSD).mp hC
  have hL_lim : Tendsto (fun n ↦ ρ (fun j ↦ g (x' n j))) atTop
      (𝓝 (ρ (fun j ↦ g (tSingVec C j)))) :=
    (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun j ↦
      ((hg_cont.continuousAt (Ioi_mem_nhds (hC_pos j))).tendsto.comp
        ((tendsto_pi_nhds.mp hx'_lim) j))
  have heq_D : (fun τ ↦ tUINorm ρ (tCfc g (D τ))) =
      fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j)) :=
    funext fun τ ↦ tUINorm_tCfc_of_isTPSD hρ g (hD τ)
  rw [heq_D, tUINorm_tCfc_of_isTPSD hρ g hC.isTPSD]
  exact ⟨hh_int, le_of_tendsto_of_tendsto hL_lim hint_lim (Eventually.of_forall hstep)⟩

/-- Forward implication `(1) ⟹ (3)` of Theorem 10 on
`(0, ∞)` (`arXiv:2109.10880v2`). -/
theorem strongLogMajorized_integral_tUINorm_add_le_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)))
    (hg_int : Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν) :
    tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν := by
  by_cases hlim : ∃ L : ℝ, Tendsto g (𝓝[>] 0) (𝓝 L)
  · obtain ⟨_, hg_lim⟩ := hlim
    exact (strongLogMajorized_integral_tUINorm_add_le_of_pos_of_tendsto ν hC hD hD_tpd hD_meas
      hD_bdd hmaj hρ hg_nn hg_conv hg_lim).2
  · obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
    have hg_cont : ContinuousOn g (Set.Ioi 0) := continuousOn_Ioi_of_convexOn_exp hg_conv
    obtain ⟨ε, hε_pos, _, _, hanti, _⟩ :=
      exists_antitoneOn_Ioc_and_slope_of_convexOn_exp hg_nn hg_conv hlim
    let ε' : ℝ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε_pos zero_lt_one
    have hε'_le_M1 : ε' ≤ M + 1 := (min_le_right ε 1).trans (by linarith)
    obtain ⟨⟨K, hK_nn, hK⟩, _⟩ := continuous_on_Ioi_bounds hg_cont hε'_pos hε'_le_M1
    obtain ⟨δ', x', hδ'_pos, hδ'_le, hδ'_lim, hx'_lim, hx'_spec⟩ :=
      exists_shifted_strongLogMajorized_seq ν hw_meas hM_nn hw_bdd hmaj
    have hstep : ∀ n : ℕ, ρ (fun j ↦ g (x' n j)) ≤
        ∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j + δ' n)) ∂ν := fun n ↦
      (strongLogMaj_vector_rho_add_le_of_pos_bdd ν hρ (hx'_spec n).2.1
        (fun j ↦ (hw_meas j).add_const _) (hδ'_pos n) (M := M + δ' n)
        (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)
        (hx'_spec n).2.2 hg_nn hg_conv).2
    let e : Fin (p * m) → ℝ := fun _ ↦ 1
    let b : ℝ := K * ρ e
    have hw_ae_pos : ∀ᵐ τ ∂ν, ∀ j, 0 < tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M :=
      (hD_tpd.and hw_bdd).mono fun τ ⟨hτ_tpd, hτ_bdd⟩ j ↦
        ⟨(isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j, (hτ_bdd j).2⟩
    have hg_int_eq : Integrable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j))) ν :=
      hg_int.congr (Eventually.of_forall fun τ ↦ tUINorm_tCfc_of_isTPSD hρ g (hD τ))
    let bound : Ω → ℝ := fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j)) + b
    have hbound_int : Integrable bound ν := hg_int_eq.add (integrable_const b)
    have hn_meas : ∀ n,
        AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j + δ' n))) ν := fun n ↦
      aestronglyMeasurable_rho_comp_Ioi_of_ae_pos (M := M + 1) ρ
        (fun j ↦ (hw_meas j).add_const _) (by linarith)
        (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ'_pos n],
          by linarith [(hτ j).2, hδ'_le n]⟩) hg_cont
    have hn_bound : ∀ n, ∀ᵐ τ ∂ν, ‖ρ (fun j ↦ g (tSingVec (D τ) j + δ' n))‖ ≤ bound τ := fun n ↦
      hw_ae_pos.mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ρ _)]
        have hcoord : ∀ j, 0 ≤ g (tSingVec (D τ) j + δ' n) ∧
            g (tSingVec (D τ) j + δ' n) ≤ g (tSingVec (D τ) j) + K := fun j ↦ by
          refine ⟨hg_nn _ (add_pos (hτ j).1 (hδ'_pos n)), ?_⟩
          by_cases hj : tSingVec (D τ) j + δ' n ≤ ε'
          · have hle_ε : tSingVec (D τ) j + δ' n ≤ ε := hj.trans (min_le_left ε 1)
            exact (hanti ⟨(hτ j).1, by linarith [hδ'_pos n]⟩
              ⟨add_pos (hτ j).1 (hδ'_pos n), hle_ε⟩
              (by linarith [hδ'_pos n])).trans (le_add_of_nonneg_right hK_nn)
          · exact (hK _ ⟨(not_le.mp hj).le, add_le_add (hτ j).2 (hδ'_le n)⟩).trans
              (le_add_of_nonneg_left (hg_nn _ (hτ j).1))
        have habs : |fun j ↦ g (tSingVec (D τ) j + δ' n)| ≤
            |(fun j ↦ g (tSingVec (D τ) j)) + K • e| := fun j ↦ by
          simp only [Pi.abs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
            abs_of_nonneg (hcoord j).1, abs_of_nonneg (add_nonneg (hg_nn _ (hτ j).1) hK_nn),
            (hcoord j).2]
        have h1 := (hρ.apply_le_of_abs_le habs).trans (map_add_le_add ρ _ (K • e))
        rwa [map_smul_eq_mul ρ, Real.norm_of_nonneg hK_nn] at h1
    have h_lim : ∀ᵐ τ ∂ν,
        Tendsto (fun n ↦ ρ (fun j ↦ g (tSingVec (D τ) j + δ' n))) atTop
          (𝓝 (ρ (fun j ↦ g (tSingVec (D τ) j)))) :=
      hw_ae_pos.mono fun τ hτ ↦ (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
        tendsto_pi_nhds.mpr fun j ↦
          ((hg_cont.continuousAt (Ioi_mem_nhds (hτ j).1)).tendsto.comp
            (by simpa using tendsto_const_nhds.add hδ'_lim))
    have hint_lim : Tendsto (fun n ↦ ∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j + δ' n)) ∂ν) atTop
        (𝓝 (∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j)) ∂ν)) :=
      tendsto_integral_of_dominated_convergence bound hn_meas hbound_int hn_bound h_lim
    have hC_pos : ∀ j, 0 < tSingVec C j := (isTPD_iff_tSingVec_pos hC.isTPSD).mp hC
    have hL_lim : Tendsto (fun n ↦ ρ (fun j ↦ g (x' n j))) atTop
        (𝓝 (ρ (fun j ↦ g (tSingVec C j)))) :=
      (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun j ↦
        ((hg_cont.continuousAt (Ioi_mem_nhds (hC_pos j))).tendsto.comp
          ((tendsto_pi_nhds.mp hx'_lim) j))
    have heq_D : (fun τ ↦ tUINorm ρ (tCfc g (D τ))) =
        fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j)) :=
      funext fun τ ↦ tUINorm_tCfc_of_isTPSD hρ g (hD τ)
    rw [heq_D, tUINorm_tCfc_of_isTPSD hρ g hC.isTPSD]
    exact le_of_tendsto_of_tendsto hL_lim hint_lim (Eventually.of_forall hstep)

/-- If `D_τ` are a.e. TPD with `‖D_τ ^ (-1)‖₁` integrable and `C ≺_{log} exp ∫ log D_τ dν`,
then `C` is automatically TPD (for `p ≠ 0`). -/
theorem isTPD_of_strongLogMajorizedBy_of_inv_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv1 : Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-1))) ν)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :
    IsTPD C := by
  obtain ⟨hlog_coord, _, _⟩ :=
    integrable_log_re_tDet_of_inv_integrable ν hD hD_tpd hD_meas hD_bdd hD_inv1
  have hpos_rhs : ∀ j : Fin (p * m), 0 < expIntegralLog ν (fun τ ↦ tSingVec (D τ) j) := fun j ↦
    (expIntegralLog_pos_iff ν _).mpr
      ⟨hD_tpd.mono fun τ hτ ↦ (isTPD_iff_tSingVec_pos (hD τ)).mp hτ j, hlog_coord j⟩
  have hprod_pos : 0 < ∏ j : Fin (p * m), tSingVec C j := by
    rw [hmaj.prod_eq]
    exact prod_pos fun j _ ↦ hpos_rhs j
  refine (isTPD_iff_tSingVec_pos hC).mpr fun j ↦ ?_
  by_contra hnot
  have hj0 : tSingVec C j = 0 := le_antisymm (not_lt.mp hnot) (tSingVec_nonneg C j)
  rw [prod_eq_zero (mem_univ j) hj0] at hprod_pos
  exact lt_irrefl 0 hprod_pos

/-- Forward implication `(1) ⟹ (2)` of Theorem 10 for
continuous `f : [0, ∞) → [0, ∞)` and arbitrary TPSD `C, D_τ`. -/
theorem strongLogMajorized_integral_tUINorm_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) :=
  weakLogMajorized_integral_tUINorm_le ν hC hD hD_meas hD_bdd hmaj.isLogMajorizedBy hρ hf_cont
    hf_pos hf_conv

/-- Forward implication `(1) ⟹ (3)` of Theorem 10 for
continuous `g : [0, ∞) → [0, ∞)` and arbitrary TPSD `C, D_τ`. -/
theorem strongLogMajorized_integral_tUINorm_add_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν ∧
      tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν :=
  weakLogMajorized_integral_tUINorm_add_le ν hC hD hD_meas hD_bdd hmaj.isLogMajorizedBy hρ hg_cont
    hg_nn hg_conv

end GeneralTheorem10

end Papers.arxiv_2109_10880
