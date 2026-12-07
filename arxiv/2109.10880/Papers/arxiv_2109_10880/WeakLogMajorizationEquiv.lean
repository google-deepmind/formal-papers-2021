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

public import Papers.arxiv_2109_10880.WeakLogMajorizationIntegral

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak Log-Majorization with Integral Average: Converse and Equivalence

Formalizes the converse directions `(2) ⟹ (1)`, `(3) ⟹ (1)` and the three-way equivalence of
Theorem 7 of `arXiv:2109.10880v2` over any `[RCLike 𝕜]`:

* `weakLogMajorized_of_forall_tUINorm_le`: `(2) ⟹ (1)` via `f_{δ, q}(x) = (x + δ)^q` (`q → 0⁺`,
  then `δ → 0⁺`).
* `weakLogMajorized_of_forall_tUINorm_add_le`: `(3) ⟹ (1)` via the repaired nonnegative convex
  map `g_δ(x) = log (1 + x / δ)`.
* `weakLogMajorized_integral_iff`, `weakLogMajorized_integral_iff_forall_tUINorm_le`, and
  `weakLogMajorized_integral_iff_forall_tUINorm_add_le`: three-way and pairwise equivalences of
  Theorem 7.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Filter Finset Function MeasureTheory Topology

section ConverseAndEquiv

private lemma finset_integrable_sum' {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} {s : Finset ι} {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma finset_integral_sum' {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ τ, (∑ i ∈ s, f i τ) ∂ν = ∑ i ∈ s, ∫ τ, f i τ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    rw [integral_add (hf j (mem_insert_self j t))
      (finset_integrable_sum' fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma finset_aemeasurable_sum' {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) ν) :
    AEMeasurable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).aemeasurable.add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [prod_insert hjt]
    exact (hf j (mem_insert_self j t)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma kyFanNorm_rpow_add_const_eval {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A) (k : ℕ) {δ q : ℝ} (hδ : 0 < δ)
    (hq : 0 < q) :
    tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc (fun x ↦ (x + δ) ^ q) A) =
      ∑ j : Fin (p * m) with j.val < k, (tSingVec A j + δ) ^ q := by
  rw [tUINorm_tCfc_of_isTPSD (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) _ hA,
    kyFanGaugeSeminorm_apply]
  have hnn : ∀ j : Fin (p * m), 0 ≤ (tSingVec A j + δ) ^ q := fun j ↦
    Real.rpow_nonneg (by linarith [tSingVec_nonneg A j]) q
  have habs : (fun j ↦ |(tSingVec A j + δ) ^ q|) = fun j ↦ (tSingVec A j + δ) ^ q :=
    funext fun j ↦ abs_of_nonneg (hnn j)
  have hanti : Antitone fun j : Fin (p * m) ↦ (tSingVec A j + δ) ^ q := fun i j hij ↦
    Real.rpow_le_rpow (by linarith [tSingVec_nonneg A j]) (by linarith [tSingVec_antitone A hij])
      hq.le
  rw [habs, TauCeti.decSort_eq_self_of_antitone hanti]

private lemma hasDerivAt_log_mean_rpow_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    HasDerivAt (fun q : ℝ ↦ Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)))
      ((∑ i ∈ s, Real.log (a i)) / (s.card : ℝ)) 0 := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ i ∈ s, HasDerivAt (fun q : ℝ ↦ (a i) ^ q) (Real.log (a i)) 0 := fun i hi ↦
    (((Real.hasDerivAt_exp (Real.log (a i) * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (a i)))).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [Real.rpow_def_of_pos (ha i hi), mul_comm])).congr_deriv
      (by simp)
  have hsum0 : HasDerivAt (fun q : ℝ ↦ ∑ i ∈ s, (a i) ^ q) (∑ i ∈ s, Real.log (a i)) 0 := by
    convert HasDerivAt.sum fun i hi ↦ hterm i hi; simp
  have hsum := hsum0.div_const (s.card : ℝ)
  have hval : (∑ i ∈ s, (a i) ^ (0 : ℝ)) / (s.card : ℝ) = 1 := by
    simp [hsc_pos.ne']
  have hlog := hsum.log (by rw [hval]; exact one_ne_zero)
  simpa only [hval, div_one] using hlog

private lemma tendsto_slope_log_mean_rpow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    Tendsto (fun n : ℕ ↦
        Real.log ((∑ i ∈ s, (a i) ^ (1 / ((n : ℝ) + 1))) / (s.card : ℝ)) /
          (1 / ((n : ℝ) + 1)))
      atTop (𝓝 ((∑ i ∈ s, Real.log (a i)) / (s.card : ℝ))) := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h0 : Real.log ((∑ i ∈ s, (a i) ^ (0 : ℝ)) / (s.card : ℝ)) = 0 := by
    simp [hsc_pos.ne']
  have hslope := (hasDerivAt_log_mean_rpow_zero s hs ha).tendsto_slope_zero_right
  have hq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
  refine (hslope.comp hq).congr fun n ↦ ?_
  simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]

private lemma abs_slope_log_mean_rpow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} {δ U q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (ha : ∀ i ∈ s, δ ≤ a i ∧ a i ≤ U) :
    |Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) / q| ≤
      max |Real.log δ| |Real.log U| := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  obtain ⟨i₀, hi₀⟩ := hs
  have hδU : δ ≤ U := (ha i₀ hi₀).1.trans (ha i₀ hi₀).2
  have hU : 0 < U := hδ.trans_le hδU
  have hlo : δ ^ q ≤ (∑ i ∈ s, (a i) ^ q) / (s.card : ℝ) := by
    rw [le_div_iff₀ hsc_pos]
    calc δ ^ q * s.card = ∑ _ ∈ s, δ ^ q := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, (a i) ^ q := sum_le_sum fun i hi ↦
        Real.rpow_le_rpow hδ.le (ha i hi).1 hq.le
  have hhi : (∑ i ∈ s, (a i) ^ q) / (s.card : ℝ) ≤ U ^ q := by
    rw [div_le_iff₀ hsc_pos]
    calc ∑ i ∈ s, (a i) ^ q ≤ ∑ _ ∈ s, U ^ q := sum_le_sum fun i hi ↦
          Real.rpow_le_rpow (hδ.trans_le (ha i hi).1).le (ha i hi).2 hq.le
      _ = U ^ q * s.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hlog_lo : q * Real.log δ ≤ Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) := by
    rw [← Real.log_rpow hδ]
    exact Real.log_le_log (Real.rpow_pos_of_pos hδ q) hlo
  have hlog_hi : Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) ≤ q * Real.log U := by
    rw [← Real.log_rpow hU]
    exact Real.log_le_log ((Real.rpow_pos_of_pos hδ q).trans_le hlo) hhi
  have hdiv_lo : Real.log δ ≤ Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) / q := by
    rwa [le_div_iff₀ hq, mul_comm]
  have hdiv_hi : Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) / q ≤ Real.log U := by
    rwa [div_le_iff₀ hq, mul_comm]
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log U|],
    by linarith [le_abs_self (Real.log U), le_max_right |Real.log δ| |Real.log U|]⟩

/-- Converse `(2) ⟹ (1)` of Theorem 7: testing
`f_{δ, q}(x) = (x + δ)^q` with `q → 0⁺` then `δ → 0⁺` yields weak log-majorization. -/
theorem weakLogMajorized_of_forall_tUINorm_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hall : ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) → (∀ x > 0, 0 < f x) →
        ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) →
          tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ)))) :
    TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) := by
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨tSingVec_antitone C,
    antitone_expIntegralLog_vec ν (M := M) (fun τ ↦ tSingVec_antitone (D τ)) hw_meas hw_bdd,
    tSingVec_nonneg C, fun j ↦ expIntegralLog_nonneg ν _, fun k ↦ ?_⟩
  let s : Finset (Fin (p * m)) := univ.filter fun j : Fin (p * m) ↦ j.val < k
  by_cases hs : s.Nonempty
  · have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hδ_step : ∀ {δ : ℝ}, 0 < δ →
        ∏ j ∈ s, tSingVec C j ≤
          ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν) := fun {δ} hδ ↦ by
      let qSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hq_pos : ∀ n, 0 < qSeq n := fun n ↦ by positivity
      have hlog_D_int : ∀ j, Integrable (fun τ ↦ Real.log (tSingVec (D τ) j + δ)) ν := fun j ↦
        (expIntegralLog_of_pos_bdd (M := M + δ) ν ((hw_meas j).add_const δ) hδ
          (hw_bdd.mono fun τ hτ ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)).1
      let φC : ℕ → ℝ := fun n ↦
        Real.log ((∑ j ∈ s, (tSingVec C j + δ) ^ qSeq n) / (s.card : ℝ)) / qSeq n
      let φD : ℕ → Ω → ℝ := fun n τ ↦
        Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ qSeq n) / (s.card : ℝ)) / qSeq n
      have hφD_meas : ∀ n, AEStronglyMeasurable (φD n) ν := fun n ↦
        (((Real.measurable_log.comp_aemeasurable
          ((finset_aemeasurable_sum' fun j _ ↦
            (((hw_meas j).add_const δ).aemeasurable.pow_const
              (qSeq n)).aestronglyMeasurable).div_const (s.card : ℝ))).div_const
          (qSeq n))).aestronglyMeasurable
      have hineq_n : ∀ n : ℕ, φC n ≤ ∫ τ, φD n τ ∂ν := fun n ↦ by
        let q := qSeq n
        have hq := hq_pos n
        let f : ℝ → ℝ := fun x ↦ (x + δ) ^ q
        have hf_cont : ContinuousOn f (Set.Ici 0) :=
          (continuous_id.add continuous_const).continuousOn.rpow_const fun x hx ↦
            Or.inl (by have hx0 : 0 ≤ x := Set.mem_Ici.mp hx; dsimp; linarith)
        have hf_pos : ∀ x > 0, 0 < f x := fun x hx ↦ Real.rpow_pos_of_pos (by linarith) q
        have hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) := by
          have heq : (fun u : ℝ ↦ Real.log (f (Real.exp u))) =
              fun u ↦ q * Real.log (Real.exp u + δ) := funext fun u ↦ by
            simp only [f, Real.log_rpow (add_pos (Real.exp_pos u) hδ)]
          rw [heq]; exact (convexOn_log_exp_add hδ).smul hq.le
        have hmain := hall (kyFanGaugeSeminorm (p * m) k)
          (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) f hf_cont hf_pos hf_conv
        rw [kyFanNorm_rpow_add_const_eval hC k hδ hq] at hmain
        have hD_eval : (fun τ ↦ tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc f (D τ))) =
            fun τ ↦ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q :=
          funext fun τ ↦ kyFanNorm_rpow_add_const_eval (hD τ) k hδ hq
        rw [hD_eval] at hmain
        have hsum_meas : AEStronglyMeasurable (fun τ ↦ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) ν :=
          (finset_aemeasurable_sum' fun j _ ↦
            (((hw_meas j).add_const δ).aemeasurable.pow_const
              q).aestronglyMeasurable).aestronglyMeasurable
        have hsum_bdd : ∀ᵐ τ ∂ν, (s.card : ℝ) * δ ^ q ≤ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q ∧
            ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q ≤ (s.card : ℝ) * (M + δ) ^ q :=
          hw_bdd.mono fun τ hτ ↦ by
            refine ⟨?_, ?_⟩
            · calc (s.card : ℝ) * δ ^ q = ∑ _ ∈ s, δ ^ q := by rw [sum_const, nsmul_eq_mul]
                _ ≤ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q :=
                  sum_le_sum fun j _ ↦ Real.rpow_le_rpow hδ.le (by linarith [(hτ j).1]) hq.le
            · calc ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q ≤ ∑ _ ∈ s, (M + δ) ^ q :=
                    sum_le_sum fun j _ ↦ Real.rpow_le_rpow
                      (by linarith [(hτ j).1]) (by linarith [(hτ j).2]) hq.le
                _ = (s.card : ℝ) * (M + δ) ^ q := by rw [sum_const, nsmul_eq_mul]
        have hD_exp := expIntegralLog_of_pos_bdd (M := (s.card : ℝ) * (M + δ) ^ q) ν hsum_meas
          (mul_pos hsc_pos (Real.rpow_pos_of_pos hδ q)) hsum_bdd
        rw [hD_exp.2] at hmain
        have hC_pos : 0 < ∑ j ∈ s, (tSingVec C j + δ) ^ q :=
          sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (by linarith [tSingVec_nonneg C j]) q) hs
        have hlog_le : Real.log (∑ j ∈ s, (tSingVec C j + δ) ^ q) ≤
            ∫ τ, Real.log (∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) ∂ν := by
          rwa [← Real.exp_log hC_pos, Real.exp_le_exp] at hmain
        have hsub_le : Real.log ((∑ j ∈ s, (tSingVec C j + δ) ^ q) / (s.card : ℝ)) ≤
            ∫ τ, Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) / (s.card : ℝ)) ∂ν := by
          have hrhs : ∫ τ, Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) / (s.card : ℝ)) ∂ν =
              (∫ τ, Real.log (∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) ∂ν) - Real.log (s.card : ℝ) := by
            have heq : (fun τ ↦
                Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) / (s.card : ℝ))) =ᵐ[ν]
                fun τ ↦ Real.log (∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) - Real.log (s.card : ℝ) :=
              hsum_bdd.mono fun τ hτ ↦ Real.log_div
                ((mul_pos hsc_pos (Real.rpow_pos_of_pos hδ q)).trans_le hτ.1).ne' hsc_pos.ne'
            rw [integral_congr_ae heq, integral_sub hD_exp.1 (integrable_const _), integral_const,
              probReal_univ, one_smul]
          rw [Real.log_div hC_pos.ne' hsc_pos.ne', hrhs]
          linarith
        have hdiv_le := div_le_div_of_nonneg_right hsub_le hq.le
        simpa only [φC, φD, integral_div] using hdiv_le
      have hφC_lim : Tendsto φC atTop
          (𝓝 ((∑ j ∈ s, Real.log (tSingVec C j + δ)) / (s.card : ℝ))) :=
        tendsto_slope_log_mean_rpow s hs fun j _ ↦ by linarith [tSingVec_nonneg C j]
      have hφD_lim : ∀ᵐ τ ∂ν, Tendsto (fun n ↦ φD n τ) atTop
          (𝓝 ((∑ j ∈ s, Real.log (tSingVec (D τ) j + δ)) / (s.card : ℝ))) :=
        hw_bdd.mono fun τ hτ ↦
          tendsto_slope_log_mean_rpow s hs fun j _ ↦ by linarith [(hτ j).1]
      have hφD_bound : ∀ n, ∀ᵐ τ ∂ν, ‖φD n τ‖ ≤ max |Real.log δ| |Real.log (M + δ)| := fun n ↦
        hw_bdd.mono fun τ hτ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_slope_log_mean_rpow_le s hs hδ (hq_pos n) fun j _ ↦
            ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩
      have hint_lim : Tendsto (fun n ↦ ∫ τ, φD n τ ∂ν) atTop
          (𝓝 (∫ τ, (∑ j ∈ s, Real.log (tSingVec (D τ) j + δ)) / (s.card : ℝ) ∂ν)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ max |Real.log δ| |Real.log (M + δ)|)
          hφD_meas (integrable_const _) hφD_bound hφD_lim
      have hlim_le := le_of_tendsto_of_tendsto hφC_lim hint_lim (Eventually.of_forall hineq_n)
      rw [integral_div, finset_integral_sum' fun j _ ↦ hlog_D_int j] at hlim_le
      have hsum_le : ∑ j ∈ s, Real.log (tSingVec C j + δ) ≤
          ∑ j ∈ s, ∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν :=
        (div_le_div_iff_of_pos_right hsc_pos).mp hlim_le
      have hexp_le := Real.exp_le_exp.mpr hsum_le
      rw [Real.exp_sum, Real.exp_sum] at hexp_le
      have hC_le : ∏ j ∈ s, tSingVec C j ≤ ∏ j ∈ s, (tSingVec C j + δ) :=
        Finset.prod_le_prod₀ (fun j _ ↦ tSingVec_nonneg C j) fun j _ ↦ by linarith
      rw [Finset.prod_congr rfl fun j _ ↦
        Real.exp_log (add_pos_of_nonneg_of_pos (tSingVec_nonneg C j) hδ)] at hexp_le
      exact hC_le.trans hexp_le
    let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have htend : Tendsto (fun n ↦ ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν))
        atTop (𝓝 (∏ j ∈ s, expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :=
      tendsto_finset_prod' s fun j _ ↦ tendsto_exp_integral_log_add ν (hw_meas j) hM_nn
        (hw_bdd.mono fun τ hτ ↦ hτ j) (fun _ ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hδ_step (by positivity : 0 < δSeq n))
  · rw [not_nonempty_iff_eq_empty] at hs
    simp [s, hs]

/-- Converse `(3) ⟹ (1)` of Theorem 7: testing the
repaired nonnegative convex map `g_δ(x) = log (1 + x / δ)` with `δ → 0⁺` yields weak
log-majorization. -/
theorem weakLogMajorized_of_forall_tUINorm_add_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hall : ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → (∀ x ≥ 0, 0 ≤ g x) →
        ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) →
          tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν) :
    TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) := by
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨tSingVec_antitone C,
    antitone_expIntegralLog_vec ν (M := M) (fun τ ↦ tSingVec_antitone (D τ)) hw_meas hw_bdd,
    tSingVec_nonneg C, fun j ↦ expIntegralLog_nonneg ν _, fun k ↦ ?_⟩
  let s : Finset (Fin (p * m)) := univ.filter fun j : Fin (p * m) ↦ j.val < k
  have hδ_step : ∀ {δ : ℝ}, 0 < δ →
      ∏ j ∈ s, tSingVec C j ≤
        ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν) := fun {δ} hδ ↦ by
    let g : ℝ → ℝ := fun x ↦ Real.log (1 + x / δ)
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      (continuous_const.add (continuous_id.div_const δ)).continuousOn.log fun x hx ↦ by
        have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
        have : 0 ≤ x / δ := div_nonneg hx0 hδ.le
        dsimp; linarith
    have hg_nn : ∀ x ≥ 0, 0 ≤ g x := fun x hx ↦
      Real.log_nonneg (by linarith [div_nonneg hx hδ.le])
    have hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) := by
      have heq : (fun u : ℝ ↦ g (Real.exp u)) =
          fun u ↦ Real.log (Real.exp u + δ) + (-Real.log δ) := funext fun u ↦ by
        have h1 : 1 + Real.exp u / δ = (Real.exp u + δ) / δ := by field_simp [hδ.ne']; ring
        simp only [g, h1, Real.log_div (add_pos (Real.exp_pos u) hδ).ne' hδ.ne']; ring
      rw [heq]; exact (convexOn_log_exp_add hδ).add (convexOn_const _ convex_univ)
    have hg_eval : ∀ {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A),
        tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc g A) =
          (∑ j ∈ s, Real.log (tSingVec A j + δ)) - (s.card : ℝ) * Real.log δ :=
      fun {A} hA ↦ by
        rw [tUINorm_tCfc_of_isTPSD (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) g hA,
          kyFanGaugeSeminorm_apply]
        have habs : (fun j ↦ |g (tSingVec A j)|) = fun j ↦ g (tSingVec A j) :=
          funext fun j ↦ abs_of_nonneg (hg_nn _ (tSingVec_nonneg A j))
        have hanti : Antitone fun j : Fin (p * m) ↦ g (tSingVec A j) := fun i j hij ↦
          Real.log_le_log (by linarith [div_nonneg (tSingVec_nonneg A j) hδ.le])
            (by gcongr; exact tSingVec_antitone A hij)
        rw [habs, TauCeti.decSort_eq_self_of_antitone hanti]
        have hterm : ∀ j : Fin (p * m),
            g (tSingVec A j) = Real.log (tSingVec A j + δ) - Real.log δ := fun j ↦ by
          have h1 : 1 + tSingVec A j / δ = (tSingVec A j + δ) / δ := by
            field_simp [hδ.ne']; ring
          simp only [g, h1]
          exact Real.log_div (by linarith [tSingVec_nonneg A j]) hδ.ne'
        simp_rw [hterm, sum_sub_distrib, sum_const, nsmul_eq_mul]; rfl
    have hmain := hall (kyFanGaugeSeminorm (p * m) k)
      (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) g hg_cont hg_nn hg_conv
    have hlog_D_int : ∀ j, Integrable (fun τ ↦ Real.log (tSingVec (D τ) j + δ)) ν := fun j ↦
      (expIntegralLog_of_pos_bdd (M := M + δ) ν ((hw_meas j).add_const δ) hδ
        (hw_bdd.mono fun τ hτ ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)).1
    have hrhs_eq : (∫ τ, tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc g (D τ)) ∂ν) =
        (∑ j ∈ s, ∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν) - (s.card : ℝ) * Real.log δ := by
      simp_rw [fun τ ↦ hg_eval (hD τ)]
      rw [integral_sub (finset_integrable_sum' fun j _ ↦ hlog_D_int j) (integrable_const _),
        finset_integral_sum' fun j _ ↦ hlog_D_int j, integral_const, probReal_univ, one_smul]
    rw [hg_eval hC, hrhs_eq] at hmain
    have hexp_le := Real.exp_le_exp.mpr (by linarith :
      ∑ j ∈ s, Real.log (tSingVec C j + δ) ≤ ∑ j ∈ s, ∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν)
    rw [Real.exp_sum, Real.exp_sum] at hexp_le
    rw [Finset.prod_congr rfl fun j _ ↦
      Real.exp_log (add_pos_of_nonneg_of_pos (tSingVec_nonneg C j) hδ)] at hexp_le
    exact (Finset.prod_le_prod₀ (fun j _ ↦ tSingVec_nonneg C j) fun j _ ↦ by linarith).trans
      hexp_le
  let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htend : Tendsto (fun n ↦ ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν))
      atTop (𝓝 (∏ j ∈ s, expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :=
    tendsto_finset_prod' s fun j _ ↦ tendsto_exp_integral_log_add ν (hw_meas j) hM_nn
      (hw_bdd.mono fun τ hτ ↦ hτ j) (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hδ_step (by positivity : 0 < δSeq n))

/-- **Theorem 7** of `arXiv:2109.10880v2`: three-way
equivalence between integral-average weak log-majorization, geometric-mean `tUINorm` dominance
for `log`-convex functions of `log x`, and arithmetic-mean `tUINorm` dominance for convex
functions of `log x` (for continuous nonnegative functions on `[0, ∞)`, where continuity at `0`
automatically supplies monotonicity). -/
theorem weakLogMajorized_integral_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    TauCeti.IsLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ↔
      (∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) → (∀ x > 0, 0 < f x) →
          ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) →
            tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ)))) ∧
      (∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → (∀ x ≥ 0, 0 ≤ g x) →
          ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) →
            tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν) := by
  refine ⟨fun hmaj ↦ ⟨fun _ hρ _ hfc hfp hfconv ↦
      weakLogMajorized_integral_tUINorm_le ν hC hD hD_meas hD_bdd hmaj hρ hfc hfp hfconv,
      fun _ hρ _ hgc hgnn hgconv ↦
      (weakLogMajorized_integral_tUINorm_add_le ν hC hD hD_meas hD_bdd hmaj hρ hgc
        (fun x hx ↦ hgnn x hx.le) hgconv).2⟩,
    fun h ↦ weakLogMajorized_of_forall_tUINorm_le ν hC hD hD_meas hD_bdd h.1⟩

/-- Pairwise equivalence `(1) ⟺ (2)` of Theorem 7. -/
theorem weakLogMajorized_integral_iff_forall_tUINorm_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    TauCeti.IsLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ↔
      ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) → (∀ x > 0, 0 < f x) →
          ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) →
            tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) :=
  ⟨fun hmaj _ hρ _ hfc hfp hfconv ↦
    weakLogMajorized_integral_tUINorm_le ν hC hD hD_meas hD_bdd hmaj hρ hfc hfp hfconv,
    weakLogMajorized_of_forall_tUINorm_le ν hC hD hD_meas hD_bdd⟩

/-- Pairwise equivalence `(1) ⟺ (3)` of Theorem 7. -/
theorem weakLogMajorized_integral_iff_forall_tUINorm_add_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    TauCeti.IsLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ↔
      ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → (∀ x ≥ 0, 0 ≤ g x) →
          ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) →
            tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν :=
  ⟨fun hmaj _ hρ _ hgc hgnn hgconv ↦
    (weakLogMajorized_integral_tUINorm_add_le ν hC hD hD_meas hD_bdd hmaj hρ hgc
      (fun x hx ↦ hgnn x hx.le) hgconv).2,
    weakLogMajorized_of_forall_tUINorm_add_le ν hC hD hD_meas hD_bdd⟩

end ConverseAndEquiv

end Papers.arxiv_2109_10880
