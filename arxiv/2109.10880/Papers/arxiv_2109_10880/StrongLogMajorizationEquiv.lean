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

public import Papers.arxiv_2109_10880.StrongLogMajorizationIntegral

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong Log-Majorization with Integral Average: Converse and Equivalence

Formalizes Lemma 15 helpers for full-product equality, the converse directions `(2) ⟹ (1)` and
`(3) ⟹ (1)`, and the three-way and pairwise equivalences of Theorem 10 of `arXiv:2109.10880v2`
over any `[RCLike 𝕜]`:

* `strongLogMajorized_of_forall_tUINorm_le`: `(2) ⟹ (1)` via `f_{δ, q}(x) = (x + δ)^q` for weak
  log-majorization and `f_q(x) = x^(-q)` (`q → 0⁺`) via Lemma 15 for
  full-product equality.
* `strongLogMajorized_of_forall_tUINorm_add_le`: `(3) ⟹ (1)` via `g_δ(x) = log (1 + x / δ)` for
  weak log-majorization and `g_q(x) = x^(-q)` (`q → 0⁺`) via Lemma 15 for full-product equality.
* `strongLogMajorized_integral_iff`, `strongLogMajorized_integral_iff_forall_tUINorm_le`, and
  `strongLogMajorized_integral_iff_forall_tUINorm_add_le`: three-way and pairwise equivalences of
  Theorem 10.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Filter Finset Function MeasureTheory Topology

section Helpers

private lemma finset_integrable_sum_sq {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} {s : Finset ι} {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma finset_integral_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ τ, (∑ i ∈ s, f i τ) ∂ν = ∑ i ∈ s, ∫ τ, f i τ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    rw [integral_add (hf j (mem_insert_self j t))
      (finset_integrable_sum_sq fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma finset_aemeasurable_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) ν) :
    AEMeasurable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).aemeasurable.add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_finset_prod_sq {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [prod_insert hjt]
    exact (hf j (mem_insert_self j t)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma expIntegralLog_le_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {g : Ω → ℝ} (hg_nn : ∀ᵐ τ ∂ν, 0 ≤ g τ) (hg_int : Integrable g ν) :
    expIntegralLog ν g ≤ ∫ τ, g τ ∂ν := by
  classical
  rw [expIntegralLog_def]
  split_ifs with hc
  · have hjen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hc.2
      (hg_int.congr (hc.1.mono fun τ hτ ↦ (Real.exp_log hτ).symm))
    exact hjen.trans_eq (integral_congr_ae (hc.1.mono fun τ hτ ↦ Real.exp_log hτ))
  · exact integral_nonneg_of_ae hg_nn

private lemma kyFanNorm_rpow_add_const_eval_sq {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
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

private lemma hasDerivAt_log_mean_rpow_zero_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    HasDerivAt (fun q : ℝ ↦ Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)))
      ((∑ i ∈ s, Real.log (a i)) / (s.card : ℝ)) 0 := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ i ∈ s, HasDerivAt (fun q : ℝ ↦ (a i) ^ q) (Real.log (a i)) 0 := fun i hi ↦
    (((Real.hasDerivAt_exp (Real.log (a i) * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (a i)))).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [Real.rpow_def_of_pos (ha i hi), mul_comm])).congr_deriv
      (by simp)
  have hsum0 : HasDerivAt (fun q : ℝ ↦ ∑ i ∈ s, (a i) ^ q) (∑ i ∈ s, Real.log (a i)) 0 :=
    (HasDerivAt.sum fun i hi ↦ hterm i hi).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hsum := hsum0.div_const (s.card : ℝ)
  have hval : (∑ i ∈ s, (a i) ^ (0 : ℝ)) / (s.card : ℝ) = 1 := by simp [hsc_pos.ne']
  have hlog := hsum.log (by rw [hval]; exact one_ne_zero)
  simpa only [hval, div_one] using hlog

private lemma tendsto_slope_log_mean_rpow_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    Tendsto (fun n : ℕ ↦
        Real.log ((∑ i ∈ s, (a i) ^ (1 / ((n : ℝ) + 1))) / (s.card : ℝ)) /
          (1 / ((n : ℝ) + 1)))
      atTop (𝓝 ((∑ i ∈ s, Real.log (a i)) / (s.card : ℝ))) := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h0 : Real.log ((∑ i ∈ s, (a i) ^ (0 : ℝ)) / (s.card : ℝ)) = 0 := by simp [hsc_pos.ne']
  have hslope := (hasDerivAt_log_mean_rpow_zero_sq s hs ha).tendsto_slope_zero_right
  have hq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
  refine (hslope.comp hq).congr fun n ↦ ?_
  simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]

private lemma abs_slope_log_mean_rpow_le_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} {δ U q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (ha : ∀ i ∈ s, δ ≤ a i ∧ a i ≤ U) :
    |Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) / q| ≤
      max |Real.log δ| |Real.log U| := by
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  obtain ⟨i₀, hi₀⟩ := hs
  have hU : 0 < U := hδ.trans_le ((ha i₀ hi₀).1.trans (ha i₀ hi₀).2)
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
    rw [← Real.log_rpow hδ]; exact Real.log_le_log (Real.rpow_pos_of_pos hδ q) hlo
  have hlog_hi : Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) ≤ q * Real.log U := by
    rw [← Real.log_rpow hU]; exact Real.log_le_log ((Real.rpow_pos_of_pos hδ q).trans_le hlo) hhi
  have hdiv_lo : Real.log δ ≤ Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) / q := by
    rwa [le_div_iff₀ hq, mul_comm]
  have hdiv_hi : Real.log ((∑ i ∈ s, (a i) ^ q) / (s.card : ℝ)) / q ≤ Real.log U := by
    rwa [div_le_iff₀ hq, mul_comm]
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log U|],
    by linarith [le_abs_self (Real.log U), le_max_right |Real.log δ| |Real.log U|]⟩

private lemma integrable_log_schatten_one_tRpow_neg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    {q : ℝ} (hq : 0 < q)
    (hD_invq : Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν) :
    (∀ᵐ τ ∂ν, 0 < tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ∧
      Integrable (fun τ ↦ Real.log (tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)))) ν := by
  obtain ⟨_, M, _, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hr_pos : 0 < p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
  have hr_real : (0 : ℝ) < (p * m : ℝ) := by exact_mod_cast hr_pos
  let c : ℝ := (p * m : ℝ) * M₀ ^ (-q)
  have hc_pos : 0 < c := mul_pos hr_real (Real.rpow_pos_of_pos hM₀_pos (-q))
  have hlow : ∀ᵐ τ ∂ν, c ≤ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) := by
    filter_upwards [hD_tpd, hw_bdd] with τ hτ_tpd hτ_bdd
    rw [tSchattenNorm_one_tRpow_eq_sum_of_isTPSD (hD τ) q]
    have hterm : ∀ j : Fin (p * m), M₀ ^ (-q) ≤ (tSingVec (D τ) j) ^ (-q) := fun j ↦
      Real.rpow_le_rpow_of_nonpos ((isTPD_iff_tSingVec_pos (hD τ)).mp hτ_tpd j)
        ((hτ_bdd j).2.trans (le_max_left M 1)) (neg_nonpos.mpr hq.le)
    calc c = ∑ _j : Fin (p * m), M₀ ^ (-q) := by
          rw [sum_const, card_fin, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ ∑ j : Fin (p * m), (tSingVec (D τ) j) ^ (-q) := sum_le_sum fun j _ ↦ hterm j
  have hpos_ae : ∀ᵐ τ ∂ν, 0 < tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) :=
    hlow.mono fun _ h ↦ hc_pos.trans_le h
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ Real.log (tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)))) ν :=
    (Real.measurable_log.comp_aemeasurable
      hD_invq.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hint : Integrable (fun τ ↦ Real.log (tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)))) ν := by
    refine ((integrable_const |Real.log c|).add hD_invq).mono' hmeas ?_
    filter_upwards [hlow] with τ hτ
    have hup : Real.log (tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ≤
        tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) :=
      (Real.log_le_sub_one_of_pos (hc_pos.trans_le hτ)).trans (by linarith)
    have hlo : Real.log c ≤ Real.log (tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) :=
      Real.log_le_log hc_pos hτ
    have hnorm_nn : 0 ≤ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) :=
      tSchattenNorm_nonneg 1 le_rfl _
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [Pi.add_apply]
    exact ⟨by linarith [neg_abs_le (Real.log c)], by linarith [abs_nonneg (Real.log c)]⟩
  exact ⟨hpos_ae, hint⟩

private lemma hasDerivAt_inv_mean_rpow_zero_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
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
  have hval : (∑ i ∈ s, (a i) ^ (-(0 : ℝ))) / (s.card : ℝ) = 1 := by simp [hsc_pos.ne']
  have hlog := hsum.log (by rw [hval]; exact one_ne_zero)
  simpa only [hval, div_one, neg_div] using hlog

private lemma full_prod_le_of_schatten_one_tRpow_neg_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν)
    (hineq : ∀ q : ℝ, 0 < q →
      tSchattenNorm 1 le_rfl (tRpow C (-q)) ≤
        ∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) :
    (∏ j : Fin (p * m), expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ≤
      ∏ j : Fin (p * m), tSingVec C j := by
  have hr_pos : 0 < p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
  have hr_real : (0 : ℝ) < (p * m : ℝ) := by exact_mod_cast hr_pos
  have hC_pos : ∀ j : Fin (p * m), 0 < tSingVec C j := (isTPD_iff_tSingVec_pos hC.isTPSD).mp hC
  obtain ⟨hlog_coord, hint_det, hdet_sum⟩ :=
    integrable_log_re_tDet_of_inv_integrable ν hD hD_tpd hD_meas hD_bdd (hD_inv 1 one_pos)
  have hLHS_lim : Tendsto (fun q : ℝ ↦
      q⁻¹ * Real.log (tSchattenNorm 1 le_rfl (tRpow C (-q)) / (p * m : ℝ)))
      (𝓝[>] 0) (𝓝 (-((p * m : ℝ)⁻¹ * Real.log (RCLike.re (tDet C))))) := by
    have heval : ∀ q : ℝ, tSchattenNorm 1 le_rfl (tRpow C (-q)) / (p * m : ℝ) =
        (∑ j : Fin (p * m), (tSingVec C j) ^ (-q)) / (p * m : ℝ) := fun q ↦ by
      rw [tSchattenNorm_one_tRpow_eq_sum_of_isTPSD hC.isTPSD q]
    have hderiv := (hasDerivAt_inv_mean_rpow_zero_sq (univ : Finset (Fin (p * m))) univ_nonempty
      fun j _ ↦ hC_pos j).tendsto_slope_zero_right
    have hlog_C : Real.log (RCLike.re (tDet C)) = ∑ j : Fin (p * m), Real.log (tSingVec C j) := by
      rw [re_tDet_eq_prod_tSingVec hC.isTPSD]
      exact Real.log_prod fun j _ ↦ (hC_pos j).ne'
    have hval0 : Real.log ((∑ j : Fin (p * m), (tSingVec C j) ^ (-(0 : ℝ))) /
        ((univ : Finset (Fin (p * m))).card : ℝ)) = 0 := by simp [hr_real.ne']
    rw [card_univ, Fintype.card_fin, Nat.cast_mul] at hderiv hval0
    have hderiv_congr : Tendsto (fun q : ℝ ↦
        q⁻¹ * Real.log (tSchattenNorm 1 le_rfl (tRpow C (-q)) / (p * m : ℝ)))
        (𝓝[>] 0) (𝓝 (-((∑ i : Fin (p * m), Real.log (tSingVec C i)) / (p * m : ℝ)))) := by
      refine hderiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (_ : 0 < q)
      simp only [zero_add, hval0, sub_zero, smul_eq_mul, heval]
    have hlim_eq : -((∑ i : Fin (p * m), Real.log (tSingVec C i)) / (p * m : ℝ)) =
        -((p * m : ℝ)⁻¹ * Real.log (RCLike.re (tDet C))) := by rw [hlog_C]; ring
    exact hlim_eq ▸ hderiv_congr
  have hRHS_lim := tendsto_inv_mul_log_integral_schatten_one_tRpow_neg ν hD hD_tpd hD_meas hD_bdd
    hD_inv
  have hev_le : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      q⁻¹ * Real.log (tSchattenNorm 1 le_rfl (tRpow C (-q)) / (p * m : ℝ)) ≤
        q⁻¹ * Real.log ((∫ τ, tSchattenNorm 1 le_rfl (tRpow (D τ) (-q)) ∂ν) / (p * m : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hpos_C : 0 < tSchattenNorm 1 le_rfl (tRpow C (-q)) / (p * m : ℝ) := by
      rw [tSchattenNorm_one_tRpow_eq_sum_of_isTPSD hC.isTPSD q]
      exact div_pos (sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hC_pos j) (-q)) univ_nonempty)
        hr_real
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_C
      (div_le_div_of_nonneg_right (hineq q hq) hr_real.le)) (inv_nonneg.mpr hq.le)
  have hlim_le := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hev_le
  have hdet_le : ∫ τ, Real.log (RCLike.re (tDet (D τ))) ∂ν ≤ Real.log (RCLike.re (tDet C)) := by
    have h1 := mul_le_mul_of_nonneg_left hlim_le hr_real.le
    rw [mul_neg, mul_neg, mul_inv_cancel_left₀ hr_real.ne', mul_inv_cancel_left₀ hr_real.ne'] at h1
    linarith
  have hexp_le := Real.exp_le_exp.mpr hdet_le
  rw [hdet_sum, Real.exp_sum, re_tDet_eq_prod_tSingVec hC.isTPSD, Real.exp_log
    (prod_pos fun j _ ↦ hC_pos j)] at hexp_le
  refine (le_of_eq ?_).trans hexp_le
  exact prod_congr rfl fun j _ ↦ expIntegralLog_eq_exp_of_ae_pos_integrable
    (hD_tpd.mono fun τ hτ ↦ (isTPD_iff_tSingVec_pos (hD τ)).mp hτ j) (hlog_coord j)

end Helpers

/-! ### Converses and Equivalences of Theorem 10 -/

section ConverseAndEquiv

/-- Converse `(2) ⟹ (1)` of Theorem 10: testing
`f_{δ, q}(x) = (x + δ)^q` for weak log-majorization and `f_q(x) = x^(-q)` (`q → 0⁺`) via
Lemma 15 for full-product equality. -/
theorem strongLogMajorized_of_forall_tUINorm_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν)
    (hall : ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
        ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) →
          Integrable (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) ν →
            tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ)))) :
    StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) := by
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  have hweak : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) := by
    refine TauCeti.isLogMajorizedBy_iff.mpr ⟨tSingVec_antitone C,
      antitone_expIntegralLog_vec ν (M := M) (fun τ ↦ tSingVec_antitone (D τ)) hw_meas hw_bdd,
      tSingVec_nonneg C, fun j ↦ expIntegralLog_nonneg ν _, fun k ↦ ?_⟩
    let s : Finset (Fin (p * m)) := univ.filter fun j : Fin (p * m) ↦ j.val < k
    by_cases hs : s.Nonempty
    · have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
      have hδ_step : ∀ {δ : ℝ}, 0 < δ → ∏ j ∈ s, tSingVec C j ≤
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
            ((finset_aemeasurable_sum_sq fun j _ ↦
              (((hw_meas j).add_const δ).aemeasurable.pow_const
                (qSeq n)).aestronglyMeasurable).div_const (s.card : ℝ))).div_const
            (qSeq n))).aestronglyMeasurable
        have hineq_n : ∀ n : ℕ, φC n ≤ ∫ τ, φD n τ ∂ν := fun n ↦ by
          let q := qSeq n
          have hq := hq_pos n
          let f : ℝ → ℝ := fun x ↦ (x + δ) ^ q
          have hf_cont : ContinuousOn f (Set.Ioi 0) :=
            (continuous_id.add continuous_const).continuousOn.rpow_const fun x hx ↦
              Or.inl (by have hx0 : 0 < x := Set.mem_Ioi.mp hx; dsimp; linarith)
          have hf_pos : ∀ x > 0, 0 < f x := fun x hx ↦ Real.rpow_pos_of_pos (by linarith) q
          have hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) := by
            have heq : (fun u : ℝ ↦ Real.log (f (Real.exp u))) =
                fun u ↦ q * Real.log (Real.exp u + δ) := funext fun u ↦ by
              simp only [f, Real.log_rpow (add_pos (Real.exp_pos u) hδ)]
            rw [heq]; exact (convexOn_log_exp_add hδ).smul hq.le
          have hD_eval : (fun τ ↦ tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc f (D τ))) =
              fun τ ↦ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q :=
            funext fun τ ↦ kyFanNorm_rpow_add_const_eval_sq (hD τ) k hδ hq
          have hsum_meas : AEStronglyMeasurable (fun τ ↦ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) ν :=
            (finset_aemeasurable_sum_sq fun j _ ↦
              (((hw_meas j).add_const δ).aemeasurable.pow_const
                q).aestronglyMeasurable).aestronglyMeasurable
          have hsum_bdd : ∀ᵐ τ ∂ν, (s.card : ℝ) * δ ^ q ≤ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q ∧
              ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q ≤ (s.card : ℝ) * (M + δ) ^ q :=
            hw_bdd.mono fun τ hτ ↦ ⟨by
              calc (s.card : ℝ) * δ ^ q = ∑ _ ∈ s, δ ^ q := by rw [sum_const, nsmul_eq_mul]
                _ ≤ ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q :=
                  sum_le_sum fun j _ ↦ Real.rpow_le_rpow hδ.le (by linarith [(hτ j).1]) hq.le,
              by
              calc ∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q ≤ ∑ _ ∈ s, (M + δ) ^ q :=
                    sum_le_sum fun j _ ↦ Real.rpow_le_rpow
                      (by linarith [(hτ j).1]) (by linarith [(hτ j).2]) hq.le
                _ = (s.card : ℝ) * (M + δ) ^ q := by rw [sum_const, nsmul_eq_mul]⟩
          have hD_exp := expIntegralLog_of_pos_bdd (M := (s.card : ℝ) * (M + δ) ^ q) ν hsum_meas
            (mul_pos hsc_pos (Real.rpow_pos_of_pos hδ q)) hsum_bdd
          have hint : Integrable (fun τ ↦
              Real.log (tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc f (D τ)))) ν :=
            hD_exp.1.congr (Eventually.of_forall fun τ ↦ by dsimp only; rw [congrFun hD_eval τ])
          have hmain := hall (kyFanGaugeSeminorm (p * m) k)
            (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) f hf_cont hf_pos hf_conv hint
          rw [kyFanNorm_rpow_add_const_eval_sq hC.isTPSD k hδ hq, hD_eval, hD_exp.2] at hmain
          have hC_pos : 0 < ∑ j ∈ s, (tSingVec C j + δ) ^ q :=
            sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (by linarith [tSingVec_nonneg C j]) q) hs
          have hlog_le : Real.log (∑ j ∈ s, (tSingVec C j + δ) ^ q) ≤
              ∫ τ, Real.log (∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) ∂ν := by
            rwa [← Real.exp_log hC_pos, Real.exp_le_exp] at hmain
          have hsub_le : Real.log ((∑ j ∈ s, (tSingVec C j + δ) ^ q) / (s.card : ℝ)) ≤
              ∫ τ, Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) / (s.card : ℝ)) ∂ν := by
            have hrhs : ∫ τ, Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) / (s.card : ℝ)) ∂ν =
                (∫ τ, Real.log (∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) ∂ν) -
                  Real.log (s.card : ℝ) := by
              have heq : (fun τ ↦
                  Real.log ((∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) / (s.card : ℝ))) =ᵐ[ν]
                  fun τ ↦ Real.log (∑ j ∈ s, (tSingVec (D τ) j + δ) ^ q) -
                    Real.log (s.card : ℝ) :=
                hsum_bdd.mono fun τ hτ ↦ Real.log_div
                  ((mul_pos hsc_pos (Real.rpow_pos_of_pos hδ q)).trans_le hτ.1).ne' hsc_pos.ne'
              rw [integral_congr_ae heq, integral_sub hD_exp.1 (integrable_const _), integral_const,
                probReal_univ, one_smul]
            rw [Real.log_div hC_pos.ne' hsc_pos.ne', hrhs]; linarith
          simpa only [φC, φD, integral_div] using div_le_div_of_nonneg_right hsub_le hq.le
        have hφC_lim : Tendsto φC atTop
            (𝓝 ((∑ j ∈ s, Real.log (tSingVec C j + δ)) / (s.card : ℝ))) :=
          tendsto_slope_log_mean_rpow_sq s hs fun j _ ↦ by linarith [tSingVec_nonneg C j]
        have hφD_lim : ∀ᵐ τ ∂ν, Tendsto (fun n ↦ φD n τ) atTop
            (𝓝 ((∑ j ∈ s, Real.log (tSingVec (D τ) j + δ)) / (s.card : ℝ))) :=
          hw_bdd.mono fun τ hτ ↦
            tendsto_slope_log_mean_rpow_sq s hs fun j _ ↦ by linarith [(hτ j).1]
        have hφD_bound : ∀ n, ∀ᵐ τ ∂ν, ‖φD n τ‖ ≤ max |Real.log δ| |Real.log (M + δ)| := fun n ↦
          hw_bdd.mono fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            exact abs_slope_log_mean_rpow_le_sq s hs hδ (hq_pos n) fun j _ ↦
              ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩
        have hint_lim := tendsto_integral_of_dominated_convergence
          (fun _ ↦ max |Real.log δ| |Real.log (M + δ)|)
          hφD_meas (integrable_const _) hφD_bound hφD_lim
        have hlim_le := le_of_tendsto_of_tendsto hφC_lim hint_lim (Eventually.of_forall hineq_n)
        rw [integral_div, finset_integral_sum_sq fun j _ ↦ hlog_D_int j] at hlim_le
        have hexp_le := Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hsc_pos).mp hlim_le)
        rw [Real.exp_sum, Real.exp_sum] at hexp_le
        have hC_le : ∏ j ∈ s, tSingVec C j ≤ ∏ j ∈ s, (tSingVec C j + δ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ tSingVec_nonneg C j) fun j _ ↦ by linarith
        rw [Finset.prod_congr rfl fun j _ ↦
          Real.exp_log (add_pos_of_nonneg_of_pos (tSingVec_nonneg C j) hδ)] at hexp_le
        exact hC_le.trans hexp_le
      let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have htend :
          Tendsto (fun n ↦ ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν))
          atTop (𝓝 (∏ j ∈ s, expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :=
        tendsto_finset_prod_sq s fun j _ ↦ tendsto_exp_integral_log_add ν (hw_meas j) hM_nn
          (hw_bdd.mono fun τ hτ ↦ hτ j) (fun _ ↦ by positivity)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hδ_step (by positivity : 0 < δSeq n))
    · rw [not_nonempty_iff_eq_empty] at hs; simp [s, hs]
  have hprod_le : ∏ j : Fin (p * m), tSingVec C j ≤
      ∏ j : Fin (p * m), expIntegralLog ν (fun τ ↦ tSingVec (D τ) j) := by
    have hfilt : (univ.filter fun j : Fin (p * m) ↦ j.val < p * m) = univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt
    simpa only [hfilt] using hweak.prod_le (p * m)
  refine strongLogMajorizedBy_iff.mpr ⟨hweak, le_antisymm hprod_le ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : NeZero m := ⟨hm.ne'⟩
    refine full_prod_le_of_schatten_one_tRpow_neg_le ν hC hD hD_tpd hD_meas hD_bdd hD_inv
      fun q hq ↦ ?_
    let f : ℝ → ℝ := fun x ↦ x ^ (-q)
    have hf_cont : ContinuousOn f (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
    have hf_pos : ∀ x > 0, 0 < f x := fun x hx ↦ Real.rpow_pos_of_pos hx (-q)
    have hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) :=
      ⟨convex_univ, fun a _ b _ α β _ _ _ ↦ by
        simp only [f, Real.log_rpow (Real.exp_pos _), Real.log_exp, smul_eq_mul]; nlinarith⟩
    have heval : ∀ {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A),
        tUINorm (schattenGaugeSeminorm (p * m) 1 le_rfl) (tCfc f A) =
          tSchattenNorm 1 le_rfl (tRpow A (-q)) := fun {A} hA ↦ by
      rw [tSchattenNorm_def, tRpow_eq_tCfc hA (-q)]
    have hint : Integrable (fun τ ↦
        Real.log (tUINorm (schattenGaugeSeminorm (p * m) 1 le_rfl) (tCfc f (D τ)))) ν := by
      simp_rw [fun τ ↦ heval (hD τ)]
      exact (integrable_log_schatten_one_tRpow_neg ν hD hD_tpd hD_meas hD_bdd hq (hD_inv q hq)).2
    have hmain := hall (schattenGaugeSeminorm (p * m) 1 le_rfl)
      (isSymmetricGauge_schattenGaugeSeminorm (p * m) 1 le_rfl) f hf_cont hf_pos hf_conv hint
    rw [heval hC.isTPSD] at hmain
    simp_rw [fun τ ↦ heval (hD τ)] at hmain
    exact hmain.trans (expIntegralLog_le_integral ν
      (Eventually.of_forall fun τ ↦ tSchattenNorm_nonneg 1 le_rfl _) (hD_inv q hq))

/-- Converse `(3) ⟹ (1)` of Theorem 10: testing
`g_δ(x) = log (1 + x / δ)` for weak log-majorization and `g_q(x) = x^(-q)` (`q → 0⁺`) via
Lemma 15 for full-product equality. -/
theorem strongLogMajorized_of_forall_tUINorm_add_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν)
    (hall : ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
        ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) →
          Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν →
            tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν) :
    StrongLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) := by
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  have hweak : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) := by
    refine TauCeti.isLogMajorizedBy_iff.mpr ⟨tSingVec_antitone C,
      antitone_expIntegralLog_vec ν (M := M) (fun τ ↦ tSingVec_antitone (D τ)) hw_meas hw_bdd,
      tSingVec_nonneg C, fun j ↦ expIntegralLog_nonneg ν _, fun k ↦ ?_⟩
    let s : Finset (Fin (p * m)) := univ.filter fun j : Fin (p * m) ↦ j.val < k
    have hδ_step : ∀ {δ : ℝ}, 0 < δ → ∏ j ∈ s, tSingVec C j ≤
        ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν) := fun {δ} hδ ↦ by
      let g : ℝ → ℝ := fun x ↦ Real.log (1 + x / δ)
      have hg_cont : ContinuousOn g (Set.Ioi 0) :=
        (continuous_const.add (continuous_id.div_const δ)).continuousOn.log fun x hx ↦ by
          have hx0 : 0 < x := Set.mem_Ioi.mp hx
          have : 0 < x / δ := div_pos hx0 hδ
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
      have hlog_D_int : ∀ j, Integrable (fun τ ↦ Real.log (tSingVec (D τ) j + δ)) ν := fun j ↦
        (expIntegralLog_of_pos_bdd (M := M + δ) ν ((hw_meas j).add_const δ) hδ
          (hw_bdd.mono fun τ hτ ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)).1
      have hint_g : Integrable
          (fun τ ↦ tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc g (D τ))) ν := by
        simp_rw [fun τ ↦ hg_eval (hD τ)]
        exact (finset_integrable_sum_sq fun j _ ↦ hlog_D_int j).sub (integrable_const _)
      have hmain := hall (kyFanGaugeSeminorm (p * m) k)
        (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) g hg_cont (fun x hx ↦ hg_nn x hx.le)
        hg_conv hint_g
      have hrhs_eq : (∫ τ, tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc g (D τ)) ∂ν) =
          (∑ j ∈ s, ∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν) - (s.card : ℝ) * Real.log δ := by
        simp_rw [fun τ ↦ hg_eval (hD τ)]
        rw [integral_sub (finset_integrable_sum_sq fun j _ ↦ hlog_D_int j) (integrable_const _),
          finset_integral_sum_sq fun j _ ↦ hlog_D_int j, integral_const, probReal_univ, one_smul]
      rw [hg_eval hC.isTPSD, hrhs_eq] at hmain
      have hexp_le := Real.exp_le_exp.mpr (by linarith :
        ∑ j ∈ s, Real.log (tSingVec C j + δ) ≤ ∑ j ∈ s, ∫ τ, Real.log (tSingVec (D τ) j + δ) ∂ν)
      rw [Real.exp_sum, Real.exp_sum] at hexp_le
      rw [Finset.prod_congr rfl fun j _ ↦
        Real.exp_log (add_pos_of_nonneg_of_pos (tSingVec_nonneg C j) hδ)] at hexp_le
      exact (Finset.prod_le_prod₀ (fun j _ ↦ tSingVec_nonneg C j) fun j _ ↦ by linarith).trans
        hexp_le
    let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have htend :
        Tendsto (fun n ↦ ∏ j ∈ s, Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν))
        atTop (𝓝 (∏ j ∈ s, expIntegralLog ν (fun τ ↦ tSingVec (D τ) j))) :=
      tendsto_finset_prod_sq s fun j _ ↦ tendsto_exp_integral_log_add ν (hw_meas j) hM_nn
        (hw_bdd.mono fun τ hτ ↦ hτ j) (fun _ ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hδ_step (by positivity : 0 < δSeq n))
  have hprod_le : ∏ j : Fin (p * m), tSingVec C j ≤
      ∏ j : Fin (p * m), expIntegralLog ν (fun τ ↦ tSingVec (D τ) j) := by
    have hfilt : (univ.filter fun j : Fin (p * m) ↦ j.val < p * m) = univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt
    simpa only [hfilt] using hweak.prod_le (p * m)
  refine strongLogMajorizedBy_iff.mpr ⟨hweak, le_antisymm hprod_le ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : NeZero m := ⟨hm.ne'⟩
    refine full_prod_le_of_schatten_one_tRpow_neg_le ν hC hD hD_tpd hD_meas hD_bdd hD_inv
      fun q hq ↦ ?_
    let g : ℝ → ℝ := fun x ↦ x ^ (-q)
    have hg_cont : ContinuousOn g (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
    have hg_nn : ∀ x > 0, 0 ≤ g x := fun x hx ↦ (Real.rpow_pos_of_pos hx (-q)).le
    have hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) :=
      ⟨convex_univ, fun a _ b _ α β hα hβ hab ↦ by
        simp only [g, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, smul_eq_mul]
        have h := convexOn_exp.2 (Set.mem_univ ((-q) * a)) (Set.mem_univ ((-q) * b)) hα hβ hab
        simp only [smul_eq_mul] at h
        rw [show (α * a + β * b) * -q = α * (-q * a) + β * (-q * b) by ring,
          mul_comm a (-q), mul_comm b (-q)]
        exact h⟩
    have heval : ∀ {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A),
        tUINorm (schattenGaugeSeminorm (p * m) 1 le_rfl) (tCfc g A) =
          tSchattenNorm 1 le_rfl (tRpow A (-q)) := fun {A} hA ↦ by
      rw [tSchattenNorm_def, tRpow_eq_tCfc hA (-q)]
    have hint : Integrable
        (fun τ ↦ tUINorm (schattenGaugeSeminorm (p * m) 1 le_rfl) (tCfc g (D τ))) ν := by
      simp_rw [fun τ ↦ heval (hD τ)]
      exact hD_inv q hq
    have hmain := hall (schattenGaugeSeminorm (p * m) 1 le_rfl)
      (isSymmetricGauge_schattenGaugeSeminorm (p * m) 1 le_rfl) g hg_cont hg_nn hg_conv hint
    rw [heval hC.isTPSD] at hmain
    simp_rw [fun τ ↦ heval (hD τ)] at hmain
    exact hmain

/-- **Theorem 10** of `arXiv:2109.10880v2`: three-way
equivalence between integral-average strong log-majorization, geometric-mean `tUINorm` dominance
for `log`-convex functions of `log x`, and arithmetic-mean `tUINorm` dominance for convex
functions of `log x` on `(0, ∞)`. -/
theorem strongLogMajorized_integral_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν) :
    StrongLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ↔
      (∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
          ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) →
            Integrable (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) ν →
              tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ)))) ∧
      (∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
          ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) →
            Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν →
              tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν) :=
  ⟨fun hmaj ↦ ⟨fun _ hρ _ _ hf_pos hf_conv hf_int ↦
      strongLogMajorized_integral_tUINorm_le_of_pos ν hC hD hD_tpd hD_meas hD_bdd hmaj hρ
        hf_pos hf_conv hf_int,
      fun _ hρ _ _ hg_nn hg_conv hg_int ↦
      strongLogMajorized_integral_tUINorm_add_le_of_pos ν hC hD hD_tpd hD_meas hD_bdd hmaj hρ
        hg_nn hg_conv hg_int⟩,
    fun h ↦ strongLogMajorized_of_forall_tUINorm_le ν hC hD hD_tpd hD_meas hD_bdd hD_inv h.1⟩

/-- Pairwise equivalence `(1) ⟺ (2)` of Theorem 10. -/
theorem strongLogMajorized_integral_iff_forall_tUINorm_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν) :
    StrongLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ↔
      ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
          ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) →
            Integrable (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) ν →
              tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) :=
  ⟨fun hmaj _ hρ _ _ hf_pos hf_conv hf_int ↦
    strongLogMajorized_integral_tUINorm_le_of_pos ν hC hD hD_tpd hD_meas hD_bdd hmaj hρ
      hf_pos hf_conv hf_int,
    strongLogMajorized_of_forall_tUINorm_le ν hC hD hD_tpd hD_meas hD_bdd hD_inv⟩

/-- Pairwise equivalence `(1) ⟺ (3)` of Theorem 10. -/
theorem strongLogMajorized_integral_iff_forall_tUINorm_add_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_tpd : ∀ᵐ τ ∂ν, IsTPD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hD_inv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 le_rfl (tRpow (D τ) (-q))) ν) :
    StrongLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)) ↔
      ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
          ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)) →
            Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν →
              tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν :=
  ⟨fun hmaj _ hρ _ _ hg_nn hg_conv hg_int ↦
    strongLogMajorized_integral_tUINorm_add_le_of_pos ν hC hD hD_tpd hD_meas hD_bdd hmaj hρ
      hg_nn hg_conv hg_int,
    strongLogMajorized_of_forall_tUINorm_add_le ν hC hD hD_tpd hD_meas hD_bdd hD_inv⟩

end ConverseAndEquiv

end Papers.arxiv_2109_10880
