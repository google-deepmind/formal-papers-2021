module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.ElemSymmLLN
public import Papers.arxiv_2111_04296.TensorMarchenkoPastur
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Converse Direction and Full Characterization of Theorem 2.3 (`arXiv:2111.04296`)

This module proves the necessity direction of Theorem 2.3 of Yaskov (*Electron.
Commun. Probab.* **28**, 2023, `arXiv:2111.04296`), deducing the uniform truncated-moment condition
`HasUniformTruncatedTensorMoments` from almost-sure weak Marchenko–Pastur convergence when the
generating coordinates `X_{N, α}` are independent copies of a standardized variable `X_0` satisfying
`𝔼[X_0] = 0`, `𝔼[X_0^2] = 1`, and `P(X_0^2 = 1) < 1`, combines both directions into the full
Theorem 2.3 equivalence `theorem_2_3`, and provides a concrete three-point (`{-√2, 0, √2}`)
non-Rademacher witness satisfying `P(X_0^2 = 1) = 0 < 1`.

## Main declarations

* `Papers.arxiv_2111_04296.theorem_2_3_necessary`: necessity direction `(2) → (3)` of
  Theorem 2.3.
* `Papers.arxiv_2111_04296.theorem_2_3`: full equivalence `(2) ↔ (3)` of
  Theorem 2.3 for i.i.d. standardized non-unit-modulus generating coordinates.
* `Papers.arxiv_2111_04296.threePoint_theorem_2_3_nonvacuous`: concrete `{ -√2, 0, √2 }`
  non-vacuity witness verifying all hypotheses (`P(X_0^2 = 1) = 0 < 1`) and conclusions of
  `theorem_2_3` simultaneously.

## Source correspondence

* `main.tex`:
  * Theorem 2.3 (equations (2)–(3), lines 141–148): `theorem_2_3_necessary`,
    `theorem_2_3`.
  * Proof of Theorem 2.3 necessity (lines 275–280, where the prose writes "Theorem 2.3" in place
    of Theorem 2.4).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Isotropic second moments, distributional transfer, and `n(N) → ∞` -/

private lemma integrable_and_integral_finset_prod
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ι → Ω → ℝ} (hf_meas : ∀ α, Measurable (f α))
    (hf_indep : iIndepFun f P) (hf_int : ∀ α, Integrable (f α) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ α ∈ s, f α ω) P ∧
      ∫ ω, (∏ α ∈ s, f α ω) ∂P = ∏ α ∈ s, ∫ ω, f α ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probReal_univ]
  | insert a s ha ih =>
    have hind : IndepFun (∏ β ∈ s, f β) (f a) P :=
      hf_indep.indepFun_finsetProd_of_notMem hf_meas ha
    have ih_int : Integrable (∏ β ∈ s, f β) P := by
      rw [show (∏ β ∈ s, f β) = fun ω ↦ ∏ β ∈ s, f β ω from by ext ω; simp]
      exact ih.1
    have hfun : (fun ω ↦ ∏ α ∈ insert a s, f α ω) = (∏ β ∈ s, f β) * f a := by
      ext ω; simp [Finset.prod_insert ha, mul_comm]
    refine ⟨hfun ▸ hind.integrable_mul ih_int (hf_int a), ?_⟩
    have hm := hind.integral_mul_eq_mul_integral
      (ih_int.aestronglyMeasurable) ((hf_int a).aestronglyMeasurable)
    have hprod_apply : ∫ ω, (∏ β ∈ s, f β) ω ∂P = ∫ ω, (∏ β ∈ s, f β ω) ∂P := by simp
    have h_int_eq : (∫ ω, (∏ α ∈ insert a s, f α ω) ∂P) =
        ∫ x, ((∏ β ∈ s, f β) * f a) x ∂P :=
      congrArg (fun g ↦ ∫ x, g x ∂P) hfun
    rw [h_int_eq, hm, hprod_apply, ih.2, Finset.prod_insert ha, mul_comm]

private lemma isRandomTensorModelWith_isotropic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) :
    Measurable x ∧
      (∀ i, Integrable (fun ω ↦ x ω i ^ 2) P) ∧
      (∀ i j, ∫ ω, x ω i * x ω j ∂P = if i = j then 1 else 0) := by
  obtain ⟨_, hX_meas, hX_indep, hX_int, hX_mean, hX_sq_int, hX_sq, hx_eq⟩ :=
    (isRandomTensorModelWith_iff P X x).1 hx
  have hx_meas : Measurable x := by
    have hfun : x = fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ X α ω) := by
      ext ω i; exact hx_eq ω i
    rw [hfun]; exact measurable_symmetricTensorVector hX_meas
  have hx_sq_int : ∀ i, Integrable (fun ω ↦ x ω i ^ 2) P := fun i ↦ by
    have hfun : (fun ω ↦ x ω i ^ 2) = fun ω ↦ ∏ α ∈ i.1, X α ω ^ 2 := by
      ext ω; rw [hx_eq ω i, ← Finset.prod_pow]
    rw [hfun]
    exact (integrable_and_integral_finset_prod (fun α ↦ (hX_meas α).pow_const 2)
      (hX_indep.comp (fun _ y ↦ y ^ 2) (fun _ ↦ measurable_id.pow_const 2)) hX_sq_int i.1).1
  refine ⟨hx_meas, hx_sq_int, fun i j ↦ ?_⟩
  classical
  let U := i.1 ∪ j.1
  let φ : Fin n → ℝ → ℝ := fun α y ↦ if α ∈ i.1 ∧ α ∈ j.1 then y ^ 2 else y
  let g : Fin n → Ω → ℝ := fun α ω ↦ φ α (X α ω)
  have hφ_meas : ∀ α, Measurable (φ α) := fun α ↦ by
    dsimp only [φ]; split_ifs <;> [exact measurable_id.pow_const 2; exact measurable_id]
  have hg_meas : ∀ α, Measurable (g α) := fun α ↦ (hφ_meas α).comp (hX_meas α)
  have hg_indep : iIndepFun g P := hX_indep.comp φ hφ_meas
  have hg_int : ∀ α, Integrable (g α) P := fun α ↦ by
    dsimp only [g, φ]; split_ifs <;> [exact hX_sq_int α; exact hX_int α]
  have hmul_eq : (fun ω ↦ x ω i * x ω j) = fun ω ↦ ∏ α ∈ U, g α ω := by
    ext ω; rw [hx_eq ω i, hx_eq ω j]
    have hiU : ∏ α ∈ i.1, X α ω = ∏ α ∈ U, if α ∈ i.1 then X α ω else 1 := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (Finset.subset_union_left (s₂ := j.1))]
    have hjU : ∏ α ∈ j.1, X α ω = ∏ α ∈ U, if α ∈ j.1 then X α ω else 1 := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (Finset.subset_union_right (s₁ := i.1))]
    rw [hiU, hjU, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α hα ↦ ?_
    rcases Finset.mem_union.1 hα with hαi | hαj
    · by_cases hαj' : α ∈ j.1 <;> simp [g, φ, hαi, hαj', sq]
    · by_cases hαi' : α ∈ i.1 <;> simp [g, φ, hαi', hαj, sq]
  rw [hmul_eq, (integrable_and_integral_finset_prod hg_meas hg_indep hg_int U).2]
  split_ifs with hij
  · subst hij
    refine Finset.prod_eq_one fun α hα ↦ ?_
    have hαi : α ∈ i.1 := by simpa [U] using hα
    simp [g, φ, hαi, hX_sq α]
  · have hnsub : ¬ (i.1 ⊆ j.1) := fun hsub ↦
      hij (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [i.2, j.2])))
    obtain ⟨α₀, hα₀i, hα₀j⟩ := Finset.not_subset.1 hnsub
    refine Finset.prod_eq_zero (Finset.mem_union_left j.1 hα₀i) ?_
    simp [g, φ, hα₀i, hα₀j, hX_mean α₀]

private lemma tendsto_n_atTop_of_choose_div {n d : ℕ → ℕ} (hdn : ∀ N, d N ≤ n N)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ ((n N).choose (d N) : ℝ) / (N : ℝ)) atTop (𝓝 ρ)) :
    Tendsto n atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  have hgt := hlim.eventually (lt_mem_nhds (show ρ / 2 < ρ by linarith))
  let N₀ : ℕ := Nat.ceil ((2 : ℝ) ^ K / (ρ / 2)) + 1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hgt
  refine ⟨max 1 (max N₀ N₁), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 ((le_max_left _ _).trans hN)
  have hN_ge0 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hdiv_gt : ρ / 2 < ((n N).choose (d N) : ℝ) / (N : ℝ) :=
    hN₁ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hch_le : (n N).choose (d N) ≤ 2 ^ (n N) := by
    rw [← Nat.sum_range_choose (n N)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (hdn N)))
  have hpow_gt : (2 : ℝ) ^ K < (2 : ℝ) ^ (n N) := by
    have h1 : (2 : ℝ) ^ K < (ρ / 2) * (N : ℝ) := by
      have hc1 : (2 : ℝ) ^ K / (ρ / 2) ≤ (Nat.ceil ((2 : ℝ) ^ K / (ρ / 2)) : ℝ) := Nat.le_ceil _
      have hc2 : (Nat.ceil ((2 : ℝ) ^ K / (ρ / 2)) : ℝ) < (N : ℝ) :=
        Nat.cast_lt.2 (by dsimp only [N₀] at hN_ge0; omega)
      exact (div_lt_iff₀' (by linarith : 0 < ρ / 2)).1 (lt_of_le_of_lt hc1 hc2)
    have h2 : (ρ / 2) * (N : ℝ) < ((n N).choose (d N) : ℝ) := ( lt_div_iff₀ hN_pos ).1 hdiv_gt
    have h3 : ((n N).choose (d N) : ℝ) ≤ (2 : ℝ) ^ (n N) := by exact_mod_cast hch_le
    linarith
  by_contra hlt; push Not at hlt
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt.le]

private lemma tendstoInMeasure_one_of_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {f : ℕ → Ω → ℝ} {g : ℕ → Ω' → ℝ}
    (hid : ∀ N, IdentDistrib (f N) (g N) P P')
    (hf : TendstoInMeasure P f atTop 1) :
    TendstoInMeasure P' g atTop 1 := by
  rw [tendstoInMeasure_one_iff, tendstoInMeasure_zero_iff_measureReal] at hf ⊢
  intro ε hε
  refine (hf ε hε).congr fun N ↦ ?_
  have hs : MeasurableSet {y : ℝ | ε ≤ |y - 1|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (measurable_id.sub measurable_const))
  change P.real (f N ⁻¹' {y : ℝ | ε ≤ |y - 1|}) = P'.real (g N ⁻¹' {y : ℝ | ε ≤ |y - 1|})
  rw [measureReal_def, measureReal_def, (hid N).measure_mem_eq hs]

private lemma setIntegral_eq_of_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {U : Ω → ℝ} {V : Ω' → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hid : IdentDistrib U V P P')
    {φ : ℝ → ℝ} (hφ : Measurable φ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω in U ⁻¹' s, φ (U ω) ∂P = ∫ ω' in V ⁻¹' s, φ (V ω') ∂P' := by
  rw [← integral_indicator (hs.preimage hU), ← integral_indicator (hs.preimage hV)]
  have heqU : Set.indicator (U ⁻¹' s) (fun ω ↦ φ (U ω)) = fun ω ↦ Set.indicator s φ (U ω) := by
    ext ω; by_cases h : U ω ∈ s <;> simp [h]
  have heqV : Set.indicator (V ⁻¹' s) (fun ω' ↦ φ (V ω')) = fun ω' ↦ Set.indicator s φ (V ω') := by
    ext ω'; by_cases h : V ω' ∈ s <;> simp [h]
  rw [heqU, heqV]
  exact (hid.comp (hφ.indicator hs)).integral_eq

/-! ### Necessity direction and full Theorem 2.3 -/

/-- Necessity direction of the Marchenko–Pastur law for the symmetric random tensor model: if
`1 ≤ d(N) ≤ n(N)` satisfy `\binom{n(N)}{d(N)} / N → ρ > 0`, the coordinates `X N α` are independent
copies of a fixed standardized random variable `X₀` satisfying `𝔼[X₀] = 0`, `𝔼[X₀^2] = 1`, and
`P(X₀^2 = 1) < 1`, and the empirical spectral distribution of the sample covariance matrix converges
weakly almost surely to `\mu_\rho`, then `HasUniformTruncatedTensorMoments P d X` holds. -/
theorem theorem_2_3_necessary
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ → ℕ} (hd : ∀ N, 1 ≤ d N)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ ((n N).choose (d N) : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_sq_int : Integrable (fun ω ↦ X₀ ω ^ 2) P)
    (hX₀_sq : ∫ ω, X₀ ω ^ 2 ∂P = 1)
    (hX₀_lt1 : P {ω | X₀ ω ^ 2 = 1} < 1)
    {X : ∀ N, Fin (n N) → Ω → ℝ}
    (hX_ident : ∀ N α, IdentDistrib (X N α) X₀ P P)
    {x : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ}
    (hx : ∀ N, IsRandomTensorModelWith P (X N) (x N))
    {S : ∀ N, Ω → Matrix (tensorProductIndex (n N) (d N)) (Fin N) ℝ}
    (hS_iid : ∀ N, IsIIDSampleMatrix P N (x N) (S N))
    (hmp :
      let : ∀ N, Nonempty (tensorProductIndex (n N) (d N)) :=
        fun N ↦ nonempty_tensorProductIndex ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).1
      HasEmpiricalMPConvergence P S ρ hρ.le) :
    HasUniformTruncatedTensorMoments P d X := by
  classical
  have hdn : ∀ N, d N ≤ n N := fun N ↦ ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).1
  let : ∀ N, Nonempty (tensorProductIndex (n N) (d N)) :=
    fun N ↦ nonempty_tensorProductIndex (hdn N)
  have hlim_card :
      Tendsto (fun N ↦ (Fintype.card (tensorProductIndex (n N) (d N)) : ℝ) / (N : ℝ))
        atTop (𝓝 ρ) := by simpa [card_tensorProductIndex] using hlim
  have hiso : ∀ N, Measurable (x N) ∧
      (∀ i, Integrable (fun ω ↦ x N ω i ^ 2) P) ∧
      (∀ i j, ∫ ω, x N ω i * x N ω j ∂P = if i = j then 1 else 0) :=
    fun N ↦ isRandomTensorModelWith_isotropic (hx N)
  have hnorm := theorem_2_1_part2 hρ hlim_card (fun N ↦ (hiso N).1) (fun N ↦ (hiso N).2.1)
    (fun N ↦ (hiso N).2.2) hS_iid hmp
  simp_rw [card_tensorProductIndex] at hnorm
  -- Construct i.i.d. sequence `Z_k = X_0^2` on `(ℕ → Ω, Measure.infinitePi (fun _ ↦ P))`.
  let P' : Measure (ℕ → Ω) := Measure.infinitePi (fun _ : ℕ ↦ P)
  let Z : ℕ → (ℕ → Ω) → ℝ := fun k ω' ↦ X₀ (ω' k) ^ 2
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (hX₀_meas.pow_const 2).comp (measurable_pi_apply k)
  have hZ_indep : iIndepFun Z P' :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P)
      (X := fun _ (ω : Ω) ↦ X₀ ω ^ 2) (fun _ ↦ hX₀_meas.pow_const 2)
  have hmap_eval : ∀ k, Measure.map (fun ω' : ℕ → Ω ↦ ω' k) P' = P :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) k
  have hZ0_ident_X0 : IdentDistrib (Z 0) (fun ω ↦ X₀ ω ^ 2) P' P :=
    { aemeasurable_fst := (hZ_meas 0).aemeasurable
      aemeasurable_snd := (hX₀_meas.pow_const 2).aemeasurable
      map_eq := by
        change Measure.map ((fun ω : Ω ↦ X₀ ω ^ 2) ∘ fun ω' : ℕ → Ω ↦ ω' 0) P' = _
        rw [← Measure.map_map (hX₀_meas.pow_const 2) (measurable_pi_apply 0), hmap_eval 0] }
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P' P' := fun k ↦
    ({ aemeasurable_fst := (hZ_meas k).aemeasurable
       aemeasurable_snd := (hX₀_meas.pow_const 2).aemeasurable
       map_eq := by
         change Measure.map ((fun ω : Ω ↦ X₀ ω ^ 2) ∘ fun ω' : ℕ → Ω ↦ ω' k) P' = _
         rw [← Measure.map_map (hX₀_meas.pow_const 2) (measurable_pi_apply k),
           hmap_eval k] } : IdentDistrib (Z k) (fun ω ↦ X₀ ω ^ 2) P' P).trans hZ0_ident_X0.symm
  have hZ_nonneg : ∀ k ω', 0 ≤ Z k ω' := fun _ _ ↦ sq_nonneg _
  have hZ_int : Integrable (Z 0) P' := hZ0_ident_X0.symm.integrable_iff.1 hX₀_sq_int
  have hZ_mean : ∫ ω', Z 0 ω' ∂P' = 1 := hZ0_ident_X0.integral_eq.trans hX₀_sq
  have hZ_lt1 : P' {ω' | Z 0 ω' = 1} < 1 := by
    have hm : MeasurableSet ({1} : Set ℝ) := MeasurableSet.singleton 1
    change P' (Z 0 ⁻¹' {1}) < 1
    rw [hZ0_ident_X0.measure_mem_eq hm]
    exact hX₀_lt1
  have hZ_nondeg := nondegenerate_of_mean_eq_one_of_prob_lt_one (hZ_meas 0) hZ_mean hZ_lt1
  -- Show `(∑ i, x N ω i ^ 2) / choose` and `elemSymmRV (n N) (d N) Z / choose` are `IdentDistrib`.
  have hU_ident : ∀ N, IdentDistrib
      (fun ω ↦ (∑ i : tensorProductIndex (n N) (d N), x N ω i ^ 2) / ((n N).choose (d N) : ℝ))
      (fun ω' ↦ elemSymmRV (n N) (d N) Z ω' / ((n N).choose (d N) : ℝ)) P P' := fun N ↦ by
    obtain ⟨_, hXN_meas, hXN_indep, _, _, _, _, hxN_eq⟩ :=
      (isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)
    let u : Fin (n N) → Ω → ℝ := fun α ω ↦ X N α ω ^ 2
    let v : Fin (n N) → (ℕ → Ω) → ℝ := fun α ω' ↦ Z α.1 ω'
    have hu_meas : ∀ α, Measurable (u α) := fun α ↦ (hXN_meas α).pow_const 2
    have hv_meas : ∀ α, Measurable (v α) := fun α ↦ hZ_meas α.1
    have hu_indep : iIndepFun u P :=
      hXN_indep.comp (fun _ y ↦ y ^ 2) (fun _ ↦ measurable_id.pow_const 2)
    have hv_indep : iIndepFun v P' := hZ_indep.precomp Fin.val_injective
    have hmap_uv : P.map (fun ω α ↦ u α ω) = P'.map (fun ω' α ↦ v α ω') := by
      rw [hu_indep.map_fun_eq_infinitePi_map hu_meas, hv_indep.map_fun_eq_infinitePi_map hv_meas]
      congr 1; ext α
      have h1 : P.map (u α) = P.map (fun ω ↦ X₀ ω ^ 2) :=
        ((hX_ident N α).comp (measurable_id.pow_const 2)).map_eq
      have h2 : P'.map (v α) = P.map (fun ω ↦ X₀ ω ^ 2) :=
        ((hZ_ident α.1).trans hZ0_ident_X0).map_eq
      rw [h1, h2]
    let Φ : (Fin (n N) → ℝ) → ℝ := fun y ↦
      (∑ i : tensorProductIndex (n N) (d N), ∏ α ∈ i.1, y α) / ((n N).choose (d N) : ℝ)
    have hΦ_meas : Measurable Φ :=
      (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_prod i.1 fun α _ ↦ measurable_pi_apply α).div_const _
    have hid_tuple : IdentDistrib (fun ω α ↦ u α ω) (fun ω' α ↦ v α ω') P P' :=
      { aemeasurable_fst := (measurable_pi_iff.2 hu_meas).aemeasurable
        aemeasurable_snd := (measurable_pi_iff.2 hv_meas).aemeasurable
        map_eq := hmap_uv }
    have hcomp := hid_tuple.comp hΦ_meas
    have hfst : Φ ∘ (fun ω α ↦ u α ω) =
        fun ω ↦ (∑ i : tensorProductIndex (n N) (d N), x N ω i ^ 2) /
          ((n N).choose (d N) : ℝ) := by
      ext ω; dsimp only [Function.comp_def, Φ, u]
      congr 2; ext i; rw [hxN_eq ω i, ← Finset.prod_pow]
    have hsnd : Φ ∘ (fun ω' α ↦ v α ω') =
        fun ω' ↦ elemSymmRV (n N) (d N) Z ω' / ((n N).choose (d N) : ℝ) := by
      ext ω'; dsimp only [Function.comp_def, Φ, v]
      rw [elemSymmRV_eq_sum_tensorProductIndex]
    rwa [hfst, hsnd] at hcomp
  have hU_lim : TendstoInMeasure P'
      (fun N ω' ↦ elemSymmRV (n N) (d N) Z ω' / ((n N).choose (d N) : ℝ)) atTop 1 :=
    tendstoInMeasure_one_of_identDistrib hU_ident hnorm
  have hn_top : Tendsto n atTop atTop := tendsto_n_atTop_of_choose_div hdn hρ hlim
  -- Express truncated moments in terms of `Z 0` under `P'`.
  let F : ℕ → ℕ → ℝ := fun m k ↦
    (k : ℝ) * (∫ ω' in {ω' | (m : ℝ) < (k : ℝ) * Z 0 ω'}, Z 0 ω' ∂P') +
    ((k : ℝ) ^ 2 / (m : ℝ)) * ∫ ω' in {ω' | (k : ℝ) * Z 0 ω' ≤ (m : ℝ)}, Z 0 ω' ^ 2 ∂P'
  have hF_nn : ∀ m k, 0 ≤ F m k := fun m k ↦
    add_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (setIntegral_nonneg (measurableSet_lt measurable_const (measurable_const.mul (hZ_meas 0)))
          fun ω' _ ↦ hZ_nonneg 0 ω'))
      (mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_le (measurable_const.mul (hZ_meas 0)) measurable_const)
          fun _ _ ↦ sq_nonneg _))
  -- Prove `Tendsto (fun N ↦ F (n N) (d N)) atTop (𝓝 0)` by subsequence reduction to Theorem 2.4.
  have hF_lim : Tendsto (fun N ↦ F (n N) (d N)) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε₀, hε₀_pos, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ N in atTop, ε₀ ≤ F (n N) (d N) :=
      hfreq.mono fun N hN ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hF_nn _ _)] at hN
    have hstep : ∀ A B : ℕ, ∃ N : ℕ, A < N ∧ B < n N ∧ ε₀ ≤ F (n N) (d N) := fun A B ↦ by
      obtain ⟨N, hF_ge, hNA, hNB⟩ :=
        (hfreq'.and_eventually ((eventually_gt_atTop A).and
          (hn_top.eventually (eventually_gt_atTop B)))).exists
      exact ⟨N, hNA, hNB, hF_ge⟩
    choose next hnext_N hnext_n hnext_F using hstep
    let Ns : ℕ → ℕ := fun k ↦ Nat.recOn k (next 0 0) (fun j prev ↦ next prev (n prev))
    have hNs_strict : StrictMono Ns := strictMono_nat_of_lt_succ fun k ↦ hnext_N (Ns k) (n (Ns k))
    have hnNs_strict : StrictMono (fun k ↦ n (Ns k)) :=
      strictMono_nat_of_lt_succ fun k ↦ hnext_n (Ns k) (n (Ns k))
    have hnNs_pos : ∀ k, 1 ≤ n (Ns k) := fun k ↦ by
      cases k with
      | zero => exact hnext_n 0 0
      | succ j => exact lt_of_le_of_lt (Nat.zero_le _) (hnext_n (Ns j) (n (Ns j)))
    have hF_Ns : ∀ k, ε₀ ≤ F (n (Ns k)) (d (Ns k)) := fun k ↦ by
      cases k with
      | zero => exact hnext_F 0 0
      | succ j => exact hnext_F (Ns j) (n (Ns j))
    let dTilde : ℕ → ℕ := fun m ↦
      if h : ∃ k, n (Ns k) = m then d (Ns h.choose) else 1
    have hdTilde_on : ∀ k, dTilde (n (Ns k)) = d (Ns k) := fun k ↦ by
      have hex : ∃ j, n (Ns j) = n (Ns k) := ⟨k, rfl⟩
      simp only [dTilde, hex, ↓reduceDIte]
      rw [hnNs_strict.injective hex.choose_spec]
    have hdTilde_bounds : ∀ m, 1 ≤ m → 1 ≤ dTilde m ∧ dTilde m ≤ m := fun m hm1 ↦ by
      by_cases hex : ∃ k, n (Ns k) = m
      · simp only [dTilde, hex, ↓reduceDIte]
        exact ⟨hd (Ns hex.choose), (hdn (Ns hex.choose)).trans_eq hex.choose_spec⟩
      · simp only [dTilde, hex, ↓reduceDIte]
        exact ⟨le_rfl, hm1⟩
    -- Show `elemSymmRV m (dTilde m) Z / m.choose (dTilde m) → 1` in `P'`-probability.
    have hi_dTilde : TendstoInMeasure P'
        (fun m ω' ↦ elemSymmRV m (dTilde m) Z ω' / (m.choose (dTilde m) : ℝ)) atTop 1 := by
      have hU_comp := tendstoInMeasure_comp_tendsto
        (f := fun N ω' ↦ elemSymmRV (n N) (d N) Z ω' / ((n N).choose (d N) : ℝ))
        (m := Ns) hU_lim hNs_strict.tendsto_atTop
      have hU_sub := tendstoInMeasure_one_iff.1 hU_comp
      have hslln : ∀ᵐ ω' ∂P',
          Tendsto (fun m ↦ (∑ j ∈ Finset.range m, Z j ω') / (m : ℝ)) atTop (𝓝 1) := by
        simpa [hZ_mean] using ProbabilityTheory.strong_law_ae_real Z hZ_int
          (fun _ _ hij ↦ hZ_indep.indepFun hij) hZ_ident
      have hU_one : TendstoInMeasure P'
          (fun m ω' ↦ (∑ j ∈ Finset.range m, Z j ω') / (m : ℝ) - 1) atTop 0 := by
        refine MeasureTheory.tendstoInMeasure_of_tendsto_ae
          (fun m ↦ (((Finset.measurable_sum _ fun j _ ↦ hZ_meas j).div_const _).sub
            measurable_const).aestronglyMeasurable) ?_
        filter_upwards [hslln] with ω' hω'; simpa using hω'.sub_const 1
      rw [tendstoInMeasure_one_iff, tendstoInMeasure_zero_iff_measureReal]
      intro ε hε
      rw [Metric.tendsto_nhds]; intro δ hδ
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
        ((tendstoInMeasure_zero_iff_measureReal.1 hU_sub ε hε).eventually (gt_mem_nhds hδ))
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
        ((tendstoInMeasure_zero_iff_measureReal.1 hU_one ε hε).eventually (gt_mem_nhds hδ))
      let M₂ : ℕ := ((Finset.range K₀).sup (fun k ↦ n (Ns k))) + 1
      rw [eventually_atTop]
      refine ⟨max 1 (max M₁ M₂), fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
      have hmM₁ : M₁ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
      have hmM₂ : M₂ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
      by_cases hex : ∃ k, n (Ns k) = m
      · obtain ⟨k, rfl⟩ := hex
        have hk_ge : K₀ ≤ k := by
          by_contra hlt; push Not at hlt
          have hsup := Finset.le_sup (f := fun j ↦ n (Ns j)) (Finset.mem_range.2 hlt)
          dsimp only [M₂] at hmM₂; omega
        rw [hdTilde_on k]
        simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hK₀ k hk_ge
      · have hd1 : dTilde m = 1 := by simp only [dTilde, hex, ↓reduceDIte]
        simp only [hd1, elemSymmRV_one, Nat.choose_one_right]
        simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hM₁ m hmM₁
    obtain ⟨hiii1, hiii2⟩ := (theorem_2_4_i_iff_iii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg
      hZ_int hZ_mean hdTilde_bounds).1 hi_dTilde
    have hF_dTilde : Tendsto (fun m ↦ F m (dTilde m)) atTop (𝓝 0) := by
      simpa [F] using hiii1.add hiii2
    have hF_comp : Tendsto (fun k ↦ F (n (Ns k)) (d (Ns k))) atTop (𝓝 0) := by
      have hc := hF_dTilde.comp hnNs_strict.tendsto_atTop
      simpa [Function.comp_def, hdTilde_on] using hc
    obtain ⟨k, hk_lt⟩ := (hF_comp.eventually (gt_mem_nhds hε₀_pos)).exists
    linarith [hF_Ns k, show F (n (Ns k)) (d (Ns k)) < ε₀ from hk_lt]
  -- Deduce `HasUniformTruncatedTensorMoments P d X` from `hF_lim`.
  rw [hasUniformTruncatedTensorMoments_iff]
  have hid_αZ : ∀ N (α : Fin (n N)), IdentDistrib (fun ω ↦ X N α ω ^ 2) (Z 0) P P' :=
    fun N α ↦ ((hX_ident N α).comp (measurable_id.pow_const 2)).trans hZ0_ident_X0.symm
  constructor
  · refine squeeze_zero
      (fun N ↦ ciSup_fin_nonneg_aux fun α ↦ mul_nonneg (Nat.cast_nonneg _)
        (setIntegral_nonneg
          (measurableSet_lt measurable_const
            (measurable_const.mul ((((isRandomTensorModelWith_iff P (X N) (x N)).1
              (hx N)).2.1 α).pow_const 2)))
          fun _ _ ↦ sq_nonneg _))
      (fun N ↦ ?_) hF_lim
    refine ciSup_fin_le_aux (hF_nn (n N) (d N)) fun α ↦ ?_
    have hXN_m := ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).2.1 α
    have heq := setIntegral_eq_of_identDistrib (hXN_m.pow_const 2) (hZ_meas 0) (hid_αZ N α)
      measurable_id (s := {y : ℝ | (n N : ℝ) < (d N : ℝ) * y})
      (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
    dsimp only [id] at heq
    rw [show ((fun ω ↦ X N α ω ^ 2) ⁻¹' {y : ℝ | (n N : ℝ) < (d N : ℝ) * y}) =
      {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2} from rfl,
      show (Z 0 ⁻¹' {y : ℝ | (n N : ℝ) < (d N : ℝ) * y}) =
      {ω' | (n N : ℝ) < (d N : ℝ) * Z 0 ω'} from rfl] at heq
    rw [heq]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_le (measurable_const.mul (hZ_meas 0)) measurable_const)
        fun _ _ ↦ sq_nonneg _))
  · refine squeeze_zero
      (fun N ↦ ciSup_fin_nonneg_aux fun α ↦ mul_nonneg (by positivity)
        (setIntegral_nonneg
          (measurableSet_le
            (measurable_const.mul ((((isRandomTensorModelWith_iff P (X N) (x N)).1
              (hx N)).2.1 α).pow_const 2)) measurable_const)
          fun _ _ ↦ by positivity))
      (fun N ↦ ?_) hF_lim
    refine ciSup_fin_le_aux (hF_nn (n N) (d N)) fun α ↦ ?_
    have hXN_m := ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).2.1 α
    have heq := setIntegral_eq_of_identDistrib (hXN_m.pow_const 2) (hZ_meas 0) (hid_αZ N α)
      (measurable_id.pow_const 2) (s := {y : ℝ | (d N : ℝ) * y ≤ (n N : ℝ)})
      (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
    have hpow4 : (fun ω ↦ (X N α ω ^ 2) ^ 2) = fun ω ↦ X N α ω ^ 4 := by ext ω; ring
    change ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, (X N α ω ^ 2) ^ 2 ∂P =
      ∫ ω' in {ω' | (d N : ℝ) * Z 0 ω' ≤ (n N : ℝ)}, Z 0 ω' ^ 2 ∂P' at heq
    rw [hpow4] at heq; rw [heq]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
      (setIntegral_nonneg (measurableSet_lt measurable_const (measurable_const.mul (hZ_meas 0)))
        fun ω' _ ↦ hZ_nonneg 0 ω'))
where
  ciSup_fin_nonneg_aux {m : ℕ} {g : Fin m → ℝ} (hg : ∀ α, 0 ≤ g α) :
      0 ≤ ⨆ α : Fin m, g α := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact (hg ⟨0, hm⟩).trans (le_ciSup (Finite.bddAbove_range g) ⟨0, hm⟩)
  ciSup_fin_le_aux {m : ℕ} {g : Fin m → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ α, g α ≤ C) :
      (⨆ α : Fin m, g α) ≤ C := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hC0
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact ciSup_le hC

/-- Necessary and sufficient condition for the Marchenko–Pastur law in the symmetric random tensor
model: for `1 ≤ d(N) ≤ n(N)` satisfying `\binom{n(N)}{d(N)} / N → ρ > 0`, when the generating
coordinates `X N α` are independent copies of a standardized random variable `X₀` satisfying
`𝔼[X₀] = 0`, `𝔼[X₀^2] = 1`, and `P(X₀^2 = 1) < 1`, almost-sure weak convergence of the empirical
spectral distribution of the sample covariance matrix to `\mu_\rho` holds if and only if
`HasUniformTruncatedTensorMoments P d X` holds. -/
theorem theorem_2_3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ → ℕ} (hd : ∀ N, 1 ≤ d N)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ ((n N).choose (d N) : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_sq_int : Integrable (fun ω ↦ X₀ ω ^ 2) P)
    (hX₀_sq : ∫ ω, X₀ ω ^ 2 ∂P = 1)
    (hX₀_lt1 : P {ω | X₀ ω ^ 2 = 1} < 1)
    {X : ∀ N, Fin (n N) → Ω → ℝ}
    (hX_ident : ∀ N α, IdentDistrib (X N α) X₀ P P)
    {x : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ}
    (hx : ∀ N, IsRandomTensorModelWith P (X N) (x N))
    {S : ∀ N, Ω → Matrix (tensorProductIndex (n N) (d N)) (Fin N) ℝ}
    (hS_iid : ∀ N, IsIIDSampleMatrix P N (x N) (S N)) :
    let : ∀ N, Nonempty (tensorProductIndex (n N) (d N)) :=
      fun N ↦ nonempty_tensorProductIndex ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).1
    HasEmpiricalMPConvergence P S ρ hρ.le ↔ HasUniformTruncatedTensorMoments P d X :=
  ⟨theorem_2_3_necessary hd hρ hlim hX₀_meas hX₀_sq_int hX₀_sq hX₀_lt1 hX_ident hx hS_iid,
   theorem_2_3_sufficient hd hρ hlim hx hS_iid⟩

/-! ### Non-vacuity witness for Theorem 2.3 (`P(X_0^2 = 1) = 0 < 1`) -/

/-- Concrete joint non-vacuity witness: three-point `{-√2, 0, √2}` coordinates on
`ℕ → ℕ → Bool × Bool` satisfy `𝔼[X₀] = 0`, `𝔼[X₀^2] = 1`, `P(X₀^2 = 1) = 0 < 1`,
`IsRandomTensorModelWith`, `IsIIDSampleMatrix`, `HasUniformTruncatedTensorMoments`, and
`HasEmpiricalMPConvergence` simultaneously for `d(N) = 1`, `n(N) = N + 1`, and `ρ = 1`. -/
theorem threePoint_theorem_2_3_nonvacuous :
    let n : ℕ → ℕ := fun N ↦ N + 1
    let d : ℕ → ℕ := fun _ ↦ 1
    let : ∀ N, Nonempty (tensorProductIndex (n N) (d N)) :=
      fun N ↦ nonempty_tensorProductIndex (by dsimp only [n, d]; omega)
    ∃ (P : Measure (ℕ → ℕ → Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X₀ : (ℕ → ℕ → Bool × Bool) → ℝ)
      (X : ∀ N, Fin (n N) → (ℕ → ℕ → Bool × Bool) → ℝ)
      (x : ∀ N, (ℕ → ℕ → Bool × Bool) → tensorProductIndex (n N) (d N) → ℝ)
      (S : ∀ N, (ℕ → ℕ → Bool × Bool) → Matrix (tensorProductIndex (n N) (d N)) (Fin N) ℝ),
      Measurable X₀ ∧
      Integrable (fun ω ↦ X₀ ω ^ 2) P ∧
      ∫ ω, X₀ ω ^ 2 ∂P = 1 ∧
      P {ω | X₀ ω ^ 2 = 1} < 1 ∧
      (∀ N α, IdentDistrib (X N α) X₀ P P) ∧
      (∀ N, IsRandomTensorModelWith P (X N) (x N)) ∧
      (∀ N, IsIIDSampleMatrix P N (x N) (S N)) ∧
      HasUniformTruncatedTensorMoments P d X ∧
      HasEmpiricalMPConvergence P S 1 zero_le_one := by
  intro n d _
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₂ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let μ₀ : Measure Bool := μ₁ + μ₂
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, μ₁, μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let μB : Measure (Bool × Bool) := μ₀.prod μ₀
  let μRow : Measure (ℕ → Bool × Bool) := Measure.infinitePi (fun _ : ℕ ↦ μB)
  let P : Measure (ℕ → ℕ → Bool × Bool) := Measure.infinitePi (fun _ : ℕ ↦ μRow)
  let g : Bool × Bool → ℝ := fun p ↦ if p.1 then (if p.2 then Real.sqrt 2 else -Real.sqrt 2) else 0
  have hg_meas : Measurable g := measurable_of_finite g
  have hg_pow_bounds : ∀ p : Bool × Bool,
      g p ^ 2 ≤ 2 ∧ g p ^ 2 ≠ 1 ∧ g p ^ 4 ≤ 4 := by
    rintro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp only [g, Bool.false_eq_true, ↓reduceIte]
    · norm_num
    · norm_num
    · rw [neg_sq, Real.sq_sqrt zero_le_two,
        show (-Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
      norm_num
    · rw [Real.sq_sqrt zero_le_two,
        show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
      norm_num
  have hg_mean : ∫ p, g p ∂μB = 0 := by
    dsimp only [μB]
    rw [integral_prod _ Integrable.of_finite]
    simp only [μ₀]
    have h_inner : ∀ b1 : Bool, ∫ b2, g (b1, b2) ∂(μ₁ + μ₂) = 0 := fun b1 ↦ by
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
      cases b1 <;> simp [μ₁, μ₂, g]
    simp_rw [h_inner]; simp
  have hg_sq : ∫ p, g p ^ 2 ∂μB = 1 := by
    dsimp only [μB]
    rw [integral_prod _ Integrable.of_finite]
    simp only [μ₀]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    have ht : ∫ b2, g (true, b2) ^ 2 ∂(μ₁ + μ₂) = 2 := by
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
      simp only [μ₁, μ₂, g, Bool.false_eq_true, ↓reduceIte, integral_smul_measure, integral_dirac,
        smul_eq_mul, neg_sq, Real.sq_sqrt zero_le_two]
      norm_num
    have hf : ∫ b2, g (false, b2) ^ 2 ∂(μ₁ + μ₂) = 0 := by simp [g]
    simp only [μ₁, μ₂, integral_smul_measure, integral_dirac, ht, hf, smul_eq_mul, mul_zero,
      add_zero]
    norm_num
  have hmap_row : ∀ r : ℕ, Measure.map (fun ω : ℕ → ℕ → Bool × Bool ↦ ω r) P = μRow :=
    fun r ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μRow) r
  have hmap_cell : ∀ r c : ℕ, Measure.map (fun ω : ℕ → ℕ → Bool × Bool ↦ ω r c) P = μB :=
    fun r c ↦ by
      change Measure.map ((fun row : ℕ → Bool × Bool ↦ row c) ∘ fun ω ↦ ω r) P = μB
      rw [← Measure.map_map (measurable_pi_apply c) (measurable_pi_apply r), hmap_row r]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μB) c
  let X₀ : (ℕ → ℕ → Bool × Bool) → ℝ := fun ω ↦ g (ω 0 0)
  let X : ∀ N, Fin (n N) → (ℕ → ℕ → Bool × Bool) → ℝ := fun _ α ω ↦ g (ω 0 α.1)
  let x : ∀ N, (ℕ → ℕ → Bool × Bool) → tensorProductIndex (n N) (d N) → ℝ :=
    fun N ω ↦ symmetricTensorVector (d := d N) (fun α ↦ X N α ω)
  let S : ∀ N, (ℕ → ℕ → Bool × Bool) → Matrix (tensorProductIndex (n N) (d N)) (Fin N) ℝ :=
    fun N ω i k ↦ symmetricTensorVector (d := d N) (fun α ↦ g (ω (k.1 + 1) α.1)) i
  have hX₀_meas : Measurable X₀ :=
    hg_meas.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
  have hX_meas : ∀ N α, Measurable (X N α) := fun _ α ↦
    hg_meas.comp ((measurable_pi_apply α.1).comp (measurable_pi_apply 0))
  have hX_ident : ∀ N α, IdentDistrib (X N α) X₀ P P := fun N α ↦
    { aemeasurable_fst := (hX_meas N α).aemeasurable
      aemeasurable_snd := hX₀_meas.aemeasurable
      map_eq := by
        change Measure.map (g ∘ fun ω : ℕ → ℕ → Bool × Bool ↦ ω 0 α.1) P =
          Measure.map (g ∘ fun ω : ℕ → ℕ → Bool × Bool ↦ ω 0 0) P
        rw [← Measure.map_map hg_meas ((measurable_pi_apply α.1).comp (measurable_pi_apply 0)),
          ← Measure.map_map hg_meas ((measurable_pi_apply 0).comp (measurable_pi_apply 0)),
          hmap_cell 0 α.1, hmap_cell 0 0] }
  have hX₀_bdd4 : Integrable (fun ω ↦ X₀ ω ^ 4) P :=
    (integrable_const (4 : ℝ)).mono' (hX₀_meas.pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact (hg_pow_bounds (ω 0 0)).2.2)
  have hX₀_sq_int : Integrable (fun ω ↦ X₀ ω ^ 2) P :=
    (integrable_const (2 : ℝ)).mono' (hX₀_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hg_pow_bounds (ω 0 0)).1)
  have hm00 : Measurable (fun ω : ℕ → ℕ → Bool × Bool ↦ ω 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hX₀_mean : ∫ ω, X₀ ω ∂P = 0 := by
    have h := integral_map hm00.aemeasurable
      (hg_meas.aestronglyMeasurable (μ := Measure.map (fun ω ↦ ω 0 0) P))
    dsimp only [X₀]
    rw [← h, hmap_cell 0 0, hg_mean]
  have hX₀_sq : ∫ ω, X₀ ω ^ 2 ∂P = 1 := by
    have h := integral_map hm00.aemeasurable
      ((hg_meas.pow_const 2).aestronglyMeasurable (μ := Measure.map (fun ω ↦ ω 0 0) P))
    dsimp only [X₀]
    rw [← h, hmap_cell 0 0, hg_sq]
  have hX₀_lt1 : P {ω | X₀ ω ^ 2 = 1} < 1 := by
    have hempty : {ω : ℕ → ℕ → Bool × Bool | X₀ ω ^ 2 = 1} = ∅ := by
      ext ω; simp only [X₀, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact (hg_pow_bounds (ω 0 0)).2.1
    rw [hempty, measure_empty]; exact zero_lt_one
  have hx_mod : ∀ N, IsRandomTensorModelWith P (X N) (x N) := fun N ↦ by
    have hrow_indep : iIndepFun (fun c (row : ℕ → Bool × Bool) ↦ g (row c)) μRow :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μB) (X := fun _ ↦ g)
        (fun _ ↦ hg_meas)
    have hfin_indep : iIndepFun (fun (α : Fin (n N)) (row : ℕ → Bool × Bool) ↦ g (row α.1)) μRow :=
      hrow_indep.precomp Fin.val_injective
    have hX_indep : iIndepFun (X N) P := by
      rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (hX_meas N)]
      have hm_row : Measurable (fun row : ℕ → Bool × Bool ↦ fun α : Fin (n N) ↦ g (row α.1)) :=
        measurable_pi_iff.2 fun α ↦ hg_meas.comp (measurable_pi_apply α.1)
      change Measure.map ((fun row : ℕ → Bool × Bool ↦ fun α : Fin (n N) ↦ g (row α.1)) ∘
        fun ω ↦ ω 0) P = _
      have hfin_m := hfin_indep.map_fun_eq_infinitePi_map
        (X := fun (α : Fin (n N)) (row : ℕ → Bool × Bool) ↦ g (row α.1))
        (fun α ↦ hg_meas.comp (measurable_pi_apply α.1))
      rw [← Measure.map_map hm_row (measurable_pi_apply 0), hmap_row 0, hfin_m]
      congr 1; funext α
      change μRow.map (g ∘ fun row ↦ row α.1) = P.map (g ∘ fun ω ↦ ω 0 α.1)
      rw [← Measure.map_map hg_meas (measurable_pi_apply α.1),
        ← Measure.map_map hg_meas ((measurable_pi_apply α.1).comp (measurable_pi_apply 0)),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ μB) α.1, hmap_cell 0 α.1]
    exact IsRandomTensorModelWith.of_fourthMoment (by dsimp only [n, d]; omega)
      (hX_meas N) hX_indep
      (fun α ↦ (hX_ident N α).integral_eq.trans hX₀_mean)
      (fun α ↦ ((hX_ident N α).comp (measurable_id.pow_const 2)).integral_eq.trans hX₀_sq)
      (fun α ↦ ((hX_ident N α).comp (measurable_id.pow_const 4)).symm.integrable_iff.1 hX₀_bdd4)
      (fun _ _ ↦ rfl)
  have hS_iid : ∀ N, IsIIDSampleMatrix P N (x N) (S N) := fun N ↦ by
    let ψ : (ℕ → Bool × Bool) → (tensorProductIndex (n N) (d N) → ℝ) :=
      fun row ↦ symmetricTensorVector (d := d N) (fun α ↦ g (row α.1))
    have hψ_meas : Measurable ψ :=
      measurable_symmetricTensorVector fun α ↦ hg_meas.comp (measurable_pi_apply α.1)
    have hrows_indep : iIndepFun (fun r (ω : ℕ → ℕ → Bool × Bool) ↦ ψ (ω r)) P :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μRow) (X := fun _ ↦ ψ)
        (fun _ ↦ hψ_meas)
    have hinj : Function.Injective (fun k : Fin N ↦ k.1 + 1) :=
      fun k₁ k₂ h ↦ Fin.ext (Nat.add_right_cancel h)
    refine ⟨hrows_indep.precomp hinj, fun k ↦ ?_⟩
    exact
      { aemeasurable_fst := (hψ_meas.comp (measurable_pi_apply (k.1 + 1))).aemeasurable
        aemeasurable_snd := (hψ_meas.comp (measurable_pi_apply 0)).aemeasurable
        map_eq := by
          change Measure.map (ψ ∘ fun ω ↦ ω (k.1 + 1)) P = Measure.map (ψ ∘ fun ω ↦ ω 0) P
          rw [← Measure.map_map hψ_meas (measurable_pi_apply (k.1 + 1)),
            ← Measure.map_map hψ_meas (measurable_pi_apply 0),
            hmap_row (k.1 + 1), hmap_row 0] }
  have hmom : HasUniformTruncatedTensorMoments P d X := by
    rw [hasUniformTruncatedTensorMoments_iff]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN2
      symm
      have : Nonempty (Fin (n N)) := ⟨⟨0, by dsimp only [n]; omega⟩⟩
      refine le_antisymm (ciSup_le fun α ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, by dsimp only [n]; omega⟩
          (mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg
            (measurableSet_lt measurable_const (measurable_const.mul ((hX_meas N _).pow_const 2)))
            fun _ _ ↦ sq_nonneg _)))
      have hempty : {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2} = ∅ := by
        ext ω; simp only [n, d, X, Nat.cast_one, one_mul, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_lt]
        have hle2 : g (ω 0 α.1) ^ 2 ≤ 2 := (hg_pow_bounds (ω 0 α.1)).1
        have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        push_cast; linarith
      simp [hempty]
    · refine squeeze_zero
        (fun N ↦ by
          have : Nonempty (Fin (n N)) := ⟨⟨0, by dsimp only [n]; omega⟩⟩
          exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, by dsimp only [n]; omega⟩
            (mul_nonneg (by positivity) (setIntegral_nonneg
              (measurableSet_le (measurable_const.mul ((hX_meas N _).pow_const 2))
                measurable_const) fun _ _ ↦ by positivity)))
        (fun N ↦ ?_)
        (show Tendsto (fun N : ℕ ↦ 4 / ((N : ℝ) + 1)) atTop (𝓝 0) from
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have : Nonempty (Fin (n N)) := ⟨⟨0, by dsimp only [n]; omega⟩⟩
      refine ciSup_le fun α ↦ ?_
      have hX4_int : Integrable (fun ω ↦ X N α ω ^ 4) P :=
        ((hX_ident N α).comp (measurable_id.pow_const 4)).symm.integrable_iff.1 hX₀_bdd4
      have hint4 : ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂P ≤ 4 := by
        refine (setIntegral_le_integral hX4_int
          (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans ?_
        refine (integral_mono hX4_int (integrable_const (4 : ℝ)) fun ω ↦
          (hg_pow_bounds (ω 0 α.1)).2.2).trans_eq (by simp)
      have hdiv : ((d N : ℝ) ^ 2 / (n N : ℝ)) = 1 / ((N : ℝ) + 1) := by
        dsimp only [d, n]; push_cast; ring
      rw [hdiv]
      calc (1 / ((N : ℝ) + 1)) *
            ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂P
          ≤ (1 / ((N : ℝ) + 1)) * 4 := mul_le_mul_of_nonneg_left hint4 (by positivity)
        _ = 4 / ((N : ℝ) + 1) := by ring
  have hlim1 : Tendsto (fun N ↦ ((n N).choose (d N) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have hrew : (fun N : ℕ ↦ 1 + 1 / (N : ℝ)) =ᶠ[atTop]
        fun N : ℕ ↦ ((n N).choose (d N) : ℝ) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN1).ne'
      dsimp only [n, d]; rw [Nat.choose_one_right]; push_cast; field_simp [hN_ne]
    refine Tendsto.congr' hrew ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hmp := (theorem_2_3 (fun _ ↦ le_rfl) zero_lt_one hlim1 hX₀_meas hX₀_sq_int hX₀_sq
    hX₀_lt1 hX_ident hx_mod hS_iid).2 hmom
  exact ⟨P, inferInstance, X₀, X, x, S, hX₀_meas, hX₀_sq_int, hX₀_sq, hX₀_lt1, hX_ident, hx_mod,
    hS_iid, hmom, hmp⟩

end Papers.arxiv_2111_04296
