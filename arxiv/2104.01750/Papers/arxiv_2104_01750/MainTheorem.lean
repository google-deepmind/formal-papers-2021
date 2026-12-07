module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, "Optimal Sampling
   Gaps for Adaptive Submodular Maximization", arXiv:2104.01750 (v5),
   https://arxiv.org/abs/2104.01750. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01750.SamplingGap

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Sampling Gap Bounds, Approximation Corollaries, and Tightness (`thm:main`)

This module completes the formalization of Section 4 of Tang and Yuan (`arXiv:2104.01750v5`):

1. **Theorem `thm:1` for general minimum sampling rate `r`**: via independent coordinate thinning
   (`retainWeight`, `thinSamplePMF`), we reduce `HasMinSamplingRate 𝒟 r` to
   `HasExactSamplingRate 𝒟' r` and prove `thm1_expectedSampleOptUtility_ge_of_minRate`.
2. **Corollary `cor:1`** (`cor1_sampling_ratio_le`, `samplingGap_le_inv`):
   when `0 ≤ emptyExpected f p` and `0 < r ≤ 1`, the sampling gap at minimum rate `r` is upper
   bounded by `1 / r`.
3. **Corollary `cor:2`**: `cor2_approx_mul_le`, `cor2_approx_sampling_ratio_le`, and
   `cor2_counterexample_without_emptyExpected_nonneg` show any `α`-approximate policy family on
   sampled subsets achieves an `α r`-approximation against the full-set optimum when
   `0 ≤ emptyExpected f p`, and fails without `0 ≤ emptyExpected f p`.
4. **Section 4.2 lower bound and Theorem `thm:main` (`inv_le_samplingGap`,
   `thm_main_samplingGap_eq_inv`)**: on a single-item deterministic instance, the sampling gap at
   minimum rate `r ∈ (0, 1]` equals `1 / r`.

## Main declarations

* `Papers.arxiv_2104_01750.thm1_expectedSampleOptUtility_ge_of_minRate`
* `Papers.arxiv_2104_01750.cor1_sampling_ratio_le`
* `Papers.arxiv_2104_01750.samplingGap_le_inv`
* `Papers.arxiv_2104_01750.cor2_approx_mul_le`
* `Papers.arxiv_2104_01750.cor2_approx_sampling_ratio_le`
* `Papers.arxiv_2104_01750.cor2_counterexample_without_emptyExpected_nonneg`
* `Papers.arxiv_2104_01750.lowerBoundFun`, `Papers.arxiv_2104_01750.lowerBoundPrior`,
  `Papers.arxiv_2104_01750.lowerBoundSamplePMF`
* `Papers.arxiv_2104_01750.inv_le_samplingGap`
* `Papers.arxiv_2104_01750.thm_main_samplingGap_eq_inv`

## Source correspondence

* `online-nonmonotone.tex` (`arXiv:2104.01750v5`):
  * Section 4.1:
    `thm1_expectedSampleOptUtility_ge_of_minRate`, `cor1_sampling_ratio_le`, `samplingGap_le_inv`,
    `cor2_approx_mul_le`, `cor2_approx_sampling_ratio_le`,
    `cor2_counterexample_without_emptyExpected_nonneg`.
  * Section 4.2 & Section 4: `lowerBoundFun`,
    `lowerBoundPrior`, `lowerBoundSamplePMF`, `inv_le_samplingGap`, `thm_main_samplingGap_eq_inv`.

## Formalization Notes

* Corollary `cor:2` in `arXiv:2104.01750v5` omits the hypothesis `0 ≤ emptyExpected f p` (which is
  explicit in `cor:1`); `cor2_counterexample_without_emptyExpected_nonneg` witnesses the failure
  when `emptyExpected f p < 0`, and `cor2_approx_sampling_ratio_le` proves the repaired bound.
-/

public section

open scoped BigOperators NNReal ENNReal
open AdaptiveSubmodular

namespace Papers.arxiv_2104_01750

/-! ### Independent coordinate thinning and Theorem `thm:1` at minimum rate `r` -/

section MinRateCoupling

private noncomputable def retainWeightOn {V : Type*} [DecidableEq V]
    (U : Finset V) (α : V → ℝ) (S : Finset V) : ℝ :=
  (∏ e ∈ S, α e) * (∏ e ∈ U \ S, (1 - α e))

private lemma sum_powerset_retainWeightOn {V : Type*} [DecidableEq V]
    (U : Finset V) (α : V → ℝ) :
    ∑ S ∈ U.powerset, retainWeightOn U α S = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [retainWeightOn]
  | @insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have hterm : ∀ S ∈ U.powerset,
        retainWeightOn (insert a U) α S + retainWeightOn (insert a U) α (insert a S) =
          retainWeightOn U α S := by
      intro S hS
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have haUS : a ∉ U \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      have hs1 : insert a U \ S = insert a (U \ S) := by
        ext x; by_cases hx : x = a <;> simp [hx, haS]
      have hs2 : insert a U \ insert a S = U \ S := by
        ext x; by_cases hx : x = a <;> simp [hx, ha]
      simp only [retainWeightOn, hs1, hs2, Finset.prod_insert haUS, Finset.prod_insert haS]
      ring
    rw [Finset.sum_congr rfl hterm, ih]

private noncomputable def retainWeight {V : Type*} [Fintype V] [DecidableEq V]
    (α : V → ℝ) (S : Finset V) : ℝ :=
  retainWeightOn Finset.univ α S

private lemma retainWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → ℝ} (h0 : ∀ e, 0 ≤ α e) (h1 : ∀ e, α e ≤ 1) (S : Finset V) :
    0 ≤ retainWeight α S :=
  mul_nonneg (Finset.prod_nonneg fun e _ ↦ h0 e)
    (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (h1 e))

private lemma sum_retainWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (α : V → ℝ) : ∑ S : Finset V, retainWeight α S = 1 := by
  simpa [retainWeight, Finset.powerset_univ] using sum_powerset_retainWeightOn Finset.univ α

private lemma sum_retainWeight_mem {V : Type*} [Fintype V] [DecidableEq V]
    (α : V → ℝ) (e : V) :
    (∑ S : Finset V, if e ∈ S then retainWeight α S else 0) = α e := by
  have huniv : (Finset.univ : Finset (Finset V)) =
      (insert e (Finset.univ.erase e)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ e), Finset.powerset_univ]
  rw [huniv, Finset.sum_powerset_insert (Finset.notMem_erase e Finset.univ)]
  have h0 : ∑ S ∈ (Finset.univ.erase e).powerset,
      (if e ∈ S then retainWeight α S else 0) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have heS : e ∉ S := fun h ↦ Finset.notMem_erase e Finset.univ (Finset.mem_powerset.mp hS h)
    simp [heS]
  have h1 : ∑ S ∈ (Finset.univ.erase e).powerset,
      (if e ∈ insert e S then retainWeight α (insert e S) else 0) =
      α e * ∑ S ∈ (Finset.univ.erase e).powerset, retainWeightOn (Finset.univ.erase e) α S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have heS : e ∉ S := fun h ↦ Finset.notMem_erase e Finset.univ (Finset.mem_powerset.mp hS h)
    have hsdiff : Finset.univ \ insert e S = Finset.univ.erase e \ S := by
      ext x; by_cases hx : x = e <;> simp [hx]
    simp only [Finset.mem_insert_self, ↓reduceIte, retainWeight, retainWeightOn,
      Finset.prod_insert heS, hsdiff]
    ring
  rw [h0, zero_add, h1, sum_powerset_retainWeightOn, mul_one]

private noncomputable def thinSamplePMF {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : PMF (Finset V)) (α : V → ℝ) (h0 : ∀ e, 0 ≤ α e) (h1 : ∀ e, α e ≤ 1) :
    PMF (Finset V) :=
  PMF.ofFintype
    (fun R : Finset V ↦ ENNReal.ofReal
      (∑ T : Finset V, (𝒟 T).toReal *
        ∑ S : Finset V, if T ∩ S = R then retainWeight α S else 0))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun R _ ↦ Finset.sum_nonneg fun T _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun S _ ↦ by
          split_ifs
          · exact retainWeight_nonneg h0 h1 S
          · exact le_rfl))]
      have hswap : (∑ R : Finset V, ∑ T : Finset V, (𝒟 T).toReal *
          ∑ S : Finset V, if T ∩ S = R then retainWeight α S else 0) =
          ∑ T : Finset V, (𝒟 T).toReal * ∑ S : Finset V, retainWeight α S := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp
      rw [hswap]
      simp_rw [sum_retainWeight_eq_one, mul_one]
      rw [PMF.sum_toReal_eq_one, ENNReal.ofReal_one])

private lemma sum_thinSamplePMF_mul {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : PMF (Finset V)) (α : V → ℝ) (h0 : ∀ e, 0 ≤ α e) (h1 : ∀ e, α e ≤ 1)
    (g : Finset V → ℝ) :
    ∑ R : Finset V, (thinSamplePMF 𝒟 α h0 h1 R).toReal * g R =
      ∑ T : Finset V, (𝒟 T).toReal *
        ∑ S : Finset V, retainWeight α S * g (T ∩ S) := by
  have htoReal : ∀ R : Finset V, (thinSamplePMF 𝒟 α h0 h1 R).toReal =
      ∑ T : Finset V, (𝒟 T).toReal *
        ∑ S : Finset V, if T ∩ S = R then retainWeight α S else 0 := by
    intro R
    unfold thinSamplePMF
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun T _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun S _ ↦ by
        split_ifs
        · exact retainWeight_nonneg h0 h1 S
        · exact le_rfl)
  simp_rw [htoReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ R : Finset V,
      (if T ∩ S = R then retainWeight α S else 0) * g R =
        if R = T ∩ S then retainWeight α S * g (T ∩ S) else 0 := fun R ↦ by
    by_cases h : R = T ∩ S
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Theorem `thm:1` (General Minimum Sampling Rate)**: if `(V, ℐ)` is an independence system,
`f` is policywise submodular w.r.t. `p` and `ℐ`, and `𝒟` includes every item with probability at
least `r ∈ [0, 1]`, then `\mathbb{E}_{T \sim \mathcal{D}}[f_{\mathrm{avg}}(\pi^*_T)] \ge
(1 - r) f(\emptyset) + r f_{\mathrm{avg}}(\pi^*_V)`. -/
theorem thm1_expectedSampleOptUtility_ge_of_minRate {V O : Type*}
    [Fintype V] [Fintype O] [DecidableEq V]
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} (hf : IsPolicywiseSubmodular f p ℐ)
    {𝒟 : PMF (Finset V)} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h𝒟 : HasMinSamplingRate 𝒟 r) :
    (1 - r) * emptyExpected f p + r * optFullUtility ℐ f p ≤
      expectedSampleOptUtility ℐ f p 𝒟 := by
  let q : V → ℝ := fun e ↦ ∑ T : Finset V, if e ∈ T then (𝒟 T).toReal else 0
  have hq_ge : ∀ e, r ≤ q e := h𝒟
  have hq_le : ∀ e, q e ≤ 1 := fun e ↦ by
    calc
      q e ≤ ∑ T : Finset V, (𝒟 T).toReal :=
        Finset.sum_le_sum fun T _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
      _ = 1 := PMF.sum_toReal_eq_one 𝒟
  let α : V → ℝ := fun e ↦ if q e = 0 then 0 else r / q e
  have hα0 : ∀ e, 0 ≤ α e := fun e ↦ by
    dsimp only [α]
    split_ifs with hq0
    · exact le_rfl
    · exact div_nonneg hr0 (hr0.trans (hq_ge e))
  have hα1 : ∀ e, α e ≤ 1 := fun e ↦ by
    dsimp only [α]
    split_ifs with hq0
    · exact hr0.trans hr1
    · exact (div_le_one (lt_of_le_of_ne (hr0.trans (hq_ge e)) (Ne.symm hq0))).mpr (hq_ge e)
  have hαq : ∀ e, α e * q e = r := fun e ↦ by
    dsimp only [α]
    split_ifs with hq0
    · have hle0 : r ≤ 0 := hq0 ▸ hq_ge e
      have hr_eq0 : r = 0 := le_antisymm hle0 hr0
      simp [hq0, hr_eq0]
    · exact div_mul_cancel₀ r hq0
  let 𝒟' : PMF (Finset V) := thinSamplePMF 𝒟 α hα0 hα1
  have h𝒟'_exact : HasExactSamplingRate 𝒟' r := by
    intro e
    have h1 : (∑ R : Finset V, if e ∈ R then (𝒟' R).toReal else 0) =
        ∑ R : Finset V, (𝒟' R).toReal * (if e ∈ R then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [h1, sum_thinSamplePMF_mul]
    have hinner : ∀ T : Finset V,
        (𝒟 T).toReal * ∑ S : Finset V, retainWeight α S * (if e ∈ T ∩ S then (1 : ℝ) else 0) =
        (if e ∈ T then (𝒟 T).toReal else 0) * α e := by
      intro T
      by_cases heT : e ∈ T
      · simp only [heT, Finset.mem_inter, true_and, ↓reduceIte]
        have hs : (∑ S : Finset V, retainWeight α S * (if e ∈ S then (1 : ℝ) else 0)) = α e := by
          have hs' : (∑ S : Finset V, retainWeight α S * (if e ∈ S then (1 : ℝ) else 0)) =
              ∑ S : Finset V, if e ∈ S then retainWeight α S else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
          rw [hs', sum_retainWeight_mem]
        rw [hs]
      · simp only [heT, Finset.mem_inter, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero,
          zero_mul]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [mul_comm]
    exact hαq e
  have hmono : expectedSampleOptUtility ℐ f p 𝒟' ≤ expectedSampleOptUtility ℐ f p 𝒟 := by
    rw [expectedSampleOptUtility_def, expectedSampleOptUtility_def, sum_thinSamplePMF_mul]
    refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    let U := (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p
    calc
      ∑ S : Finset V, retainWeight α S *
          (optCondPolicy (restrictIndep ℐ (T ∩ S) ∅) f p ⊥).expectedUtility f p
        ≤ ∑ S : Finset V, retainWeight α S * U := by
          refine Finset.sum_le_sum fun S _ ↦
            mul_le_mul_of_nonneg_left ?_ (retainWeight_nonneg hα0 hα1 S)
          have h0 : ∅ ∈ restrictIndep ℐ (T ∩ S) ∅ := by
            simp [mem_restrictIndep_iff, hℐ.empty_mem]
          exact expectedUtility_optCondPolicy_bot_mono h0
            (restrictIndep_mono_right ℐ Finset.inter_subset_left ∅) f p
      _ = (∑ S : Finset V, retainWeight α S) * U := by rw [← Finset.sum_mul]
      _ = U := by rw [sum_retainWeight_eq_one, one_mul]
  exact (thm1_expectedSampleOptUtility_ge hℐ hf hr0 h𝒟'_exact).trans hmono

end MinRateCoupling

/-! ### Corollaries `cor:1` and `cor:2` -/

section Corollaries

/-- **Corollary `cor:1` (Instance Sampling Ratio Bound)**: when `f` is policywise submodular
w.r.t. `p` and `(V, ℐ)`, `0 ≤ f(\emptyset)`, `0 < r ≤ 1`, and `𝒟` has minimum marginal rate `r`
with positive expected sample optimum, `f_{\mathrm{avg}}(\pi^*_V) /
\mathbb{E}_{T \sim \mathcal{D}}[f_{\mathrm{avg}}(\pi^*_T)] \le 1 / r`. -/
theorem cor1_sampling_ratio_le {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} (hf : IsPolicywiseSubmodular f p ℐ)
    (hf0 : 0 ≤ emptyExpected f p) {𝒟 : PMF (Finset V)} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h𝒟 : HasMinSamplingRate 𝒟 r) (hsamp_pos : 0 < expectedSampleOptUtility ℐ f p 𝒟) :
    optFullUtility ℐ f p / expectedSampleOptUtility ℐ f p 𝒟 ≤ 1 / r := by
  have h1 := thm1_expectedSampleOptUtility_ge_of_minRate hℐ hf hr0.le hr1 h𝒟
  have h2 : 0 ≤ (1 - r) * emptyExpected f p := mul_nonneg (sub_nonneg.mpr hr1) hf0
  have h3 : r * optFullUtility ℐ f p ≤ expectedSampleOptUtility ℐ f p 𝒟 := by linarith
  rw [div_le_div_iff₀ hsamp_pos hr0, one_mul, mul_comm]
  exact h3

/-- **Corollary `cor:1` (Supremum Sampling Gap Bound)**: for every `0 < r ≤ 1`, the sampling gap
at minimum rate `r` satisfies `samplingGap r ≤ 1 / r`. -/
theorem samplingGap_le_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    samplingGap r ≤ 1 / r := by
  rw [samplingGap_def]
  refine csSup_le ?_ ?_
  · let ℐ₀ : Set (Finset (Fin 1)) := Set.univ
    let f₀ : Finset (Fin 1) → (Fin 1 → Fin 1) → ℝ := fun _ _ ↦ 1
    let p₀ : PMF (Fin 1 → Fin 1) := PMF.pure (fun _ ↦ 0)
    let 𝒟₀ : PMF (Finset (Fin 1)) := PMF.pure Finset.univ
    have hℐ₀ : IsHereditaryFamily ℐ₀ := ⟨trivial, fun _ _ _ _ ↦ trivial⟩
    have hf₀ : IsPolicywiseSubmodular f₀ p₀ ℐ₀ := by
      intro ψa ψb _ _ _ R _
      rw [condPolicyMarginal_def, condPolicyMarginal_def]
      simp [f₀]
    have hempty₀ : emptyExpected f₀ p₀ = 1 := by
      rw [emptyExpected_def]
      simp [f₀, p₀]
    have huniv_T : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    have h1_eq : ({0} : Finset (Fin 1)) = Finset.univ := by decide
    have h𝒟₀ : HasMinSamplingRate 𝒟₀ r := by
      intro e
      fin_cases e
      rw [huniv_T, Finset.sum_insert (by decide), Finset.sum_singleton, h1_eq]
      have h𝒟₀_one : (𝒟₀ {0}).toReal = 1 := by
        rw [h1_eq]
        simp [𝒟₀, PMF.pure_apply]
      simp only [Fin.zero_eta, Fin.isValue, Finset.notMem_empty, ↓reduceIte, Finset.univ_unique,
        Fin.default_eq_zero, Finset.mem_singleton, zero_add, h𝒟₀_one]
      exact hr1
    have hfull₀ : optFullUtility ℐ₀ f₀ p₀ = 1 := by
      rw [optFullUtility_def, optCondPolicy_def, AdaptivePolicy.expectedUtility_ofDet]
      simp [f₀, p₀]
    have hsamp₀ : expectedSampleOptUtility ℐ₀ f₀ p₀ 𝒟₀ = 1 := by
      rw [expectedSampleOptUtility_def, huniv_T, Finset.sum_insert (by decide),
        Finset.sum_singleton, h1_eq]
      simp [𝒟₀, PMF.pure_apply, optCondPolicy_def, AdaptivePolicy.expectedUtility_ofDet, f₀, p₀]
    refine ⟨1, 1, 1, ℐ₀, f₀, p₀, 𝒟₀, hℐ₀, hf₀, ?_, h𝒟₀, ?_, ?_⟩
    · rw [hempty₀]; exact zero_le_one
    · rw [hsamp₀]; exact zero_lt_one
    · rw [hfull₀, hsamp₀, div_one]
  · rintro g ⟨n, m, ℐ, f, p, 𝒟, hℐ, hf, hf0, h𝒟, hsamp_pos, rfl⟩
    exact cor1_sampling_ratio_le hℐ hf hf0 hr0 hr1 h𝒟 hsamp_pos

/-- **Corollary `cor:2` (Multiplicative Approximation Guarantee)**: if `f` is policywise
submodular w.r.t. `p` and `(V, ℐ)`, `𝒟` has minimum marginal rate `r ∈ [0, 1]`, and for each `T`
there exists an `α`-approximate `ℐ^T_∅`-restricted policy `π^α_T` (`α ≥ 0`), then
`α ((1 - r) f(\emptyset) + r f_{\mathrm{avg}}(\pi^*_V)) \le
\mathbb{E}_{T \sim \mathcal{D}}[f_{\mathrm{avg}}(\pi^\alpha_T)]`. -/
theorem cor2_approx_mul_le {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} (hf : IsPolicywiseSubmodular f p ℐ)
    {𝒟 : PMF (Finset V)} {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα : 0 ≤ α)
    (h𝒟 : HasMinSamplingRate 𝒟 r)
    (happrox : ∀ T : Finset V, ∃ πT : AdaptivePolicy V O,
      IsRestrictedPolicy ℐ T ∅ p πT ∧
      α * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p ≤
        πT.expectedUtility f p) :
    ∃ πApprox : Finset V → AdaptivePolicy V O,
      (∀ T : Finset V, IsRestrictedPolicy ℐ T ∅ p (πApprox T)) ∧
      α * ((1 - r) * emptyExpected f p + r * optFullUtility ℐ f p) ≤
        ∑ T : Finset V, (𝒟 T).toReal * (πApprox T).expectedUtility f p := by
  choose πApprox hfeas hval using happrox
  refine ⟨πApprox, hfeas, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left
    (thm1_expectedSampleOptUtility_ge_of_minRate hℐ hf hr0 hr1 h𝒟) hα
  refine h1.trans ?_
  rw [expectedSampleOptUtility_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  calc
    α * ((𝒟 T).toReal * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p)
      = (𝒟 T).toReal *
          (α * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p) := by ring
    _ ≤ (𝒟 T).toReal * (πApprox T).expectedUtility f p :=
        mul_le_mul_of_nonneg_left (hval T) ENNReal.toReal_nonneg

/-- **Corollary `cor:2` (Repaired Ratio Bound)**: assuming `0 ≤ f(\emptyset)` (omitted in
`arXiv:2104.01750v5` Corollary `cor:2`), any family `π^α_T` of `α`-approximate
`ℐ^T_∅`-restricted policies (`α > 0`, `0 < r ≤ 1`) satisfies
`f_{\mathrm{avg}}(\pi^*_V) / \mathbb{E}_{T \sim \mathcal{D}}[f_{\mathrm{avg}}(\pi^\alpha_T)] \le
1 / (\alpha r)`. -/
theorem cor2_approx_sampling_ratio_le {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} (hf : IsPolicywiseSubmodular f p ℐ)
    (hf0 : 0 ≤ emptyExpected f p) {𝒟 : PMF (Finset V)} {r α : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hα : 0 < α) (h𝒟 : HasMinSamplingRate 𝒟 r)
    (πApprox : Finset V → AdaptivePolicy V O)
    (happrox : ∀ T : Finset V,
      α * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p ≤
        (πApprox T).expectedUtility f p)
    (hpos : 0 < ∑ T : Finset V, (𝒟 T).toReal * (πApprox T).expectedUtility f p) :
    optFullUtility ℐ f p /
        (∑ T : Finset V, (𝒟 T).toReal * (πApprox T).expectedUtility f p) ≤
      1 / (α * r) := by
  have h1 := mul_le_mul_of_nonneg_left
    (thm1_expectedSampleOptUtility_ge_of_minRate hℐ hf hr0.le hr1 h𝒟) hα.le
  have h2 : 0 ≤ (1 - r) * emptyExpected f p := mul_nonneg (sub_nonneg.mpr hr1) hf0
  have h3 : α * r * optFullUtility ℐ f p ≤
      ∑ T : Finset V, (𝒟 T).toReal * (πApprox T).expectedUtility f p := by
    calc
      α * r * optFullUtility ℐ f p ≤
          α * ((1 - r) * emptyExpected f p + r * optFullUtility ℐ f p) := by nlinarith
      _ ≤ α * expectedSampleOptUtility ℐ f p 𝒟 := h1
      _ = ∑ T : Finset V, (𝒟 T).toReal *
            (α * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p) := by
          rw [expectedSampleOptUtility_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ ↦ by ring
      _ ≤ ∑ T : Finset V, (𝒟 T).toReal * (πApprox T).expectedUtility f p :=
          Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left (happrox T) ENNReal.toReal_nonneg
  rw [div_le_div_iff₀ hpos (mul_pos hα hr0), one_mul, mul_comm]
  exact h3

/-- **Erratum Counterexample for Corollary `cor:2`**: without `0 ≤ f(\emptyset)`, Corollary `cor:2`
fails even on a single-item deterministic policywise submodular instance (`f(\emptyset) = -1`,
`f(\{0\}) = 3`, `r = 1 / 2`, `α = 1`, `π^α_T = \pi^*_T`), where
`f_{\mathrm{avg}}(\pi^*_V) / \mathbb{E}_T[f_{\mathrm{avg}}(\pi^1_T)] = 3 > 2 = 1 / (1 \cdot 1/2)`.
-/
theorem cor2_counterexample_without_emptyExpected_nonneg :
    ∃ (ℐ : Set (Finset (Fin 1))) (f : Finset (Fin 1) → (Fin 1 → Fin 1) → ℝ)
      (p : PMF (Fin 1 → Fin 1)) (𝒟 : PMF (Finset (Fin 1)))
      (πApprox : Finset (Fin 1) → AdaptivePolicy (Fin 1) (Fin 1)),
      let r : ℝ := 1 / 2
      let α : ℝ := 1
      IsHereditaryFamily ℐ ∧
      IsPolicywiseSubmodular f p ℐ ∧
      HasMinSamplingRate 𝒟 r ∧
      (∀ T : Finset (Fin 1), IsRestrictedPolicy ℐ T ∅ p (πApprox T) ∧
        α * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p ≤
          (πApprox T).expectedUtility f p) ∧
      emptyExpected f p < 0 ∧
      0 < ∑ T : Finset (Fin 1), (𝒟 T).toReal * (πApprox T).expectedUtility f p ∧
      1 / (α * r) <
        optFullUtility ℐ f p /
          (∑ T : Finset (Fin 1), (𝒟 T).toReal * (πApprox T).expectedUtility f p) := by
  let ℐ : Set (Finset (Fin 1)) := Set.univ
  let f : Finset (Fin 1) → (Fin 1 → Fin 1) → ℝ := fun S _ ↦ if (0 : Fin 1) ∈ S then 3 else -1
  let p : PMF (Fin 1 → Fin 1) := PMF.pure (fun _ ↦ 0)
  let 𝒟 : PMF (Finset (Fin 1)) :=
    PMF.ofFintype (fun T : Finset (Fin 1) ↦ ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
      have hcard : Fintype.card (Finset (Fin 1)) = 2 := by decide
      rw [Finset.sum_const, Finset.card_univ, hcard, two_nsmul]
      norm_cast
      norm_num)
  let πApprox : Finset (Fin 1) → AdaptivePolicy (Fin 1) (Fin 1) :=
    fun T ↦ optCondPolicy (restrictIndep ℐ T ∅) f p ⊥
  have hℐ : IsHereditaryFamily ℐ := ⟨trivial, fun _ _ _ _ ↦ trivial⟩
  have hf : IsPolicywiseSubmodular f p ℐ := by
    intro ψa ψb hle _ _ R hdisj
    by_cases h0b : (0 : Fin 1) ∈ ψb.dom
    · have hR0 : (0 : Fin 1) ∉ R := Finset.disjoint_right.mp hdisj h0b
      have hfam : restrictIndep ℐ R ψb.dom = {∅} := by
        ext A
        simp only [mem_restrictIndep_iff, ℐ, Set.mem_univ, true_and, Set.mem_singleton_iff]
        constructor
        · intro hAR
          ext x
          fin_cases x
          simp only [Finset.notMem_empty, iff_false]
          exact fun hx ↦ hR0 (hAR hx)
        · rintro rfl
          exact Finset.empty_subset R
      have h0_mem : ∅ ∈ restrictIndep ℐ R ψb.dom := by rw [hfam]; exact Set.mem_singleton ∅
      have hsub_a : (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa).IsFeasiblePolicy
          (restrictIndep ℐ R ψb.dom) p := optCondPolicy_isFeasible h0_mem f p ψa
      have hsub_b : (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb).IsFeasiblePolicy
          (restrictIndep ℐ R ψb.dom) p := optCondPolicy_isFeasible h0_mem f p ψb
      have ha_eq : condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa) ψa =
          0 := by
        rw [condPolicyMarginal_def, div_eq_zero_iff]
        left
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hd : d ∈ (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa).law.support
        · have hsel : d.selectedSet (fun _ ↦ 0) = ∅ := by
            have hm := hsub_a d hd (fun _ ↦ 0) (by simp [p])
            rwa [hfam, Set.mem_singleton_iff] at hm
          have huniv_phi : ∀ φ : Fin 1 → Fin 1, φ = fun _ ↦ 0 := fun φ ↦ by
            ext x; fin_cases x; simp
          have hsum0 : (∑ φ : Fin 1 → Fin 1, if ψa.ConsistentWith φ then
              (p φ).toReal * (f (ψa.dom ∪ d.selectedSet φ) φ - f ψa.dom φ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun φ _ ↦ ?_
            rw [huniv_phi φ, hsel, Finset.union_empty, sub_self, mul_zero, ite_self]
          rw [hsum0, mul_zero]
        · have hz : (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa).law d = 0 := by
            rwa [PMF.mem_support_iff, not_not] at hd
          simp [hz]
      have hb_eq : condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb) ψb =
          0 := by
        rw [condPolicyMarginal_def, div_eq_zero_iff]
        left
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hd : d ∈ (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb).law.support
        · have hsel : d.selectedSet (fun _ ↦ 0) = ∅ := by
            have hm := hsub_b d hd (fun _ ↦ 0) (by simp [p])
            rwa [hfam, Set.mem_singleton_iff] at hm
          have huniv_phi : ∀ φ : Fin 1 → Fin 1, φ = fun _ ↦ 0 := fun φ ↦ by
            ext x; fin_cases x; simp
          have hsum0 : (∑ φ : Fin 1 → Fin 1, if ψb.ConsistentWith φ then
              (p φ).toReal * (f (ψb.dom ∪ d.selectedSet φ) φ - f ψb.dom φ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun φ _ ↦ ?_
            rw [huniv_phi φ, hsel, Finset.union_empty, sub_self, mul_zero, ite_self]
          rw [hsum0, mul_zero]
        · have hz : (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb).law d = 0 := by
            rwa [PMF.mem_support_iff, not_not] at hd
          simp [hz]
      rw [ha_eq, hb_eq]
    · have hdom_b : ψb.dom = ∅ := by
        ext x; fin_cases x; simp [h0b]
      have hdom_a : ψa.dom = ∅ := Finset.subset_empty.mp (hdom_b ▸ PartialRealization.dom_mono hle)
      have hψb_bot : ψb = ⊥ :=
        (PartialRealization.eq_of_le_of_dom_subset bot_le (by simp [hdom_b])).symm
      have hψa_bot : ψa = ⊥ :=
        (PartialRealization.eq_of_le_of_dom_subset bot_le (by simp [hdom_a])).symm
      subst hψa_bot hψb_bot
      exact le_rfl
  have huniv_T : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h𝒟_toReal : ∀ T : Finset (Fin 1), (𝒟 T).toReal = 1 / 2 := fun T ↦ by
    simp [𝒟, PMF.ofFintype_apply]
  have h𝒟 : HasMinSamplingRate 𝒟 (1 / 2) := by
    intro e
    fin_cases e
    rw [huniv_T, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [h𝒟_toReal]
  have hempty : emptyExpected f p = -1 := by
    rw [emptyExpected_def]
    have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
    rw [huniv_phi, Finset.sum_singleton]
    simp [f, p]
  have hfull : optFullUtility ℐ f p = 3 := by
    rw [optFullUtility_def]
    refine le_antisymm ?_ ?_
    · rw [optCondPolicy_def, AdaptivePolicy.expectedUtility_ofDet]
      have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
      rw [huniv_phi, Finset.sum_singleton]
      simp only [p, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, f]
      split_ifs <;> norm_num
    · have hsing : (AdaptivePolicy.singleton (0 : Fin 1)).IsFeasiblePolicy
          (restrictIndep ℐ Finset.univ ∅) p := by
        intro d hd φ _
        have hsing_eq : (AdaptivePolicy.singleton (0 : Fin 1) : AdaptivePolicy (Fin 1) (Fin 1)) =
            AdaptivePolicy.ofDet (DetPolicy.singleton 0) := rfl
        rw [hsing_eq, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
        subst hd
        simp [ℐ]
      have hle := expectedUtility_le_optCondPolicy_bot
        (by simp [ℐ] : ∅ ∈ restrictIndep ℐ Finset.univ ∅) f p hsing
      rw [AdaptivePolicy.expectedUtility_singleton, singletonExpected_def] at hle
      have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
      rw [huniv_phi, Finset.sum_singleton] at hle
      simpa [f, p] using hle
  have hT_empty : (optCondPolicy (restrictIndep ℐ ∅ ∅) f p ⊥).expectedUtility f p = -1 := by
    rw [optCondPolicy_def, AdaptivePolicy.expectedUtility_ofDet]
    have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
    rw [huniv_phi, Finset.sum_singleton]
    have hfeas := optCondPolicy_isFeasible (by simp [ℐ] : ∅ ∈ restrictIndep ℐ ∅ ∅) f p ⊥
    have hsel : (optCondDetPolicy (restrictIndep ℐ ∅ ∅) f p ⊥).selectedSet (fun _ ↦ 0) = ∅ := by
      have hm := hfeas _ (by
        rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff])
        (fun _ ↦ 0) (by simp [p])
      exact Finset.subset_empty.mp (mem_restrictIndep_iff.mp hm).2
    simp [p, hsel, f]
  have hT_full : (optCondPolicy (restrictIndep ℐ {0} ∅) f p ⊥).expectedUtility f p = 3 := by
    have heq_fam : restrictIndep ℐ ({0} : Finset (Fin 1)) ∅ = restrictIndep ℐ Finset.univ ∅ := by
      congr 1
    rw [heq_fam, ← optFullUtility_def, hfull]
  have hsamp : (∑ T : Finset (Fin 1), (𝒟 T).toReal * (πApprox T).expectedUtility f p) = 1 := by
    dsimp only [πApprox]
    rw [huniv_T, Finset.sum_insert (by decide), Finset.sum_singleton, h𝒟_toReal, h𝒟_toReal,
      hT_empty, hT_full]
    norm_num
  refine ⟨ℐ, f, p, 𝒟, πApprox, hℐ, hf, h𝒟, fun T ↦ ?_, ?_, ?_, ?_⟩
  · refine ⟨optCondPolicy_isFeasible (by simp [ℐ]) f p ⊥, ?_⟩
    dsimp only [πApprox]
    rw [one_mul]
  · rw [hempty]; norm_num
  · rw [hsamp]; norm_num
  · rw [hfull, hsamp]; norm_num

end Corollaries

/-! ### Section 4.2 lower bound and Theorem `thm:main` -/

section TightnessAndMainTheorem

/-- Single-item lower-bound utility function (`sec:2`): `f(S, φ) = 1` if `0 ∈ S` and `0`
otherwise. -/
noncomputable def lowerBoundFun (S : Finset (Fin 1)) (_φ : Fin 1 → Fin 1) : ℝ :=
  if (0 : Fin 1) ∈ S then 1 else 0

/-- Deterministic single-state prior for the Section 4.2 lower-bound instance. -/
noncomputable def lowerBoundPrior : PMF (Fin 1 → Fin 1) :=
  PMF.pure (fun _ ↦ 0)

/-- Single-item Bernoulli sampling distribution `𝒟` on `Finset (Fin 1)` selecting `{0}` with
probability `r ∈ [0, 1]` and `∅` with probability `1 - r`. -/
noncomputable def lowerBoundSamplePMF (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    PMF (Finset (Fin 1)) :=
  PMF.ofFintype
    (fun T : Finset (Fin 1) ↦ ENNReal.ofReal (if (0 : Fin 1) ∈ T then r else 1 - r))
    (by
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
      rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ ↦ by
        split_ifs
        · exact hr0
        · exact sub_nonneg.mpr hr1), huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton_self]
      have h1 : (1 - r) + r = 1 := by ring
      rw [h1, ENNReal.ofReal_one])

/-- **Section 4.2 Lower Bound**: for every `0 < r ≤ 1`, the sampling gap at minimum rate `r` is
at least `1 / r`. -/
theorem inv_le_samplingGap {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 / r ≤ samplingGap r := by
  let ℐ : Set (Finset (Fin 1)) := Set.univ
  let 𝒟 := lowerBoundSamplePMF r hr0.le hr1
  have hℐ : IsHereditaryFamily ℐ := ⟨trivial, fun _ _ _ _ ↦ trivial⟩
  have hf : IsPolicywiseSubmodular lowerBoundFun lowerBoundPrior ℐ := by
    intro ψa ψb hle _ _ R hdisj
    by_cases h0b : (0 : Fin 1) ∈ ψb.dom
    · have hR0 : (0 : Fin 1) ∉ R := Finset.disjoint_right.mp hdisj h0b
      have hfam : restrictIndep ℐ R ψb.dom = {∅} := by
        ext A
        simp only [mem_restrictIndep_iff, ℐ, Set.mem_univ, true_and, Set.mem_singleton_iff]
        constructor
        · intro hAR
          ext x; fin_cases x
          simp only [Finset.notMem_empty, iff_false]
          exact fun hx ↦ hR0 (hAR hx)
        · rintro rfl; exact Finset.empty_subset R
      have h0_mem : ∅ ∈ restrictIndep ℐ R ψb.dom := by rw [hfam]; exact Set.mem_singleton ∅
      have hzero : ∀ ψ : PartialRealization (Fin 1) (Fin 1),
          condPolicyMarginal lowerBoundFun lowerBoundPrior
            (optCondPolicy (restrictIndep ℐ R ψb.dom) lowerBoundFun lowerBoundPrior ψ) ψ = 0 := by
        intro ψ
        rw [condPolicyMarginal_def, div_eq_zero_iff]
        left
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hd : d ∈
            (optCondPolicy (restrictIndep ℐ R ψb.dom) lowerBoundFun lowerBoundPrior ψ).law.support
        · have hsel : d.selectedSet (fun _ ↦ 0) = ∅ := by
            have hm := optCondPolicy_isFeasible h0_mem lowerBoundFun lowerBoundPrior ψ d hd
              (fun _ ↦ 0) (by simp [lowerBoundPrior])
            rwa [hfam, Set.mem_singleton_iff] at hm
          have huniv_phi : ∀ φ : Fin 1 → Fin 1, φ = fun _ ↦ 0 := fun φ ↦ by
            ext x; fin_cases x; simp
          have hsum0 : (∑ φ : Fin 1 → Fin 1, if ψ.ConsistentWith φ then
              (lowerBoundPrior φ).toReal *
                (lowerBoundFun (ψ.dom ∪ d.selectedSet φ) φ - lowerBoundFun ψ.dom φ) else 0) =
              0 := by
            refine Finset.sum_eq_zero fun φ _ ↦ ?_
            rw [huniv_phi φ, hsel, Finset.union_empty, sub_self, mul_zero, ite_self]
          rw [hsum0, mul_zero]
        · have hz :
              (optCondPolicy (restrictIndep ℐ R ψb.dom) lowerBoundFun lowerBoundPrior ψ).law d =
                0 := by
            rwa [PMF.mem_support_iff, not_not] at hd
          simp [hz]
      rw [hzero ψb, hzero ψa]
    · have hdom_b : ψb.dom = ∅ := by ext x; fin_cases x; simp [h0b]
      have hdom_a : ψa.dom = ∅ := Finset.subset_empty.mp (hdom_b ▸ PartialRealization.dom_mono hle)
      have hψb_bot : ψb = ⊥ :=
        (PartialRealization.eq_of_le_of_dom_subset bot_le (by simp [hdom_b])).symm
      have hψa_bot : ψa = ⊥ :=
        (PartialRealization.eq_of_le_of_dom_subset bot_le (by simp [hdom_a])).symm
      subst hψa_bot hψb_bot
      exact le_rfl
  have hempty : emptyExpected lowerBoundFun lowerBoundPrior = 0 := by
    rw [emptyExpected_def]
    simp [lowerBoundFun]
  have huniv_T : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h𝒟_toReal : ∀ T : Finset (Fin 1),
      (𝒟 T).toReal = if (0 : Fin 1) ∈ T then r else 1 - r := fun T ↦ by
    dsimp only [𝒟, lowerBoundSamplePMF]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
    split_ifs
    · exact hr0.le
    · exact sub_nonneg.mpr hr1
  have h𝒟 : HasMinSamplingRate 𝒟 r := by
    intro e
    fin_cases e
    rw [huniv_T, Finset.sum_insert (by decide), Finset.sum_singleton, h𝒟_toReal, h𝒟_toReal]
    simp
  have hfull : optFullUtility ℐ lowerBoundFun lowerBoundPrior = 1 := by
    rw [optFullUtility_def]
    refine le_antisymm ?_ ?_
    · rw [optCondPolicy_def, AdaptivePolicy.expectedUtility_ofDet]
      have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
      rw [huniv_phi, Finset.sum_singleton]
      simp only [lowerBoundPrior, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
        lowerBoundFun]
      by_cases hmem : (0 : Fin 1) ∈
          (optCondDetPolicy (restrictIndep ℐ {0} ∅) lowerBoundFun
            (PMF.pure fun _ ↦ 0) ⊥).selectedSet (fun _ ↦ 0) <;> simp [hmem]
    · have hsing : (AdaptivePolicy.singleton (0 : Fin 1)).IsFeasiblePolicy
          (restrictIndep ℐ Finset.univ ∅) lowerBoundPrior := by
        intro d hd φ _
        have hsing_eq : (AdaptivePolicy.singleton (0 : Fin 1) : AdaptivePolicy (Fin 1) (Fin 1)) =
            AdaptivePolicy.ofDet (DetPolicy.singleton 0) := rfl
        rw [hsing_eq, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
        subst hd
        simp [ℐ]
      have hle := expectedUtility_le_optCondPolicy_bot
        (by simp [ℐ] : ∅ ∈ restrictIndep ℐ Finset.univ ∅) lowerBoundFun lowerBoundPrior hsing
      rw [AdaptivePolicy.expectedUtility_singleton, singletonExpected_def] at hle
      have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
      rw [huniv_phi, Finset.sum_singleton] at hle
      simpa [lowerBoundFun, lowerBoundPrior] using hle
  have hT_empty :
      (optCondPolicy (restrictIndep ℐ ∅ ∅) lowerBoundFun lowerBoundPrior ⊥).expectedUtility
        lowerBoundFun lowerBoundPrior = 0 := by
    rw [optCondPolicy_def, AdaptivePolicy.expectedUtility_ofDet]
    have huniv_phi : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by decide
    rw [huniv_phi, Finset.sum_singleton]
    have hfeas := optCondPolicy_isFeasible (by simp [ℐ] : ∅ ∈ restrictIndep ℐ ∅ ∅)
      lowerBoundFun lowerBoundPrior ⊥
    have hsel : (optCondDetPolicy (restrictIndep ℐ ∅ ∅) lowerBoundFun lowerBoundPrior ⊥).selectedSet
        (fun _ ↦ 0) = ∅ := by
      have hm := hfeas _ (by
        rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff])
        (fun _ ↦ 0) (by simp [lowerBoundPrior])
      exact Finset.subset_empty.mp (mem_restrictIndep_iff.mp hm).2
    rw [hsel]
    simp [lowerBoundPrior, lowerBoundFun]
  have hT_full :
      (optCondPolicy (restrictIndep ℐ {0} ∅) lowerBoundFun lowerBoundPrior ⊥).expectedUtility
        lowerBoundFun lowerBoundPrior = 1 := by
    have heq_fam : restrictIndep ℐ ({0} : Finset (Fin 1)) ∅ = restrictIndep ℐ Finset.univ ∅ := by
      congr 1
    rw [heq_fam, ← optFullUtility_def, hfull]
  have hsamp : expectedSampleOptUtility ℐ lowerBoundFun lowerBoundPrior 𝒟 = r := by
    rw [expectedSampleOptUtility_def, huniv_T, Finset.sum_insert (by decide), Finset.sum_singleton,
      h𝒟_toReal, h𝒟_toReal, hT_empty, hT_full]
    simp
  rw [samplingGap_def]
  refine le_csSup ?_ ?_
  · refine ⟨1 / r, ?_⟩
    rintro g ⟨n, m, ℐ', f', p', 𝒟', hℐ', hf', hf0', h𝒟', hsamp_pos', rfl⟩
    exact cor1_sampling_ratio_le hℐ' hf' hf0' hr0 hr1 h𝒟' hsamp_pos'
  · refine ⟨1, 1, ℐ, lowerBoundFun, lowerBoundPrior, 𝒟, hℐ, hf, ?_, h𝒟, ?_, ?_⟩
    · rw [hempty]
    · rw [hsamp]; exact hr0
    · rw [hfull, hsamp]

/-- **Theorem `thm:main` (Optimal Sampling Gap)**: for every minimum sampling rate `r ∈ (0, 1]`,
the worst-case sampling gap for maximizing a policywise submodular function over independence
systems is exactly `1 / r`. -/
theorem thm_main_samplingGap_eq_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    samplingGap r = 1 / r :=
  le_antisymm (samplingGap_le_inv hr0 hr1) (inv_le_samplingGap hr0 hr1)

end TightnessAndMainTheorem

end Papers.arxiv_2104_01750
