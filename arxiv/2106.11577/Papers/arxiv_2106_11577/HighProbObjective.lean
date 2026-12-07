module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Zhang, Yule Zhang, Jia Wu, Xiantao
   Xiao, "Solving Stochastic Optimization with Expectation Constraints Efficiently by a
   Stochastic Augmented Lagrangian-Type Algorithm", arXiv:2106.11577v3,
   https://arxiv.org/abs/2106.11577. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11577.BasicProperties
public import PaperLib.Probability.Martingale.LightTailDrift

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp

/-!
# High-Probability Objective Convergence Rate for SLPMM

Light-tail martingale-difference concentration bounds for the stochastic objective, supermartingale
bad-event Azuma concentration for the cumulative dual-constraint inner-product process, and the
high-probability objective suboptimality rate for the Cesàro-averaged SLPMM iterate for Liwei
Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao, *Solving Stochastic Optimization with Expectation
Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm*
(`arXiv:2106.11577v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11577.measureReal_avg_fObj_sub_F_ge_le_exp`,
  `Papers.arxiv_2106_11577.measureReal_avg_F_sub_fObj_ge_le_exp`: light-tail empirical objective
  concentration along the SLPMM iterates and at a fixed point `z ∈ C`.
* `Papers.arxiv_2106_11577.dualInnerProcess`,
  `Papers.arxiv_2106_11577.supermartingale_dualInnerProcess`,
  `Papers.arxiv_2106_11577.measureReal_dualInnerProcess_ge_le`: cumulative dual-constraint
  inner-product supermartingale and bad-event concentration bound.
* `Papers.arxiv_2106_11577.high_prob_objective_rate`: `O((log K)^{3/2} / √K)` high-probability
  objective suboptimality rate for `1 ≤ K` and `0 ≤ ρ`.

## Source correspondence

* Section 4 (``, ``, ``):
  `measureReal_avg_fObj_sub_F_ge_le_exp`, `measureReal_avg_F_sub_fObj_ge_le_exp`.
* Section 4, Lemma 9 (``) and Lemma 10 (``):
  `MeasureTheory.Supermartingale.measureReal_ge_le_exp_add_sum_bad`, `dualInnerProcess`,
  `supermartingale_dualInnerProcess`, `measureReal_dualInnerProcess_ge_le` (generalized from
  `1 ≤ t` to all `t : ℕ`).
* Section 4, Theorem 3 (``): `high_prob_objective_rate` (using consistent
  light-tail scale `σo` for the typographical `σ_0` in Theorem 3).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

namespace Papers.arxiv_2106_11577

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Light-tail objective concentration bounds -/

section LightTailObjective

variable {n p : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]

private lemma isProbabilityMeasure_of_ident {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} {ξ0 : Ω → Ξ} (hξ0 : Measurable ξ0) (hident0 : Measure.map ξ0 P = Pξ) :
    IsProbabilityMeasure Pξ := by
  refine ⟨?_⟩
  rw [← hident0, Measure.map_apply hξ0 MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma abs_le_mul_exp_sq_div {σo : ℝ} (hσo : 0 < σo) (u : ℝ) :
    |u| ≤ σo * Real.exp (u ^ 2 / σo ^ 2) := by
  set t : ℝ := u / σo
  have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have ht2 : 1 + t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
  have habs : |u| = σo * |t| := by
    dsimp only [t]
    rw [abs_div, abs_of_pos hσo]
    field_simp [hσo.ne']
  have hsq : t ^ 2 = u ^ 2 / σo ^ 2 := by dsimp only [t]; rw [div_pow]
  rw [habs, ← hsq]
  exact mul_le_mul_of_nonneg_left (ht1.trans ht2) hσo.le

private lemma integrable_F_of_lightTail {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {C : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    (hF_meas : Measurable (Function.uncurry F)) {σo : ℝ} (hσo : 0 < σo)
    (hF_exp : ∀ x ∈ C,
      Integrable (fun z ↦ Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2)) Pξ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    Integrable (F x) Pξ := by
  have hFx_meas : Measurable (F x) := hF_meas.comp (measurable_const.prodMk measurable_id)
  have hsub_int : Integrable (fun z ↦ F x z - fObj Pξ F x) Pξ := by
    refine ((hF_exp x hx).const_mul σo).mono'
      (hFx_meas.sub measurable_const).stronglyMeasurable.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_mul_exp_sq_div hσo (F x z - fObj Pξ F x)
  have heq : F x = (fun z ↦ F x z - fObj Pξ F x) + fun _ ↦ fObj Pξ F x := by
    ext z; simp
  rw [heq]
  exact hsub_int.add (integrable_const _)

private lemma measureReal_avg_signed_F_sub_fObj_ge_le_exp
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σo : ℝ} (hσo : 0 < σo)
    (hF_exp : ∀ x ∈ C,
      Integrable (fun z ↦ Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2)) Pξ)
    (hF_lt : ∀ x ∈ C,
      ∫ z, Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2) ∂Pξ ≤ Real.exp 1)
    {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : ∀ k < K, Measurable[prefixFiltration ξ hξ k] (X k))
    (hX_mem : ∀ k < K, ∀ ω, X k ω ∈ C)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    P.real {ω | ρ * σo / Real.sqrt (K : ℝ) ≤
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, sgn * (F (X k ω) (ξ k ω) - fObj Pξ F (X k ω))} ≤
      Real.exp (-ρ ^ 2 / 3) := by
  let ℱ := prefixFiltration ξ hξ
  have hPξ_prob : IsProbabilityMeasure Pξ :=
    isProbabilityMeasure_of_ident (hξ 0) (hξ_ident 0)
  have hf_meas : Measurable (fObj Pξ F) := (stronglyMeasurable_fObj hF_meas).measurable
  have hsgn_abs : |sgn| = 1 := by
    have : |sgn| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsgn, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg sgn) zero_le_one).mp this
  let dPair : ↥C × Ξ → ℝ := fun q ↦ sgn * (F q.1.1 q.2 - fObj Pξ F q.1.1)
  let hPair : ↥C × Ξ → ℝ := fun q ↦ Real.exp ((F q.1.1 q.2 - fObj Pξ F q.1.1) ^ 2 / σo ^ 2)
  have hq1_meas : Measurable (fun q : ↥C × Ξ ↦ q.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hdiff_meas : Measurable (fun q : ↥C × Ξ ↦ F q.1.1 q.2 - fObj Pξ F q.1.1) :=
    (hF_meas.comp (hq1_meas.prodMk measurable_snd)).sub (hf_meas.comp hq1_meas)
  have hdPair_sm : StronglyMeasurable dPair :=
    (measurable_const.mul hdiff_meas).stronglyMeasurable
  have hhPair_sm : StronglyMeasurable hPair :=
    (Real.continuous_exp.measurable.comp
      ((hdiff_meas.pow_const 2).div_const (σo ^ 2))).stronglyMeasurable
  let D : ℕ → Ω → ℝ := fun k ω ↦ sgn * (F (X k ω) (ξ k ω) - fObj Pξ F (X k ω))
  have hkey : ∀ k < K,
      StronglyMeasurable[ℱ (k + 1)] (D k) ∧
      Integrable (D k) P ∧
      P[D k | ℱ k] =ᵐ[P] 0 ∧
      Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σo ^ 2)) P ∧
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σo ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1 := by
    intro k hk
    let Xk : Ω → ↥C := fun ω ↦ ⟨X k ω, hX_mem k hk ω⟩
    have hXk_meas : Measurable[ℱ k] Xk := (hX_meas k hk).subtype_mk
    have hXk_amb : Measurable Xk := hXk_meas.mono (ℱ.le k) le_rfl
    have hξk_succ : Measurable[ℱ (k + 1)] (ξ k) := measurable_prefixFiltration_succ ξ hξ k
    have hDk_meas : StronglyMeasurable[ℱ (k + 1)] (D k) := by
      have hm : Measurable[ℱ (k + 1)] (fun ω ↦ dPair (Xk ω, ξ k ω)) :=
        hdPair_sm.measurable.comp
          ((hXk_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk hξk_succ)
      exact hm.stronglyMeasurable
    have hindep : Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P :=
      (hξ_indep.indep_prefixFiltration hξ k).symm
    have hprod_map : P.map (fun ω ↦ (Xk ω, ξ k ω)) = (P.map Xk).prod Pξ := by
      have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le k)
        hXk_meas (hξ k) hindep MeasurableSet.univ
      simpa [Measure.restrict_univ, hξ_ident k] using h
    have hPXk_prob : IsProbabilityMeasure (P.map Xk) :=
      isProbabilityMeasure_of_ident hXk_amb rfl
    have hhPair_prod_int : Integrable hPair ((P.map Xk).prod Pξ) := by
      refine ⟨hhPair_sm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have henorm : (fun q : ↥C × Ξ ↦ ‖hPair q‖ₑ) = fun q ↦ ENNReal.ofReal (hPair q) := by
        ext q
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
      rw [henorm, lintegral_prod _ hhPair_sm.measurable.ennreal_ofReal.aemeasurable]
      have hinner : ∀ u : ↥C,
          ∫⁻ z, ENNReal.ofReal (hPair (u, z)) ∂Pξ ≤ ENNReal.ofReal (Real.exp 1) := fun u ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hF_exp u.1 u.2)
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hF_lt u.1 u.2)
      calc ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hPair (u, z)) ∂Pξ ∂(P.map Xk)
          ≤ ∫⁻ _ : ↥C, ENNReal.ofReal (Real.exp 1) ∂(P.map Xk) := lintegral_mono hinner
        _ = ENNReal.ofReal (Real.exp 1) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hh_int : Integrable (fun ω ↦ hPair (Xk ω, ξ k ω)) P := by
      rw [← hprod_map, integrable_map_measure hhPair_sm.aestronglyMeasurable
        (hXk_amb.prodMk (hξ k)).aemeasurable] at hhPair_prod_int
      exact hhPair_prod_int
    have hD_sq_eq : (fun ω ↦ Real.exp (D k ω ^ 2 / σo ^ 2)) = fun ω ↦ hPair (Xk ω, ξ k ω) := by
      ext ω
      dsimp only [D, hPair, Xk]
      rw [mul_pow, hsgn, one_mul]
    have hDk_int : Integrable (D k) P := by
      refine (hh_int.const_mul σo).mono' (hDk_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [D, hPair, Xk]
        rw [Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul]
        exact abs_le_mul_exp_sq_div hσo _
    have hce_D := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) hXk_meas (hξ k) hindep hdPair_sm hDk_int
    have hDk_zero : P[D k | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [hce_D] with ω hω
      change P[fun ω' ↦ dPair (Xk ω', ξ k ω') | ℱ k] ω = 0
      rw [hω, hξ_ident k]
      dsimp only [dPair, Xk]
      have hintF := integrable_F_of_lightTail hF_meas hσo hF_exp (hX_mem k hk ω)
      rw [integral_const_mul, integral_sub hintF (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← fObj_def, sub_self, mul_zero]
    have hce_exp := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) hXk_meas (hξ k) hindep hhPair_sm hh_int
    have hDk_lt : P[fun ω ↦ Real.exp (D k ω ^ 2 / σo ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1 := by
      rw [hD_sq_eq]
      filter_upwards [hce_exp] with ω hω
      rw [hω, hξ_ident k]
      exact hF_lt (X k ω) (hX_mem k hk ω)
    exact ⟨hDk_meas, hDk_int, hDk_zero, hD_sq_eq ▸ hh_int, hDk_lt⟩
  exact measureReal_inv_mul_sum_range_ge_le_exp_of_lightTail K hK hσo hρ
    (fun k hk ↦ (hkey k hk).1) (fun k hk ↦ (hkey k hk).2.1)
    (fun k hk ↦ (hkey k hk).2.2.1) (fun k hk ↦ (hkey k hk).2.2.2.1)
    (fun k hk ↦ (hkey k hk).2.2.2.2)

/-- High-probability light-tail concentration bound for the empirical objective gap along the
SLPMM primal iterates `x^k`. -/
theorem measureReal_avg_fObj_sub_F_ge_le_exp
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hF_meas : Measurable (Function.uncurry F))
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σo : ℝ} (hσo : 0 < σo)
    (hF_exp : ∀ x ∈ C,
      Integrable (fun z ↦ Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2)) Pξ)
    (hF_lt : ∀ x ∈ C,
      ∫ z, Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2) ∂Pξ ≤ Real.exp 1)
    {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.real {ω | ρ * σo / Real.sqrt (K : ℝ) ≤
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
            fObj Pξ F (slpmmPrimal C G v0 v σ α x0 ξ k ω) -
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
            F (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω)} ≤
      Real.exp (-ρ ^ 2 / 3) := by
  have h := measureReal_avg_signed_F_sub_fObj_ge_le_exp (P := P) (Pξ := Pξ) (C := C)
    hF_meas hξ hξ_indep hξ_ident hσo hF_exp hF_lt hK hρ
    (X := slpmmPrimal C G v0 v σ α x0 ξ)
    (fun k _ ↦ (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
      hσ hα x0 hξ k).fst)
    (fun k _ ω ↦ slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω)
    (sgn := -1) (by norm_num)
  refine (le_of_eq ?_).trans h
  congr 1
  ext ω
  change (ρ * σo / Real.sqrt (K : ℝ) ≤ _) ↔ (ρ * σo / Real.sqrt (K : ℝ) ≤ _)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine iff_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)))
  ring

/-- High-probability light-tail concentration bound for the empirical objective deviation at any
fixed point `z ∈ C`. -/
theorem measureReal_avg_F_sub_fObj_ge_le_exp
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σo : ℝ} (hσo : 0 < σo)
    (hF_exp : ∀ x ∈ C,
      Integrable (fun z' ↦ Real.exp ((F x z' - fObj Pξ F x) ^ 2 / σo ^ 2)) Pξ)
    (hF_lt : ∀ x ∈ C,
      ∫ z', Real.exp ((F x z' - fObj Pξ F x) ^ 2 / σo ^ 2) ∂Pξ ≤ Real.exp 1)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ C)
    {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.real {ω | ρ * σo / Real.sqrt (K : ℝ) ≤
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, F z (ξ k ω) -
          (1 / (K : ℝ)) * ∑ _k ∈ Finset.range K, fObj Pξ F z} ≤
      Real.exp (-ρ ^ 2 / 3) := by
  have h := measureReal_avg_signed_F_sub_fObj_ge_le_exp (P := P) (Pξ := Pξ) (C := C)
    hF_meas hξ hξ_indep hξ_ident hσo hF_exp hF_lt hK hρ
    (X := fun _ _ ↦ z) (fun _ _ ↦ measurable_const) (fun _ _ _ ↦ hz)
    (sgn := 1) (by norm_num)
  refine (le_of_eq ?_).trans h
  congr 1
  ext ω
  change (ρ * σo / Real.sqrt (K : ℝ) ≤ _) ↔ (ρ * σo / Real.sqrt (K : ℝ) ≤ _)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine iff_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)))
  ring

end LightTailObjective

/-! ### Supermartingale bad-event bound for the cumulative dual inner-product process -/

section DualInnerSupermartingale

variable {n p : ℕ} {Ξ Ω : Type*}

/-- Cumulative dual-constraint inner-product process
`Z_t(ω) = ∑_{k=0}^{t-1} ⟪λ^k(ω), G(z, ξ^k(ω))⟫` at a comparison point `z`. -/
noncomputable def dualInnerProcess (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t, ⟪slpmmDual C G v0 v σ α x0 ξ k ω, G z (ξ k ω)⟫_ℝ

/-- Unapplied definitional formula for `dualInnerProcess`. -/
theorem dualInnerProcess_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (z : EuclideanSpace ℝ (Fin n)) :
    dualInnerProcess C G v0 v σ α x0 ξ z =
      fun t ω ↦ ∑ k ∈ Finset.range t, ⟪slpmmDual C G v0 v σ α x0 ξ k ω, G z (ξ k ω)⟫_ℝ := by
  rfl

/-- Pointwise evaluation formula for `dualInnerProcess`. -/
@[simp, grind =] theorem dualInnerProcess_apply (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) :
    dualInnerProcess C G v0 v σ α x0 ξ z t ω =
      ∑ k ∈ Finset.range t, ⟪slpmmDual C G v0 v σ α x0 ξ k ω, G z (ξ k ω)⟫_ℝ := by
  rfl

private lemma supermartingale_dualInnerProcess [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z' ↦ v x z' i))
    {νg κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z', ‖G x z'‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z' (i : Fin p), ‖v x z' i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ feasibleSet C Pξ G) :
    Supermartingale (dualInnerProcess C G v0 v σ α x0 ξ z) (prefixFiltration ξ hξ) P := by
  let ℱ := prefixFiltration ξ hξ
  let Z := dualInnerProcess C G v0 v σ α x0 ξ z
  let lam := slpmmDual C G v0 v σ α x0 ξ
  have hz_C : z ∈ C := (mem_feasibleSet_iff.mp hz).1
  have hz_feas : ∀ i : Fin p, (gVec Pξ G z).ofLp i ≤ 0 := (mem_feasibleSet_iff.mp hz).2
  have hPξ_prob : IsProbabilityMeasure Pξ :=
    isProbabilityMeasure_of_ident (hξ 0) (hξ_ident 0)
  obtain ⟨R, hR_dist⟩ := Metric.isBounded_iff.mp hC_comp.isBounded
  have hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R := fun x' hx' x'' hx'' ↦ by
    simpa [dist_eq_norm] using hR_dist hx' hx''
  have hlam_bdd : ∀ k ω, ‖lam k ω‖ ≤ (k : ℝ) * (σ * beta0 p νg κg R) := by
    intro k
    induction k with
    | zero => intro ω; simp [lam]
    | succ k ih =>
      intro ω
      have hstep := abs_norm_slpmmDual_succ_sub_le hC_ne hC_comp hC_conv hC_diam v0
        hG_bdd hv_bdd hκg hσ hα hx0 ξ k ω
      have hk := ih ω
      push_cast
      linarith [(abs_le.mp hstep).2]
  have hGz_meas : Measurable (G z) := hG_meas.comp (measurable_const.prodMk measurable_id)
  have hGz_int : Integrable (G z) Pξ :=
    Integrable.of_bound hGz_meas.stronglyMeasurable.aestronglyMeasurable νg
      (Filter.Eventually.of_forall fun ξ' ↦ hG_bdd z hz_C ξ')
  have hterm_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ⟪lam k ω, G z (ξ k ω)⟫_ℝ) := by
    intro k
    have hlam_k : Measurable[ℱ (k + 1)] (lam k) :=
      ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
        hσ hα x0 hξ k).snd).mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hξ_k : Measurable[ℱ (k + 1)] (ξ k) := measurable_prefixFiltration_succ ξ hξ k
    exact (continuous_inner.measurable.comp
      (hlam_k.prodMk (hGz_meas.comp hξ_k))).stronglyMeasurable
  have hterm_int : ∀ k, Integrable (fun ω ↦ ⟪lam k ω, G z (ξ k ω)⟫_ℝ) P := fun k ↦ by
    refine Integrable.of_bound
      ((hterm_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      ((k : ℝ) * (σ * beta0 p νg κg R) * νg) (Filter.Eventually.of_forall fun ω ↦ ?_)
    calc ‖⟪lam k ω, G z (ξ k ω)⟫_ℝ‖
        ≤ ‖lam k ω‖ * ‖G z (ξ k ω)‖ := norm_inner_le_norm _ _
      _ ≤ ((k : ℝ) * (σ * beta0 p νg κg R)) * νg :=
          mul_le_mul (hlam_bdd k ω) (hG_bdd z hz_C (ξ k ω)) (norm_nonneg _)
            ((norm_nonneg _).trans (hlam_bdd k ω))
  have hZ_adp : StronglyAdapted ℱ Z := fun t ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    exact (hterm_meas k).mono (ℱ.mono (by rw [Finset.mem_range] at hk; omega))
  have hZ_int : ∀ t, Integrable (Z t) P := fun t ↦ by
    induction t with
    | zero =>
      change Integrable (fun _ : Ω ↦ (0 : ℝ)) P
      exact integrable_const 0
    | succ t ih =>
      have heq : Z (t + 1) = Z t + fun ω ↦ ⟪lam t ω, G z (ξ t ω)⟫_ℝ := by
        ext ω; simp [Z, lam, Finset.sum_range_succ]
      rw [heq]
      exact ih.add (hterm_int t)
  refine supermartingale_of_condExp_sub_nonneg_nat hZ_adp hZ_int fun k ↦ ?_
  have hdiff : Z k - Z (k + 1) = fun ω ↦ -⟪lam k ω, G z (ξ k ω)⟫_ℝ := by
    ext ω
    simp [Z, lam, Finset.sum_range_succ]
  rw [hdiff]
  let f : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun q ↦ -⟪q.1, G z q.2⟫_ℝ
  have hf_sm : StronglyMeasurable f :=
    (continuous_inner.measurable.comp
      (measurable_fst.prodMk (hGz_meas.comp measurable_snd))).neg.stronglyMeasurable
  have hlam_k_meas : Measurable[ℱ k] (lam k) :=
    (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ k).snd
  have hindep : Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P :=
    (hξ_indep.indep_prefixFiltration hξ k).symm
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le k) hlam_k_meas (hξ k) hindep hf_sm (hterm_int k).neg
  filter_upwards [hce] with ω hω
  change 0 ≤ P[fun ω' ↦ f (lam k ω', ξ k ω') | ℱ k] ω
  rw [hω, hξ_ident k]
  dsimp only [f]
  have hlin : (∫ ξ', -⟪lam k ω, G z ξ'⟫_ℝ ∂Pξ) = -⟪lam k ω, gVec Pξ G z⟫_ℝ := by
    rw [integral_neg]
    let clm : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ (lam k ω)
    simpa [clm, gVec_def] using congrArg Neg.neg (clm.integral_comp_comm hGz_int)
  rw [hlin, neg_nonneg, PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  exact mul_nonpos_of_nonpos_of_nonneg (hz_feas i)
    (slpmmDual_ofLp_nonneg C G v0 v σ α x0 ξ k ω i)

/-- Bad-event supermartingale concentration bound for `dualInnerProcess` at any feasible point
`z ∈ feasibleSet C Pξ G`. -/
theorem measureReal_dualInnerProcess_ge_le [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z' ↦ v x z' i))
    {νg κg : ℝ} (hνg : 0 < νg) (hG_bdd : ∀ x ∈ C, ∀ z', ‖G x z'‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z' (i : Fin p), ‖v x z' i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ feasibleSet C Pξ G)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (t : ℕ) :
    P.real {ω | γ ≤ dualInnerProcess C G v0 v σ α x0 ξ z t ω} ≤
      Real.exp (-γ ^ 2 / (2 * (t : ℝ) * c ^ 2)) +
        ∑ j ∈ Finset.range t,
          P.real {ω | 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg} := by
  let ℱ := prefixFiltration ξ hξ
  let Z := dualInnerProcess C G v0 v σ α x0 ξ z
  let Y : ℕ → Ω → ℝ := fun j ω ↦ ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg
  have hZ_sup := supermartingale_dualInnerProcess hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
    hG_bdd hv_bdd hκg hσ hα hx0 hξ hξ_indep hξ_ident hz
  have hZ0 : Z 0 =ᵐ[P] 0 := Filter.Eventually.of_forall fun ω ↦ by simp [Z]
  have hY_adp : StronglyAdapted ℱ Y := fun j ↦
    (continuous_norm.comp_stronglyMeasurable
      ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
        hσ hα x0 hξ j).snd.stronglyMeasurable)).sub stronglyMeasurable_const
  have hz_C : z ∈ C := (mem_feasibleSet_iff.mp hz).1
  have hbad : ∀ k, ∀ᵐ ω ∂P, c < |Z (k + 1) ω - Z k ω| → 0 < Y k ω := fun k ↦
    Filter.Eventually.of_forall fun ω hgt ↦ by
      have hinc : Z (k + 1) ω - Z k ω = ⟪slpmmDual C G v0 v σ α x0 ξ k ω, G z (ξ k ω)⟫_ℝ := by
        simp [Z, Finset.sum_range_succ]
      rw [hinc] at hgt
      have hcs : |⟪slpmmDual C G v0 v σ α x0 ξ k ω, G z (ξ k ω)⟫_ℝ| ≤
          ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ * νg :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hG_bdd z hz_C (ξ k ω)) (norm_nonneg _))
      have hdiv : c / νg < ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ :=
        (div_lt_iff₀ hνg).mpr (hgt.trans_le hcs)
      dsimp only [Y]
      linarith
  exact hZ_sup.measureReal_ge_le_exp_add_sum_bad hZ0 hY_adp hc.le hbad t hγ.le

end DualInnerSupermartingale

/-! ### High-probability objective convergence rate -/

section HighProbObjectiveRate

variable {n p : ℕ} {Ξ Ω : Type*}

private lemma convexOn_F_of_subgrad {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z, F x z + ⟪v0 x z, y - x⟫_ℝ ≤ F y z) (z : Ξ) :
    ConvexOn ℝ C fun x ↦ F x z := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set w := a • x + b • y
  have hw : w ∈ C := hC hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hv0_sub w hw x hx z) ha
  have h2 := mul_le_mul_of_nonneg_left (hv0_sub w hw y hy z) hb
  have hcomb : a * ⟪v0 w z, x - w⟫_ℝ + b * ⟪v0 w z, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - w) + b • (y - w) = 0 := by
      calc a • (x - w) + b • (y - w)
          = (a • x + b • y) - (a + b) • w := by rw [smul_sub, smul_sub, add_smul]; abel
        _ = w - (1 : ℝ) • w := by rw [hab]
        _ = 0 := by rw [one_smul, sub_self]
    rw [hzero, inner_zero_right]
  have hw_sum : a * F w z + b * F w z = F w z := by rw [← add_mul, hab, one_mul]
  linarith

private lemma euclidean_norm_sq_eq_sum_coords {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ i : Fin m, (y.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma max_zero_sq_le_sq_of_le' {a b : ℝ} (hab : a ≤ b) :
    (max a 0) ^ 2 ≤ b ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_pow two_ne_zero]
    exact sq_nonneg b
  · rw [max_eq_left ha]
    exact pow_le_pow_left₀ ha hab 2

private lemma avg_F_sub_le_dualInnerProcess
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κf : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z', ‖G x z'‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z', ‖v0 x z'‖ ≤ κf)
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z', F x z' + ⟪v0 x z', y - x⟫_ℝ ≤ F y z')
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z' (i : Fin p),
      (G x z').ofLp i + ⟪v x z' i, y - x⟫_ℝ ≤ (G y z').ofLp i)
    {x0 z : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hz : z ∈ C)
    (ξ : ℕ → Ω → Ξ) {K : ℕ} (hK : 1 ≤ K) (ω : Ω) :
    let σ := 1 / Real.sqrt (K : ℝ)
    let α := Real.sqrt (K : ℝ)
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        F (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω) -
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, F z (ξ k ω) ≤
      (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ z K ω +
        theta5 νg κf R / Real.sqrt (K : ℝ) := by
  intro σ α
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := Real.sqrt_pos.mpr hK_pos
  have hσ : 0 < σ := one_div_pos.mpr hα
  have hstep : ∀ k : ℕ,
      F (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω) - F z (ξ k ω) ≤
        κf ^ 2 / (2 * α) + σ * νg ^ 2 / 2 +
          ⟪slpmmDual C G v0 v σ α x0 ξ k ω, G z (ξ k ω)⟫_ℝ +
          (1 / (2 * σ)) * (‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ^ 2 -
            ‖slpmmDual C G v0 v σ α x0 ξ (k + 1) ω‖ ^ 2) +
          (α / 2) * (‖z - slpmmPrimal C G v0 v σ α x0 ξ k ω‖ ^ 2 -
            ‖z - slpmmPrimal C G v0 v σ α x0 ξ (k + 1) ω‖ ^ 2) := fun k ↦ by
    set xk := slpmmPrimal C G v0 v σ α x0 ξ k ω
    set xk1 := slpmmPrimal C G v0 v σ α x0 ξ (k + 1) ω
    set lamk := slpmmDual C G v0 v σ α x0 ξ k ω
    set lamk1 := slpmmDual C G v0 v σ α x0 ξ (k + 1) ω
    have hxk : xk ∈ C := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
    have hopt := opt_x_step_le hC_ne hC_comp hC_conv hσ hα xk lamk
      (v0 xk (ξ k ω)) (G xk (ξ k ω)) (v xk (ξ k ω)) hz
    have hxk1_eq : slpmmStep C σ α xk lamk (v0 xk (ξ k ω)) (G xk (ξ k ω)) (v xk (ξ k ω)) =
        xk1 := rfl
    have hlamk1_eq : slpmmDualStep σ lamk (G xk (ξ k ω)) (v xk (ξ k ω)) xk xk1 = lamk1 := rfl
    dsimp only at hopt
    rw [hxk1_eq, hlamk1_eq] at hopt
    have hsubF : F xk (ξ k ω) + ⟪v0 xk (ξ k ω), z - xk⟫_ℝ ≤ F z (ξ k ω) :=
      hv0_sub xk hxk z hz (ξ k ω)
    have hv0_young : -⟪v0 xk (ξ k ω), xk1 - xk⟫_ℝ - (α / 2) * ‖xk1 - xk‖ ^ 2 ≤
        κf ^ 2 / (2 * α) := by
      have hcs : -⟪v0 xk (ξ k ω), xk1 - xk⟫_ℝ ≤ κf * ‖xk1 - xk‖ := by
        rw [← inner_neg_right]
        calc ⟪v0 xk (ξ k ω), -(xk1 - xk)⟫_ℝ
            ≤ ‖v0 xk (ξ k ω)‖ * ‖-(xk1 - xk)‖ := real_inner_le_norm _ _
          _ = ‖v0 xk (ξ k ω)‖ * ‖xk1 - xk‖ := by rw [norm_neg]
          _ ≤ κf * ‖xk1 - xk‖ :=
              mul_le_mul_of_nonneg_right (hv0_bdd xk hxk (ξ k ω)) (norm_nonneg _)
      have hsq : 0 ≤ (α / 2) * (‖xk1 - xk‖ - κf / α) ^ 2 := by positivity
      have hexp : (α / 2) * (‖xk1 - xk‖ - κf / α) ^ 2 =
          (α / 2) * ‖xk1 - xk‖ ^ 2 - κf * ‖xk1 - xk‖ + κf ^ 2 / (2 * α) := by
        field_simp [hα.ne']; ring
      linarith
    have hmax_sum :
        ∑ i : Fin p,
          (max (lamk.ofLp i + σ * ((G xk (ξ k ω)).ofLp i + ⟪v xk (ξ k ω) i, z - xk⟫_ℝ)) 0) ^ 2 ≤
        ‖lamk‖ ^ 2 + 2 * σ * ⟪lamk, G z (ξ k ω)⟫_ℝ + σ ^ 2 * νg ^ 2 := by
      have h1 :
          ∑ i : Fin p,
            (max (lamk.ofLp i + σ * ((G xk (ξ k ω)).ofLp i + ⟪v xk (ξ k ω) i, z - xk⟫_ℝ)) 0) ^ 2 ≤
          ∑ i : Fin p, (lamk.ofLp i + σ * (G z (ξ k ω)).ofLp i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ max_zero_sq_le_sq_of_le' ?_
        have hs := hv_sub xk hxk z hz (ξ k ω) i
        nlinarith
      have h2 : ∑ i : Fin p, (lamk.ofLp i + σ * (G z (ξ k ω)).ofLp i) ^ 2 =
          ‖lamk‖ ^ 2 + 2 * σ * ⟪lamk, G z (ξ k ω)⟫_ℝ + σ ^ 2 * ‖G z (ξ k ω)‖ ^ 2 := by
        have hin : ⟪lamk, G z (ξ k ω)⟫_ℝ =
            ∑ i : Fin p, lamk.ofLp i * (G z (ξ k ω)).ofLp i := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
        have hmid : ∑ i : Fin p, 2 * lamk.ofLp i * (σ * (G z (ξ k ω)).ofLp i) =
            2 * σ * ∑ i : Fin p, lamk.ofLp i * (G z (ξ k ω)).ofLp i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [euclidean_norm_sq_eq_sum_coords, euclidean_norm_sq_eq_sum_coords, hin]
        simp only [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hmid]
      have h3 : ‖G z (ξ k ω)‖ ^ 2 ≤ νg ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hG_bdd z hz (ξ k ω)) 2
      nlinarith [h1, h2, h3, sq_nonneg σ]
    have hmul_max := mul_le_mul_of_nonneg_left hmax_sum (by positivity : 0 ≤ 1 / (2 * σ))
    have haug_simp : (1 / (2 * σ)) * (‖lamk‖ ^ 2 + 2 * σ * ⟪lamk, G z (ξ k ω)⟫_ℝ +
          σ ^ 2 * νg ^ 2) - (1 / (2 * σ)) * ‖lamk1‖ ^ 2 =
        (1 / (2 * σ)) * (‖lamk‖ ^ 2 - ‖lamk1‖ ^ 2) + ⟪lamk, G z (ξ k ω)⟫_ℝ + σ * νg ^ 2 / 2 := by
      field_simp [hσ.ne']; ring
    linarith
  have htel : ∀ r : ℕ,
      ∑ k ∈ Finset.range r,
          (F (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω) - F z (ξ k ω)) ≤
        (r : ℝ) * (κf ^ 2 / (2 * α) + σ * νg ^ 2 / 2) +
          dualInnerProcess C G v0 v σ α x0 ξ z r ω +
          (1 / (2 * σ)) * (‖slpmmDual C G v0 v σ α x0 ξ 0 ω‖ ^ 2 -
            ‖slpmmDual C G v0 v σ α x0 ξ r ω‖ ^ 2) +
          (α / 2) * (‖z - slpmmPrimal C G v0 v σ α x0 ξ 0 ω‖ ^ 2 -
            ‖z - slpmmPrimal C G v0 v σ α x0 ξ r ω‖ ^ 2) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, dualInnerProcess_apply, Finset.sum_range_succ,
        ← dualInnerProcess_apply]
      have hs := hstep r
      push_cast
      linarith
  have htK := htel K
  simp only [slpmmDual_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_sub, slpmmPrimal_zero] at htK
  have hlamK_nonpos : (1 / (2 * σ)) * (-‖slpmmDual C G v0 v σ α x0 ξ K ω‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (sq_nonneg _))
  have hx0_dist : ‖z - x0‖ ^ 2 - ‖z - slpmmPrimal C G v0 v σ α x0 ξ K ω‖ ^ 2 ≤ R ^ 2 := by
    have h1 : ‖z - x0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC_diam z hz x0 hx0) 2
    linarith [sq_nonneg ‖z - slpmmPrimal C G v0 v σ α x0 ξ K ω‖]
  have hprox_bd := mul_le_mul_of_nonneg_left hx0_dist (by positivity : 0 ≤ α / 2)
  have hsum_bd :
      ∑ k ∈ Finset.range K,
          (F (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω) - F z (ξ k ω)) ≤
        (K : ℝ) * (κf ^ 2 / (2 * α) + σ * νg ^ 2 / 2) + (α / 2) * R ^ 2 +
          dualInnerProcess C G v0 v σ α x0 ξ z K ω := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hsum_bd (by positivity : 0 ≤ 1 / (K : ℝ))
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine hdiv.trans_eq ?_
  dsimp only [σ, α]
  rw [theta5_def]
  field_simp [hK_pos.ne', hα.ne']
  rw [Real.sq_sqrt hK_pos.le]
  ring

private lemma kappa3_pos_and_psi_pos {νg κf κg ε0 R σ α : ℝ} {s : ℕ}
    (hνg : 0 ≤ νg) (hκf : 0 ≤ κf) (hκg : 0 ≤ κg) (hR : 0 ≤ R)
    (hε0 : 0 < ε0) (hσ : 0 < σ) (hα : 0 < α) (hs : 1 ≤ s) :
    0 < kappa3 p νg κg ε0 R ∧ 0 < psi p νg κf κg ε0 R σ α s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hβ0_nn : 0 ≤ beta0 p νg κg R := by rw [beta0_def]; positivity
  set x : ℝ := 32 * (beta0 p νg κg R) ^ 2 / ε0 ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hxlog : -1 ≤ x * Real.log x := by
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, zero_mul]; norm_num
    · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      rw [Real.log_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - x⁻¹ ≤ Real.log x) hx_pos.le
      have hsimp : x * (1 - x⁻¹) = x - 1 := by field_simp [hx_pos.ne']
      linarith
  have hlog_term : -(ε0 / 4) ≤
      (8 * (beta0 p νg κg R) ^ 2 / ε0) * Real.log (32 * (beta0 p νg κg R) ^ 2 / ε0 ^ 2) := by
    have heq : (8 * (beta0 p νg κg R) ^ 2 / ε0) *
          Real.log (32 * (beta0 p νg κg R) ^ 2 / ε0 ^ 2) =
        (ε0 / 4) * (x * Real.log x) := by
      dsimp only [x]; field_simp [hε0.ne']; ring
    rw [heq]; nlinarith
  have hκ3_ge : 2 * beta0 p νg κg R + ε0 / 4 ≤ kappa3 p νg κg ε0 R := by
    rw [kappa3_def]; linarith
  have hκ3_pos : 0 < kappa3 p νg κg ε0 R := by linarith
  refine ⟨hκ3_pos, ?_⟩
  rw [psi_def, kappa0_def, kappa1_def, kappa2_def]
  have h0 : 0 ≤ 2 * κf * R / ε0 := by positivity
  have h1 : 0 ≤ R ^ 2 / ε0 * (α / (s : ℝ)) := by positivity
  have h2 : 0 ≤ (νg ^ 2 / ε0) * σ := by positivity
  have h3 : (2 * beta0 p νg κg R + ε0 / 4) * σ ≤ kappa3 p νg κg ε0 R * σ * (s : ℝ) := by
    calc (2 * beta0 p νg κg R + ε0 / 4) * σ
        ≤ kappa3 p νg κg ε0 R * σ := mul_le_mul_of_nonneg_right hκ3_ge hσ.le
      _ = kappa3 p νg κg ε0 R * σ * 1 := (mul_one _).symm
      _ ≤ kappa3 p νg κg ε0 R * σ * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hs1 (mul_pos hκ3_pos hσ).le
  have h4 : 0 < (ε0 / 4) * σ := by positivity
  nlinarith

private lemma phi_div_sqrt_le {νg κf κg ε0 R ρ : ℝ} {K : ℕ}
    (hνg : 0 ≤ νg) (hκg : 0 ≤ κg) (hR : 0 ≤ R) (hε0 : 0 < ε0)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    let σ := 1 / Real.sqrt (K : ℝ)
    let α := Real.sqrt (K : ℝ)
    let s := Nat.ceil (Real.sqrt (K : ℝ))
    let μ := Real.exp (-ρ) / (K : ℝ)
    phi p νg κf κg ε0 R σ α μ s / Real.sqrt (K : ℝ) ≤
      (kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R) / Real.sqrt (K : ℝ) +
        ((16 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ))) / Real.sqrt (K : ℝ) +
        kappa2 p νg κg ε0 R / (K : ℝ) := by
  intro σ α s μ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hsqrt1 : 1 ≤ Real.sqrt (K : ℝ) := Real.one_le_sqrt.mpr hK1
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr hsqrt_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ge : Real.sqrt (K : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    have hlt := (Nat.ceil_lt_add_one hsqrt_pos.le).le
    dsimp only [s] at *
    linarith
  have hα_div_s : α / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr hs_ge
  have hσ_mul_s : σ * (s : ℝ) ≤ 2 := by
    dsimp only [σ]
    rw [one_div_mul_eq_div, div_le_iff₀ hsqrt_pos]
    linarith
  have hlog_μ : Real.log (1 / μ) = ρ + Real.log (K : ℝ) := by
    have hinv : 1 / μ = (K : ℝ) * Real.exp ρ := by
      dsimp only [μ]
      rw [one_div_div, Real.exp_neg, div_inv_eq_mul]
    rw [hinv, Real.log_mul hK_pos.ne' (Real.exp_pos ρ).ne', Real.log_exp, add_comm]
  have hlog_nn : 0 ≤ ρ + Real.log (K : ℝ) := add_nonneg hρ.le (Real.log_nonneg hK1)
  have hκ1_nn : 0 ≤ kappa1 ε0 R := by rw [kappa1_def]; positivity
  have hκ3_pos : 0 < kappa3 p νg κg ε0 R :=
    (kappa3_pos_and_psi_pos hνg le_rfl hκg hR hε0 (one_div_pos.mpr hsqrt_pos) hsqrt_pos hs1).1
  have hphi_le : phi p νg κf κg ε0 R σ α μ s ≤
      (kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R) +
        (16 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ)) +
        kappa2 p νg κg ε0 R * σ := by
    rw [phi_def, psi_def, hlog_μ]
    have ht1 : kappa1 ε0 R * (α / (s : ℝ)) ≤ kappa1 ε0 R :=
      mul_le_of_le_one_right hκ1_nn hα_div_s
    have ht3 : kappa3 p νg κg ε0 R * σ * (s : ℝ) ≤ 2 * kappa3 p νg κg ε0 R := by
      calc kappa3 p νg κg ε0 R * σ * (s : ℝ)
          = kappa3 p νg κg ε0 R * (σ * (s : ℝ)) := by ring
        _ ≤ kappa3 p νg κg ε0 R * 2 := mul_le_mul_of_nonneg_left hσ_mul_s hκ3_pos.le
        _ = 2 * kappa3 p νg κg ε0 R := by ring
    have ht4 : (8 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ)) * σ * (s : ℝ) ≤
        (16 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ)) := by
      have hcoef : 0 ≤ (8 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ)) := by positivity
      calc (8 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ)) * σ * (s : ℝ)
          = ((8 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ))) * (σ * (s : ℝ)) := by ring
        _ ≤ ((8 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left hσ_mul_s hcoef
        _ = (16 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ)) := by ring
    linarith
  refine (div_le_div_of_nonneg_right hphi_le hsqrt_pos.le).trans_eq ?_
  rw [add_div, add_div]
  congr 1
  dsimp only [σ]
  rw [mul_one_div, div_div, Real.mul_self_sqrt hK_pos.le]

/-- High-probability convergence rate for the objective suboptimality
`fObj Pξ F (slpmmAvg ...) - fObj Pξ F xStar` at stepsizes `α = √K` and `σ = 1 / √K`. -/
theorem high_prob_objective_rate [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hF_meas : Measurable (Function.uncurry F))
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z, F x z + ⟪v0 x z, y - x⟫_ℝ ≤ F y z)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {x0 xHat xStar : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    (hOpt : IsOptimal C Pξ F G xStar)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σo : ℝ} (hσo : 0 < σo)
    (hF_exp : ∀ x ∈ C,
      Integrable (fun z ↦ Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2)) Pξ)
    (hF_lt : ∀ x ∈ C,
      ∫ z, Real.exp ((F x z - fObj Pξ F x) ^ 2 / σo ^ 2) ∂Pξ ≤ Real.exp 1)
    {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.real {ω |
        fObj Pξ F (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) x0 ξ K ω) -
          fObj Pξ F xStar ≤
        Real.sqrt (2 * ρ) * νg *
          ((kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R) / Real.sqrt (K : ℝ) +
            ((16 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ))) / Real.sqrt (K : ℝ) +
            kappa2 p νg κg ε0 R / (K : ℝ)) +
          2 * σo * ρ / Real.sqrt (K : ℝ) +
          theta5 νg κf R / Real.sqrt (K : ℝ)} ≥
      1 - 2 * Real.exp (-ρ ^ 2 / 3) - 2 * Real.exp (-ρ) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hneg : 1 - 2 * Real.exp (-(0 : ℝ) ^ 2 / 3) - 2 * Real.exp (-(0 : ℝ)) ≤ 0 := by norm_num
    exact hneg.trans measureReal_nonneg
  · have hPξ_prob : IsProbabilityMeasure Pξ :=
      isProbabilityMeasure_of_ident (hξ 0) (hξ_ident 0)
    have hneΩ : Nonempty Ω := by
      by_contra! hemp
      have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hemp]
      exact one_ne_zero ((measure_univ (μ := P)).symm.trans h0)
    obtain ⟨ω₀⟩ := hneΩ
    have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
    have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
    have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    set σ := 1 / Real.sqrt (K : ℝ)
    set α := Real.sqrt (K : ℝ)
    have hσ_pos : 0 < σ := one_div_pos.mpr hsqrt_pos
    have hα_pos : 0 < α := hsqrt_pos
    have hxStar_feas : xStar ∈ feasibleSet C Pξ G := (isOptimal_iff.mp hOpt).1
    have hxStar_C : xStar ∈ C := (mem_feasibleSet_iff.mp hxStar_feas).1
    have hf_conv : ConvexOn ℝ C (fObj Pξ F) :=
      convexOn_fObj hC_conv (convexOn_F_of_subgrad hC_conv hv0_sub)
        (fun x hx ↦ integrable_F_of_lightTail hF_meas hσo hF_exp hx)
    have hjensen : ∀ ω,
        fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) ≤
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
            fObj Pξ F (slpmmPrimal C G v0 v σ α x0 ξ k ω) := fun ω ↦ by
      rw [slpmmAvg_def, Finset.smul_sum]
      have hw_nn : ∀ _k ∈ Finset.range K, 0 ≤ (K : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hK_pos.le
      have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
      have hmem : ∀ k ∈ Finset.range K, slpmmPrimal C G v0 v σ α x0 ξ k ω ∈ C := fun k _ ↦
        slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ_pos hα_pos hx0 ξ k ω
      have hj := hf_conv.map_sum_le hw_nn hw_sum hmem
      simpa only [smul_eq_mul, one_div, Finset.mul_sum] using hj
    let A1 : Ω → ℝ := fun ω ↦
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, fObj Pξ F (slpmmPrimal C G v0 v σ α x0 ξ k ω) -
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, F (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω)
    let A2 : Ω → ℝ := fun ω ↦
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, F xStar (ξ k ω) -
        (1 / (K : ℝ)) * ∑ _k ∈ Finset.range K, fObj Pξ F xStar
    have hdet : ∀ ω,
        fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) - fObj Pξ F xStar ≤
          A1 ω + A2 ω +
            (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ xStar K ω +
            theta5 νg κf R / Real.sqrt (K : ℝ) := fun ω ↦ by
      have hj := hjensen ω
      have htel := avg_F_sub_le_dualInnerProcess hC_ne hC_comp hC_conv hC_diam
        hG_bdd hv0_bdd hv0_sub hv_sub hx0 hxStar_C ξ hK ω
      have hconst : (1 / (K : ℝ)) * ∑ _k ∈ Finset.range K, fObj Pξ F xStar =
          fObj Pξ F xStar := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hK_pos.ne']
      dsimp only [A1, A2]
      linarith
    let E1 : Set Ω := {ω | ρ * σo / Real.sqrt (K : ℝ) < A1 ω}
    let E2 : Set Ω := {ω | ρ * σo / Real.sqrt (K : ℝ) < A2 ω}
    have hE1_le : P.real E1 ≤ Real.exp (-ρ ^ 2 / 3) := by
      have hsub : E1 ⊆ {ω | ρ * σo / Real.sqrt (K : ℝ) ≤ A1 ω} :=
        fun _ (hω : ρ * σo / Real.sqrt (K : ℝ) < _) ↦ hω.le
      exact (measureReal_mono hsub).trans
        (measureReal_avg_fObj_sub_F_ge_le_exp hC_ne hC_comp hC_conv hF_meas hG_meas
          hv0_meas hv_meas hσ_pos hα_pos hx0 hξ hξ_indep hξ_ident hσo hF_exp hF_lt hK hρ_pos.le)
    have hE2_le : P.real E2 ≤ Real.exp (-ρ ^ 2 / 3) := by
      have hsub : E2 ⊆ {ω | ρ * σo / Real.sqrt (K : ℝ) ≤ A2 ω} :=
        fun _ (hω : ρ * σo / Real.sqrt (K : ℝ) < _) ↦ hω.le
      exact (measureReal_mono hsub).trans
        (measureReal_avg_F_sub_fObj_ge_le_exp hF_meas hξ hξ_indep hξ_ident hσo
          hF_exp hF_lt hxStar_C hK hρ_pos.le)
    let rhsDual : ℝ := Real.sqrt (2 * ρ) * νg *
      ((kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R) / Real.sqrt (K : ℝ) +
        ((16 * (beta0 p νg κg R) ^ 2 / ε0) * (ρ + Real.log (K : ℝ))) / Real.sqrt (K : ℝ) +
        kappa2 p νg κg ε0 R / (K : ℝ))
    let E3 : Set Ω :=
      {ω | rhsDual < (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ xStar K ω}
    have hE3_le : P.real E3 ≤ 2 * Real.exp (-ρ) := by
      rcases eq_or_lt_of_le hνg with hνg0 | hνg_pos
      · have hemp : E3 = ∅ := by
          ext ω
          simp only [Set.mem_empty_iff_false, iff_false]
          change ¬ rhsDual < (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ xStar K ω
          have hZ0 : dualInnerProcess C G v0 v σ α x0 ξ xStar K ω = 0 := by
            rw [dualInnerProcess_apply]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hg0 : G xStar (ξ k ω) = 0 :=
              norm_le_zero_iff.mp ((hG_bdd xStar hxStar_C (ξ k ω)).trans hνg0.symm.le)
            rw [hg0, inner_zero_right]
          have hrhs0 : rhsDual = 0 := by dsimp only [rhsDual]; rw [← hνg0]; ring
          rw [hZ0, mul_zero, hrhs0]
          exact lt_irrefl 0
        rw [hemp, measureReal_empty]
        positivity
      · let s := Nat.ceil (Real.sqrt (K : ℝ))
        let μ := Real.exp (-ρ) / (K : ℝ)
        have hs1 : 1 ≤ s := Nat.ceil_pos.mpr hsqrt_pos
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hμ_pos : 0 < μ := div_pos (Real.exp_pos _) hK_pos
        have hμ_le_one : μ ≤ 1 := by
          dsimp only [μ]
          rw [div_le_iff₀ hK_pos, one_mul]
          exact (Real.exp_le_one_iff.mpr (by linarith)).trans hK1
        have hlog_nn : 0 ≤ Real.log (1 / μ) :=
          Real.log_nonneg ((one_le_div hμ_pos).mpr hμ_le_one)
        have hpsi_pos : 0 < psi p νg κf κg ε0 R σ α s :=
          (kappa3_pos_and_psi_pos hνg hκf hκg hR hε0 hσ_pos hα_pos hs1).2
        have hphi_pos : 0 < phi p νg κf κg ε0 R σ α μ s := by
          rw [phi_def]
          have htail_nn : 0 ≤ (8 * (beta0 p νg κg R) ^ 2 / ε0) *
              Real.log (1 / μ) * σ * (s : ℝ) := by
            have : 0 ≤ beta0 p νg κg R := by rw [beta0_def]; positivity
            positivity
          linarith
        let c := νg * phi p νg κf κg ε0 R σ α μ s
        let γ := Real.sqrt (2 * ρ * (K : ℝ)) * c
        have hc_pos : 0 < c := mul_pos hνg_pos hphi_pos
        have hγ_pos : 0 < γ := mul_pos (Real.sqrt_pos.mpr (by positivity)) hc_pos
        have hγ_div_le : (1 / (K : ℝ)) * γ ≤ rhsDual := by
          have hphi_bd := phi_div_sqrt_le (p := p) (κf := κf) hνg hκg hR hε0 hK hρ_pos
          dsimp only at hphi_bd
          have heq : (1 / (K : ℝ)) * γ =
              Real.sqrt (2 * ρ) * νg * (phi p νg κf κg ε0 R σ α μ s / Real.sqrt (K : ℝ)) := by
            dsimp only [γ, c]
            rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * ρ)]
            field_simp [hK_pos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hK_pos.le]
          rw [heq]
          exact mul_le_mul_of_nonneg_left hphi_bd (by positivity)
        have hE3_sub : E3 ⊆ {ω | γ ≤ dualInnerProcess C G v0 v σ α x0 ξ xStar K ω} := by
          intro ω hω
          change rhsDual < (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ xStar K ω at hω
          change γ ≤ dualInnerProcess C G v0 v σ α x0 ξ xStar K ω
          have hlt : (1 / (K : ℝ)) * γ <
              (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ xStar K ω :=
            hγ_div_le.trans_lt hω
          exact le_of_lt (lt_of_mul_lt_mul_left hlt (by positivity))
        have hl13 := measureReal_dualInnerProcess_ge_le hC_ne hC_comp hC_conv hG_meas
          hv0_meas hv_meas hνg_pos hG_bdd hv_bdd hκg hσ_pos hα_pos hx0
          hξ hξ_indep hξ_ident hxStar_feas hc_pos hγ_pos K
        have hexp_eq : Real.exp (-γ ^ 2 / (2 * (K : ℝ) * c ^ 2)) = Real.exp (-ρ) := by
          congr 1
          dsimp only [γ]
          rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ρ * (K : ℝ))]
          field_simp [hK_pos.ne', hc_pos.ne']
        have hbad_sum : ∑ j ∈ Finset.range K,
              P.real {ω | 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg} ≤
            Real.exp (-ρ) := by
          have hj_le : ∀ j ∈ Finset.range K,
              P.real {ω | 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg} ≤ μ := fun j _ ↦ by
            have hc_div : c / νg = phi p νg κf κg ε0 R σ α μ s :=
              mul_div_cancel_left₀ _ hνg_pos.ne'
            have hsub_j : {ω | 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg} ⊆
                {ω | phi p νg κf κg ε0 R σ α μ s ≤ ‖slpmmDual C G v0 v σ α x0 ξ j ω‖} := by
              intro ω hω
              change 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg at hω
              change phi p νg κf κg ε0 R σ α μ s ≤ ‖slpmmDual C G v0 v σ α x0 ξ j ω‖
              rw [hc_div] at hω
              linarith
            exact (measureReal_mono hsub_j).trans
              (measureReal_norm_slpmmDual_ge_le hC_ne hC_comp hC_conv hC_diam
                hG_meas hv0_meas hv_meas hG_bdd hv0_bdd hv_bdd hκg hv_sub
                hσ_pos hα_pos hx0 hxHat hε0 hslater hξ hξ_indep hξ_ident hμ_pos hs1 j)
          calc ∑ j ∈ Finset.range K,
                P.real {ω | 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg}
              ≤ ∑ _j ∈ Finset.range K, μ := Finset.sum_le_sum hj_le
            _ = (K : ℝ) * μ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = Real.exp (-ρ) := by
                dsimp only [μ]
                exact mul_div_cancel₀ _ hK_pos.ne'
        calc P.real E3
            ≤ P.real {ω | γ ≤ dualInnerProcess C G v0 v σ α x0 ξ xStar K ω} :=
              measureReal_mono hE3_sub
          _ ≤ Real.exp (-γ ^ 2 / (2 * (K : ℝ) * c ^ 2)) +
              ∑ j ∈ Finset.range K,
                P.real {ω | 0 < ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ - c / νg} := hl13
          _ ≤ Real.exp (-ρ) + Real.exp (-ρ) := by rw [hexp_eq]; linarith
          _ = 2 * Real.exp (-ρ) := by ring
    let Good : Set Ω := {ω |
      fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) - fObj Pξ F xStar ≤
        rhsDual + 2 * σo * ρ / Real.sqrt (K : ℝ) + theta5 νg κf R / Real.sqrt (K : ℝ)}
    have hcov : Set.univ ⊆ Good ∪ (E1 ∪ (E2 ∪ E3)) := fun ω _ ↦ by
      by_cases h1 : ω ∈ E1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : ω ∈ E2
        · exact Or.inr (Or.inr (Or.inl h2))
        · by_cases h3 : ω ∈ E3
          · exact Or.inr (Or.inr (Or.inr h3))
          · left
            have ha1 : A1 ω ≤ ρ * σo / Real.sqrt (K : ℝ) := not_lt.mp h1
            have ha2 : A2 ω ≤ ρ * σo / Real.sqrt (K : ℝ) := not_lt.mp h2
            have ha3 : (1 / (K : ℝ)) * dualInnerProcess C G v0 v σ α x0 ξ xStar K ω ≤ rhsDual :=
              not_lt.mp h3
            have hd := hdet ω
            change fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) - fObj Pξ F xStar ≤
              rhsDual + 2 * σo * ρ / Real.sqrt (K : ℝ) + theta5 νg κf R / Real.sqrt (K : ℝ)
            have htwo : ρ * σo / Real.sqrt (K : ℝ) + ρ * σo / Real.sqrt (K : ℝ) =
                2 * σo * ρ / Real.sqrt (K : ℝ) := by ring
            linarith
    have huniv : (1 : ℝ) ≤ P.real (Good ∪ (E1 ∪ (E2 ∪ E3))) := by
      have h1 : P.real Set.univ = 1 := probReal_univ
      rw [← h1]
      exact measureReal_mono hcov
    have hu1 := measureReal_union_le (μ := P) Good (E1 ∪ (E2 ∪ E3))
    have hu2 := measureReal_union_le (μ := P) E1 (E2 ∪ E3)
    have hu3 := measureReal_union_le (μ := P) E2 E3
    change 1 - 2 * Real.exp (-ρ ^ 2 / 3) - 2 * Real.exp (-ρ) ≤ P.real Good
    linarith

end HighProbObjectiveRate

end Papers.arxiv_2106_11577
