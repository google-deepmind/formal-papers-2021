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

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Independence.CondExp

/-!
# Expected Convergence Rates for SLPMM

Expected constraint violation and expected objective optimality gap bounds for the Cesàro-averaged
iterate of the SLPMM algorithm, together with the resulting `O(1 / √K)` expected convergence rates
under step parameters `α = √K` and `σ = 1 / √K`, for Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao
Xiao, *Solving Stochastic Optimization with Expectation Constraints Efficiently by a Stochastic
Augmented Lagrangian-Type Algorithm* (`arXiv:2106.11577v3`).

## Main declarations

* `Papers.arxiv_2106_11577.gVec_ofLp_le_of_slpmmStep`,
  `Papers.arxiv_2106_11577.integral_gVec_slpmmAvg_le`: one-step and Cesàro-averaged expected
  constraint violation bounds.
* `Papers.arxiv_2106_11577.F_slpmmStep_le`,
  `Papers.arxiv_2106_11577.integral_fObj_slpmmAvg_sub_le`: one-step and Cesàro-averaged expected
  objective suboptimality bounds.
* `Papers.arxiv_2106_11577.expected_constraint_rate`,
  `Papers.arxiv_2106_11577.expected_objective_rate`: `O(1 / √K)` expected constraint violation
  and objective gap rates for `1 ≤ K`.

## Source correspondence

* Section 3, Lemma 7 (``, ``): `gVec_ofLp_le_of_slpmmStep`,
  `integral_gVec_slpmmAvg_le` (proved without requiring `2 α - p κ_g^2 σ > 0`).
* Section 3, Lemma 8 (``, ``–``, ``):
  `F_slpmmStep_le`, `integral_fObj_slpmmAvg_sub_le`.
* Section 3, Theorem 1 (`` `(i)` and `(ii)`): `expected_constraint_rate`
  (generalized from `K > max(1, p κ_g^2 / 2)` to `1 ≤ K`) and `expected_objective_rate`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_11577

/-! ### Internal Euclidean, convexity, and conditional expectation helpers -/

section Helpers

private lemma nonempty_of_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra! hemp
  have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hemp]
  exact one_ne_zero ((measure_univ (μ := P)).symm.trans h0)

private lemma isProbabilityMeasure_of_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} {Y : Ω → Ξ}
    (hY : Measurable Y) (hmap : Measure.map Y P = Pξ) :
    IsProbabilityMeasure Pξ := by
  refine ⟨?_⟩
  rw [← hmap, Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma euclidean_norm_sq_eq_sum {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ i : Fin m, (y.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma abs_ofLp_le_norm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |y.ofLp i| ≤ ‖y‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg y), euclidean_norm_sq_eq_sum]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y.ofLp j)) (mem_univ i))

private lemma max_zero_sq_le_sq_of_le {a b : ℝ} (hab : a ≤ b) :
    (max a 0) ^ 2 ≤ b ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_pow two_ne_zero]
    exact sq_nonneg b
  · rw [max_eq_left ha]
    exact pow_le_pow_left₀ ha hab 2

private lemma convexOn_of_subgrad {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ x ∈ C, ∀ y ∈ C, f x + ⟪u x, y - x⟫_ℝ ≤ f y) :
    ConvexOn ℝ C f := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set w := a • x + b • y
  have hw : w ∈ C := hC hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hsub w hw x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hsub w hw y hy) hb
  have hcomb : a * ⟪u w, x - w⟫_ℝ + b * ⟪u w, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - w) + b • (y - w) = 0 := by
      dsimp only [w]
      calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    rw [hzero, inner_zero_right]
  have hfw : a * f w + b * f w = f w := by linear_combination f w * hab
  linarith

private lemma integral_comp_prodMk_eq_of_indep {α Ξ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    (ℱ : Filtration ℕ mΩ) (k : ℕ)
    {X : Ω → α} {Y : Ω → Ξ} {f : α × Ξ → ℝ}
    (hX : Measurable[ℱ k] X) (hY : Measurable Y)
    (hindep : Indep (MeasurableSpace.comap Y inferInstance) (ℱ k) P)
    (hmap : Measure.map Y P = Pξ)
    (hf : StronglyMeasurable f)
    (hint : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P = ∫ ω, (∫ z, f (X ω, z) ∂Pξ) ∂P := by
  rw [← integral_condExp (ℱ.le k)]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le k) hX hY hindep hf hint] with ω hω
  rw [hω, hmap]

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range K, f k ω) P ∧
      ∫ ω, (∑ k ∈ Finset.range K, f k ω) ∂P = ∑ k ∈ Finset.range K, ∫ ω, f k ω ∂P := by
  induction K with
  | zero => simp
  | succ m ih =>
    have heq : (fun ω ↦ ∑ k ∈ Finset.range (m + 1), f k ω) =
        (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) + f m := by
      funext ω; exact Finset.sum_range_succ _ m
    refine ⟨?_, ?_⟩
    · rw [heq]; exact ih.1.add (hf m)
    · simp_rw [Finset.sum_range_succ]
      rw [integral_add ih.1 (hf m), ih.2]

private lemma norm_slpmmDual_le {n p : ℕ} {Ξ Ω : Type*}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ≤ (k : ℝ) * (σ * beta0 p νg κg R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_norm_slpmmDual_succ_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd
      hκg hσ hα hx0 ξ k ω
    have hle := (abs_le.mp hstep).2
    push_cast
    linarith

private lemma measurable_slpmmAvg {n p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (x0 : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (K : ℕ) :
    Measurable (slpmmAvg C G v0 v σ α x0 ξ K) := by
  have hprimal : ∀ k, Measurable (slpmmPrimal C G v0 v σ α x0 ξ k) := fun k ↦
    ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ k).fst).mono
      ((prefixFiltration ξ hξ).le k) le_rfl
  have hsum : Measurable (fun ω ↦ ∑ k ∈ Finset.range K, slpmmPrimal C G v0 v σ α x0 ξ k ω) := by
    induction K with
    | zero => exact measurable_const
    | succ m ih =>
      have heq : (fun ω ↦ ∑ k ∈ Finset.range (m + 1), slpmmPrimal C G v0 v σ α x0 ξ k ω) =
          fun ω ↦ (∑ k ∈ Finset.range m, slpmmPrimal C G v0 v σ α x0 ξ k ω) +
            slpmmPrimal C G v0 v σ α x0 ξ m ω := by
        funext ω; exact Finset.sum_range_succ _ m
      rw [heq]
      exact ih.add (hprimal m)
  exact hsum.const_smul (K : ℝ)⁻¹

private lemma kappa3_pos (p : ℕ) {νg κg ε0 R : ℝ}
    (hνg : 0 ≤ νg) (hκg : 0 ≤ κg) (hR : 0 ≤ R) (hε0 : 0 < ε0) :
    0 < kappa3 p νg κg ε0 R := by
  set b : ℝ := beta0 p νg κg R
  have hb : 0 ≤ b := by
    dsimp only [b]
    rw [beta0_def]
    positivity
  set x : ℝ := 32 * b ^ 2 / ε0 ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hxlog : -1 ≤ x * Real.log x := by
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, zero_mul]
      norm_num
    · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      rw [Real.log_inv] at hinv
      have h1 : 1 - x⁻¹ ≤ Real.log x := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hx_pos.le
      have hsimp : x * (1 - x⁻¹) = x - 1 := by field_simp [hx_pos.ne']
      linarith
  have hlog_term : -(ε0 / 4) ≤ (8 * b ^ 2 / ε0) * Real.log (32 * b ^ 2 / ε0 ^ 2) := by
    have heq : (8 * b ^ 2 / ε0) * Real.log (32 * b ^ 2 / ε0 ^ 2) =
        (ε0 / 4) * (x * Real.log x) := by
      dsimp only [x]
      field_simp [hε0.ne']
      ring
    rw [heq]
    nlinarith
  rw [kappa3_def]
  dsimp only [b] at hb hlog_term
  linarith

end Helpers

/-! ### Expected constraint violation bound -/

section ConstraintViolation

variable {n p : ℕ} {Ξ Ω : Type*}

/-- Deterministic one-step upper bound on coordinate `i` of `gk` in terms of the dual multiplier
increment `λ^{k+1}_i - λ^k_i` and `‖λ^k‖`. -/
theorem gVec_ofLp_le_of_slpmmStep {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ C)
    {κf νg κg : ℝ}
    (lamk : EuclideanSpace ℝ (Fin p)) (v0k : EuclideanSpace ℝ (Fin n))
    (gk : EuclideanSpace ℝ (Fin p)) (vk : Fin p → EuclideanSpace ℝ (Fin n))
    (hv0k : ‖v0k‖ ≤ κf) (hgk : ‖gk‖ ≤ νg) (hvk : ∀ i : Fin p, ‖vk i‖ ≤ κg)
    (hκg : 0 ≤ κg) (i : Fin p) :
    let xk1 := slpmmStep C σ α xk lamk v0k gk vk
    let lamk1 := slpmmDualStep σ lamk gk vk xk xk1
    gk.ofLp i ≤
      (1 / σ) * (lamk1.ofLp i - lamk.ofLp i) +
        (κg / α) * (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) := by
  intro xk1 lamk1
  have hmax : lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ) ≤ lamk1.ofLp i := by
    dsimp only [lamk1]
    rw [slpmmDualStep_ofLp_apply]
    exact le_max_left _ 0
  have hlin : gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ ≤ (1 / σ) * (lamk1.ofLp i - lamk.ofLp i) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ) ≤ lamk1.ofLp i - lamk.ofLp i by linarith)
      (by positivity : 0 ≤ 1 / σ)
    have hleft : (1 / σ) * (σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ)) =
        gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ := by
      field_simp [hσ.ne']
    linarith
  have hcs : -⟪vk i, xk1 - xk⟫_ℝ ≤ κg * ‖xk1 - xk‖ := by
    have h1 := abs_real_inner_le_norm (vk i) (xk1 - xk)
    have h2 : ‖vk i‖ * ‖xk1 - xk‖ ≤ κg * ‖xk1 - xk‖ :=
      mul_le_mul_of_nonneg_right (hvk i) (norm_nonneg _)
    linarith [(abs_le.mp h1).1]
  have hstep := norm_slpmmStep_sub_le hC_ne hC_comp hC_conv hσ hα hxk lamk v0k gk vk
    hv0k hgk hvk hκg
  have hmul_step : κg * ‖xk1 - xk‖ ≤
      (κg / α) * (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) := by
    calc κg * ‖xk1 - xk‖
        ≤ κg * ((1 / α) *
            (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ)) :=
          mul_le_mul_of_nonneg_left hstep hκg
      _ = (κg / α) *
            (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) := by
          ring
  linarith

/-- Expected constraint violation bound for the Cesàro-averaged iterate `x̂^K` in terms of the
expected dual multiplier norms over `K ≥ 1` iterations. -/
theorem integral_gVec_slpmmAvg_le [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ j : Fin p, Measurable (Function.uncurry fun x z ↦ v x z j))
    (hG_conv : ∀ j z, ConvexOn ℝ C fun x ↦ (G x z).ofLp j)
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (j : Fin p), ‖v x z j‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ k, Measure.map (ξ k) P = Pξ)
    {K : ℕ} (hK : 1 ≤ K) (i : Fin p) :
    ∫ ω, (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ∂P ≤
      (1 / (σ * (K : ℝ))) * ∫ ω, (slpmmDual C G v0 v σ α x0 ξ K ω).ofLp i ∂P +
        (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
        (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) *
          ∑ k ∈ Finset.range K, ∫ ω, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ∂P := by
  let ℱ := prefixFiltration ξ hξ
  let xk := fun k ω ↦ slpmmPrimal C G v0 v σ α x0 ξ k ω
  let lamk := fun k ω ↦ slpmmDual C G v0 v σ α x0 ξ k ω
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPξ_prob : IsProbabilityMeasure Pξ := isProbabilityMeasure_of_map (hξ 0) (hξ_ident 0)
  have hG_int : ∀ x ∈ C, Integrable (G x) Pξ := fun x hx ↦
    Integrable.of_bound
      (hG_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
      νg (Filter.Eventually.of_forall fun z ↦ hG_bdd x hx z)
  have hg_bdd : ∀ x ∈ C, |(gVec Pξ G x).ofLp i| ≤ νg := fun x hx ↦ by
    calc |(gVec Pξ G x).ofLp i|
        ≤ ‖gVec Pξ G x‖ := abs_ofLp_le_norm _ i
      _ = ‖∫ z, G x z ∂Pξ‖ := by rw [gVec_def]
      _ ≤ ∫ z, ‖G x z‖ ∂Pξ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ξ, νg ∂Pξ :=
          integral_mono (hG_int x hx).norm (integrable_const νg) fun z ↦ hG_bdd x hx z
      _ = νg := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hproj_meas : Measurable (fun y : EuclideanSpace ℝ (Fin p) ↦ y.ofLp i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  have hg_coord_sm : StronglyMeasurable (fun x ↦ (gVec Pξ G x).ofLp i) :=
    (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable (stronglyMeasurable_gVec hG_meas)
  have hxk_meas_ℱ : ∀ k, Measurable[ℱ k] (xk k) := fun k ↦
    (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ k).fst
  have hxk_meas : ∀ k, Measurable (xk k) := fun k ↦ (hxk_meas_ℱ k).mono (ℱ.le k) le_rfl
  have hlam_meas : ∀ k, Measurable (lamk k) := fun k ↦
    ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
      hσ hα x0 hξ k).snd).mono (ℱ.le k) le_rfl
  have hlam_int : ∀ k, Integrable (lamk k) P := fun k ↦
    Integrable.of_bound (hlam_meas k).stronglyMeasurable.aestronglyMeasurable
      ((k : ℝ) * (σ * beta0 p νg κg R))
      (Filter.Eventually.of_forall fun ω ↦
        norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα hx0 ξ k ω)
  have hlam_coord_int : ∀ k, Integrable (fun ω ↦ (lamk k ω).ofLp i) P := fun k ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp (hlam_int k)
  have hg_xk_int : ∀ k, Integrable (fun ω ↦ (gVec Pξ G (xk k ω)).ofLp i) P := fun k ↦
    Integrable.of_bound (hg_coord_sm.comp_measurable (hxk_meas k)).aestronglyMeasurable νg
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hg_bdd _ (slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω))
  have hg_avg_int : Integrable (fun ω ↦ (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i) P :=
    Integrable.of_bound
      (hg_coord_sm.comp_measurable
        (measurable_slpmmAvg hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ
          K)).aestronglyMeasurable
      νg (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hg_bdd _ (slpmmAvg_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ hK ω))
  -- Stepwise expectation inequality for each k
  let c0 : ℝ := (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ)
  let c1 : ℝ := Real.sqrt (p : ℝ) * κg ^ 2 / α
  have hstep_int : ∀ k,
      ∫ ω, (gVec Pξ G (xk k ω)).ofLp i ∂P ≤
        (1 / σ) * (∫ ω, (lamk (k + 1) ω).ofLp i ∂P - ∫ ω, (lamk k ω).ofLp i ∂P) +
          c0 + c1 * ∫ ω, ‖lamk k ω‖ ∂P := fun k ↦ by
    let fG : EuclideanSpace ℝ (Fin n) × Ξ → ℝ := fun q ↦ (G q.1 q.2).ofLp i
    have hfG_sm : StronglyMeasurable fG :=
      (hproj_meas.comp hG_meas).stronglyMeasurable
    have hfG_int : Integrable (fun ω ↦ fG (xk k ω, ξ k ω)) P :=
      Integrable.of_bound
        (hfG_sm.comp_measurable ((hxk_meas k).prodMk (hξ k))).aestronglyMeasurable νg
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_ofLp_le_norm _ i).trans
            (hG_bdd _ (slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω) (ξ k ω)))
    have hindep : Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P :=
      (hξ_indep.indep_prefixFiltration hξ k).symm
    have hident_G : ∫ ω, fG (xk k ω, ξ k ω) ∂P = ∫ ω, (gVec Pξ G (xk k ω)).ofLp i ∂P := by
      rw [integral_comp_prodMk_eq_of_indep ℱ k (hxk_meas_ℱ k) (hξ k) hindep (hξ_ident k)
        hfG_sm hfG_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hmem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
      exact (gVec_ofLp_apply (hG_int _ hmem) i).symm
    have hpt : ∀ ω, fG (xk k ω, ξ k ω) ≤
        (1 / σ) * ((lamk (k + 1) ω).ofLp i - (lamk k ω).ofLp i) + c0 + c1 * ‖lamk k ω‖ := fun ω ↦ by
      have hmem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
      have ha2 := gVec_ofLp_le_of_slpmmStep hC_ne hC_comp hC_conv hσ hα hmem (lamk k ω)
        (v0 (xk k ω) (ξ k ω)) (G (xk k ω) (ξ k ω)) (v (xk k ω) (ξ k ω))
        (hv0_bdd _ hmem _) (hG_bdd _ hmem _) (hv_bdd _ hmem _) hκg i
      have hlam_succ : slpmmDualStep σ (lamk k ω) (G (xk k ω) (ξ k ω)) (v (xk k ω) (ξ k ω))
          (xk k ω) (slpmmStep C σ α (xk k ω) (lamk k ω) (v0 (xk k ω) (ξ k ω))
            (G (xk k ω) (ξ k ω)) (v (xk k ω) (ξ k ω))) = lamk (k + 1) ω :=
        (slpmmDual_succ C G v0 v σ α x0 ξ k ω).symm
      dsimp only at ha2
      rw [hlam_succ] at ha2
      dsimp only [fG, c0, c1]
      linarith [show (κg / α) * (κf + Real.sqrt (p : ℝ) * κg * ‖lamk k ω‖ +
            Real.sqrt (p : ℝ) * νg * κg * σ) =
          (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
            (Real.sqrt (p : ℝ) * κg ^ 2 / α) * ‖lamk k ω‖ by ring]
    have hrhs_int1 : Integrable (fun ω ↦ (1 / σ) * ((lamk (k + 1) ω).ofLp i - (lamk k ω).ofLp i))
        P := ((hlam_coord_int (k + 1)).sub (hlam_coord_int k)).const_mul (1 / σ)
    have hrhs_int2 : Integrable (fun _ : Ω ↦ c0) P := integrable_const c0
    have hrhs_int3 : Integrable (fun ω ↦ c1 * ‖lamk k ω‖) P := (hlam_int k).norm.const_mul c1
    have hrhs_int : Integrable
        (fun ω ↦ (1 / σ) * ((lamk (k + 1) ω).ofLp i - (lamk k ω).ofLp i) + c0 + c1 * ‖lamk k ω‖)
        P := (hrhs_int1.add hrhs_int2).add hrhs_int3
    have hint_le := integral_mono hfG_int hrhs_int hpt
    have hrhs12 : Integrable
        (fun ω ↦ (1 / σ) * ((lamk (k + 1) ω).ofLp i - (lamk k ω).ofLp i) + c0) P :=
      hrhs_int1.add hrhs_int2
    rw [hident_G, integral_add hrhs12 hrhs_int3,
      integral_add hrhs_int1 hrhs_int2, integral_const_mul,
      integral_sub (hlam_coord_int (k + 1)) (hlam_coord_int k),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
    exact hint_le
  -- Sum over k ∈ range K and telescope
  have hsum_le : ∑ k ∈ Finset.range K, ∫ ω, (gVec Pξ G (xk k ω)).ofLp i ∂P ≤
      (1 / σ) * ∫ ω, (lamk K ω).ofLp i ∂P + (K : ℝ) * c0 +
        c1 * ∑ k ∈ Finset.range K, ∫ ω, ‖lamk k ω‖ ∂P := by
    calc ∑ k ∈ Finset.range K, ∫ ω, (gVec Pξ G (xk k ω)).ofLp i ∂P
        ≤ ∑ k ∈ Finset.range K,
            ((1 / σ) * (∫ ω, (lamk (k + 1) ω).ofLp i ∂P - ∫ ω, (lamk k ω).ofLp i ∂P) +
              c0 + c1 * ∫ ω, ‖lamk k ω‖ ∂P) :=
          Finset.sum_le_sum fun k _ ↦ hstep_int k
      _ = (1 / σ) * ∑ k ∈ Finset.range K,
            (∫ ω, (lamk (k + 1) ω).ofLp i ∂P - ∫ ω, (lamk k ω).ofLp i ∂P) +
          (K : ℝ) * c0 + c1 * ∑ k ∈ Finset.range K, ∫ ω, ‖lamk k ω‖ ∂P := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      _ = (1 / σ) * ∫ ω, (lamk K ω).ofLp i ∂P + (K : ℝ) * c0 +
            c1 * ∑ k ∈ Finset.range K, ∫ ω, ‖lamk k ω‖ ∂P := by
          rw [Finset.sum_range_sub (fun k ↦ ∫ ω, (lamk k ω).ofLp i ∂P) K]
          have h0 : ∫ ω, (lamk 0 ω).ofLp i ∂P = 0 := by simp [lamk]
          rw [h0, sub_zero]
  -- Jensen's inequality on gVec_i
  have hg_conv := convexOn_gVec_ofLp hC_conv hG_conv hG_int i
  have hjensen_pt : ∀ ω, (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ≤
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (gVec Pξ G (xk k ω)).ofLp i := fun ω ↦ by
    have hw_nn : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ (K : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hK_pos.le
    have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
    have hmem : ∀ k ∈ Finset.range K, xk k ω ∈ C := fun k _ ↦
      slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
    have hj := hg_conv.map_sum_le hw_nn hw_sum hmem
    rw [← Finset.smul_sum, ← slpmmAvg_def] at hj
    refine hj.trans_eq ?_
    simp only [smul_eq_mul, ← Finset.mul_sum, one_div]
  obtain ⟨hsum_g_int, hsum_g_eq⟩ :=
    integrable_sum_range K (fun k ω ↦ (gVec Pξ G (xk k ω)).ofLp i) hg_xk_int
  have hjensen_int := integral_mono hg_avg_int (hsum_g_int.const_mul (1 / (K : ℝ))) hjensen_pt
  rw [integral_const_mul, hsum_g_eq] at hjensen_int
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (K : ℝ))
  refine hjensen_int.trans (hdiv.trans_eq ?_)
  dsimp only [c0, c1, lamk]
  field_simp [hσ.ne', hα.ne', hK_pos.ne']

end ConstraintViolation

/-! ### Expected objective reduction bound -/

section ObjectiveReduction

variable {n p : ℕ} {Ξ Ω : Type*}

/-- Deterministic one-step upper bound on `F xk z_ξ` relative to any comparison point `z ∈ C`,
combining subproblem optimality, objective/constraint subgradient inequalities, and proximal
completion of squares. -/
theorem F_slpmmStep_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {κf : ℝ} (hv0_bdd : ∀ x ∈ C, ∀ z_ξ, ‖v0 x z_ξ‖ ≤ κf)
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z_ξ, F x z_ξ + ⟪v0 x z_ξ, y - x⟫_ℝ ≤ F y z_ξ)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z_ξ (i : Fin p),
      (G x z_ξ).ofLp i + ⟪v x z_ξ i, y - x⟫_ℝ ≤ (G y z_ξ).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {xk z : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ C) (hz : z ∈ C)
    (lamk : EuclideanSpace ℝ (Fin p)) (z_ξ : Ξ) :
    let xk1 := slpmmStep C σ α xk lamk (v0 xk z_ξ) (G xk z_ξ) (v xk z_ξ)
    let lamk1 := slpmmDualStep σ lamk (G xk z_ξ) (v xk z_ξ) xk xk1
    F xk z_ξ ≤
      F z z_ξ + κf ^ 2 / (2 * α) - (1 / (2 * σ)) * (‖lamk1‖ ^ 2 - ‖lamk‖ ^ 2) +
        ⟪lamk, G z z_ξ⟫_ℝ + (σ / 2) * ‖G z z_ξ‖ ^ 2 +
        (α / 2) * (‖z - xk‖ ^ 2 - ‖z - xk1‖ ^ 2) := by
  intro xk1 lamk1
  set v0k := v0 xk z_ξ
  set gk := G xk z_ξ
  set vk := v xk z_ξ
  have hopt := opt_x_step_le hC_ne hC_comp hC_conv hσ hα xk lamk v0k gk vk hz
  dsimp only at hopt
  have hsub_F : ⟪v0k, z - xk⟫_ℝ ≤ F z z_ξ - F xk z_ξ := by
    linarith [hv0_sub xk hxk z hz z_ξ]
  have hyoung : -⟪v0k, xk1 - xk⟫_ℝ - (α / 2) * ‖xk1 - xk‖ ^ 2 ≤ κf ^ 2 / (2 * α) := by
    have hcs : -⟪v0k, xk1 - xk⟫_ℝ ≤ κf * ‖xk1 - xk‖ := by
      have h1 := abs_real_inner_le_norm v0k (xk1 - xk)
      have h2 : ‖v0k‖ * ‖xk1 - xk‖ ≤ κf * ‖xk1 - xk‖ :=
        mul_le_mul_of_nonneg_right (hv0_bdd xk hxk z_ξ) (norm_nonneg _)
      linarith [(abs_le.mp h1).1]
    have hsq : κf * ‖xk1 - xk‖ - (α / 2) * ‖xk1 - xk‖ ^ 2 ≤ κf ^ 2 / (2 * α) := by
      have hdiff : κf ^ 2 / (2 * α) - (κf * ‖xk1 - xk‖ - (α / 2) * ‖xk1 - xk‖ ^ 2) =
          (α * ‖xk1 - xk‖ - κf) ^ 2 / (2 * α) := by
        field_simp [hα.ne']
        ring
      have hnn : 0 ≤ (α * ‖xk1 - xk‖ - κf) ^ 2 / (2 * α) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
    linarith
  have hdual_sum :
      (1 / (2 * σ)) *
        ∑ i : Fin p, (max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, z - xk⟫_ℝ)) 0) ^ 2 ≤
      (1 / (2 * σ)) * ‖lamk‖ ^ 2 + ⟪lamk, G z z_ξ⟫_ℝ + (σ / 2) * ‖G z z_ξ‖ ^ 2 := by
    have h1 :
        ∑ i : Fin p, (max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, z - xk⟫_ℝ)) 0) ^ 2 ≤
        ∑ i : Fin p, (lamk.ofLp i + σ * (G z z_ξ).ofLp i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ max_zero_sq_le_sq_of_le ?_
      have hsub_G := hv_sub xk hxk z hz z_ξ i
      nlinarith
    have h2 : ∑ i : Fin p, (lamk.ofLp i + σ * (G z z_ξ).ofLp i) ^ 2 =
        ‖lamk‖ ^ 2 + 2 * σ * ⟪lamk, G z z_ξ⟫_ℝ + σ ^ 2 * ‖G z z_ξ‖ ^ 2 := by
      have hin : ⟪lamk, G z z_ξ⟫_ℝ = ∑ i : Fin p, lamk.ofLp i * (G z z_ξ).ofLp i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      have hmid : ∑ i : Fin p, 2 * lamk.ofLp i * (σ * (G z z_ξ).ofLp i) =
          2 * σ * ∑ i : Fin p, lamk.ofLp i * (G z z_ξ).ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [euclidean_norm_sq_eq_sum, euclidean_norm_sq_eq_sum, hin]
      simp only [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hmid]
    have hmul := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity : 0 ≤ 1 / (2 * σ))
    refine hmul.trans_eq ?_
    field_simp [hσ.ne']
  linarith

/-- Expected objective optimality gap bound for the Cesàro-averaged iterate `x̂^K` against any
feasible comparison point `z ∈ feasibleSet C Pξ G` over `K ≥ 1` iterations. -/
theorem integral_fObj_slpmmAvg_sub_le [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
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
    (hF_int : ∀ x ∈ C, Integrable (F x) Pξ)
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z, F x z + ⟪v0 x z, y - x⟫_ℝ ≤ F y z)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ k, Measure.map (ξ k) P = Pξ)
    {K : ℕ} (hK : 1 ≤ K)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ feasibleSet C Pξ G) :
    (∫ ω, fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) ∂P) - fObj Pξ F z ≤
      κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2 + (α / (2 * (K : ℝ))) * R ^ 2 := by
  obtain ⟨hzC, hz_feas⟩ := mem_feasibleSet_iff.mp hz
  let ℱ := prefixFiltration ξ hξ
  let xk := fun k ω ↦ slpmmPrimal C G v0 v σ α x0 ξ k ω
  let lamk := fun k ω ↦ slpmmDual C G v0 v σ α x0 ξ k ω
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPξ_prob : IsProbabilityMeasure Pξ := isProbabilityMeasure_of_map (hξ 0) (hξ_ident 0)
  have hGz_meas : Measurable (G z) := hG_meas.comp (measurable_const.prodMk measurable_id)
  have hGz_int : Integrable (G z) Pξ :=
    Integrable.of_bound hGz_meas.stronglyMeasurable.aestronglyMeasurable νg
      (Filter.Eventually.of_forall fun z' ↦ hG_bdd z hzC z')
  have hfObj_sm : StronglyMeasurable (fObj Pξ F) := stronglyMeasurable_fObj hF_meas
  have hfObj_bdd : ∀ x ∈ C, |fObj Pξ F x| ≤ |fObj Pξ F x0| + κf * R := fun x hx ↦ by
    have hdiff : |fObj Pξ F x - fObj Pξ F x0| ≤ κf * R := by
      rw [fObj_def, fObj_def, ← integral_sub (hF_int x hx) (hF_int x0 hx0)]
      calc |∫ z', (F x z' - F x0 z') ∂Pξ|
          ≤ ∫ z', ‖F x z' - F x0 z'‖ ∂Pξ := by
            have hn := norm_integral_le_integral_norm (μ := Pξ) (fun z' ↦ F x z' - F x0 z')
            rwa [Real.norm_eq_abs] at hn
        _ ≤ ∫ _ : Ξ, (κf * R) ∂Pξ :=
            integral_mono ((hF_int x hx).sub (hF_int x0 hx0)).norm (integrable_const _) fun z' ↦ by
              rw [Real.norm_eq_abs]
              exact abs_sub_le_of_subgrad_bdd hC_diam hv0_sub hv0_bdd hx hx0 z'
        _ = κf * R := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have htri := abs_add_le (fObj Pξ F x0) (fObj Pξ F x - fObj Pξ F x0)
    rw [add_sub_cancel] at htri
    exact htri.trans (by linarith)
  have hxk_meas_ℱ : ∀ k, Measurable[ℱ k] (xk k) := fun k ↦
    (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ k).fst
  have hxk_meas : ∀ k, Measurable (xk k) := fun k ↦ (hxk_meas_ℱ k).mono (ℱ.le k) le_rfl
  have hlam_meas_ℱ : ∀ k, Measurable[ℱ k] (lamk k) := fun k ↦
    (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ k).snd
  have hlam_meas : ∀ k, Measurable (lamk k) := fun k ↦ (hlam_meas_ℱ k).mono (ℱ.le k) le_rfl
  have hf_xk_int : ∀ k, Integrable (fun ω ↦ fObj Pξ F (xk k ω)) P := fun k ↦
    Integrable.of_bound (hfObj_sm.comp_measurable (hxk_meas k)).aestronglyMeasurable
      (|fObj Pξ F x0| + κf * R)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hfObj_bdd _ (slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω))
  have hf_avg_int : Integrable (fun ω ↦ fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω)) P :=
    Integrable.of_bound
      (hfObj_sm.comp_measurable
        (measurable_slpmmAvg hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ
          K)).aestronglyMeasurable
      (|fObj Pξ F x0| + κf * R)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hfObj_bdd _ (slpmmAvg_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ hK ω))
  have hlam_sq_int : ∀ k, Integrable (fun ω ↦ ‖lamk k ω‖ ^ 2) P := fun k ↦
    Integrable.of_bound
      ((continuous_norm.measurable.comp (hlam_meas k)).stronglyMeasurable.aestronglyMeasurable.pow
        2)
      (((k : ℝ) * (σ * beta0 p νg κg R)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα hx0 ξ k ω) 2)
  have hdist_sq_int : ∀ k, Integrable (fun ω ↦ ‖z - xk k ω‖ ^ 2) P := fun k ↦
    Integrable.of_bound
      ((continuous_norm.measurable.comp
          (measurable_const.sub (hxk_meas k))).stronglyMeasurable.aestronglyMeasurable.pow 2)
      (R ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hC_diam z hzC _ (slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω)) 2)
  -- Stepwise expectation inequality for each k
  let cStep : ℝ := fObj Pξ F z + κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2
  have hstep_int : ∀ k,
      ∫ ω, fObj Pξ F (xk k ω) ∂P ≤
        cStep - (1 / (2 * σ)) * (∫ ω, ‖lamk (k + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖lamk k ω‖ ^ 2 ∂P) +
          (α / 2) * (∫ ω, ‖z - xk k ω‖ ^ 2 ∂P - ∫ ω, ‖z - xk (k + 1) ω‖ ^ 2 ∂P) := fun k ↦ by
    have hindep : Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P :=
      (hξ_indep.indep_prefixFiltration hξ k).symm
    -- Integrability and expectation of F (xk k ω) (ξ k ω)
    have hFx0_meas : Measurable (F x0) := hF_meas.comp (measurable_const.prodMk measurable_id)
    have hFx0_ξ_int : Integrable (fun ω ↦ F x0 (ξ k ω)) P := by
      have h1 : Integrable (F x0) (Measure.map (ξ k) P) := by
        rw [hξ_ident k]
        exact hF_int x0 hx0
      exact (integrable_map_measure hFx0_meas.stronglyMeasurable.aestronglyMeasurable
        (hξ k).aemeasurable).mp h1
    have hFxk_int : Integrable (fun ω ↦ F (xk k ω) (ξ k ω)) P := by
      have hdom : Integrable (fun ω ↦ ‖F x0 (ξ k ω)‖ + κf * R) P :=
        hFx0_ξ_int.norm.add (integrable_const _)
      refine hdom.mono'
        (hF_meas.comp ((hxk_meas k).prodMk (hξ k))).stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hmem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
      have hsub := abs_sub_le_of_subgrad_bdd hC_diam hv0_sub hv0_bdd hmem hx0 (ξ k ω)
      have htri := abs_add_le (F x0 (ξ k ω)) (F (xk k ω) (ξ k ω) - F x0 (ξ k ω))
      rw [add_sub_cancel] at htri
      linarith
    have hident_F : ∫ ω, F (xk k ω) (ξ k ω) ∂P = ∫ ω, fObj Pξ F (xk k ω) ∂P :=
      integral_comp_prodMk_eq_of_indep ℱ k (hxk_meas_ℱ k) (hξ k) hindep (hξ_ident k)
        hF_meas.stronglyMeasurable hFxk_int
    -- Integrability and expectation of F z (ξ k ω)
    have hFz_meas : Measurable (F z) := hF_meas.comp (measurable_const.prodMk measurable_id)
    have hFz_ξ_int : Integrable (fun ω ↦ F z (ξ k ω)) P := by
      have h1 : Integrable (F z) (Measure.map (ξ k) P) := by
        rw [hξ_ident k]
        exact hF_int z hzC
      exact (integrable_map_measure hFz_meas.stronglyMeasurable.aestronglyMeasurable
        (hξ k).aemeasurable).mp h1
    have hident_Fz : ∫ ω, F z (ξ k ω) ∂P = fObj Pξ F z := by
      have hm := integral_map (μ := P) (hξ k).aemeasurable
        hFz_meas.stronglyMeasurable.aestronglyMeasurable
      rw [hξ_ident k] at hm
      exact hm.symm
    -- Integrability and nonpositivity of ∫ ⟪lamk k ω, G z (ξ k ω)⟫_ℝ ∂P
    let fIn : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun q ↦ ⟪q.1, G z q.2⟫_ℝ
    have hfIn_sm : StronglyMeasurable fIn :=
      (continuous_inner.measurable.comp
        (measurable_fst.prodMk (hGz_meas.comp measurable_snd))).stronglyMeasurable
    have hfIn_int : Integrable (fun ω ↦ fIn (lamk k ω, ξ k ω)) P :=
      Integrable.of_bound
        (hfIn_sm.comp_measurable ((hlam_meas k).prodMk (hξ k))).aestronglyMeasurable
        (((k : ℝ) * (σ * beta0 p νg κg R)) * νg)
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [fIn]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul
              (norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα
                hx0 ξ k ω)
              (hG_bdd z hzC (ξ k ω)) (norm_nonneg _)
              (by have : 0 ≤ beta0 p νg κg R := by rw [beta0_def]; positivity
                  positivity)))
    have hinner_nonpos : ∫ ω, fIn (lamk k ω, ξ k ω) ∂P ≤ 0 := by
      rw [integral_comp_prodMk_eq_of_indep ℱ k (hlam_meas_ℱ k) (hξ k) hindep (hξ_ident k)
        hfIn_sm hfIn_int]
      refine integral_nonpos fun ω ↦ ?_
      have hlin : (∫ z', ⟪lamk k ω, G z z'⟫_ℝ ∂Pξ) = ⟪lamk k ω, gVec Pξ G z⟫_ℝ := by
        let clm : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ (lamk k ω)
        simpa [clm, gVec_def] using (clm.integral_comp_comm hGz_int)
      rw [hlin, PiLp.inner_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonpos_of_nonpos_of_nonneg (hz_feas i)
        (slpmmDual_ofLp_nonneg C G v0 v σ α x0 ξ k ω i)
    -- Pointwise one-step bound
    have hpt : ∀ ω, F (xk k ω) (ξ k ω) ≤
        F z (ξ k ω) + (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) + fIn (lamk k ω, ξ k ω) -
          (1 / (2 * σ)) * (‖lamk (k + 1) ω‖ ^ 2 - ‖lamk k ω‖ ^ 2) +
          (α / 2) * (‖z - xk k ω‖ ^ 2 - ‖z - xk (k + 1) ω‖ ^ 2) := fun ω ↦ by
      have hmem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
      have ha8 := F_slpmmStep_le hC_ne hC_comp hC_conv hv0_bdd hv0_sub hv_sub hσ hα hmem hzC
        (lamk k ω) (ξ k ω)
      have hx_succ : slpmmStep C σ α (xk k ω) (lamk k ω) (v0 (xk k ω) (ξ k ω))
          (G (xk k ω) (ξ k ω)) (v (xk k ω) (ξ k ω)) = xk (k + 1) ω :=
        (slpmmPrimal_succ C G v0 v σ α x0 ξ k ω).symm
      have hlam_succ : slpmmDualStep σ (lamk k ω) (G (xk k ω) (ξ k ω)) (v (xk k ω) (ξ k ω))
          (xk k ω) (xk (k + 1) ω) = lamk (k + 1) ω :=
        (slpmmDual_succ C G v0 v σ α x0 ξ k ω).symm
      dsimp only at ha8
      rw [hx_succ] at ha8
      rw [hlam_succ] at ha8
      have hG_sq : (σ / 2) * ‖G z (ξ k ω)‖ ^ 2 ≤ (σ / 2) * νg ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hG_bdd z hzC (ξ k ω)) 2) (by positivity)
      dsimp only [fIn]
      linarith
    have hr1 : Integrable (fun ω ↦ F z (ξ k ω) + (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2)) P :=
      hFz_ξ_int.add (integrable_const _)
    have hr2 : Integrable (fun ω ↦ (1 / (2 * σ)) * (‖lamk (k + 1) ω‖ ^ 2 - ‖lamk k ω‖ ^ 2)) P :=
      ((hlam_sq_int (k + 1)).sub (hlam_sq_int k)).const_mul (1 / (2 * σ))
    have hr3 : Integrable (fun ω ↦ (α / 2) * (‖z - xk k ω‖ ^ 2 - ‖z - xk (k + 1) ω‖ ^ 2)) P :=
      ((hdist_sq_int k).sub (hdist_sq_int (k + 1))).const_mul (α / 2)
    have hr12 : Integrable
        (fun ω ↦ F z (ξ k ω) + (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) + fIn (lamk k ω, ξ k ω)) P :=
      hr1.add hfIn_int
    have hr123 : Integrable
        (fun ω ↦ F z (ξ k ω) + (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) + fIn (lamk k ω, ξ k ω) -
          (1 / (2 * σ)) * (‖lamk (k + 1) ω‖ ^ 2 - ‖lamk k ω‖ ^ 2)) P :=
      hr12.sub hr2
    have hr_all : Integrable
        (fun ω ↦ F z (ξ k ω) + (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) + fIn (lamk k ω, ξ k ω) -
          (1 / (2 * σ)) * (‖lamk (k + 1) ω‖ ^ 2 - ‖lamk k ω‖ ^ 2) +
          (α / 2) * (‖z - xk k ω‖ ^ 2 - ‖z - xk (k + 1) ω‖ ^ 2)) P :=
      hr123.add hr3
    have hint_le := integral_mono hFxk_int hr_all hpt
    rw [hident_F, integral_add hr123 hr3,
      integral_sub hr12 hr2, integral_add hr1 hfIn_int,
      integral_add hFz_ξ_int (integrable_const _), hident_Fz,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_sub (hlam_sq_int (k + 1)) (hlam_sq_int k),
      integral_const_mul, integral_sub (hdist_sq_int k) (hdist_sq_int (k + 1))] at hint_le
    dsimp only [cStep]
    linarith
  -- Sum over k ∈ range K and telescope
  have hsum_le : ∑ k ∈ Finset.range K, ∫ ω, fObj Pξ F (xk k ω) ∂P ≤
      (K : ℝ) * cStep + (α / 2) * R ^ 2 := by
    have htel_lam : 0 ≤ ∑ k ∈ Finset.range K,
        (∫ ω, ‖lamk (k + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖lamk k ω‖ ^ 2 ∂P) := by
      rw [Finset.sum_range_sub (fun k ↦ ∫ ω, ‖lamk k ω‖ ^ 2 ∂P) K]
      have h0 : ∫ ω, ‖lamk 0 ω‖ ^ 2 ∂P = 0 := by simp [lamk]
      rw [h0, sub_zero]
      exact integral_nonneg fun ω ↦ sq_nonneg _
    have htel_x : ∑ k ∈ Finset.range K,
        (∫ ω, ‖z - xk k ω‖ ^ 2 ∂P - ∫ ω, ‖z - xk (k + 1) ω‖ ^ 2 ∂P) ≤ R ^ 2 := by
      rw [Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖z - xk k ω‖ ^ 2 ∂P) K]
      have hx0_int : ∫ ω, ‖z - xk 0 ω‖ ^ 2 ∂P = ‖z - x0‖ ^ 2 := by
        simp [xk, probReal_univ]
      have hxK_nn : 0 ≤ ∫ ω, ‖z - xk K ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hdiam0 : ‖z - x0‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hC_diam z hzC x0 hx0) 2
      linarith
    calc ∑ k ∈ Finset.range K, ∫ ω, fObj Pξ F (xk k ω) ∂P
        ≤ ∑ k ∈ Finset.range K,
            (cStep -
              (1 / (2 * σ)) * (∫ ω, ‖lamk (k + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖lamk k ω‖ ^ 2 ∂P) +
              (α / 2) * (∫ ω, ‖z - xk k ω‖ ^ 2 ∂P - ∫ ω, ‖z - xk (k + 1) ω‖ ^ 2 ∂P)) :=
          Finset.sum_le_sum fun k _ ↦ hstep_int k
      _ = (K : ℝ) * cStep -
            (1 / (2 * σ)) * ∑ k ∈ Finset.range K,
              (∫ ω, ‖lamk (k + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖lamk k ω‖ ^ 2 ∂P) +
            (α / 2) * ∑ k ∈ Finset.range K,
              (∫ ω, ‖z - xk k ω‖ ^ 2 ∂P - ∫ ω, ‖z - xk (k + 1) ω‖ ^ 2 ∂P) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (K : ℝ) * cStep + (α / 2) * R ^ 2 := by
          have h1 := mul_nonneg (by positivity : 0 ≤ 1 / (2 * σ)) htel_lam
          have h2 := mul_le_mul_of_nonneg_left htel_x (by positivity : 0 ≤ α / 2)
          linarith
  -- Jensen's inequality on fObj
  have hF_conv : ∀ z', ConvexOn ℝ C fun x ↦ F x z' := fun z' ↦
    convexOn_of_subgrad hC_conv (u := fun x ↦ v0 x z')
      (fun x hx y hy ↦ hv0_sub x hx y hy z')
  have hf_conv := convexOn_fObj hC_conv hF_conv hF_int
  have hjensen_pt : ∀ ω, fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) ≤
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, fObj Pξ F (xk k ω) := fun ω ↦ by
    have hw_nn : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ (K : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hK_pos.le
    have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
    have hmem : ∀ k ∈ Finset.range K, xk k ω ∈ C := fun k _ ↦
      slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
    have hj := hf_conv.map_sum_le hw_nn hw_sum hmem
    rw [← Finset.smul_sum, ← slpmmAvg_def] at hj
    refine hj.trans_eq ?_
    simp only [smul_eq_mul, ← Finset.mul_sum, one_div]
  obtain ⟨hsum_f_int, hsum_f_eq⟩ :=
    integrable_sum_range K (fun k ω ↦ fObj Pξ F (xk k ω)) hf_xk_int
  have hjensen_int := integral_mono hf_avg_int (hsum_f_int.const_mul (1 / (K : ℝ))) hjensen_pt
  rw [integral_const_mul, hsum_f_eq] at hjensen_int
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (K : ℝ))
  have htot : ∫ ω, fObj Pξ F (slpmmAvg C G v0 v σ α x0 ξ K ω) ∂P ≤
      fObj Pξ F z + κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2 + (α / (2 * (K : ℝ))) * R ^ 2 := by
    refine hjensen_int.trans (hdiv.trans_eq ?_)
    dsimp only [cStep]
    field_simp [hα.ne', hK_pos.ne']
  linarith

end ObjectiveReduction

/-! ### `O(1 / √K)` expected convergence rates -/

section ConvergenceRates

variable {n p : ℕ} {Ξ Ω : Type*}

/-- Expected `O(1 / √K)` constraint violation rate for the Cesàro-averaged SLPMM iterate `x̂^K`
with step parameters `α = √K` and `σ = 1 / √K`. -/
theorem expected_constraint_rate [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ j : Fin p, Measurable (Function.uncurry fun x z ↦ v x z j))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (j : Fin p), ‖v x z j‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (j : Fin p),
      (G x z).ofLp j + ⟪v x z j, y - x⟫_ℝ ≤ (G y z).ofLp j)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ j : Fin p, (gVec Pξ G xHat).ofLp j ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ k, Measure.map (ξ k) P = Pξ)
    {K : ℕ} (hK : 1 ≤ K) (i : Fin p) :
    ∫ ω, (gVec Pξ G
        (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) x0 ξ K ω)).ofLp i ∂P ≤
      ((1 + Real.sqrt (p : ℝ) * κg ^ 2) * kappaBar p νg κf κg ε0 R + κg * κf) /
          Real.sqrt (K : ℝ) +
        ((1 + Real.sqrt (p : ℝ) * κg ^ 2) * kappa2 p νg κg ε0 R +
          Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) := by
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
  have hK1_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := zero_lt_one.trans_le hK1_real
  set α : ℝ := Real.sqrt (K : ℝ)
  set σ : ℝ := 1 / Real.sqrt (K : ℝ)
  have hα : 0 < α := Real.sqrt_pos.mpr hK_pos
  have hσ : 0 < σ := one_div_pos.mpr hα
  have hα_ge1 : 1 ≤ α := by
    dsimp only [α]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hK1_real
  have hα_sq : α * α = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
  have hG_conv : ∀ j z, ConvexOn ℝ C fun x ↦ (G x z).ofLp j := fun j z ↦
    convexOn_of_subgrad hC_conv (u := fun x ↦ v x z j)
      (fun x hx y hy ↦ hv_sub x hx y hy z j)
  have hcons := integral_gVec_slpmmAvg_le hC_ne hC_comp hC_conv hC_diam hG_meas hv0_meas hv_meas
    hG_conv hG_bdd hv0_bdd hv_bdd hκg hσ hα hx0 hξ hξ_indep hξ_ident hK i
  -- Choose s = ⌈√K⌉
  set s : ℕ := Nat.ceil α
  have hs_ge_α : α ≤ (s : ℝ) := Nat.le_ceil α
  have hs_pos_real : (0 : ℝ) < (s : ℝ) := hα.trans_le hs_ge_α
  have hs1 : 1 ≤ s := by
    have hlt : (0 : ℕ) < s := Nat.cast_pos.mp hs_pos_real
    omega
  have hs_le_two_α : (s : ℝ) ≤ 2 * α := by
    have hlt := (Nat.ceil_lt_add_one hα.le).le
    linarith
  -- Bound psi at s
  let Ψ : ℝ := psi p νg κf κg ε0 R σ α s
  have hΨ_le : Ψ ≤ kappaBar p νg κf κg ε0 R + kappa2 p νg κg ε0 R / α := by
    dsimp only [Ψ]
    rw [psi_def, kappaBar_def]
    have hk1_nn : 0 ≤ kappa1 ε0 R := by rw [kappa1_def]; positivity
    have hk1_bd : kappa1 ε0 R * (α / (s : ℝ)) ≤ kappa1 ε0 R := by
      have hdiv_le : α / (s : ℝ) ≤ 1 := (div_le_one hs_pos_real).mpr hs_ge_α
      nlinarith
    have hk2_eq : kappa2 p νg κg ε0 R * σ = kappa2 p νg κg ε0 R / α := by
      dsimp only [σ, α]; ring
    have hk3_pos : 0 < kappa3 p νg κg ε0 R := kappa3_pos p hνg hκg hR hε0
    have hk3_bd : kappa3 p νg κg ε0 R * σ * (s : ℝ) ≤ 2 * kappa3 p νg κg ε0 R := by
      have hdiv_le : σ * (s : ℝ) ≤ 2 := by
        dsimp only [σ, α] at hs_le_two_α ⊢
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hα]
        linarith
      calc kappa3 p νg κg ε0 R * σ * (s : ℝ)
          = kappa3 p νg κg ε0 R * (σ * (s : ℝ)) := by ring
        _ ≤ kappa3 p νg κg ε0 R * 2 := mul_le_mul_of_nonneg_left hdiv_le hk3_pos.le
        _ = 2 * kappa3 p νg κg ε0 R := by ring
    linarith
  -- Bound dual expectation terms via Ψ
  have hdual_le : ∀ t, ∫ ω, ‖slpmmDual C G v0 v σ α x0 ξ t ω‖ ∂P ≤ Ψ := fun t ↦
    integral_norm_slpmmDual_le_psi hC_ne hC_comp hC_conv hC_diam hG_meas hv0_meas hv_meas
      hG_bdd hv0_bdd hv_bdd hκg hv_sub hσ hα hx0 hxHat hε0 hslater hξ hξ_indep hξ_ident hs1 t
  have hlamK_meas : Measurable (slpmmDual C G v0 v σ α x0 ξ K) :=
    ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
      hσ hα x0 hξ K).snd).mono ((prefixFiltration ξ hξ).le K) le_rfl
  have hlamK_int : Integrable (slpmmDual C G v0 v σ α x0 ξ K) P :=
    Integrable.of_bound hlamK_meas.stronglyMeasurable.aestronglyMeasurable
      ((K : ℝ) * (σ * beta0 p νg κg R))
      (Filter.Eventually.of_forall fun ω ↦
        norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα hx0 ξ K ω)
  have hlamK_coord_int : Integrable
      (fun ω ↦ (slpmmDual C G v0 v σ α x0 ξ K ω).ofLp i) P :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp hlamK_int
  have hlamK_coord_le : ∫ ω, (slpmmDual C G v0 v σ α x0 ξ K ω).ofLp i ∂P ≤ Ψ := by
    refine (integral_mono hlamK_coord_int hlamK_int.norm fun ω ↦ ?_).trans (hdual_le K)
    exact (le_abs_self _).trans (abs_ofLp_le_norm _ i)
  have hsum_dual_le : ∑ k ∈ Finset.range K, ∫ ω, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ∂P ≤
      (K : ℝ) * Ψ := by
    calc ∑ k ∈ Finset.range K, ∫ ω, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ∂P
        ≤ ∑ _k ∈ Finset.range K, Ψ := Finset.sum_le_sum fun k _ ↦ hdual_le k
      _ = (K : ℝ) * Ψ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Combine all bounds
  have hc1_nn : 0 ≤ 1 / (σ * (K : ℝ)) := by positivity
  have hc2_nn : 0 ≤ Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ)) := by positivity
  have hstep1 : ∫ ω, (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ∂P ≤
      (1 / (σ * (K : ℝ))) * Ψ + (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
        (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) * ((K : ℝ) * Ψ) := by
    linarith [mul_le_mul_of_nonneg_left hlamK_coord_le hc1_nn,
      mul_le_mul_of_nonneg_left hsum_dual_le hc2_nn]
  have hstep2 : (1 / (σ * (K : ℝ))) * Ψ + (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
      (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) * ((K : ℝ) * Ψ) =
      ((1 + Real.sqrt (p : ℝ) * κg ^ 2) / α) * Ψ +
        (κg * κf) / α + (Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) := by
    have hσ_eq : σ = 1 / α := rfl
    rw [hσ_eq, ← hα_sq]
    field_simp [hα.ne']
    ring
  have hc3_nn : 0 ≤ (1 + Real.sqrt (p : ℝ) * κg ^ 2) / α := by positivity
  have hstep3 := mul_le_mul_of_nonneg_left hΨ_le hc3_nn
  have hstep4 : ((1 + Real.sqrt (p : ℝ) * κg ^ 2) / α) *
        (kappaBar p νg κf κg ε0 R + kappa2 p νg κg ε0 R / α) +
      (κg * κf) / α + (Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) =
      ((1 + Real.sqrt (p : ℝ) * κg ^ 2) * kappaBar p νg κf κg ε0 R + κg * κf) / α +
        ((1 + Real.sqrt (p : ℝ) * κg ^ 2) * kappa2 p νg κg ε0 R +
          Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) := by
    rw [← hα_sq]
    field_simp [hα.ne']
    ring
  dsimp only [σ, α] at hstep1 hstep2 hstep3 hstep4 ⊢
  linarith

/-- Expected `O(1 / √K)` objective optimality gap rate for the Cesàro-averaged SLPMM iterate
`x̂^K` at an optimal solution `xStar` with step parameters `α = √K` and `σ = 1 / √K`. -/
theorem expected_objective_rate [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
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
    (hF_int : ∀ x ∈ C, Integrable (F x) Pξ)
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z, F x z + ⟪v0 x z, y - x⟫_ℝ ≤ F y z)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {x0 xStar : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (hxStar : IsOptimal C Pξ F G xStar)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ k, Measure.map (ξ k) P = Pξ)
    {K : ℕ} (hK : 1 ≤ K) :
    (∫ ω, fObj Pξ F
        (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) x0 ξ K ω) ∂P) -
      fObj Pξ F xStar ≤
      (κf ^ 2 + νg ^ 2 + R ^ 2) / (2 * Real.sqrt (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := Real.sqrt (K : ℝ)
  set σ : ℝ := 1 / Real.sqrt (K : ℝ)
  have hα : 0 < α := Real.sqrt_pos.mpr hK_pos
  have hσ : 0 < σ := one_div_pos.mpr hα
  have hα_sq : α * α = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
  have hobj := integral_fObj_slpmmAvg_sub_le hC_ne hC_comp hC_conv hC_diam
    hF_meas hG_meas hv0_meas hv_meas hF_int hG_bdd hv0_bdd hv_bdd hκg hv0_sub hv_sub
    hσ hα hx0 hξ hξ_indep hξ_ident hK hxStar.1
  refine hobj.trans_eq ?_
  have hσ_eq : σ = 1 / α := rfl
  rw [hσ_eq, ← hα_sq]
  field_simp [hα.ne']

end ConvergenceRates

end Papers.arxiv_2106_11577
