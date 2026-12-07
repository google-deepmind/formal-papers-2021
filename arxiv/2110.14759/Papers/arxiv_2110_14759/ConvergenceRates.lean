module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14759.ConvergenceBasic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Generalized Frank-Wolfe Convergence Rates (Convex Regularizer), Attainment, and Stationarity

Formalization of global minimum attainment, gradient continuity under semi-concavity,
limit-point stationarity, and the convex-regularizer (`σg ≥ 0` / `σg = 0`) convergence rates of
Theorem 1 from Section 4.1 and Appendix B.2.1, B.2.4, and B.2.5 of Lê-Huu and Alahari
(`arXiv:2110.14759v2`). All results hold under standard Lean axioms.

## Main declarations

- **Attainment, gradient continuity & stationarity**: `continuousAt_grad_of_isSemiConcave`,
  `continuousOn_grad_of_isSemiConcave`, `exists_isMinOn_compositeObj`,
  `isStationary_of_subseq_tendsto_condGradNorm`, `exists_stationary_limit_point`.
- **Asymptotic convergence tools**: `tendsto_zero_of_eventually_sub_succ_ge_mul`,
  `tendsto_sum_sq_div_sum_of_tendsto_zero`, `tendsto_condGradNorm_zero_of_convergent_obj`.
- **Convex-`g` convergence rates across all four stepsize schemes**:
  `compositeObj_sub_succ_ge_const`, `min_condGradNorm_le_const`,
  `compositeObj_sub_succ_ge_constLen`, `min_condGradNorm_le_constLen`,
  `compositeObj_sub_succ_ge_nonsummable`, `min_condGradNorm_le_nonsummable`,
  `tendsto_min_condGradNorm_zero_of_nonsummable_diminishing`,
  `exists_stationary_subseq_of_nonsummable_diminishing`,
  `tendsto_condGradNorm_zero_of_nonsummable_diminishing_convergent_obj`,
  `tendsto_condGradNorm_zero_of_nonsummable_sq_summable`,
  `theorem1_cell13_nonmonotone_counterexample`,
  `compositeObj_sub_adaptive_ge_convex`, `min_condGradNorm_le_adaptive_convex`,
  `min_condGradNorm_le_lineSearch_convex`, `tendsto_condGradNorm_zero_of_adaptive_convex`,
  `tendsto_condGradNorm_zero_of_lineSearch_convex`.

## Source correspondence

- `neurips_2021_regularizedFW.tex`, Section 4.1 (Theorem 1 `theorem:convergence`, inline
  convergence-rate table Row 1), Appendix B.2.1 (Convex `g`, `eq:bound-on-S-convex`,
  `eq:bound-on-S-convex-constant-step-length`, `eq:bound-on-S-Delta`,
  `eq:stepsize-adaptive-short-convex`, `eq:toto-convex`, `eq:tata-convex`), Appendix B.2.4
  (Table 5 `tab:convergence-summary` Row 1), and Appendix B.2.5 (`Convergence of S(x^{(k)})`).

## Formalization notes

- Appendix B.2.5 (`sec:convergence-analysis-full`, line 1170) asserts that for all non-highlighted
  cells of Theorem 1, `F_k - F_{k+1} ≥ δ_k ≥ 0` so `(F_k)` is monotonically decreasing;
  `theorem1_cell13_nonmonotone_counterexample` refutes that step in Cell `(1, 3)` (`σg = 0`,
  `∑ α_k = ∞`, `α_k → 0`). Under general diminishing non-summable stepsizes without
  `∑ α_k^2 < ∞`, `min_{0 ≤ i ≤ k} S_i → 0`
  (`tendsto_min_condGradNorm_zero_of_nonsummable_diminishing`) and existence of a stationary limit
  point (`exists_stationary_subseq_of_nonsummable_diminishing`) hold unconditionally, while
  `S_k → 0` is proved unconditionally under `∑ α_k^2 < ∞`
  (`tendsto_condGradNorm_zero_of_nonsummable_sq_summable`) and conditioned on `(F(x_k))`
  convergence (`tendsto_condGradNorm_zero_of_nonsummable_diminishing_convergent_obj`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_14759

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_range_sub_succ (u : ℕ → ℝ) (k : ℕ) :
    u 0 - u (k + 1) = ∑ i ∈ Finset.range (k + 1), (u i - u (i + 1)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma traj_eq_of_diam_zero {domf : Set E} {σg : ℝ} {gradf : E → E} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hΩ0 : Metric.diam {z | g z ≠ ⊤} = 0) (k : ℕ) :
    p k = x k := by
  have hd := norm_sub_le_diam_dom hg.isCompact_dom
    (htraj.mem_dom hg.convex_dom k) (htraj.sol_mem_dom k)
  rw [hΩ0] at hd; exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hd (norm_nonneg _)))

private lemma min_condGradNorm_nonpos_of_diam_zero {domf : Set E} {σg : ℝ} {gradf : E → E}
    {g : E → EReal} (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hΩ0 : Metric.diam {z | g z ≠ ⊤} = 0) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤ 0 := by
  have hle : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
      (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤ condGradNorm gradf g (x 0) (p 0) :=
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.succ_pos k))
  exact hle.trans_eq (by simp [condGradNorm_apply, traj_eq_of_diam_zero hg htraj hΩ0 0])

/-! ### 1. Gradient continuity, global minimum attainment, and limit-point stationarity -/

section AttainmentAndStationarity

/-- Under `IsSemiConcaveAssumption domf Lf f gradf`, `gradf` is continuous at every point of the
open convex domain `domf`. -/
theorem continuousAt_grad_of_isSemiConcave {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) {x₀ : E} (hx₀ : x₀ ∈ domf) :
    ContinuousAt gradf x₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hf.isOpen x₀ hx₀
  have hlittle := (hf.hasFDerivAt hx₀).isLittleO.bound (by positivity : 0 < ε / 6)
  rw [Metric.eventually_nhds_iff] at hlittle
  obtain ⟨r₂, hr₂, hbound⟩ := hlittle
  let r : ℝ := min (min r₁ r₂) (ε / (Lf + 1))
  have hr_pos : 0 < r := lt_min (lt_min hr₁ hr₂) (div_pos hε (by linarith [hf.nonneg]))
  let t : ℝ := r / 3
  have ht_pos : 0 < t := by positivity
  refine ⟨t, ht_pos, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  by_cases hdy : gradf y - gradf x₀ = 0
  · rw [hdy, norm_zero]; exact hε
  · have hd_pos : 0 < ‖gradf y - gradf x₀‖ := norm_pos_iff.2 hdy
    let v : E := ‖gradf y - gradf x₀‖⁻¹ • (gradf y - gradf x₀)
    have hv_norm : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd_pos.ne']
    let z : E := y - t • v
    have ht_lt_r : t < r := by dsimp only [t]; linarith
    have hr_le_r₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le_r₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hy_dom : y ∈ domf := hball₁ (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hz_dist : ‖z - x₀‖ < 2 * t := by
      have htri : ‖z - x₀‖ ≤ ‖y - x₀‖ + ‖t • v‖ := by
        rw [show z - x₀ = (y - x₀) - t • v by dsimp only [z]; rw [sub_right_comm]]
        exact norm_sub_le (y - x₀) (t • v)
      have htv : ‖t • v‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one]
      linarith
    have h2t_lt_r : 2 * t < r := by dsimp only [t]; linarith
    have hz_dom : z ∈ domf := hball₁ (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hf1 := hf.le_add_inner_add_sq hy_dom hz_dom
    have hz_sub : z - y = -(t • v) := by simp [z]
    rw [hz_sub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one] at hf1
    have hf2 := hf.le_add_inner_add_sq hx₀ hy_dom
    have hf3 := hbound (by rw [dist_eq_norm]; linarith : dist z x₀ < r₂)
    simp only [innerSL_apply_apply] at hf3
    have hf3_le : -(f z) ≤ -f x₀ - ⟪gradf x₀, z - x₀⟫ + (ε / 6) * ‖z - x₀‖ := by
      linarith [(neg_le_abs _).trans (Real.norm_eq_abs _ ▸ hf3)]
    have hzx : ⟪gradf x₀, z - x₀⟫ = ⟪gradf x₀, y - x₀⟫ - t * ⟪gradf x₀, v⟫ := by
      rw [show z - x₀ = (y - x₀) - t • v by dsimp only [z]; rw [sub_right_comm],
        inner_sub_right, real_inner_smul_right]
    rw [hzx] at hf3_le
    have hy_sq : ‖y - x₀‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    have hLf_t : Lf * t ≤ ε / 3 := by
      have hr_mul : r * (Lf + 1) ≤ ε :=
        (le_div_iff₀ (by linarith [hf.nonneg] : 0 < Lf + 1)).1 (min_le_right _ _)
      have h1 : Lf * t ≤ (Lf + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      have h2 : (Lf + 1) * t = (r * (Lf + 1)) / 3 := by dsimp only [t]; ring
      linarith
    have hstep : t * ⟪gradf y - gradf x₀, v⟫ ≤ t * (2 * ε / 3) := by
      rw [inner_sub_left]
      have hcomb : t * (⟪gradf y, v⟫ - ⟪gradf x₀, v⟫) ≤
          (Lf / 2) * t ^ 2 + (Lf / 2) * ‖y - x₀‖ ^ 2 + (ε / 6) * ‖z - x₀‖ := by linarith
      have hbd1 : (Lf / 2) * ‖y - x₀‖ ^ 2 ≤ (Lf / 2) * t ^ 2 :=
        mul_le_mul_of_nonneg_left hy_sq (div_nonneg hf.nonneg (by norm_num))
      have hbd2 : (ε / 6) * ‖z - x₀‖ ≤ (ε / 6) * (2 * t) :=
        mul_le_mul_of_nonneg_left hz_dist.le (by positivity)
      calc t * (⟪gradf y, v⟫ - ⟪gradf x₀, v⟫)
          ≤ (Lf / 2) * t ^ 2 + (Lf / 2) * t ^ 2 + (ε / 6) * (2 * t) := by linarith
        _ = t * (Lf * t + ε / 3) := by ring
        _ ≤ t * (ε / 3 + ε / 3) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ = t * (2 * ε / 3) := by ring
    have hinner_d : ⟪gradf y - gradf x₀, v⟫ = ‖gradf y - gradf x₀‖ := by
      dsimp only [v]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hd_pos.ne', one_mul]
    rw [hinner_d] at hstep; linarith [le_of_mul_le_mul_left hstep ht_pos]

/-- Under `IsSemiConcaveAssumption domf Lf f gradf`, `gradf` is continuous on `domf`. -/
theorem continuousOn_grad_of_isSemiConcave {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) : ContinuousOn gradf domf :=
  fun _ hx ↦ (continuousAt_grad_of_isSemiConcave hf hx).continuousWithinAt

/-- Existence of a global minimizer `xStar ∈ {z | g z ≠ ⊤}` of the composite objective
`TauCeti.compositeObj f g` under `IsSemiConcaveAssumption` and `IsStrongConvexRegAssumption`. -/
theorem exists_isMinOn_compositeObj {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) :
    ∃ xStar ∈ {z | g z ≠ ⊤}, ∀ y, g y ≠ ⊤ →
      TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g y := by
  let φ : E → EReal := fun q ↦ ((f q : ℝ) : EReal) + g q
  have hf_lsc : LowerSemicontinuousOn (fun q : E ↦ ((f q : ℝ) : EReal)) {z | g z ≠ ⊤} := by
    refine ContinuousOn.lowerSemicontinuousOn fun q hq ↦ ?_
    have hfc := (hf.hasFDerivAt (hg.dom_subset hq)).continuousAt
    exact (continuous_coe_real_ereal.continuousAt.comp hfc).continuousWithinAt
  have hg_lsc : LowerSemicontinuousOn g {z | g z ≠ ⊤} :=
    hg.lowerSemicontinuous.lowerSemicontinuousOn _
  have hφ : LowerSemicontinuousOn φ {z | g z ≠ ⊤} :=
    hf_lsc.add' hg_lsc fun _ _ ↦
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  obtain ⟨xStar, hx_mem, hx_min⟩ := hφ.exists_isMinOn hg.nonempty_dom hg.isCompact_dom
  refine ⟨xStar, hx_mem, fun y hy ↦ ?_⟩
  have hle := isMinOn_iff.1 hx_min y hy; dsimp only [φ] at hle
  rwa [← EReal.coe_toReal hx_mem (hg.ne_bot xStar), ← EReal.coe_toReal hy (hg.ne_bot y),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

/-- If a subsequence `x (φ j)` stays in `dom g`, converges to `xStar`, and has conditional
gradient norm `S(x (φ j)) → 0`, then `xStar ∈ dom g` is a stationary point of `f + g`. -/
theorem isStationary_of_subseq_tendsto_condGradNorm {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E}
    (hx_dom : ∀ k, x k ∈ {z | g z ≠ ⊤}) (hp_sol : ∀ k, IsGFWSubproblemSol gradf g (x k) (p k))
    {φ : ℕ → ℕ} {xStar : E} (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar))
    (hS : Tendsto (fun j ↦ condGradNorm gradf g (x (φ j)) (p (φ j))) atTop (𝓝 0)) :
    xStar ∈ {z | g z ≠ ⊤} ∧ -gradf xStar ∈ TauCeti.subdifferential (innerₗ E) g xStar := by
  have hxStar_mem : xStar ∈ {z | g z ≠ ⊤} :=
    hg.isClosed_dom.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hx_dom (φ j))
  refine ⟨hxStar_mem, ?_⟩
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hg.ne_bot hxStar_mem]
  intro q hq; rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  have hpoint : ∀ j, ⟪gradf (x (φ j)), x (φ j) - q⟫ - (g q).toReal -
      condGradNorm gradf g (x (φ j)) (p (φ j)) ≤ -(g (x (φ j))).toReal := fun j ↦ by
    have hsup := (isGreatest_condGradNorm (hp_sol (φ j))).2 ⟨q, hq, rfl⟩
    dsimp only at hsup; linarith
  have hgrad_lim : Tendsto (fun j ↦ gradf (x (φ j))) atTop (𝓝 (gradf xStar)) :=
    (continuousAt_grad_of_isSemiConcave hf (hg.dom_subset hxStar_mem)).tendsto.comp hlim
  have hlhs_lim :
      Tendsto (fun j ↦ ⟪gradf (x (φ j)), x (φ j) - q⟫ - (g q).toReal -
        condGradNorm gradf g (x (φ j)) (p (φ j)))
        atTop (𝓝 (⟪gradf xStar, xStar - q⟫ - (g q).toReal)) := by
    have hq_lim : Tendsto (fun j ↦ x (φ j) - q) atTop (𝓝 (xStar - q)) :=
      hlim.sub (tendsto_const_nhds (x := q))
    have h0 :
        Tendsto (fun j ↦ ⟪gradf (x (φ j)), x (φ j) - q⟫ - (g q).toReal -
          condGradNorm gradf g (x (φ j)) (p (φ j)))
          atTop (𝓝 (⟪gradf xStar, xStar - q⟫ - (g q).toReal - 0)) :=
      ((hgrad_lim.inner hq_lim).sub (tendsto_const_nhds (x := (g q).toReal))).sub hS
    rwa [sub_zero] at h0
  have hlsc_at := hg.lowerSemicontinuous xStar
  have hle_ereal : ∀ a : ℝ, (a : EReal) < g xStar →
      (⟪gradf xStar, xStar - q⟫ - (g q).toReal : ℝ) ≤ -a := fun a ha ↦ by
    have hev_le : ∀ᶠ j in atTop,
        ⟪gradf (x (φ j)), x (φ j) - q⟫ - (g q).toReal -
          condGradNorm gradf g (x (φ j)) (p (φ j)) ≤ -a := by
      filter_upwards [hlim.eventually (hlsc_at a ha)] with j hj
      have hj_real : a < (g (x (φ j))).toReal := by
        have hj' : (a : EReal) < g (x (φ j)) := hj
        rwa [← EReal.coe_toReal (hx_dom (φ j)) (hg.ne_bot _), EReal.coe_lt_coe_iff] at hj'
      linarith [hpoint j]
    exact le_of_tendsto hlhs_lim hev_le
  have hle_coe : ((⟪gradf xStar, xStar - q⟫ - (g q).toReal : ℝ) : EReal) ≤ -g xStar := by
    rw [← EReal.coe_toReal hxStar_mem (hg.ne_bot xStar), ← EReal.coe_neg, EReal.coe_le_coe_iff]
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha1, ha2⟩ := exists_between hgt
    have ha_lt : ((-a : ℝ) : EReal) < g xStar := by
      rw [← EReal.coe_toReal hxStar_mem (hg.ne_bot xStar), EReal.coe_lt_coe_iff]; linarith
    linarith [hle_ereal (-a) ha_lt]
  rw [← EReal.coe_toReal hxStar_mem (hg.ne_bot xStar), ← EReal.coe_neg,
    EReal.coe_le_coe_iff] at hle_coe
  have hsym : ⟪gradf xStar, xStar - q⟫ = -⟪gradf xStar, q - xStar⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- If `condGradNorm gradf g (x k) (p k) → 0` along a generalized Frank-Wolfe trajectory under
`IsSemiConcaveAssumption` and `IsStrongConvexRegAssumption`, then every limit point of `(x k)` is a
stationary point of `f + g`, and by compactness of `{z | g z ≠ ⊤}` at least one stationary limit
point exists. -/
theorem exists_stationary_limit_point {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hS : Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0)) :
    (∀ {φ : ℕ → ℕ} {xStar : E}, StrictMono φ →
        Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar) →
        xStar ∈ {z | g z ≠ ⊤} ∧ -gradf xStar ∈ TauCeti.subdifferential (innerₗ E) g xStar) ∧
      ∃ xStar ∈ {z | g z ≠ ⊤},
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar)) ∧
        -gradf xStar ∈ TauCeti.subdifferential (innerₗ E) g xStar := by
  have hall : ∀ {φ : ℕ → ℕ} {xStar : E}, StrictMono φ →
      Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar) →
      xStar ∈ {z | g z ≠ ⊤} ∧ -gradf xStar ∈ TauCeti.subdifferential (innerₗ E) g xStar :=
    fun hφ hlim ↦ isStationary_of_subseq_tendsto_condGradNorm hf hg
      (fun k ↦ htraj.mem_dom hg.convex_dom k) htraj.sol hlim (hS.comp hφ.tendsto_atTop)
  obtain ⟨xStar, hxStar_mem, φ, hφ, hlim⟩ :=
    hg.isCompact_dom.tendsto_subseq fun k ↦ htraj.mem_dom hg.convex_dom k
  exact ⟨@hall, xStar, hxStar_mem, ⟨φ, hφ, hlim⟩, (hall hφ hlim).2⟩

end AttainmentAndStationarity

/-! ### 2. Asymptotic convergence helpers (Appendix B.2.1 & B.2.5) -/

section AsymptoticHelpers

private lemma tendsto_nhds_of_antitone_bddBelow {u : ℕ → ℝ} {Fstar : ℝ}
    (hanti : Antitone u) (hlow : ∀ k, Fstar ≤ u k) :
    ∃ L, Tendsto u atTop (𝓝 L) := by
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨L, hL⟩
  · exfalso
    obtain ⟨k, hk⟩ := (tendsto_atBot.1 hbot (Fstar - 1)).exists
    linarith [hlow k]
  · exact ⟨L, hL⟩

omit [InnerProductSpace ℝ E] in
/-- If `u : ℕ → ℝ` is bounded below by `Fstar`, `0 < c`, `0 ≤ s k`, and `c * s k ≤ u k - u (k + 1)`
for all `k ≥ k₀`, then `s k → 0`. -/
theorem tendsto_zero_of_eventually_sub_succ_ge_mul {u s : ℕ → ℝ} {Fstar c : ℝ}
    (hc : 0 < c) (hlow : ∀ k, Fstar ≤ u k) (hs_nonneg : ∀ k, 0 ≤ s k)
    (k₀ : ℕ) (hstep : ∀ k ≥ k₀, c * s k ≤ u k - u (k + 1)) :
    Tendsto s atTop (𝓝 0) := by
  have hanti : Antitone (fun m ↦ u (k₀ + m)) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hm := hstep (k₀ + m) (Nat.le_add_right k₀ m)
      have hcs : 0 ≤ c * s (k₀ + m) := mul_nonneg hc.le (hs_nonneg _)
      rw [← Nat.add_assoc]; linarith
  obtain ⟨L, hL⟩ := tendsto_nhds_of_antitone_bddBelow hanti fun m ↦ hlow _
  have hdiff : Tendsto (fun m ↦ u (k₀ + m) - u (k₀ + (m + 1))) atTop (𝓝 0) := by
    have hL1 : Tendsto (fun m ↦ u (k₀ + (m + 1))) atTop (𝓝 L) := by
      simpa only [Function.comp_def] using hL.comp (tendsto_add_atTop_nat 1)
    have h := hL.sub hL1
    rwa [sub_self] at h
  have hcs_shift : Tendsto (fun m ↦ c * s (k₀ + m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun m ↦ mul_nonneg hc.le (hs_nonneg _))
      (fun m ↦ by simpa only [Nat.add_assoc] using hstep (k₀ + m) (Nat.le_add_right k₀ m))
  have hs_shift : Tendsto (fun m ↦ s (m + k₀)) atTop (𝓝 0) := by
    have h := hcs_shift.const_mul c⁻¹
    have hid : (fun m ↦ c⁻¹ * (c * s (k₀ + m))) = fun m ↦ s (m + k₀) := by
      ext m; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, Nat.add_comm]
    rwa [hid, mul_zero] at h
  exact (tendsto_add_atTop_iff_nat k₀).1 hs_shift

omit [InnerProductSpace ℝ E] in
/-- Weighted Cesàro ratio limit: if `0 ≤ α k`, `α k → 0`, and `∑ i < k + 1, α i → ∞`, then
`(∑ i < k + 1, α i ^ 2) / (∑ i < k + 1, α i) → 0`. -/
theorem tendsto_sum_sq_div_sum_of_tendsto_zero {α : ℕ → ℝ} (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop) :
    Tendsto (fun k ↦ (∑ i ∈ Finset.range (k + 1), α i ^ 2) / ∑ i ∈ Finset.range (k + 1), α i)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hα_zero) (ε / 2) (half_pos hε)
  let C : ℝ := ∑ i ∈ Finset.range N, α i ^ 2
  have hdiv : ∀ᶠ k in atTop, 0 < ∑ i ∈ Finset.range (k + 1), α i ∧
      C / (ε / 2) < ∑ i ∈ Finset.range (k + 1), α i :=
    (tendsto_atTop.1 hα_div 1).and (tendsto_atTop.1 hα_div (C / (ε / 2) + 1)) |>.mono
      fun k ⟨hk1, hk2⟩ ↦ ⟨by linarith, by linarith⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hdiv
  refine ⟨max N K₀, fun k hk ↦ ?_⟩
  obtain ⟨hsum_pos, hsum_gt⟩ := hK₀ k (le_trans (le_max_right N K₀) hk)
  have hkN : N ≤ k + 1 := Nat.le_succ_of_le (le_trans (le_max_left N K₀) hk)
  have hsplit : ∑ i ∈ Finset.range (k + 1), α i ^ 2 =
      C + ∑ i ∈ Finset.Ico N (k + 1), α i ^ 2 := by
    dsimp only [C]; rw [← Finset.sum_range_add_sum_Ico (fun i ↦ α i ^ 2) hkN]
  have htail : ∑ i ∈ Finset.Ico N (k + 1), α i ^ 2 ≤
      (ε / 2) * ∑ i ∈ Finset.Ico N (k + 1), α i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hbd := hN i (Finset.mem_Ico.1 hi).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα_nonneg i)] at hbd
    rw [sq]; exact mul_le_mul_of_nonneg_right hbd.le (hα_nonneg i)
  have htail_full : ∑ i ∈ Finset.Ico N (k + 1), α i ≤ ∑ i ∈ Finset.range (k + 1), α i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i _ _ ↦ hα_nonneg i
  have hnum_le : ∑ i ∈ Finset.range (k + 1), α i ^ 2 ≤
      C + (ε / 2) * ∑ i ∈ Finset.range (k + 1), α i := by
    rw [hsplit]; nlinarith [half_pos hε]
  have hratio_nonneg : 0 ≤ (∑ i ∈ Finset.range (k + 1), α i ^ 2) /
      ∑ i ∈ Finset.range (k + 1), α i :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hsum_pos.le
  have hC_div : C / ∑ i ∈ Finset.range (k + 1), α i < ε / 2 := by
    rw [div_lt_iff₀ hsum_pos]
    calc C = (C / (ε / 2)) * (ε / 2) := by field_simp [(half_pos hε).ne']
      _ < (∑ i ∈ Finset.range (k + 1), α i) * (ε / 2) :=
          mul_lt_mul_of_pos_right hsum_gt (half_pos hε)
      _ = (ε / 2) * ∑ i ∈ Finset.range (k + 1), α i := mul_comm _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
  calc (∑ i ∈ Finset.range (k + 1), α i ^ 2) / ∑ i ∈ Finset.range (k + 1), α i
      ≤ (C + (ε / 2) * ∑ i ∈ Finset.range (k + 1), α i) / ∑ i ∈ Finset.range (k + 1), α i :=
        div_le_div_of_nonneg_right hnum_le hsum_pos.le
    _ = C / ∑ i ∈ Finset.range (k + 1), α i + ε / 2 := by
        rw [add_div, mul_div_cancel_right₀ _ hsum_pos.ne']
    _ < ε := by linarith

private lemma condGradNorm_sub_compositeObj_abs_le {gradf : E → E} {f : E → ℝ} {g : E → EReal}
    {x y px py : E} (hpx : IsGFWSubproblemSol gradf g x px)
    (hpy : IsGFWSubproblemSol gradf g y py) :
    |(condGradNorm gradf g x px - TauCeti.compositeObj f g x) -
        (condGradNorm gradf g y py - TauCeti.compositeObj f g y)| ≤
      |f y - f x| + |⟪gradf x, x⟫ - ⟪gradf y, y⟫| +
        ‖gradf x - gradf y‖ * (‖px‖ + ‖py‖) := by
  have hlin_x := hpx.le hpy.mem_dom
  have hlin_y := hpy.le hpx.mem_dom
  have hdiff_obj (z pz : E) :
      condGradNorm gradf g z pz - TauCeti.compositeObj f g z =
        ⟪gradf z, z⟫ - f z - (⟪gradf z, pz⟫ + (g pz).toReal) := by
    simp only [condGradNorm_apply, TauCeti.compositeObj_def, inner_sub_right]; ring
  have hpsi_bd : |(⟪gradf x, px⟫ + (g px).toReal) - (⟪gradf y, py⟫ + (g py).toReal)| ≤
      max |⟪gradf x - gradf y, px⟫| |⟪gradf x - gradf y, py⟫| := by
    have hlow : ⟪gradf x - gradf y, px⟫ ≤
        (⟪gradf x, px⟫ + (g px).toReal) - (⟪gradf y, py⟫ + (g py).toReal) := by
      rw [inner_sub_left]; linarith
    have hup : (⟪gradf x, px⟫ + (g px).toReal) - (⟪gradf y, py⟫ + (g py).toReal) ≤
        ⟪gradf x - gradf y, py⟫ := by
      rw [inner_sub_left]; linarith
    rw [abs_le]
    exact ⟨by linarith [neg_le_abs (⟪gradf x - gradf y, px⟫),
        le_max_left |⟪gradf x - gradf y, px⟫| |⟪gradf x - gradf y, py⟫|],
      by linarith [le_abs_self (⟪gradf x - gradf y, py⟫),
        le_max_right |⟪gradf x - gradf y, px⟫| |⟪gradf x - gradf y, py⟫|]⟩
  have hnorm_bd :
      max |⟪gradf x - gradf y, px⟫| |⟪gradf x - gradf y, py⟫| ≤
        ‖gradf x - gradf y‖ * (‖px‖ + ‖py‖) := by
    refine max_le ?_ ?_
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  rw [hdiff_obj x px, hdiff_obj y py]
  calc |(⟪gradf x, x⟫ - f x - (⟪gradf x, px⟫ + (g px).toReal)) -
        (⟪gradf y, y⟫ - f y - (⟪gradf y, py⟫ + (g py).toReal))|
      = |((f y - f x) + (⟪gradf x, x⟫ - ⟪gradf y, y⟫)) -
          ((⟪gradf x, px⟫ + (g px).toReal) - (⟪gradf y, py⟫ + (g py).toReal))| := by
          congr 1; ring
    _ ≤ |(f y - f x) + (⟪gradf x, x⟫ - ⟪gradf y, y⟫)| +
          |(⟪gradf x, px⟫ + (g px).toReal) - (⟪gradf y, py⟫ + (g py).toReal)| := abs_sub _ _
    _ ≤ |f y - f x| + |⟪gradf x, x⟫ - ⟪gradf y, y⟫| +
          ‖gradf x - gradf y‖ * (‖px‖ + ‖py‖) := by
          linarith [abs_add_le (f y - f x) (⟪gradf x, x⟫ - ⟪gradf y, y⟫), hpsi_bd, hnorm_bd]

private lemma exists_downcrossing_Ico (S : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {m k_hi : ℕ}
    (hk_ge : m ≤ k_hi) (hm_ge : ε ≤ S m) (hk_lt : S k_hi < ε / 2) :
    ∃ a b : ℕ, m ≤ a ∧ a < b ∧ b ≤ k_hi ∧
      S a ≥ ε ∧ S b < ε / 2 ∧ ∀ i ∈ Finset.Ico a b, ε / 2 ≤ S i := by
  let T_hi := (Finset.Icc m k_hi).filter (fun i ↦ S i < ε / 2)
  have hk_in : k_hi ∈ T_hi := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk_ge, le_rfl⟩, hk_lt⟩
  let b := T_hi.min' ⟨k_hi, hk_in⟩
  have hb_mem := T_hi.min'_mem ⟨k_hi, hk_in⟩
  have hb_icc := (Finset.mem_filter.1 hb_mem).1
  have hb_lt : S b < ε / 2 := (Finset.mem_filter.1 hb_mem).2
  have hm_ne_b : m < b := lt_of_le_of_ne (Finset.mem_Icc.1 hb_icc).1 fun hmb ↦ by
    rw [← hmb] at hb_lt; linarith [hε]
  let T_lo := (Finset.Ico m b).filter (fun i ↦ ε ≤ S i)
  have hm_in_lo : m ∈ T_lo := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hm_ne_b⟩, hm_ge⟩
  let a := T_lo.max' ⟨m, hm_in_lo⟩
  have ha_mem := T_lo.max'_mem ⟨m, hm_in_lo⟩
  have ha_ico := (Finset.mem_Ico.1 (Finset.mem_filter.1 ha_mem).1)
  refine ⟨a, b, ha_ico.1, ha_ico.2, (Finset.mem_Icc.1 hb_icc).2,
    (Finset.mem_filter.1 ha_mem).2, hb_lt, fun i hi ↦ ?_⟩
  by_contra hi_lt; push Not at hi_lt
  have hi_in : i ∈ T_hi := Finset.mem_filter.2 ⟨Finset.mem_Icc.2
    ⟨ha_ico.1.trans (Finset.mem_Ico.1 hi).1,
      (Finset.mem_Ico.1 hi).2.le.trans (Finset.mem_Icc.1 hb_icc).2⟩, hi_lt⟩
  linarith [Finset.min'_le T_hi i hi_in, (Finset.mem_Ico.1 hi).2]

/-- Variational excursion argument: if `F(x k)` converges as `k → ∞`, `liminf S(x k) = 0`, and on
any tail where `S(x i) ≥ ε` the objective decreases by at least `(ε / 2) * α i`, then `S(x k) → 0`.
-/
theorem tendsto_condGradNorm_zero_of_convergent_obj {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    {Flim : ℝ} (hF_lim : Tendsto (fun k ↦ TauCeti.compositeObj f g (x k)) atTop (𝓝 Flim))
    (h_excursion : ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ε ≤ condGradNorm gradf g (x i) (p i) →
      (ε / 2) * α i ≤ TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1)))
    (hliminf : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, condGradNorm gradf g (x k) (p k) < ε) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  let S := fun k ↦ condGradNorm gradf g (x k) (p k)
  let F := fun k ↦ TauCeti.compositeObj f g (x k)
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hcont_f : ContinuousOn f {z | g z ≠ ⊤} := fun z hz ↦
    (hf.hasFDerivAt (hg.dom_subset hz)).continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn gradf {z | g z ≠ ⊤} :=
    (continuousOn_grad_of_isSemiConcave hf).mono hg.dom_subset
  have hcont_gx : ContinuousOn (fun z : E ↦ ⟪gradf z, z⟫) {z | g z ≠ ⊤} :=
    hcont_g.inner (continuousOn_id : ContinuousOn (id : E → E) {z | g z ≠ ⊤})
  have huc_f := hg.isCompact_dom.uniformContinuousOn_of_continuous hcont_f
  have huc_g := hg.isCompact_dom.uniformContinuousOn_of_continuous hcont_g
  have huc_gx := hg.isCompact_dom.uniformContinuousOn_of_continuous hcont_gx
  obtain ⟨R, hR_pos, hR_bd⟩ : ∃ R > 0, ∀ z ∈ {w | g w ≠ ⊤}, ‖z‖ ≤ R := by
    obtain ⟨z₀, hz₀⟩ := hg.nonempty_dom
    exact ⟨‖z₀‖ + Metric.diam {w | g w ≠ ⊤} + 1, by positivity, fun z hz ↦ by
      linarith [norm_sub_le_diam_dom hg.isCompact_dom hz₀ hz, norm_sub_norm_le z z₀]⟩
  rw [Metric.uniformContinuousOn_iff] at huc_f huc_g huc_gx
  obtain ⟨δ₁, hδ₁, huc₁⟩ := huc_f (ε / 12) (by positivity)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := huc_gx (ε / 12) (by positivity)
  obtain ⟨δ₃, hδ₃, huc₃⟩ := huc_g (ε / (24 * R)) (by positivity)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hΩ : 0 ≤ Metric.diam {z | g z ≠ ⊤} := Metric.diam_nonneg
  let Δ_step := (ε / 4) * (δ / (Metric.diam {z | g z ≠ ⊤} + 1))
  have hΔ_pos : 0 < Δ_step := by positivity
  have hF_cauchy : ∀ᶠ k in atTop, ∀ j ≥ k, |F k - F j| < min (ε / 4) Δ_step := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hF_lim) (min (ε / 8) (Δ_step / 2))
      (lt_min (by positivity) (half_pos hΔ_pos))
    refine eventually_atTop.2 ⟨K, fun k hk j hj ↦ ?_⟩
    have hk1 := hK k hk
    have hj1 := hK j (hk.trans hj)
    rw [Real.dist_eq] at hk1 hj1
    calc |F k - F j| = |(F k - Flim) - (F j - Flim)| := by ring_nf
      _ ≤ |F k - Flim| + |F j - Flim| := abs_sub _ _
      _ < min (ε / 8) (Δ_step / 2) + min (ε / 8) (Δ_step / 2) := add_lt_add hk1 hj1
      _ ≤ min (ε / 4) Δ_step := le_min
          (by linarith [min_le_left (ε / 8) (Δ_step / 2)])
          (by linarith [min_le_right (ε / 8) (Δ_step / 2)])
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hF_cauchy
  obtain ⟨K₂, hK₂⟩ := h_excursion (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (condGradNorm_nonneg (htraj.mem_dom hg.convex_dom m)
    (htraj.sol m))]
  by_contra hge; push Not at hge
  obtain ⟨k_hi, hk_ge, hk_lt⟩ := hliminf (ε / 2) (half_pos hε) m
  obtain ⟨a, b, hma, hab, _, ha_ge, hb_lt, hmid⟩ :=
    exists_downcrossing_Ico S hε hk_ge (by dsimp only [ε]; linarith) hk_lt
  have hxa : x a ∈ {z | g z ≠ ⊤} := htraj.mem_dom hg.convex_dom a
  have hxb : x b ∈ {z | g z ≠ ⊤} := htraj.mem_dom hg.convex_dom b
  have hS_ab : ε / 2 < |S a - S b| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hF_ab : |F a - F b| < min (ε / 4) Δ_step :=
    hK₁ a ((le_max_left K₁ K₂).trans (hm.trans hma)) b hab.le
  have hdiff_env : |(S a - F a) - (S b - F b)| > ε / 4 := by
    have htri : |S a - S b| ≤ |(S a - F a) - (S b - F b)| + |F a - F b| := by
      rw [show S a - S b = ((S a - F a) - (S b - F b)) + (F a - F b) by ring]; exact abs_add_le _ _
    linarith [lt_of_lt_of_le hF_ab (min_le_left _ _)]
  have hdist_ge : δ ≤ dist (x a) (x b) := by
    by_contra hlt; push Not at hlt
    have h1 := huc₁ (x a) hxa (x b) hxb (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 := huc₂ (x a) hxa (x b) hxb
      (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 := huc₃ (x a) hxa (x b) hxb
      (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h1 h2; rw [dist_eq_norm] at h3
    have hbd := condGradNorm_sub_compositeObj_abs_le (f := f) (htraj.sol a) (htraj.sol b)
    have hpab : ‖p a‖ + ‖p b‖ ≤ 2 * R := by
      linarith [hR_bd (p a) (htraj.sol_mem_dom a), hR_bd (p b) (htraj.sol_mem_dom b)]
    have h3m : ‖gradf (x a) - gradf (x b)‖ * (‖p a‖ + ‖p b‖) ≤ (ε / (24 * R)) * (2 * R) :=
      mul_le_mul h3.le hpab (by positivity) (by positivity)
    have h3s : (ε / (24 * R)) * (2 * R) = ε / 12 := by field_simp [hR_pos.ne']; ring
    have hab_f : |f (x b) - f (x a)| < ε / 12 := by simpa only [abs_sub_comm] using h1
    dsimp only [S, F] at hdiff_env; linarith
  have hstep_sum : δ ≤ (Metric.diam {z | g z ≠ ⊤} + 1) * ∑ i ∈ Finset.Ico a b, α i := by
    have htri : dist (x a) (x b) ≤ ∑ i ∈ Finset.Ico a b, dist (x i) (x (i + 1)) := by
      have htri_gen : ∀ m, a ≤ m →
          dist (x a) (x m) ≤ ∑ i ∈ Finset.Ico a m, dist (x i) (x (i + 1)) := fun m ham ↦ by
        induction m, ham using Nat.le_induction with
        | base => simp
        | succ m hm_le ih =>
          rw [Finset.sum_Ico_succ_top hm_le]
          exact (dist_triangle (x a) (x m) (x (m + 1))).trans (add_le_add ih le_rfl)
      exact htri_gen b hab.le
    have hterm : ∀ i ∈ Finset.Ico a b,
        dist (x i) (x (i + 1)) ≤ (Metric.diam {z | g z ≠ ⊤} + 1) * α i := fun i _ ↦ by
      rw [dist_eq_norm, htraj.step_eq i, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (htraj.step_mem_Icc i).1, mul_comm]
      have hd := norm_sub_le_diam_dom hg.isCompact_dom (htraj.mem_dom hg.convex_dom i)
        (htraj.sol_mem_dom i)
      exact mul_le_mul_of_nonneg_right (by linarith) (htraj.step_mem_Icc i).1
    exact hdist_ge.trans (htri.trans
      ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm))
  have hα_sum : δ / (Metric.diam {z | g z ≠ ⊤} + 1) ≤ ∑ i ∈ Finset.Ico a b, α i :=
    (div_le_iff₀' (by positivity)).2 hstep_sum
  have hdrop : (ε / 4) * ∑ i ∈ Finset.Ico a b, α i ≤ F a - F b := by
    have htele : F a - F b = ∑ i ∈ Finset.Ico a b, (F i - F (i + 1)) := by
      have htele_gen : ∀ m, a ≤ m → F a - F m = ∑ i ∈ Finset.Ico a m, (F i - F (i + 1)) :=
        fun m ham ↦ by
          induction m, ham using Nat.le_induction with
          | base => simp
          | succ m hm_le ih => rw [Finset.sum_Ico_succ_top hm_le, ← ih]; ring
      exact htele_gen b hab.le
    rw [htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ge : K₂ ≤ i :=
      (le_max_right K₁ K₂).trans (hm.trans (hma.trans (Finset.mem_Ico.1 hi).1))
    linarith [hK₂ i hi_ge (hmid i hi)]
  have hdrop_abs : Δ_step ≤ F a - F b :=
    (mul_le_mul_of_nonneg_left hα_sum (by positivity : 0 ≤ ε / 4)).trans hdrop
  linarith [hdrop_abs.trans (le_abs_self _), hF_ab, min_le_right (ε / 4) Δ_step]

end AsymptoticHelpers

/-! ### 3. Convex `g` (`σg = 0`: Section 4.1 Row 1, Appendix B.2.1 & Table 5) -/

section ConvexRegime

private lemma descentCoeff_le_convex {Lf σg α : ℝ} (hσ : 0 ≤ σg)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    descentCoeff Lf σg α ≤ (Lf / 2) * α ^ 2 := by
  rw [descentCoeff_apply]
  have h1 : 0 ≤ σg * α * (1 - α) := mul_nonneg (mul_nonneg hσ hα.1) (sub_nonneg.2 hα.2)
  nlinarith

private lemma mul_descentCoeff_le_convex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) (hα : α k ∈ Set.Icc (0 : ℝ) 1) :
    ‖p k - x k‖ ^ 2 * descentCoeff Lf σg (α k) ≤
      (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) * α k ^ 2 := by
  have hK := descentCoeff_le_convex (Lf := Lf) hg.nonneg hα
  by_cases hK0 : 0 ≤ descentCoeff Lf σg (α k)
  · have hdiam := norm_sub_sq_le_diam_sq_dom hg.isCompact_dom
      (htraj.mem_dom hg.convex_dom k) (htraj.sol_mem_dom k)
    calc ‖p k - x k‖ ^ 2 * descentCoeff Lf σg (α k)
        ≤ Metric.diam {z | g z ≠ ⊤} ^ 2 * ((Lf / 2) * α k ^ 2) :=
          mul_le_mul hdiam hK hK0 (sq_nonneg _)
      _ = (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) * α k ^ 2 := by ring
  · have h0 : ‖p k - x k‖ ^ 2 * descentCoeff Lf σg (α k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hK0)
    have hpos : 0 ≤ (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) * α k ^ 2 := by
      have := hf.nonneg; positivity
    exact h0.trans hpos

/-- One-step decrease bound for constant stepsize `α_k = α`:
`α * S_k - Lf * Ω ^ 2 * α ^ 2 / 2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge_const {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℝ}
    (hα_mem : α ∈ Set.Icc (0 : ℝ) 1)
    (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α)) (k : ℕ) :
    α * condGradNorm gradf g (x k) (p k) -
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α ^ 2) / 2 ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have hstep := compositeObj_sub_succ_ge hf hg htraj k
  have hK_mul := mul_descentCoeff_le_convex hf hg htraj k hα_mem
  rw [mul_comm, div_mul_eq_mul_div] at hK_mul; linarith

/-- Minimum conditional gradient norm bound for constant stepsize `0 < α ≤ 1`:
`min_{0 ≤ i ≤ k} S_i ≤ (F(x 0) - Fstar) / (α * (k + 1)) + Lf * Ω ^ 2 * α / 2`. -/
theorem min_condGradNorm_le_const {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α)) {Fstar : ℝ}
    (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (α * ((k : ℝ) + 1)) +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α) / 2 := by
  have hsum_pos : 0 < ∑ _i ∈ Finset.range (k + 1), α := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; positivity
  have hraw := min_condGradNorm_le_sum_div hf hg htraj k hsum_pos (hFstar (k + 1))
  have hsum_K : ∑ i ∈ Finset.range (k + 1), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg α ≤
      ((k : ℝ) + 1) * (Metric.diam {z | g z ≠ ⊤} ^ 2 * ((Lf / 2) * α ^ 2)) := by
    calc ∑ i ∈ Finset.range (k + 1), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg α
        ≤ ∑ _i ∈ Finset.range (k + 1),
            (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) * α ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_descentCoeff_le_convex hf hg htraj i ⟨hα_pos.le, hα_le⟩
      _ = ((k : ℝ) + 1) * (Metric.diam {z | g z ≠ ⊤} ^ 2 * ((Lf / 2) * α ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  have hα_sum_eq : ∑ _i ∈ Finset.range (k + 1), α = α * ((k : ℝ) + 1) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiv :
      ((TauCeti.compositeObj f g (x 0) - Fstar) +
          ∑ i ∈ Finset.range (k + 1), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg α) /
        (α * ((k : ℝ) + 1)) ≤
      ((TauCeti.compositeObj f g (x 0) - Fstar) +
          ((k : ℝ) + 1) * (Metric.diam {z | g z ≠ ⊤} ^ 2 * ((Lf / 2) * α ^ 2))) /
        (α * ((k : ℝ) + 1)) := by
    rw [← hα_sum_eq]; exact div_le_div_of_nonneg_right (by linarith) hsum_pos.le
  rw [hα_sum_eq] at hraw
  have hsplit : ((TauCeti.compositeObj f g (x 0) - Fstar) +
      ((k : ℝ) + 1) * (Metric.diam {z | g z ≠ ⊤} ^ 2 * ((Lf / 2) * α ^ 2))) /
        (α * ((k : ℝ) + 1)) =
      (TauCeti.compositeObj f g (x 0) - Fstar) / (α * ((k : ℝ) + 1)) +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α) / 2 := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hα_pos.ne', hk1]
  linarith

/-- One-step decrease bound for constant step length `α_k = α / ‖p k - x k‖`:
`(α / Ω) * S_k - Lf * α ^ 2 / 2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge_constLen {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖) (k : ℕ) :
    (α / Metric.diam {z | g z ≠ ⊤}) * condGradNorm gradf g (x k) (p k) - (Lf * α ^ 2) / 2 ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have hstep := compositeObj_sub_succ_ge hf hg htraj k
  by_cases hpk : p k = x k
  · have hS0 : condGradNorm gradf g (x k) (p k) = 0 := by simp [condGradNorm_apply, hpk]
    have hx_eq : x (k + 1) = x k := by
      rw [htraj.step_eq k, hpk, sub_self, smul_zero, add_zero]
    rw [hS0, mul_zero, zero_sub, hx_eq, sub_self]
    have := hf.nonneg; linarith [show 0 ≤ (Lf * α ^ 2) / 2 by positivity]
  · have hnorm_pos : 0 < ‖p k - x k‖ := norm_pos_iff.2 (sub_ne_zero.2 hpk)
    have hdiam : ‖p k - x k‖ ≤ Metric.diam {z | g z ≠ ⊤} :=
      norm_sub_le_diam_dom hg.isCompact_dom (htraj.mem_dom hg.convex_dom k) (htraj.sol_mem_dom k)
    have hΩ_pos : 0 < Metric.diam {z | g z ≠ ⊤} := lt_of_lt_of_le hnorm_pos hdiam
    have hαk := hlen k hpk
    have hK := descentCoeff_le_convex (Lf := Lf) hg.nonneg (htraj.step_mem_Icc k)
    have hS0 := condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
    have hterm1 : (α / Metric.diam {z | g z ≠ ⊤}) * condGradNorm gradf g (x k) (p k) ≤
        αseq k * condGradNorm gradf g (x k) (p k) :=
      mul_le_mul_of_nonneg_right
        (by rw [hαk]; exact div_le_div_of_nonneg_left hα_pos.le hnorm_pos hdiam) hS0
    have hterm2 : descentCoeff Lf σg (αseq k) * ‖p k - x k‖ ^ 2 ≤ (Lf * α ^ 2) / 2 := by
      calc descentCoeff Lf σg (αseq k) * ‖p k - x k‖ ^ 2
          ≤ ((Lf / 2) * αseq k ^ 2) * ‖p k - x k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hK (sq_nonneg _)
        _ = (Lf * α ^ 2) / 2 := by rw [hαk]; field_simp [hnorm_pos.ne']
    linarith

/-- Minimum conditional gradient norm bound for constant step length `α_k = α / ‖p k - x k‖`:
`min_{0 ≤ i ≤ k} S_i ≤ (Δ₀ * Ω) / (α * (k + 1)) + Lf * Ω * α / 2`. -/
theorem min_condGradNorm_le_constLen {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖) {Fstar : ℝ}
    (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      ((TauCeti.compositeObj f g (x 0) - Fstar) * Metric.diam {z | g z ≠ ⊤}) / (α * ((k : ℝ) + 1)) +
        (Lf * Metric.diam {z | g z ≠ ⊤} * α) / 2 := by
  have htele := sum_range_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) k
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hΩ_nonneg : 0 ≤ Metric.diam {z | g z ≠ ⊤} := Metric.diam_nonneg
  by_cases hΩ0 : Metric.diam {z | g z ≠ ⊤} = 0
  · rw [hΩ0, mul_zero, zero_div, mul_zero, zero_mul, zero_div, add_zero]
    exact min_condGradNorm_nonpos_of_diam_zero hg htraj hΩ0 k
  · have hΩ_pos : 0 < Metric.diam {z | g z ≠ ⊤} := lt_of_le_of_ne hΩ_nonneg (Ne.symm hΩ0)
    have hsum :
        ((k : ℝ) + 1) * ((α / Metric.diam {z | g z ≠ ⊤}) * Smin - (Lf * α ^ 2) / 2) ≤
          TauCeti.compositeObj f g (x 0) - Fstar := by
      have hle_sum :
          ∑ _i ∈ Finset.range (k + 1),
              ((α / Metric.diam {z | g z ≠ ⊤}) * Smin - (Lf * α ^ 2) / 2) ≤
            ∑ i ∈ Finset.range (k + 1),
              (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hstep := compositeObj_sub_succ_ge_constLen hf hg hα_pos htraj hlen i
        have hmul := mul_le_mul_of_nonneg_left
          (Finset.inf'_le _ hi : Smin ≤ condGradNorm gradf g (x i) (p i))
          (by positivity : 0 ≤ α / Metric.diam {z | g z ≠ ⊤})
        linarith
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        at hle_sum
      linarith [hFstar (k + 1)]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv : (α / Metric.diam {z | g z ≠ ⊤}) * Smin ≤
        (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) + (Lf * α ^ 2) / 2 := by
      have h1 := (le_div_iff₀' hk1_pos).2 (by linarith :
        ((k : ℝ) + 1) * ((α / Metric.diam {z | g z ≠ ⊤}) * Smin) ≤
          (TauCeti.compositeObj f g (x 0) - Fstar) + ((k : ℝ) + 1) * ((Lf * α ^ 2) / 2))
      rwa [add_div, mul_div_cancel_left₀ _ hk1_pos.ne'] at h1
    have hcoeff_pos : 0 < α / Metric.diam {z | g z ≠ ⊤} := div_pos hα_pos hΩ_pos
    have hfinal := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 hcoeff_pos.le)
    rw [inv_mul_cancel_left₀ hcoeff_pos.ne'] at hfinal
    have hid : (α / Metric.diam {z | g z ≠ ⊤})⁻¹ *
        ((TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) + (Lf * α ^ 2) / 2) =
        ((TauCeti.compositeObj f g (x 0) - Fstar) * Metric.diam {z | g z ≠ ⊤}) /
            (α * ((k : ℝ) + 1)) +
          (Lf * Metric.diam {z | g z ≠ ⊤} * α) / 2 := by
      field_simp [hα_pos.ne', hΩ_pos.ne', hk1_pos.ne']
    linarith

/-- One-step decrease bound for general stepsizes `α k ∈ [0, 1]`:
`α k * S_k - Lf * Ω ^ 2 * α k ^ 2 / 2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge_nonsummable {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) :
    α k * condGradNorm gradf g (x k) (p k) -
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α k ^ 2) / 2 ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have hstep := compositeObj_sub_succ_ge hf hg htraj k
  have hK_mul := mul_descentCoeff_le_convex hf hg htraj k (htraj.step_mem_Icc k)
  rw [mul_comm, div_mul_eq_mul_div] at hK_mul; linarith

/-- Minimum conditional gradient norm bound for general stepsizes `α`:
`min_{0 ≤ i ≤ k} S_i ≤ ((F(x 0) - Fstar) + (Lf * Ω ^ 2 / 2) * ∑ α_i ^ 2) / ∑ α_i`. -/
theorem min_condGradNorm_le_nonsummable {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ)
    (hα_pos : 0 < ∑ i ∈ Finset.range (k + 1), α i) {Fstar : ℝ}
    (hFstar : Fstar ≤ TauCeti.compositeObj f g (x (k + 1))) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (∑ i ∈ Finset.range (k + 1), α i) +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
          ((∑ i ∈ Finset.range (k + 1), α i ^ 2) / ∑ i ∈ Finset.range (k + 1), α i) := by
  have hraw := min_condGradNorm_le_sum_div hf hg htraj k hα_pos hFstar
  have hsum_K : ∑ i ∈ Finset.range (k + 1), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i) ≤
      (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) * ∑ i ∈ Finset.range (k + 1), α i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_descentCoeff_le_convex hf hg htraj i (htraj.step_mem_Icc i)
  have hdiv :
      ((TauCeti.compositeObj f g (x 0) - Fstar) +
          ∑ i ∈ Finset.range (k + 1), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i)) /
        ∑ i ∈ Finset.range (k + 1), α i ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (∑ i ∈ Finset.range (k + 1), α i) +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
          ((∑ i ∈ Finset.range (k + 1), α i ^ 2) / ∑ i ∈ Finset.range (k + 1), α i) := by
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
  exact hraw.trans hdiv

/-- Asymptotic minimum-gap convergence for diminishing non-summable stepsizes: if `∑ α k = ∞` and
`α k → 0`, then `min_{0 ≤ i ≤ k} S_i → 0`. -/
theorem tendsto_min_condGradNorm_zero_of_nonsummable_diminishing {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i))) atTop (𝓝 0) := by
  have hratio := tendsto_sum_sq_div_sum_of_tendsto_zero (fun k ↦ (htraj.step_mem_Icc k).1)
    hα_zero hα_div
  have hfirst : Tendsto (fun k ↦ (TauCeti.compositeObj f g (x 0) - Fstar) /
      ∑ i ∈ Finset.range (k + 1), α i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hα_div
  have hrhs : Tendsto (fun k ↦ (TauCeti.compositeObj f g (x 0) - Fstar) /
      (∑ i ∈ Finset.range (k + 1), α i) +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
          ((∑ i ∈ Finset.range (k + 1), α i ^ 2) / ∑ i ∈ Finset.range (k + 1), α i))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hfirst.add (tendsto_const_nhds.mul hratio)
  have hev_pos : ∀ᶠ k in atTop, 0 < ∑ i ∈ Finset.range (k + 1), α i :=
    (tendsto_atTop.1 hα_div 1).mono fun _ hk ↦ by linarith
  have hev_le : ∀ᶠ k in atTop,
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
          (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
        (TauCeti.compositeObj f g (x 0) - Fstar) / (∑ i ∈ Finset.range (k + 1), α i) +
          (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
            ((∑ i ∈ Finset.range (k + 1), α i ^ 2) / ∑ i ∈ Finset.range (k + 1), α i) :=
    hev_pos.mono fun k hk ↦ min_condGradNorm_le_nonsummable hf hg htraj k hk (hFstar (k + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun k ↦
      Finset.le_inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩ _ fun i _ ↦
        condGradNorm_nonneg (htraj.mem_dom hg.convex_dom i) (htraj.sol i))
    hev_le

private lemma tendsto_zero_liminf_of_nonsummable_diminishing {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, condGradNorm gradf g (x k) (p k) < ε := by
  intro ε hε N
  have hsum_shift (u : ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ Finset.range (k + 1), u (N + i) = ∑ i ∈ Finset.Icc N (N + k), u i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega)]
  have hshift_div : Tendsto (fun k ↦ ∑ i ∈ Finset.Icc N (N + k), α i) atTop atTop := by
    have heq : ∀ k, ∑ i ∈ Finset.Icc N (N + k), α i =
        (∑ i ∈ Finset.range (N + k + 1), α i) - ∑ i ∈ Finset.range N, α i := fun k ↦ by
      have hsub : Finset.Icc N (N + k) = Finset.Ico N (N + k + 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hsub, ← Finset.sum_range_add_sum_Ico α (by omega : N ≤ N + k + 1)]; ring
    simp_rw [heq]
    have hcomp : Tendsto (fun k ↦ ∑ i ∈ Finset.range (N + k + 1), α i) atTop atTop :=
      hα_div.comp ((tendsto_add_atTop_nat N).congr fun k ↦ Nat.add_comm k N)
    simpa only [sub_eq_add_neg] using hcomp.atTop_add tendsto_const_nhds
  have hα_shift_zero : Tendsto (fun k ↦ α (N + k)) atTop (𝓝 0) :=
    hα_zero.comp ((tendsto_add_atTop_nat N).congr fun k ↦ Nat.add_comm k N)
  have htail_ratio : Tendsto (fun k ↦ (∑ i ∈ Finset.Icc N (N + k), α i ^ 2) /
      ∑ i ∈ Finset.Icc N (N + k), α i) atTop (𝓝 0) := by
    have hdiv' : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α (N + i)) atTop atTop := by
      simp_rw [hsum_shift α]; exact hshift_div
    have hrat := tendsto_sum_sq_div_sum_of_tendsto_zero (fun k ↦ (htraj.step_mem_Icc (N + k)).1)
      hα_shift_zero hdiv'
    simpa only [hsum_shift (fun j ↦ α j ^ 2), hsum_shift α] using hrat
  have hbound_lim : Tendsto (fun k ↦
      (TauCeti.compositeObj f g (x N) - Fstar) / ∑ i ∈ Finset.Icc N (N + k), α i +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
          ((∑ i ∈ Finset.Icc N (N + k), α i ^ 2) / ∑ i ∈ Finset.Icc N (N + k), α i))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := TauCeti.compositeObj f g (x N) - Fstar)).div_atTop
      hshift_div
    have h2 := h1.add
      ((tendsto_const_nhds (x := Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2)).mul htail_ratio)
    rwa [mul_zero, add_zero] at h2
  have hev_pos : ∀ᶠ k in atTop, 0 < ∑ i ∈ Finset.Icc N (N + k), α i :=
    (tendsto_atTop.1 hshift_div 1).mono fun _ hk ↦ by linarith
  have hev_lt : ∀ᶠ k in atTop, dist
      ((TauCeti.compositeObj f g (x N) - Fstar) / ∑ i ∈ Finset.Icc N (N + k), α i +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
          ((∑ i ∈ Finset.Icc N (N + k), α i ^ 2) / ∑ i ∈ Finset.Icc N (N + k), α i)) 0 < ε :=
    hbound_lim.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨k, hk_pos, hk_lt⟩ := (hev_pos.and hev_lt).exists
  have hS_le := min_condGradNorm_Icc_le_sum_div hf hg htraj (Nat.le_add_right N k) hk_pos
    (hFstar (N + k + 1))
  have hsum_K : ∑ i ∈ Finset.Icc N (N + k), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i) ≤
      (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) * ∑ i ∈ Finset.Icc N (N + k), α i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_descentCoeff_le_convex hf hg htraj i (htraj.step_mem_Icc i)
  have hdiv_le :
      ((TauCeti.compositeObj f g (x N) - Fstar) +
          ∑ i ∈ Finset.Icc N (N + k), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i)) /
        ∑ i ∈ Finset.Icc N (N + k), α i ≤
      (TauCeti.compositeObj f g (x N) - Fstar) / ∑ i ∈ Finset.Icc N (N + k), α i +
        (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
          ((∑ i ∈ Finset.Icc N (N + k), α i ^ 2) / ∑ i ∈ Finset.Icc N (N + k), α i) := by
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hrhs_lt : (TauCeti.compositeObj f g (x N) - Fstar) / ∑ i ∈ Finset.Icc N (N + k), α i +
      (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2) *
        ((∑ i ∈ Finset.Icc N (N + k), α i ^ 2) / ∑ i ∈ Finset.Icc N (N + k), α i) < ε := by
    rw [Real.dist_eq, sub_zero] at hk_lt; exact (le_abs_self _).trans_lt hk_lt
  have hinf_lt : (Finset.Icc N (N + k)).inf' (Finset.nonempty_Icc.2 (Nat.le_add_right N k))
      (fun i ↦ condGradNorm gradf g (x i) (p i)) < ε := (hS_le.trans hdiv_le).trans_lt hrhs_lt
  obtain ⟨i, hi_mem, hi_lt⟩ := (Finset.inf'_lt_iff (Finset.nonempty_Icc.2 (Nat.le_add_right N k))).1
    hinf_lt
  exact ⟨i, (Finset.mem_Icc.1 hi_mem).1, hi_lt⟩

/-- Unconditional existence of a stationary limit point under diminishing non-summable stepsizes
`α k → 0` and `∑ α k = ∞` (without assuming `∑ α k ^ 2 < ∞` or convergence of `(F (x k))`). -/
theorem exists_stationary_subseq_of_nonsummable_diminishing {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    ∃ xStar ∈ {z | g z ≠ ⊤},
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar)) ∧
      -gradf xStar ∈ TauCeti.subdifferential (innerₗ E) g xStar := by
  classical
  have hliminf := tendsto_zero_liminf_of_nonsummable_diminishing hf hg htraj hα_zero hα_div hFstar
  let nextIdx : ℕ → ℕ → ℕ := fun n prev ↦
    Nat.find (hliminf (1 / ((n : ℝ) + 2)) (by positivity) (prev + 1))
  let ψ : ℕ → ℕ := Nat.rec (Nat.find (hliminf 1 zero_lt_one 0)) (fun n prev ↦ nextIdx n prev)
  have hψ_succ : ∀ n, ψ n < ψ (n + 1) := fun n ↦
    (Nat.find_spec (hliminf (1 / ((n : ℝ) + 2)) (by positivity) (ψ n + 1))).1
  have hψ_bd : ∀ n, condGradNorm gradf g (x (ψ n)) (p (ψ n)) < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      have h0 : condGradNorm gradf g (x (ψ 0)) (p (ψ 0)) < 1 :=
        (Nat.find_spec (hliminf 1 zero_lt_one 0)).2
      simpa only [Nat.cast_zero, zero_add, div_one] using h0
    | succ m =>
      have hspec := (Nat.find_spec (hliminf (1 / ((m : ℝ) + 2)) (by positivity) (ψ m + 1))).2
      simpa only [ψ, nextIdx, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hspec
  have hψ_tendsto : Tendsto (fun n ↦ condGradNorm gradf g (x (ψ n)) (p (ψ n))) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun n ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom (ψ n)) (htraj.sol (ψ n)))
      fun n ↦ (hψ_bd n).le
  obtain ⟨xStar, hxStar_mem, θ, hθ_strict, hθ_lim⟩ :=
    hg.isCompact_dom.tendsto_subseq fun n ↦ htraj.mem_dom hg.convex_dom (ψ n)
  have hstat := isStationary_of_subseq_tendsto_condGradNorm hf hg
    (fun k ↦ htraj.mem_dom hg.convex_dom k) htraj.sol
    (show Tendsto (fun j ↦ x ((ψ ∘ θ) j)) atTop (𝓝 xStar) from hθ_lim)
    (hψ_tendsto.comp hθ_strict.tendsto_atTop)
  exact ⟨xStar, hxStar_mem, ⟨ψ ∘ θ, (strictMono_nat_of_lt_succ hψ_succ).comp hθ_strict, hθ_lim⟩,
    hstat.2⟩

/-- Asymptotic convergence `S(x k) → 0` for diminishing non-summable stepsizes whenever `(F(x k))`
converges (for instance under square-summable stepsizes `∑ α_k ^ 2 < ∞`). -/
theorem tendsto_condGradNorm_zero_of_nonsummable_diminishing_convergent_obj {domf : Set E}
    {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k))
    {Flim : ℝ} (hF_lim : Tendsto (fun k ↦ TauCeti.compositeObj f g (x k)) atTop (𝓝 Flim)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  refine tendsto_condGradNorm_zero_of_convergent_obj hf hg htraj hF_lim ?_
    (tendsto_zero_liminf_of_nonsummable_diminishing hf hg htraj hα_zero hα_div hFstar)
  intro ε hε
  let C : ℝ := Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2
  have hC_nonneg : 0 ≤ C := by have := hf.nonneg; positivity
  by_cases hC0 : C = 0
  · refine ⟨0, fun i _ hiS ↦ ?_⟩
    have hstep := compositeObj_sub_succ_ge_nonsummable hf hg htraj i
    have hdiv0 : Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α i ^ 2 / 2 = 0 := by
      calc Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α i ^ 2 / 2 = C * α i ^ 2 := by dsimp [C]; ring
        _ = 0 := by rw [hC0, zero_mul]
    rw [hdiv0, sub_zero] at hstep
    have hmul : (ε / 2) * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
      rw [mul_comm (ε / 2)]; exact mul_le_mul_of_nonneg_left (by linarith) (htraj.step_mem_Icc i).1
    exact hmul.trans hstep
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hα_zero) (ε / (2 * C)) (by positivity)
    refine ⟨N, fun i hi hiS ↦ ?_⟩
    have hbd := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htraj.step_mem_Icc i).1] at hbd
    have hstep := compositeObj_sub_succ_ge_nonsummable hf hg htraj i
    have hquad : Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α i ^ 2 / 2 ≤ (ε / 2) * α i := by
      have hmul : C * α i ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hbd.le hC_pos.le
        have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
        linarith
      calc Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α i ^ 2 / 2 = (C * α i) * α i := by dsimp [C]; ring
        _ ≤ (ε / 2) * α i := mul_le_mul_of_nonneg_right hmul (htraj.step_mem_Icc i).1
    have hmulS : ε * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
      rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left hiS (htraj.step_mem_Icc i).1
    linarith

/-- Unconditional asymptotic convergence `S(x k) → 0` for non-summable, square-summable
stepsizes `∑ α_k = ∞`, `∑ α_k ^ 2 < ∞`. -/
theorem tendsto_condGradNorm_zero_of_nonsummable_sq_summable {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hα_sq.tendsto_atTop_zero) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htraj.step_mem_Icc k).1]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hk'
  let C : ℝ := Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2
  have hC_nonneg : 0 ≤ C := by have := hf.nonneg; positivity
  let tail : ℕ → ℝ := fun k ↦ C * ∑' j : ℕ, α (k + j) ^ 2
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hsum' : Tendsto (fun k ↦ ∑' j : ℕ, α (k + j) ^ 2) atTop (𝓝 0) := by
      have hid : ∀ k, ∑' j : ℕ, α (k + j) ^ 2 = (∑' j : ℕ, α j ^ 2) -
          ∑ j ∈ Finset.range k, α j ^ 2 := fun k ↦ by
        have hcomm : (fun j ↦ α (k + j) ^ 2) = fun j ↦ α (j + k) ^ 2 := by
          funext j; rw [Nat.add_comm]
        rw [hcomm, ← hα_sq.sum_add_tsum_nat_add k]; ring
      simp_rw [hid]
      have hsub := (tendsto_const_nhds (x := ∑' j : ℕ, α j ^ 2)).sub hα_sq.hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub
    have hmul := (tendsto_const_nhds (x := C)).mul hsum'; rwa [mul_zero] at hmul
  let u : ℕ → ℝ := fun k ↦ TauCeti.compositeObj f g (x k) + tail k
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun k ↦ by
    have hstep := compositeObj_sub_succ_ge_nonsummable hf hg htraj k
    have hαS := mul_nonneg (htraj.step_mem_Icc k).1
      (condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k))
    have hsplit : ∑' j : ℕ, α (k + j) ^ 2 = α k ^ 2 + ∑' j : ℕ, α (k + 1 + j) ^ 2 := by
      have hsumm : Summable (fun j ↦ α (k + j) ^ 2) := by
        simpa only [Nat.add_comm] using (summable_nat_add_iff k).2 hα_sq
      have hshift : (fun j ↦ α (k + (j + 1)) ^ 2) = fun j ↦ α (k + 1 + j) ^ 2 := by
        funext j; rw [show k + (j + 1) = k + 1 + j by omega]
      rw [hsumm.tsum_eq_zero_add, add_zero, hshift]
    have htail_diff : tail k - tail (k + 1) = Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α k ^ 2 / 2 := by
      dsimp only [tail, C]; rw [hsplit]; ring
    dsimp only [u]; linarith
  obtain ⟨Flim, hFlim⟩ := tendsto_nhds_of_antitone_bddBelow (Fstar := Fstar) hu_anti fun k ↦ by
    have htail_nn : 0 ≤ tail k := mul_nonneg hC_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [u]; linarith [hFstar k]
  have hF_lim : Tendsto (fun k ↦ TauCeti.compositeObj f g (x k)) atTop (𝓝 Flim) := by
    rw [show (fun k ↦ TauCeti.compositeObj f g (x k)) = fun k ↦ u k - tail k by ext k; simp [u]]
    have hsub := hFlim.sub htail_zero; rwa [sub_zero] at hsub
  exact tendsto_condGradNorm_zero_of_nonsummable_diminishing_convergent_obj hf hg htraj hα_zero
    hα_div hFstar hF_lim

/-- Counterexample showing non-monotonicity of `(F(x k))` and negative one-step decrease lower
bounds under convex `g` (`σg = 0`) and diminishing non-summable stepsizes `∑ α_k = ∞`, `α_k → 0`:
on `E = ℝ` with `f x = (1 / 2) * x ^ 2` (`Lf = 1`) and `g = charIndicator [-1, 1]` (`σg = 0`,
`Ω = 2`), every trajectory assumption holds while `F(x_{2m}) < F(x_{2m+1})` and
`α_{2m} * S_{2m} - Lf * Ω ^ 2 * α_{2m} ^ 2 / 2 < 0` for all `m`. -/
theorem theorem1_cell13_nonmonotone_counterexample :
    let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let gradf : ℝ → ℝ := id
    let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Icc (-1 : ℝ) 1)
    let α : ℕ → ℝ := fun k ↦
      if k % 2 = 0 then (1 : ℝ) / ((k / 2 : ℕ) + 2) else (1 : ℝ) / ((k / 2 : ℕ) + 3)
    let x : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else (1 : ℝ) / ((k / 2 : ℕ) + 2)
    let p : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 else -1
    IsGFWAssumptions (Set.univ : Set ℝ) 1 0 f gradf g ∧
      IsGFWTrajectory gradf g x p α ∧ Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop ∧
      (∀ z, g z ≠ ⊤ → (0 : ℝ) ≤ TauCeti.compositeObj f g z) ∧
      (g 0 ≠ ⊤ ∧ TauCeti.compositeObj f g 0 = 0) ∧
      (∀ m : ℕ, TauCeti.compositeObj f g (x (2 * m)) < TauCeti.compositeObj f g (x (2 * m + 1))) ∧
      (∀ m : ℕ, α (2 * m) * condGradNorm gradf g (x (2 * m)) (p (2 * m)) -
        1 * Metric.diam {z | g z ≠ ⊤} ^ 2 * α (2 * m) ^ 2 / 2 < 0) := by
  intro f gradf g α x p
  have hf_assump : IsSemiConcaveAssumption (Set.univ : Set ℝ) 1 f gradf := by
    refine ⟨zero_le_one, isOpen_univ, convex_univ, fun z _ ↦ ?_, ?_⟩
    · have h : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (w * w))
          ((1 / 2 : ℝ) * (1 * z + z * 1)) z :=
        ((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (1 / 2 : ℝ)
      have hd : HasDerivAt f z z := by
        rw [show (fun w : ℝ ↦ (1 / 2 : ℝ) * (w * w)) = f by ext w; dsimp only [f]; ring,
          show (1 / 2 : ℝ) * (1 * z + z * 1) = z by ring] at h
        exact h
      exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [gradf, innerSL_apply_apply, mul_comm])
    · rw [show (fun z : ℝ ↦ f z - (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) by
        ext z; simp [f, Real.norm_eq_abs, sq_abs]]
      exact concaveOn_const _ convex_univ
  have hg_toReal : ∀ z : ℝ, (g z).toReal = 0 := fun z ↦ by
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1 <;> simp [g, hz]
  have hg_dom : {z | g z ≠ ⊤} = Set.Icc (-1 : ℝ) 1 :=
    VariationalAnalysis.setOf_charIndicator_ne_top _
  have hg_mem : ∀ z ∈ Set.Icc (-1 : ℝ) 1, g z ≠ ⊤ := fun z hz ↦ by
    dsimp only [g]; rw [VariationalAnalysis.charIndicator_of_mem hz]; exact EReal.coe_ne_top 0
  have hg_assump : IsStrongConvexRegAssumption (Set.univ : Set ℝ) 0 g := by
    refine ⟨le_rfl, ⟨0, hg_mem 0 (by norm_num)⟩, VariationalAnalysis.charIndicator_ne_bot _,
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_Icc, ?_,
      hg_dom.symm ▸ isCompact_Icc, Set.subset_univ _⟩
    rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn
      (VariationalAnalysis.charIndicator_ne_bot _), hg_dom, strongConvexOn_iff_convex,
      show (fun z : ℝ ↦ (g z).toReal - 0 / 2 * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) by
        ext z; simp [hg_toReal]]
    exact convexOn_const _ (convex_Icc (-1 : ℝ) 1)
  have hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp only [α]
    split_ifs <;> exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have htraj : IsGFWTrajectory gradf g x p α := by
    refine ⟨hg_mem (x 0) (by rw [show x 0 = 0 by simp [x]]; norm_num),
      fun k ↦ ⟨⟨hg_mem (p k) (by dsimp only [p]; split_ifs <;> norm_num), fun q hq ↦ ?_⟩,
        hα_mem k, ?_⟩⟩
    · have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := hg_dom ▸ hq
      rw [hg_toReal, hg_toReal, add_zero, add_zero]; simp only [Real.inner_apply, id_eq, gradf]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · simp [x, hk]
      · have hx0 : (0 : ℝ) ≤ x k := by dsimp only [x]; simp only [hk]; positivity
        rw [show p k = -1 by simp [p, hk]]; nlinarith [hq_mem.1]
    · rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · simp [x, α, p, hk, show (k + 1) % 2 = 1 by omega, show (k + 1) / 2 = k / 2 by omega]
      · simp only [x, α, p, hk, show (k + 1) % 2 = 0 by omega, ↓reduceIte, one_ne_zero, smul_eq_mul]
        have h2 : ((k / 2 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
        have h3 : ((k / 2 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
        field_simp; ring
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k ↦ (hα_mem k).1) fun k ↦ ?_
    dsimp only [α]
    split_ifs <;> exact div_le_div_iff₀ (by positivity) (by positivity) |>.2 (by norm_cast; omega)
  have hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop := by
    have hnot : ¬ Summable α := fun hsum ↦ by
      have hsum3 : Summable (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 3)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ by
          dsimp only [α]; split_ifs <;>
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by norm_cast; omega)) hsum
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).1 (by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hsum3))
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hα_mem k).1).1 hnot).comp
      (tendsto_add_atTop_nat 1)
  refine ⟨⟨hf_assump, hg_assump⟩, htraj, hα_lim, hα_div,
    fun z _ ↦ by rw [TauCeti.compositeObj_def, hg_toReal, add_zero]; dsimp only [f]; positivity,
    ⟨hg_mem 0 (by norm_num), by rw [TauCeti.compositeObj_def, hg_toReal, add_zero]; simp [f]⟩,
    fun m ↦ ?_, fun m ↦ ?_⟩
  · simp only [TauCeti.compositeObj_def, hg_toReal, add_zero]; dsimp only [f, x]
    simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
      show (2 * m + 1) / 2 = m by omega, ↓reduceIte, one_ne_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  · have hdiam : Metric.diam {z | g z ≠ ⊤} = 2 := by
      rw [hg_dom, Real.diam_Icc (by norm_num)]; norm_num
    simp only [condGradNorm_apply, hg_toReal, gradf, id_eq, x, show (2 * m) % 2 = 0 by omega,
      show (2 * m) / 2 = m by omega, ↓reduceIte, Real.inner_apply, zero_mul, mul_zero, add_zero,
      sub_zero, α, hdiam]
    rw [zero_sub, neg_lt_zero]; positivity

/-- One-step decrease bound for the adaptive stepsize in the convex-`g` regime (`0 < Lf`):
`min S_k (S_k ^ 2 / (Lf * Ω ^ 2)) / 2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_adaptive_ge_convex {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf 0 g) (hLf : 0 < Lf) {x p : E}
    (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p) :
    (1 / 2 : ℝ) * min (condGradNorm gradf g x p)
        (condGradNorm gradf g x p ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize Lf 0 gradf g x p • (p - x)) := by
  have hpos : 0 < Lf + 0 := by linarith
  have hS0 := condGradNorm_nonneg hx hp
  have hdiam := norm_sub_sq_le_diam_sq_dom hg.isCompact_dom hx hp.mem_dom
  by_cases hr0 : ‖p - x‖ ^ 2 = 0
  · have hpx : p = x := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hr0))
    have hS_zero : condGradNorm gradf g x p = 0 := by simp [condGradNorm_apply, hpx]
    rw [hS_zero, sq, mul_zero, zero_div, min_self, mul_zero, hpx, sub_self, smul_zero, add_zero,
      sub_self]
  · have hr_pos : 0 < ‖p - x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hr0)
    have hΩ_pos : 0 < Metric.diam {z | g z ≠ ⊤} ^ 2 := lt_of_lt_of_le hr_pos hdiam
    by_cases hratio : adaptiveStepRatio Lf 0 gradf g x p ≤ 1
    · have htoto := compositeObj_sub_adaptive_ge_toto hf hg hpos hx hp hratio
      simp only [add_zero, zero_div] at htoto
      have hid : ‖p - x‖ ^ 2 / (2 * Lf) * (condGradNorm gradf g x p / ‖p - x‖ ^ 2) ^ 2 =
          condGradNorm gradf g x p ^ 2 / (2 * Lf * ‖p - x‖ ^ 2) := by
        field_simp [hLf.ne', hr_pos.ne']
      rw [hid] at htoto
      have hge : (1 / 2 : ℝ) * (condGradNorm gradf g x p ^ 2 /
          (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) ≤
          condGradNorm gradf g x p ^ 2 / (2 * Lf * ‖p - x‖ ^ 2) := by
        have hid1 : (1 / 2 : ℝ) * (condGradNorm gradf g x p ^ 2 /
            (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) =
            condGradNorm gradf g x p ^ 2 / (2 * Lf * Metric.diam {z | g z ≠ ⊤} ^ 2) := by ring
        rw [hid1]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hdiam (by positivity))
      exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans hge).trans htoto
    · have htata := compositeObj_sub_adaptive_ge_tata hf hg hpos hx hp (lt_of_not_ge hratio)
      have hratio' : 1 < condGradNorm gradf g x p / (Lf * ‖p - x‖ ^ 2) := by
        have h := lt_of_not_ge hratio
        have hid : adaptiveStepRatio Lf 0 gradf g x p =
            condGradNorm gradf g x p / (Lf * ‖p - x‖ ^ 2) := by
          rw [adaptiveStepRatio_apply]; ring
        rwa [hid] at h
      have hLr : Lf * ‖p - x‖ ^ 2 < condGradNorm gradf g x p :=
        (one_lt_div (by positivity)).1 hratio'
      have hhalf : (1 / 2 : ℝ) * condGradNorm gradf g x p ≤
          condGradNorm gradf g x p - (Lf / 2) * ‖p - x‖ ^ 2 := by linarith
      exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hhalf).trans htata

private lemma min_condGradNorm_le_of_min_sub_succ_ge {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hg : IsStrongConvexRegAssumption domf 0 g) (hLf : 0 < Lf)
    {x p : ℕ → E} {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    (hstep : ∀ i,
      (1 / 2 : ℝ) * min (condGradNorm gradf g (x i) (p i))
        (condGradNorm gradf g (x i) (p i) ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) ≤
      TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1)))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      max (2 * (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1))
        (Real.sqrt (2 * Lf * (TauCeti.compositeObj f g (x 0) - Fstar)) *
          Metric.diam {z | g z ≠ ⊤} / Real.sqrt ((k : ℝ) + 1)) := by
  have htele := sum_range_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) k
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hSmin_nonneg : 0 ≤ Smin :=
    Finset.le_inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩ _ fun i _ ↦
      condGradNorm_nonneg (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
  have hΔ0_nonneg : 0 ≤ TauCeti.compositeObj f g (x 0) - Fstar := by linarith [hFstar 0]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hS0 : Smin = 0
  · rw [hS0]; exact le_max_of_le_left (by positivity)
  · have hSmin_pos : 0 < Smin := lt_of_le_of_ne hSmin_nonneg (Ne.symm hS0)
    have hΩ_pos : 0 < Metric.diam {z | g z ≠ ⊤} := by
      by_contra hΩ0
      have hΩ_eq : Metric.diam {z | g z ≠ ⊤} = 0 := le_antisymm (not_lt.1 hΩ0) Metric.diam_nonneg
      linarith [min_condGradNorm_nonpos_of_diam_zero hg htraj hΩ_eq k]
    have hmono : ∀ i ∈ Finset.range (k + 1),
        (1 / 2 : ℝ) * min Smin (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) ≤
          TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1)) := fun i hi ↦ by
      have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
      have hmin_le : min Smin (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) ≤
          min (condGradNorm gradf g (x i) (p i))
            (condGradNorm gradf g (x i) (p i) ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) :=
        le_min ((min_le_left _ _).trans hSi) ((min_le_right _ _).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hSmin_nonneg hSi 2) (by positivity)))
      exact (mul_le_mul_of_nonneg_left hmin_le (by norm_num)).trans (hstep i)
    have hsum_bd : ((k : ℝ) + 1) * ((1 / 2 : ℝ) *
        min Smin (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2))) ≤
        TauCeti.compositeObj f g (x 0) - Fstar := by
      calc ((k : ℝ) + 1) * ((1 / 2 : ℝ) *
            min Smin (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)))
          = ∑ _i ∈ Finset.range (k + 1), (1 / 2 : ℝ) *
              min Smin (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) :=
            Finset.sum_le_sum hmono
        _ ≤ TauCeti.compositeObj f g (x 0) - Fstar := by linarith [hFstar (k + 1)]
    rcases le_total Smin (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) with hle | hge
    · rw [min_eq_left hle] at hsum_bd
      exact le_max_of_le_left ((le_div_iff₀ hk1_pos).2 (by linarith))
    · rw [min_eq_right hge] at hsum_bd
      refine le_max_of_le_right ?_
      have hsq_le : Smin ^ 2 ≤
          2 * Lf * (TauCeti.compositeObj f g (x 0) - Fstar) * Metric.diam {z | g z ≠ ⊤} ^ 2 /
            ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk1_pos]
        have h2 := mul_le_mul_of_nonneg_left hsum_bd
          (by positivity : 0 ≤ 2 * Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)
        have hlhs : 2 * Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 *
            (((k : ℝ) + 1) * (1 / 2 * (Smin ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)))) =
            ((k : ℝ) + 1) * Smin ^ 2 := by field_simp [hLf.ne', hΩ_pos.ne']
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hSmin_nonneg, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq Metric.diam_nonneg] at hsqrt
      simpa only [mul_div_assoc] using hsqrt

private lemma adaptiveStepSize_zero_convex_eq_one (gradf : E → E) (g : E → EReal) (x p : E) :
    adaptiveStepSize 0 0 gradf g x p = 1 := by simp [adaptiveStepSize_apply]

private lemma compositeObj_sub_adaptive_ge_zero_convex {domf : Set E} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf 0 g) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) :
    condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize 0 0 gradf g x p • (p - x)) := by
  rw [adaptiveStepSize_zero_convex_eq_one]
  have hfund := compositeObj_add_smul_sub_le hf hg hx hp (right_mem_Icc.2 zero_le_one)
  have hK0 : descentCoeff 0 0 1 = 0 := by simp [descentCoeff_apply]
  rw [hK0, zero_mul, add_zero, one_smul] at hfund; rw [one_smul]; linarith

private lemma min_condGradNorm_le_max_of_sub_succ_ge {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    {x p : ℕ → E}
    (hstep : ∀ i, condGradNorm gradf g (x i) (p i) ≤
      TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1)))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      max (2 * (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1))
        (Real.sqrt (2 * 0 * (TauCeti.compositeObj f g (x 0) - Fstar)) *
          Metric.diam {z | g z ≠ ⊤} / Real.sqrt ((k : ℝ) + 1)) := by
  have htele := sum_range_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) k
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : ((k : ℝ) + 1) * Smin ≤ TauCeti.compositeObj f g (x 0) - Fstar := by
    calc ((k : ℝ) + 1) * Smin
        = ∑ _i ∈ Finset.range (k + 1), Smin := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (k + 1), condGradNorm gradf g (x i) (p i) :=
          Finset.sum_le_sum fun i hi ↦ Finset.inf'_le _ hi
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ ≤ TauCeti.compositeObj f g (x 0) - Fstar := by linarith [hFstar (k + 1)]
  have h1 : Smin ≤ (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) :=
    (le_div_iff₀' hk1_pos).2 hsum
  have h2 : (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) ≤
      2 * (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [hFstar 0]) hk1_pos.le
  exact le_max_of_le_left (h1.trans h2)

/-- Minimum conditional gradient norm bound for the adaptive stepsize in the convex-`g` regime:
`min_{0 ≤ i ≤ k} S_i ≤ max (2 * Δ₀ / (k + 1)) (√(2 * Lf * Δ₀) * Ω / √(k + 1))`. -/
theorem min_condGradNorm_le_adaptive_convex {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf 0 g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize Lf 0 gradf g (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      max (2 * (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1))
        (Real.sqrt (2 * Lf * (TauCeti.compositeObj f g (x 0) - Fstar)) *
          Metric.diam {z | g z ≠ ⊤} / Real.sqrt ((k : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hf.nonneg with hLf0 | hLf
  · rw [← hLf0] at hf hadapt ⊢
    exact min_condGradNorm_le_max_of_sub_succ_ge (fun i ↦ by
      have hstep := compositeObj_sub_adaptive_ge_zero_convex hf hg
        (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
      rwa [← hadapt i, ← htraj.step_eq i] at hstep) hFstar k
  · exact min_condGradNorm_le_of_min_sub_succ_ge hg hLf htraj (fun i ↦ by
      have hstep := compositeObj_sub_adaptive_ge_convex hf hg hLf
        (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
      rwa [← hadapt i, ← htraj.step_eq i] at hstep) hFstar k

/-- Minimum conditional gradient norm bound for exact line search in the convex-`g` regime:
`min_{0 ≤ i ≤ k} S_i ≤ max (2 * Δ₀ / (k + 1)) (√(2 * Lf * Δ₀) * Ω / √(k + 1))`. -/
theorem min_condGradNorm_le_lineSearch_convex {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf 0 g) {x p : ℕ → E} {α : ℕ → ℝ}
    (hls : IsExactLineSearchGFW f gradf g x p α)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      max (2 * (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1))
        (Real.sqrt (2 * Lf * (TauCeti.compositeObj f g (x 0) - Fstar)) *
          Metric.diam {z | g z ≠ ⊤} / Real.sqrt ((k : ℝ) + 1)) := by
  let htraj := hls.to_trajectory
  rcases eq_or_lt_of_le hf.nonneg with hLf0 | hLf
  · rw [← hLf0] at hf ⊢
    exact min_condGradNorm_le_max_of_sub_succ_ge (fun i ↦ by
      have hstep := compositeObj_sub_adaptive_ge_zero_convex hf hg
        (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
      have hdom := (hls.step i).compositeObj_sub_ge_adaptive (Lf := 0) le_rfl
        (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
      rw [← htraj.step_eq i] at hdom; exact hstep.trans hdom) hFstar k
  · exact min_condGradNorm_le_of_min_sub_succ_ge hg hLf htraj (fun i ↦ by
      have hadapt := compositeObj_sub_adaptive_ge_convex hf hg hLf
        (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
      have hdom := (hls.step i).compositeObj_sub_ge_adaptive (Lf := Lf) le_rfl
        (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
      rw [← htraj.step_eq i] at hdom; exact hadapt.trans hdom) hFstar k

private lemma tendsto_zero_of_min_sub_succ_ge {u s : ℕ → ℝ} {Fstar c : ℝ}
    (hc : 0 < c) (hlow : ∀ k, Fstar ≤ u k) (hs_nonneg : ∀ k, 0 ≤ s k)
    (hstep : ∀ k, (1 / 2 : ℝ) * min (s k) (s k ^ 2 / c) ≤ u k - u (k + 1)) :
    Tendsto s atTop (𝓝 0) := by
  have hδ_nonneg : ∀ k, 0 ≤ (1 / 2 : ℝ) * min (s k) (s k ^ 2 / c) := fun k ↦
    mul_nonneg (by norm_num) (le_min (hs_nonneg k) (div_nonneg (sq_nonneg _) hc.le))
  have hanti : Antitone u := antitone_nat_of_succ_le fun k ↦ by linarith [hstep k, hδ_nonneg k]
  obtain ⟨L, hL⟩ := tendsto_nhds_of_antitone_bddBelow hanti hlow
  have hdiff : Tendsto (fun k ↦ u k - u (k + 1)) atTop (𝓝 0) := by
    have hL1 : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
    have h := hL.sub hL1; rwa [sub_self] at h
  have hmin_zero : Tendsto (fun k ↦ min (s k) (s k ^ 2 / c)) atTop (𝓝 0) := by
    have h2 := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      hδ_nonneg hstep).const_mul (2 : ℝ)
    have hid : (fun k ↦ (2 : ℝ) * ((1 / 2 : ℝ) * min (s k) (s k ^ 2 / c))) =
        fun k ↦ min (s k) (s k ^ 2 / c) := by ext k; ring
    rwa [hid, mul_zero] at h2
  rw [Metric.tendsto_atTop] at hmin_zero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hmin_zero (min ε (ε ^ 2 / c)) (lt_min hε (div_pos (sq_pos_of_pos hε) hc))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_bd := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (hs_nonneg k) (div_nonneg (sq_nonneg _) hc.le))]
    at hk_bd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg k)]
  rcases lt_min_iff.1 hk_bd with ⟨hk1, hk2⟩
  rcases le_total (s k) (s k ^ 2 / c) with hle | hge
  · rwa [min_eq_left hle] at hk1
  · rw [min_eq_right hge] at hk2
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((div_lt_div_iff_of_pos_right hc).1 hk2)

private lemma tendsto_condGradNorm_zero_of_convex_min_step {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hg : IsStrongConvexRegAssumption domf 0 g) (hLf : 0 < Lf)
    {x p : ℕ → E} {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    (hstep : ∀ k,
      (1 / 2 : ℝ) * min (condGradNorm gradf g (x k) (p k))
        (condGradNorm gradf g (x k) (p k) ^ 2 / (Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)) ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  by_cases hΩ0 : Metric.diam {z | g z ≠ ⊤} = 0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    simp [condGradNorm_apply, traj_eq_of_diam_zero hg htraj hΩ0 k]
  · have hΩ_pos : 0 < Metric.diam {z | g z ≠ ⊤} :=
      lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hΩ0)
    exact tendsto_zero_of_min_sub_succ_ge (by positivity : 0 < Lf * Metric.diam {z | g z ≠ ⊤} ^ 2)
      hFstar (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) hstep

/-- Asymptotic convergence `S(x k) → 0` for the adaptive stepsize in the convex-`g` regime. -/
theorem tendsto_condGradNorm_zero_of_adaptive_convex {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf 0 g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize Lf 0 gradf g (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hf.nonneg with hLf0 | hLf
  · rw [← hLf0] at hf hadapt
    refine tendsto_zero_of_eventually_sub_succ_ge_mul zero_lt_one hFstar
      (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦ ?_
    have hstep := compositeObj_sub_adaptive_ge_zero_convex hf hg
      (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
    rw [← hadapt k, ← htraj.step_eq k] at hstep; simpa only [one_mul] using hstep
  · exact tendsto_condGradNorm_zero_of_convex_min_step hg hLf htraj (fun k ↦ by
      have hstep := compositeObj_sub_adaptive_ge_convex hf hg hLf
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      rwa [← hadapt k, ← htraj.step_eq k] at hstep) hFstar

/-- Asymptotic convergence `S(x k) → 0` for exact line search in the convex-`g` regime. -/
theorem tendsto_condGradNorm_zero_of_lineSearch_convex {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf 0 g) {x p : ℕ → E} {α : ℕ → ℝ}
    (hls : IsExactLineSearchGFW f gradf g x p α)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  let htraj := hls.to_trajectory
  rcases eq_or_lt_of_le hf.nonneg with hLf0 | hLf
  · rw [← hLf0] at hf
    refine tendsto_zero_of_eventually_sub_succ_ge_mul zero_lt_one hFstar
      (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦ ?_
    have hstep := compositeObj_sub_adaptive_ge_zero_convex hf hg
      (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
    have hdom := (hls.step k).compositeObj_sub_ge_adaptive (Lf := 0) le_rfl
      (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
    rw [← htraj.step_eq k] at hdom; simpa only [one_mul] using hstep.trans hdom
  · exact tendsto_condGradNorm_zero_of_convex_min_step hg hLf htraj (fun k ↦ by
      have hstep := compositeObj_sub_adaptive_ge_convex hf hg hLf
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      have hdom := (hls.step k).compositeObj_sub_ge_adaptive (Lf := Lf) le_rfl
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      rw [← htraj.step_eq k] at hdom; exact hstep.trans hdom) hFstar

end ConvexRegime

end Papers.arxiv_2110_14759

end
