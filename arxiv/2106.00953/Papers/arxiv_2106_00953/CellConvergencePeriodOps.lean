module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellConvergenceLinearBridge

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Uniform-in-`N` Derivative Bounds for `periodOp2D`, `periodKernelCLM`, and `periodZeroMeanOp`

Derives **uniform-in-`(N, q₀)`** $C^m$ bounds for `periodOp2D`, `periodKernelCLM`, and
`periodZeroMeanOp` by combining `norm_iteratedFDeriv_bridgeAction_bound`,
`integral_stdGaussianN_girsanov`, and `integral_predictable_sum_abs_pow_le`, supporting Section 4.3
(`sec:ConvergenceDiscreteProblem`, Theorem 4.6 `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_periodOp2D_lift_le`
* `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_periodKernelCLM_le`
* `Papers.«arxiv-2106.00953».norm_iteratedDeriv_periodZeroMeanOp_le`

## Source correspondence

* Uniform-in-$N$ $C^m$ operator derivative bounds for `I_{τ, 1+τ}` in Section 4.3
  (`thm:disc-to-cont`) of `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section UniformOperatorBounds

/-- **Uniform-in-`(N, q₀)` scalar $C^m$ bound for `periodOp2D`**: for every bounded measurable
`ψ : UnitAddTorus (Fin 2) → ℝ` (`|ψ y| ≤ Mψ`), `q ↦ periodOp2D v σ N (q.1) ψ (q.2)` is $C^m$
at every `q₀ : STVec` with `‖D^m ... q₀‖ ≤ C * Mψ`, where `C` depends only on `v`, `σ`, and `m`.
-/
theorem norm_iteratedFDeriv_periodOp2D_lift_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {ψ : UnitAddTorus (Fin 2) → ℝ} {Mψ : ℝ}, 0 ≤ Mψ →
        Measurable ψ → (∀ y, |ψ y| ≤ Mψ) → ∀ q₀ : STVec,
        ContDiffAt ℝ (m : ℕ∞ω)
          (fun q : STVec ↦ periodOp2D v σ N (q.1 : UnitAddCircle) ψ
            (fun c ↦ (q.2 c : UnitAddCircle))) q₀ ∧
          ‖iteratedFDeriv ℝ m
            (fun q : STVec ↦ periodOp2D v σ N (q.1 : UnitAddCircle) ψ
              (fun c ↦ (q.2 c : UnitAddCircle))) q₀‖ ≤ C * Mψ := by
  choose Mh hMh_nn hMh_bd using norm_iteratedFDeriv_bridgeShift_le v hσ
  let CQ : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * Mh i * Mh (r - i)
  have hCQ_nn : ∀ r, 0 ≤ CQ r := fun r ↦ Finset.sum_nonneg fun i _ ↦ by
    have := hMh_nn i; have := hMh_nn (r - i); positivity
  let Cterm : ℕ → ℕ → ℝ := fun r l ↦
    2 ^ l * (CQ r ^ l + (Fintype.card (Fin r → Fin 3) : ℝ) ^ (l + 1) *
      (2 * (l.factorial : ℝ) * Real.exp (Mh r ^ 2)))
  let Cval : ℝ := if m = 0 then 1 else
    ∑ c : OrderedFinpartition m, ∑ i : Fin c.length, Cterm (c.partSize i) c.length
  have hC_nn : 0 ≤ Cval := by
    dsimp only [Cval]
    split_ifs with hm0
    · exact zero_le_one
    · exact Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun i _ ↦ by
        dsimp only [Cterm]
        have := hCQ_nn (c.partSize i)
        positivity
  refine ⟨Cval, hC_nn, fun {N} hN {ψ} {Mψ} hMψ hψm hψb q₀ ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let f : STVec → ℝ := fun q ↦
    periodOp2D v σ N (q.1 : UnitAddCircle) ψ (fun c ↦ (q.2 c : UnitAddCircle))
  let Ψ : (Fin N → Fin 2 → ℝ) → ℝ := fun ξ ↦
    ψ (fun c ↦ (bridgeRefPath v σ N q₀ N ξ c : UnitAddCircle))
  let S : STVec → (Fin N → Fin 2 → ℝ) → ℝ := fun q ξ ↦
    ∑ k : Fin N, ∑ c : Fin 2,
      (ξ k c * bridgeShift v σ N q₀ q k ξ c + (bridgeShift v σ N q₀ q k ξ c) ^ 2 / 2)
  let F : STVec → (Fin N → Fin 2 → ℝ) → ℝ := fun q ξ ↦ Ψ ξ * Real.exp (-S q ξ)
  let g : STVec → ℝ := fun q ↦ ∫ ξ : Fin N → Fin 2 → ℝ, F q ξ ∂(stdGaussianN N)
  have hΨ_meas : Measurable Ψ :=
    hψm.comp (measurable_pi_iff.mpr fun c ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply c).comp (measurable_bridgeRefPath v σ N q₀ N)))
  have hΨ_bd : ∀ ξ, |Ψ ξ| ≤ Mψ := fun ξ ↦ hψb _
  have hS_joint : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦ -S p.1 p.2 := by
    refine (ContDiff.sum fun k _ ↦ ContDiff.sum fun c _ ↦ ?_).neg
    have hξ_cd : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦ p.2 k c :=
      ((ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj k : (Fin N → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))).contDiff.comp
        contDiff_snd
    have hsh_cd : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
        bridgeShift v σ N q₀ p.1 k p.2 c :=
      (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (contDiff_bridgeShift_joint v σ N q₀ k)
    exact (hξ_cd.mul hsh_cd).add ((hsh_cd.pow 2).div_const 2)
  have hE_joint : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦ Real.exp (-S p.1 p.2) :=
    Real.contDiff_exp.comp hS_joint
  have hF_cd : ∀ ξ, ContDiff ℝ ∞ fun q : STVec ↦ F q ξ := fun ξ ↦
    contDiff_const.mul (hE_joint.comp (contDiff_id.prodMk contDiff_const))
  have hS_z : ∀ ξ, ContDiff ℝ ∞ fun z : STVec ↦ -S z ξ := fun ξ ↦ by
    refine (ContDiff.sum fun k _ ↦ ContDiff.sum fun c _ ↦ ?_).neg
    have hhc : ContDiff ℝ ∞ fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ c :=
      (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (contDiff_bridgeShift_q v σ N q₀ k ξ)
    exact (contDiff_const.mul hhc).add ((hhc.pow 2).div_const 2)
  have hE_z : ∀ ξ, ContDiff ℝ ∞ fun z : STVec ↦ Real.exp (-S z ξ) := fun ξ ↦
    Real.contDiff_exp.comp (hS_z ξ)
  have hF_meas : ∀ j ≤ m, ∀ q ∈ Metric.ball q₀ 1,
      AEStronglyMeasurable (fun ξ ↦ iteratedFDeriv ℝ j (fun z ↦ F z ξ) q) (stdGaussianN N) :=
    fun j _ q _ ↦ by
      have heq : (fun ξ ↦ iteratedFDeriv ℝ j (fun z ↦ F z ξ) q) =
          fun ξ ↦ Ψ ξ • iteratedFDeriv ℝ j (fun z ↦ Real.exp (-S z ξ)) q := funext fun ξ ↦ by
        have h1 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := Ψ ξ) (x := q)
          ((hE_z ξ).contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        simpa only [F, smul_eq_mul] using h1
      rw [heq]
      exact (hΨ_meas.aestronglyMeasurable).smul
        (continuous_iteratedFDeriv_fst hE_joint j q).aestronglyMeasurable
  choose Kj hKj_nn hKj_bd using fun j : ℕ ↦
    norm_iteratedFDeriv_bridgeAction_bound v σ hMh_nn hMh_bd hN q₀ j
  let L : ℕ → (Fin N → Fin 2 → ℝ) → ℝ := fun j ξ ↦
    Mψ * Kj j * ∏ k : Fin N, ∏ c : Fin 2,
      ((1 + |ξ k c|) ^ j * (Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c)))
  have hL_int : ∀ j ≤ m, Integrable (L j) (stdGaussianN N) := fun j _ ↦
    (integrable_pi_fin_prod_poly_exp N (Mh 0) j).const_mul (Mψ * Kj j)
  have hF_bd : ∀ j ≤ m, ∀ q ∈ Metric.ball q₀ 1, ∀ ξ,
      ‖iteratedFDeriv ℝ j (fun z ↦ F z ξ) q‖ ≤ L j ξ := fun j _ q hq ξ ↦ by
    have hsm : iteratedFDeriv ℝ j (fun z ↦ F z ξ) q =
        Ψ ξ • iteratedFDeriv ℝ j (fun z ↦ Real.exp (-S z ξ)) q := by
      have h1 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := Ψ ξ) (x := q)
        ((hE_z ξ).contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      simpa only [F, smul_eq_mul] using h1
    rw [hsm, norm_smul, Real.norm_eq_abs]
    have hE_bd := hKj_bd j q hq ξ
    calc |Ψ ξ| * ‖iteratedFDeriv ℝ j (fun z ↦ Real.exp (-S z ξ)) q‖
        ≤ Mψ * (Kj j * ∏ k : Fin N, ∏ c : Fin 2,
            ((1 + |ξ k c|) ^ j * (Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c)))) :=
          mul_le_mul (hΨ_bd ξ) hE_bd (norm_nonneg _) hMψ
      _ = L j ξ := by dsimp only [L]; ring
  have hdiff := contDiffAt_and_iteratedFDeriv_integral_of_bound (x₀ := q₀) one_pos m hF_cd
    hF_meas hL_int hF_bd
  have heq_ball : ∀ q ∈ Metric.ball q₀ 1, f q = g q := fun q hq ↦ by
    dsimp only [f]
    rw [periodOp2D_eq_integral_stdGaussianN v σ N hψm q]
    let Fq : (Fin N → Fin 2 → ℝ) → ℝ := fun η ↦
      ψ (fun c ↦ (schemePath2DFrom v σ (1 / (N : ℝ)) q.1 (extendFin N η) q.2 N c : UnitAddCircle))
    have hFq_m : Measurable Fq := hψm.comp (measurable_pi_iff.mpr fun c ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply c).comp
        ((measurable_schemePath2DFrom v σ (1 / (N : ℝ)) q.1 q.2 N).comp
          (measurable_extendFin N))))
    have hFq_b : ∀ η, |Fq η| ≤ Mψ := fun η ↦ hψb _
    have hshift_m : ∀ k : Fin N, Measurable (bridgeShift v σ N q₀ q k) := fun k ↦
      (contDiff_bridgeShift_joint v σ N q₀ k).continuous.measurable.comp
        (measurable_const.prodMk measurable_id)
    have hshift_b : ∀ (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) (c : Fin 2),
        |bridgeShift v σ N q₀ q k ξ c| ≤ Mh 0 / Real.sqrt (N : ℝ) := fun k ξ c ↦ by
      have h1 := norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q hq 0
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1
    have hgir := (integral_stdGaussianN_girsanov N hFq_m hFq_b hshift_m
      (isPredictableFin_bridgeShift v σ N q₀ q) hshift_b).2
    rw [hgir]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hpath := schemePath2DFrom_bridgeShift v hσ hN q₀ q ξ N le_rfl
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hzero : 1 - (N : ℝ) / (N : ℝ) = 0 := by simp [hN0]
    rw [hzero, zero_smul, add_zero] at hpath
    simp only [Fq, hpath, F, Ψ, S]
  have hev : f =ᶠ[𝓝 q₀] g :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds q₀ one_pos) heq_ball
  have hcd_f : ContDiffAt ℝ (m : ℕ∞ω) f q₀ := hdiff.1.congr_of_eventuallyEq hev
  refine ⟨hcd_f, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hCval1 : Cval = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hCval1, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, periodOp2D_apply]
    refine abs_integral_le_integral_abs.trans ?_
    have hint : Integrable (fun y : UnitAddTorus (Fin 2) ↦ |ψ y|)
        (periodKernel2D v σ N (q₀.1 : UnitAddCircle) (fun c ↦ (q₀.2 c : UnitAddCircle))) :=
      Integrable.of_bound (continuous_abs.measurable.comp hψm).aestronglyMeasurable Mψ
        (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hψb y)
    have hmono := integral_mono hint (integrable_const Mψ) fun y ↦ hψb y
    simpa [measure_univ] using hmono
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev m).eq_of_nhds, hdiff.2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hS0 : ∀ ξ, -S q₀ ξ = 0 := fun ξ ↦ by
      simp [S, bridgeShift_self]
    have hE0 : ∀ l ξ, ‖iteratedFDeriv ℝ l Real.exp (-S q₀ ξ)‖ ≤ 1 := fun l ξ ↦ by
      rw [hS0 ξ]; exact norm_iteratedFDeriv_exp_zero l
    let u_r : ∀ r : ℕ, (Fin r → Fin 3) → Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun r α k ξ c ↦
        iteratedFDeriv ℝ r (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ c) q₀
          (fun i ↦ basisST (α i))
    have hu_meas : ∀ r α k, Measurable (u_r r α k) := fun r α k ↦ by
      refine measurable_pi_iff.mpr fun c ↦ ?_
      have hcd_j : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
          bridgeShift v σ N q₀ p.1 k p.2 c :=
        (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_bridgeShift_joint v σ N q₀ k)
      have hc : Continuous fun ξ : Fin N → Fin 2 → ℝ ↦
          iteratedFDeriv ℝ r (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q₀ (fun i ↦ basisST (α i)) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ STVec) ℝ
          (fun i ↦ basisST (α i))).continuous.comp (continuous_iteratedFDeriv_fst hcd_j r q₀)
      exact hc.measurable
    have hu_pred : ∀ r α, IsPredictableFin N (u_r r α) := fun r α ↦ by
      rw [isPredictableFin_iff]
      intro k ξ₁ ξ₂ hagree
      ext c
      dsimp only [u_r]
      have hfn : (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ₁ c) =
          fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ₂ c := funext fun z ↦
        congrFun (congrFun (bridgeShift_congr v σ N q₀ k hagree) z) c
      rw [hfn]
    have hu_bd : ∀ r α k ξ c, |u_r r α k ξ c| ≤ Mh r / Real.sqrt (N : ℝ) := fun r α k ξ c ↦ by
      dsimp only [u_r]
      have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ r (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q₀)
        (fun i ↦ basisST (α i))
      have h2 : ‖iteratedFDeriv ℝ r (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q₀‖ ≤
          Mh r / Real.sqrt (N : ℝ) :=
        norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q₀
          (Metric.mem_ball_self one_pos) r
      have hprod : ∏ i : Fin r, ‖basisST (α i)‖ ≤ 1 := by
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_basisST_le (α i)
      rw [Real.norm_eq_abs] at h1
      calc |iteratedFDeriv ℝ r (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q₀
            (fun i ↦ basisST (α i))|
          ≤ ‖iteratedFDeriv ℝ r (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q₀‖ *
              ∏ i : Fin r, ‖basisST (α i)‖ := h1
        _ ≤ (Mh r / Real.sqrt (N : ℝ)) * 1 :=
            mul_le_mul h2 hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (by have := hMh_nn r; positivity)
        _ = Mh r / Real.sqrt (N : ℝ) := mul_one _
    let S_lin : ∀ r : ℕ, (Fin r → Fin 3) → (Fin N → Fin 2 → ℝ) → ℝ := fun r α ξ ↦
      ∑ k : Fin N, ∑ c : Fin 2, u_r r α k ξ c * ξ k c
    have hS0_bd : ∀ r : ℕ, ∀ ξ, ‖iteratedFDeriv ℝ r (fun z ↦ -S z ξ) q₀‖ ≤
        CQ r + ∑ α : Fin r → Fin 3, |S_lin r α ξ| := fun r ξ ↦ by
      have hhc : ∀ k c, ContDiff ℝ ∞ fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ c := fun k c ↦
        (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_bridgeShift_q v σ N q₀ k ξ)
      let Mpart : STVec → ℝ := fun z ↦
        ∑ k : Fin N, ∑ c : Fin 2, ξ k c * bridgeShift v σ N q₀ z k ξ c
      let Qpart : STVec → ℝ := fun z ↦
        ∑ k : Fin N, ∑ c : Fin 2, (bridgeShift v σ N q₀ z k ξ c) ^ 2 / 2
      have hM_cd : ContDiff ℝ ∞ Mpart := ContDiff.sum fun k _ ↦
        ContDiff.sum fun c _ ↦ contDiff_const.mul (hhc k c)
      have hQ_cd : ContDiff ℝ ∞ Qpart := ContDiff.sum fun k _ ↦
        ContDiff.sum fun c _ ↦ ((hhc k c).pow 2).div_const 2
      have hS_split : (fun z ↦ -S z ξ) = -(Mpart + Qpart) := funext fun z ↦ by
        simp only [S, Mpart, Qpart, Pi.neg_apply, Pi.add_apply, Finset.sum_add_distrib]
      rw [hS_split, iteratedFDeriv_neg_apply, norm_neg,
        iteratedFDeriv_add_apply (hM_cd.contDiffAt.of_le (by simp))
          (hQ_cd.contDiffAt.of_le (by simp)),
        add_comm (iteratedFDeriv ℝ r Mpart q₀)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hQ_bd : ‖iteratedFDeriv ℝ r Qpart q₀‖ ≤ CQ r := by
          have hQ_out : Qpart = fun z ↦ ∑ k : Fin N, (fun w ↦
              ∑ c : Fin 2, (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2) z := rfl
          rw [hQ_out, iteratedFDeriv_finsetSum_at' Finset.univ (fun k _ ↦
            (ContDiff.sum fun c _ ↦ ((hhc k c).pow 2).div_const 2).contDiffAt.of_le
              (by simp))]
          refine (norm_sum_le _ _).trans ?_
          have hk_bd : ∀ k : Fin N, ‖iteratedFDeriv ℝ r (fun w ↦
                ∑ c : Fin 2, (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2) q₀‖ ≤
              CQ r / (N : ℝ) := fun k ↦ by
            rw [iteratedFDeriv_finsetSum_at' Finset.univ (fun c _ ↦
              (((hhc k c).pow 2).div_const 2).contDiffAt.of_le (by simp))]
            refine (norm_sum_le _ _).trans ?_
            have hc_bd : ∀ c : Fin 2, ‖iteratedFDeriv ℝ r (fun w ↦
                  (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2) q₀‖ ≤
                CQ r / (2 * (N : ℝ)) := fun c ↦ by
              have hsq_eq : (fun w : STVec ↦ (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2) =
                  (1 / 2 : ℝ) • fun w ↦
                    bridgeShift v σ N q₀ w k ξ c * bridgeShift v σ N q₀ w k ξ c :=
                funext fun w ↦ by simp [sq]; ring
              rw [hsq_eq, iteratedFDeriv_const_smul_apply
                (((hhc k c).mul (hhc k c)).contDiffAt.of_le (by simp)), norm_smul,
                Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hm := norm_iteratedFDeriv_mul_le (hhc k c) (hhc k c) q₀
                (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))
              have hsum_le : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
                    ‖iteratedFDeriv ℝ i (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖ *
                    ‖iteratedFDeriv ℝ (r - i) (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖ ≤
                  CQ r / (N : ℝ) := by
                have hterm_i : ∀ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
                      ‖iteratedFDeriv ℝ i (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖ *
                      ‖iteratedFDeriv ℝ (r - i) (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖ ≤
                    (r.choose i : ℝ) * Mh i * Mh (r - i) / (N : ℝ) := fun i _ ↦ by
                  have hi1 := norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q₀
                    (Metric.mem_ball_self one_pos) i
                  have hi2 := norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q₀
                    (Metric.mem_ball_self one_pos) (r - i)
                  calc (r.choose i : ℝ) *
                        ‖iteratedFDeriv ℝ i (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖ *
                        ‖iteratedFDeriv ℝ (r - i) (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖
                      ≤ (r.choose i : ℝ) * (Mh i / Real.sqrt (N : ℝ)) *
                          (Mh (r - i) / Real.sqrt (N : ℝ)) := by
                        gcongr
                        exact mul_nonneg (Nat.cast_nonneg _) (by have := hMh_nn i; positivity)
                    _ = (r.choose i : ℝ) * Mh i * Mh (r - i) /
                          (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
                    _ = (r.choose i : ℝ) * Mh i * Mh (r - i) / (N : ℝ) := by
                        rw [Real.mul_self_sqrt hNpos.le]
                calc ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
                      ‖iteratedFDeriv ℝ i (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖ *
                      ‖iteratedFDeriv ℝ (r - i) (fun w ↦ bridgeShift v σ N q₀ w k ξ c) q₀‖
                    ≤ ∑ i ∈ Finset.range (r + 1),
                        (r.choose i : ℝ) * Mh i * Mh (r - i) / (N : ℝ) :=
                      Finset.sum_le_sum hterm_i
                  _ = CQ r / (N : ℝ) := by rw [← Finset.sum_div]
              calc (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ r (fun w ↦
                    bridgeShift v σ N q₀ w k ξ c * bridgeShift v σ N q₀ w k ξ c) q₀‖
                  ≤ (1 / 2 : ℝ) * (CQ r / (N : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hm.trans hsum_le) (by positivity)
                _ = CQ r / (2 * (N : ℝ)) := by ring
            calc ∑ c : Fin 2, ‖iteratedFDeriv ℝ r (fun w ↦
                  (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2) q₀‖
                ≤ ∑ _c : Fin 2, CQ r / (2 * (N : ℝ)) := Finset.sum_le_sum fun c _ ↦ hc_bd c
              _ = 2 * (CQ r / (2 * (N : ℝ))) := by simp
              _ = CQ r / (N : ℝ) := by ring
          calc ∑ k : Fin N, ‖iteratedFDeriv ℝ r (fun w ↦
                ∑ c : Fin 2, (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2) q₀‖
              ≤ ∑ _k : Fin N, CQ r / (N : ℝ) := Finset.sum_le_sum fun k _ ↦ hk_bd k
            _ = (N : ℝ) * (CQ r / (N : ℝ)) := by simp
            _ = CQ r := by field_simp [hNpos.ne']
        exact hQ_bd
      · refine (norm_cmm_stvec_le_sum_basis _).trans (Finset.sum_le_sum fun α _ ↦ le_of_eq ?_)
        congr 1
        have hM_out : Mpart = fun z ↦ ∑ k : Fin N, (fun w ↦
            ∑ c : Fin 2, ξ k c * bridgeShift v σ N q₀ w k ξ c) z := rfl
        rw [hM_out, iteratedFDeriv_finsetSum_at' Finset.univ (fun k _ ↦
          (ContDiff.sum fun c _ ↦ contDiff_const.mul (hhc k c)).contDiffAt.of_le
            (by simp)),
          sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iteratedFDeriv_finsetSum_at' Finset.univ (fun c _ ↦
          (contDiff_const.mul (hhc k c)).contDiffAt.of_le (by simp)),
          sum_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hsm : (fun w : STVec ↦ ξ k c * bridgeShift v σ N q₀ w k ξ c) =
            ξ k c • fun w ↦ bridgeShift v σ N q₀ w k ξ c := rfl
        rw [hsm, iteratedFDeriv_const_smul_apply ((hhc k c).contDiffAt.of_le (by simp)),
          smul_apply, smul_eq_mul, mul_comm]
    have hE_at_q0 : ∀ ξ : Fin N → Fin 2 → ℝ,
        ‖iteratedFDeriv ℝ m (fun z ↦ Real.exp (-S z ξ)) q₀‖ ≤
          ∑ c : OrderedFinpartition m, ∑ i : Fin c.length,
            2 ^ c.length * (CQ (c.partSize i) ^ c.length +
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length) :=
      fun ξ ↦ by
        have hS_cd : ContDiff ℝ ∞ fun z : STVec ↦ -S z ξ := hS_z ξ
        have hexp_ca : ContDiffAt ℝ (m : ℕ∞ω) Real.exp (-S q₀ ξ) :=
          (Real.contDiff_exp (n := (∞ : ℕ∞ω))).contDiffAt.of_le
            (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        have hS_ca : ContDiffAt ℝ (m : ℕ∞ω) (fun z : STVec ↦ -S z ξ) q₀ :=
          hS_cd.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        have hcomp := iteratedFDeriv_comp (g := Real.exp) (f := fun z : STVec ↦ -S z ξ) (x := q₀)
          hexp_ca hS_ca le_rfl
        change ‖iteratedFDeriv ℝ m (Real.exp ∘ fun z ↦ -S z ξ) q₀‖ ≤ _
        rw [hcomp]
        have htri : ‖∑ c : OrderedFinpartition m,
            (c.compAlongOrderedFinpartitionL ℝ STVec ℝ ℝ)
              (iteratedFDeriv ℝ c.length Real.exp (-S q₀ ξ))
              (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q₀)‖ ≤
            ∑ c : OrderedFinpartition m,
              ‖iteratedFDeriv ℝ c.length Real.exp (-S q₀ ξ)‖ *
                ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q₀‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
            c.norm_compAlongOrderedFinpartition_le _ _)
        refine htri.trans (Finset.sum_le_sum fun c _ ↦ ?_)
        have hc_ne : Nonempty (Fin c.length) := by
          obtain ⟨i, _⟩ := c.cover ⟨0, hm_pos⟩
          exact ⟨i⟩
        let a : Fin c.length → ℝ := fun i ↦
          CQ (c.partSize i) + ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|
        have ha_nn : ∀ i, 0 ≤ a i := fun i ↦
          add_nonneg (hCQ_nn _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have hprod1 : (∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i)
            (fun z ↦ -S z ξ) q₀‖) ≤ ∏ i : Fin c.length, a i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hS0_bd (c.partSize i) ξ
        have hprod2 : ∏ i : Fin c.length, a i ≤ ∑ i : Fin c.length, a i ^ c.length := by
          simpa [Fintype.card_fin] using finset_prod_le_sum_pow ha_nn
        have hsum_i : ∑ i : Fin c.length, a i ^ c.length ≤
            ∑ i : Fin c.length, 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h2 := finset_sum_pow_le ({(0 : Fin 2), 1} : Finset (Fin 2))
            (Finset.insert_nonempty _ _)
            (x := fun t : Fin 2 ↦ if t = 0 then CQ (c.partSize i)
              else ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|)
            (fun t _ ↦ by
              split_ifs <;> [exact hCQ_nn _; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _])
            c.length
          have hsum2 : (∑ t ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)),
              if t = 0 then CQ (c.partSize i)
              else ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|) = a i := by
            rw [Finset.sum_pair (by decide)]
            simp [a]
          have hpow2 : (∑ t ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)),
              (if t = 0 then CQ (c.partSize i)
              else ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|) ^ c.length) =
              CQ (c.partSize i) ^ c.length +
                (∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|) ^ c.length := by
            rw [Finset.sum_pair (by decide)]
            simp
          have hcard2 : (({(0 : Fin 2), 1} : Finset (Fin 2)).card : ℝ) = 2 := by simp
          rw [hsum2, hpow2, hcard2] at h2
          have hS_pow : (∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|) ^ c.length ≤
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length := by
            simpa only [Finset.card_univ] using finset_sum_pow_le Finset.univ
              Finset.univ_nonempty
              (x := fun α : Fin (c.partSize i) → Fin 3 ↦ |S_lin (c.partSize i) α ξ|)
              (fun _ _ ↦ abs_nonneg _) c.length
          calc a i ^ c.length
              ≤ 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
                  (∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ|) ^ c.length) := h2
            _ ≤ 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
                  (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                    ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length) := by
                gcongr
        calc ‖iteratedFDeriv ℝ c.length Real.exp (-S q₀ ξ)‖ *
              ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q₀‖
            ≤ 1 * ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q₀‖ :=
              mul_le_mul_of_nonneg_right (hE0 c.length ξ)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ = ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q₀‖ :=
              one_mul _
          _ ≤ ∑ i : Fin c.length, a i ^ c.length := hprod1.trans hprod2
          _ ≤ _ := hsum_i
    let RHS : (Fin N → Fin 2 → ℝ) → ℝ := fun ξ ↦ Mψ * ∑ c : OrderedFinpartition m,
      ∑ i : Fin c.length, 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
        (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
          ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length)
    have hRHS_int : Integrable RHS (stdGaussianN N) := by
      refine (integrable_finsetSum Finset.univ fun c _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul Mψ
      refine ((integrable_const _).add
        ((integrable_finsetSum Finset.univ fun α _ ↦
          (integral_predictable_sum_abs_pow_le hN (hu_meas (c.partSize i) α)
            (hu_pred (c.partSize i) α)
            (hu_bd (c.partSize i) α) c.length).1).const_mul _)).const_mul _
    have hnorm_int : Integrable (fun ξ ↦ ‖iteratedFDeriv ℝ m (fun z ↦ F z ξ) q₀‖)
        (stdGaussianN N) :=
      (hL_int m le_rfl).mono' (hF_meas m le_rfl q₀ (Metric.mem_ball_self one_pos)).norm
        (Eventually.of_forall fun ξ ↦ by
          simpa only [Real.norm_eq_abs, abs_norm] using hF_bd m le_rfl q₀
            (Metric.mem_ball_self one_pos) ξ)
    have hpt_bd : ∀ ξ, ‖iteratedFDeriv ℝ m (fun z ↦ F z ξ) q₀‖ ≤ RHS ξ := fun ξ ↦ by
      have hsm : iteratedFDeriv ℝ m (fun z ↦ F z ξ) q₀ =
          Ψ ξ • iteratedFDeriv ℝ m (fun z ↦ Real.exp (-S z ξ)) q₀ := by
        have h1 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := Ψ ξ) (x := q₀)
          ((hE_z ξ).contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        simpa only [F, smul_eq_mul] using h1
      rw [hsm, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hΨ_bd ξ) (hE_at_q0 ξ) (norm_nonneg _) hMψ
    have hmono := integral_mono hnorm_int hRHS_int hpt_bd
    have hRHS_val : ∫ ξ, RHS ξ ∂(stdGaussianN N) ≤ Cval * Mψ := by
      dsimp only [RHS]
      rw [integral_const_mul]
      have houter_int : ∀ c ∈ (Finset.univ : Finset (OrderedFinpartition m)),
          Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦ ∑ i : Fin c.length,
            2 ^ c.length * (CQ (c.partSize i) ^ c.length +
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length))
            (stdGaussianN N) := fun c _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦
          ((integrable_const _).add ((integrable_finsetSum Finset.univ fun α _ ↦
            (integral_predictable_sum_abs_pow_le hN (hu_meas (c.partSize i) α)
              (hu_pred (c.partSize i) α)
              (hu_bd (c.partSize i) α) c.length).1).const_mul _)).const_mul _
      rw [integral_finsetSum Finset.univ houter_int]
      have hterm_val : ∀ (c : OrderedFinpartition m) (i : Fin c.length),
          ∫ ξ : Fin N → Fin 2 → ℝ, 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length)
            ∂(stdGaussianN N) ≤ Cterm (c.partSize i) c.length := fun c i ↦ by
        rw [integral_const_mul, integral_add (integrable_const _)
          ((integrable_finsetSum Finset.univ fun α _ ↦
            (integral_predictable_sum_abs_pow_le hN (hu_meas (c.partSize i) α)
              (hu_pred (c.partSize i) α)
              (hu_bd (c.partSize i) α) c.length).1).const_mul _),
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
          integral_const_mul, integral_finsetSum Finset.univ fun α _ ↦
            (integral_predictable_sum_abs_pow_le hN (hu_meas (c.partSize i) α)
              (hu_pred (c.partSize i) α)
              (hu_bd (c.partSize i) α) c.length).1]
        have hsum_α : ∑ α : Fin (c.partSize i) → Fin 3,
            ∫ ξ : Fin N → Fin 2 → ℝ, |S_lin (c.partSize i) α ξ| ^ c.length ∂(stdGaussianN N) ≤
            (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) *
              (2 * ((c.length).factorial : ℝ) * Real.exp (Mh (c.partSize i) ^ 2)) := by
          have ht := fun α : Fin (c.partSize i) → Fin 3 ↦
            (integral_predictable_sum_abs_pow_le hN (hu_meas (c.partSize i) α)
              (hu_pred (c.partSize i) α)
              (hu_bd (c.partSize i) α) c.length).2
          simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ
            (fun α : Fin (c.partSize i) → Fin 3 ↦ ∫ ξ, |S_lin (c.partSize i) α ξ| ^ c.length
              ∂(stdGaussianN N))
            _ fun α _ ↦ ht α
        have hpow_m : (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
              ((Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) *
                (2 * ((c.length).factorial : ℝ) * Real.exp (Mh (c.partSize i) ^ 2))) =
            (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ (c.length + 1) *
              (2 * ((c.length).factorial : ℝ) * Real.exp (Mh (c.partSize i) ^ 2)) := by
          rw [pow_succ]; ring
        dsimp only [Cterm]
        calc 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3,
                  ∫ ξ, |S_lin (c.partSize i) α ξ| ^ c.length ∂(stdGaussianN N))
            ≤ 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
                (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                  ((Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) *
                    (2 * ((c.length).factorial : ℝ) * Real.exp (Mh (c.partSize i) ^ 2)))) := by
              gcongr
          _ = 2 ^ c.length * (CQ (c.partSize i) ^ c.length +
                (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ (c.length + 1) *
                  (2 * ((c.length).factorial : ℝ) * Real.exp (Mh (c.partSize i) ^ 2))) := by
              rw [hpow_m]
      have hinner_int : ∀ c : OrderedFinpartition m,
          ∫ ξ : Fin N → Fin 2 → ℝ, ∑ i : Fin c.length,
            2 ^ c.length * (CQ (c.partSize i) ^ c.length +
              (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length)
            ∂(stdGaussianN N) ≤ ∑ i : Fin c.length, Cterm (c.partSize i) c.length := fun c ↦ by
        have hhi : ∀ i ∈ (Finset.univ : Finset (Fin c.length)),
            Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦
              2 ^ c.length * (CQ (c.partSize i) ^ c.length +
                (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                  ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length))
              (stdGaussianN N) := fun i _ ↦
          ((integrable_const _).add ((integrable_finsetSum Finset.univ fun α _ ↦
            (integral_predictable_sum_abs_pow_le hN (hu_meas (c.partSize i) α)
              (hu_pred (c.partSize i) α)
              (hu_bd (c.partSize i) α) c.length).1).const_mul _)).const_mul _
        rw [integral_finsetSum Finset.univ hhi]
        exact Finset.sum_le_sum fun i _ ↦ hterm_val c i
      have htot := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hinner_int c
      dsimp only [Cval]
      simp only [hm0, ↓reduceIte]
      calc Mψ * ∑ c : OrderedFinpartition m, ∫ ξ, ∑ i : Fin c.length,
              2 ^ c.length * (CQ (c.partSize i) ^ c.length +
                (Fintype.card (Fin (c.partSize i) → Fin 3) : ℝ) ^ c.length *
                  ∑ α : Fin (c.partSize i) → Fin 3, |S_lin (c.partSize i) α ξ| ^ c.length)
              ∂(stdGaussianN N)
          ≤ Mψ * ∑ c : OrderedFinpartition m, ∑ i : Fin c.length,
              Cterm (c.partSize i) c.length := mul_le_mul_of_nonneg_left htot hMψ
        _ = (∑ c : OrderedFinpartition m, ∑ i : Fin c.length, Cterm (c.partSize i) c.length) *
              Mψ := mul_comm _ _
    exact (norm_integral_le_integral_norm _).trans (hmono.trans hRHS_val)

/-- **Uniform-in-`(N, q₀)` operator derivative bound for `periodKernelCLM`**:
`‖iteratedFDeriv ℝ m (periodKernelCLM v σ hN) q₀‖ ≤ C` with `C` independent of `N` and `q₀`. -/
theorem norm_iteratedFDeriv_periodKernelCLM_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (hN : 0 < N), ∀ q₀ : STVec,
      ‖iteratedFDeriv ℝ m (periodKernelCLM v σ hN) q₀‖ ≤ C := by
  obtain ⟨C, hC_nn, hC_bd⟩ := norm_iteratedFDeriv_periodOp2D_lift_le v hσ m
  refine ⟨C, hC_nn, fun {N} hN q₀ ↦ ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound hC_nn fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun ψ ↦ ?_
  have hev := iteratedFDeriv_clm_apply_const_apply
    ((contDiff_periodKernelCLM v hσ hN).of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))) le_rfl
    (x := q₀) (u := ψ) (m := w)
  have hfn : (fun y : STVec ↦ periodKernelCLM v σ hN y ψ) =
      fun y : STVec ↦ periodOp2D v σ N (y.1 : UnitAddCircle) ψ
        (fun c ↦ (y.2 c : UnitAddCircle)) := funext fun y ↦
    periodKernelCLM_apply v hσ hN y ψ
  rw [← hev, hfn]
  have hbound := (hC_bd hN (norm_nonneg ψ) ψ.continuous.measurable
    (fun y ↦ by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ y) q₀).2
  have h1 := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ m (fun y : STVec ↦ periodOp2D v σ N (y.1 : UnitAddCircle) ψ
      (fun c ↦ (y.2 c : UnitAddCircle))) q₀) w
  calc ‖(iteratedFDeriv ℝ m (fun y : STVec ↦ periodOp2D v σ N (y.1 : UnitAddCircle) ψ
          (fun c ↦ (y.2 c : UnitAddCircle))) q₀) w‖
      ≤ ‖iteratedFDeriv ℝ m (fun y : STVec ↦ periodOp2D v σ N (y.1 : UnitAddCircle) ψ
          (fun c ↦ (y.2 c : UnitAddCircle))) q₀‖ * ∏ i, ‖w i‖ := h1
    _ ≤ (C * ‖ψ‖) * ∏ i, ‖w i‖ :=
        mul_le_mul_of_nonneg_right hbound (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = (C * ∏ i, ‖w i‖) * ‖ψ‖ := by ring

/-- **Uniform-in-`(N, τ₀)` operator derivative bound for `periodZeroMeanOp`**:
`‖iteratedDeriv m (periodZeroMeanOp v σ hN) τ₀‖ ≤ C` with `C` independent of `N` and `τ₀`. -/
theorem norm_iteratedDeriv_periodZeroMeanOp_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (hN : 0 < N), ∀ τ₀ : ℝ,
      ‖iteratedDeriv m (periodZeroMeanOp v σ hN) τ₀‖ ≤ C := by
  obtain ⟨C, hC_nn, hC_bd⟩ := norm_iteratedFDeriv_periodOp2D_lift_le v hσ m
  refine ⟨C, hC_nn, fun {N} hN τ₀ ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine ContinuousMultilinearMap.opNorm_le_bound hC_nn fun v_t ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun ψ ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg hC_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg ψ))).mpr
    fun x ↦ ?_
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 2 → ℝ, (fun c : Fin 2 ↦ (x₀ c : UnitAddCircle)) = x := by
    choose x₀ hx₀ using fun c : Fin 2 ↦ QuotientAddGroup.mk_surjective (x c)
    exact ⟨x₀, funext hx₀⟩
  let evalPt : ZeroMeanC2 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ (φ : C(UnitAddTorus (Fin 2), ℝ)) x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun φ ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm φ.1 x
  have h1 := iteratedFDeriv_clm_apply_const_apply
    ((contDiff_periodZeroMeanOp v hσ hN).of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))) le_rfl
    (x := τ₀) (u := ψ) (m := v_t)
  have h2 := evalPt.iteratedFDeriv_comp_left
    ((contDiff_periodZeroMeanOp v hσ hN).clm_apply (contDiff_const (c := ψ))).contDiffAt
    (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)) (x := τ₀)
  have h2_app := congrArg
    (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ) ℝ ↦ M v_t) h2
  let g : STVec → ℝ := fun q ↦ periodKernelCLM v σ hN q ψ.1
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_periodKernelCLM v hσ hN).clm_apply contDiff_const
  have hg_eq : g = fun q : STVec ↦ periodOp2D v σ N (q.1 : UnitAddCircle) ψ.1
      (fun c ↦ (q.2 c : UnitAddCircle)) := funext fun q ↦ periodKernelCLM_apply v hσ hN q ψ.1
  let ι : ℝ →ᴬ[ℝ] STVec :=
    { toFun := fun τ ↦ (τ, x₀)
      linear := LinearMap.inl ℝ ℝ (Fin 2 → ℝ)
      map_vadd' := fun p w ↦ by simp
      cont := by fun_prop }
  have hι_norm : ‖ι.contLinear‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z ↦ by
      rw [one_mul]
      change ‖(z, (0 : Fin 2 → ℝ))‖ ≤ ‖z‖
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg z)]
  have hfn : (evalPt ∘ fun τ : ℝ ↦ periodZeroMeanOp v σ hN τ ψ) = g ∘ ⇑ι := by
    ext τ
    rw [Function.comp_apply, Function.comp_apply]
    change ((periodZeroMeanOp v σ hN τ ψ : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x = g (τ, x₀)
    rw [periodZeroMeanOp_apply v hσ, ← hx₀, hg_eq]
  have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) g (ftaylorSeries ℝ g) := hg_cd.ftaylorSeries
  have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (g ∘ ⇑ι)
      (fun τ n ↦ (ftaylorSeries ℝ g (ι τ) n).compContinuousLinearMap fun _ ↦ ι.contLinear) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp
      ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
  have hcomp_eq : iteratedFDeriv ℝ m (g ∘ ⇑ι) τ₀ =
      (iteratedFDeriv ℝ m g (τ₀, x₀)).compContinuousLinearMap fun _ ↦ ι.contLinear := by
    rw [← hTS_comp.eq_iteratedFDeriv (by simp) τ₀, ← hTS.eq_iteratedFDeriv (by simp) (τ₀, x₀)]
    rfl
  change |evalPt ((iteratedFDeriv ℝ m (periodZeroMeanOp v σ hN) τ₀ v_t) ψ)| ≤ _
  rw [← h1]
  change |(evalPt.compContinuousMultilinearMap
    (iteratedFDeriv ℝ m (fun τ ↦ periodZeroMeanOp v σ hN τ ψ) τ₀)) v_t| ≤ _
  rw [← h2_app, hfn, hcomp_eq]
  have hbound : ‖iteratedFDeriv ℝ m g (τ₀, x₀)‖ ≤ C * ‖ψ‖ := by
    rw [hg_eq]
    exact (hC_bd hN (norm_nonneg ψ.1) ψ.1.continuous.measurable
      (fun y ↦ by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ.1 y)
      (τ₀, x₀)).2
  have hle1 : ‖((iteratedFDeriv ℝ m g (τ₀, x₀)).compContinuousLinearMap
      fun _ ↦ ι.contLinear) v_t‖ ≤
      ‖(iteratedFDeriv ℝ m g (τ₀, x₀)).compContinuousLinearMap
        fun _ ↦ ι.contLinear‖ * ∏ i, ‖v_t i‖ :=
    ContinuousMultilinearMap.le_opNorm _ v_t
  have hle2 : ‖(iteratedFDeriv ℝ m g (τ₀, x₀)).compContinuousLinearMap
      fun _ ↦ ι.contLinear‖ ≤ ‖iteratedFDeriv ℝ m g (τ₀, x₀)‖ := by
    refine ((iteratedFDeriv ℝ m g (τ₀, x₀)).norm_compContinuousLinearMap_le _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hι_norm
  rw [← Real.norm_eq_abs]
  calc ‖((iteratedFDeriv ℝ m g (τ₀, x₀)).compContinuousLinearMap
          fun _ ↦ ι.contLinear) v_t‖
      ≤ ‖(iteratedFDeriv ℝ m g (τ₀, x₀)).compContinuousLinearMap
          fun _ ↦ ι.contLinear‖ * ∏ i, ‖v_t i‖ := hle1
    _ ≤ (C * ‖ψ‖) * ∏ i, ‖v_t i‖ :=
        mul_le_mul_of_nonneg_right (hle2.trans hbound) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = C * (∏ i, ‖v_t i‖) * ‖ψ‖ := by ring

end UniformOperatorBounds

end Papers.arxiv_2106_00953
