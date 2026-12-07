module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.BilevelSBMASteps

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Stochastic Bilevel Momentum Algorithm with Projections (SBMA): Theorem 6

Formalizes Theorem 6 (`\label{thm:6}`, `lines 2057–2088`, `2287–2472`) of Appendix I
(`\label{section:sbo_alter}`) of Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`) over
`EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin d')`, building on the Frobenius-space carrier,
Lemma 16, and projected-SEMA recursions in `Papers.«arxiv-2104.14840».BilevelSBMASteps`.

## Main declarations

* `Papers.«arxiv-2104.14840».sbma_neumann_tail_le_of_log` — logarithmic Neumann iteration count
  bound `32 * C_3 * (d' / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4`.
* `Papers.«arxiv-2104.14840».sbma_convergence` — Theorem 6 (`\label{thm:6}`): non-asymptotic
  `O(1 / (T + 1))` convergence of SBMA to an `ε`-stationary point and `5 ε ^ 2` joint tracking
  residual bound under `IsFilteredSbmaOracle`.

## Formalization notes

* Equation `\label{eqn:sbo_proj}` (`lines 2036, 2048, 2055`) projects `V_0, V_{t+1}` onto operator
  norm `L_{gxy}` (or `1 / L_{gxy}`) instead of `C_{gxy}` from `\label{ass:5_proj}` (`line 2026`),
  and writes `+ η_y O_{gy}` (`line 2052`) for lower-level minimization.
* Lemma 16 (`\label{lem:sbo_var_1_proj}`, `lines 2105–2108`) cyclically permutes `(C_2, C_3, C_4)`
  relative to its proof (`lines 2141–2148`).
* Line `2204` includes an extraneous `γ^2` inside `C_5`; `sbmaC5` uses `2 d' (k^2 / C_{gyy}^2 +
  1 / λ^2)`.
* Theorem 6 (`\label{thm:6}`, `lines 2063–2073`) omits `/ ε^2` in `T ≥ 20 Δ_F / η_x`, omits
  square roots in `η_x`, references an undefined `τ` and extra `T`, and omits `C_3 d'` inside
  the `ln(...)` lower bound for `k_t`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2104_14840

private lemma integral_le_of_condExp_le_const {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {f : Ω → ℝ} {c : ℝ} (h : P[f | ℱ t] ≤ᵐ[P] fun _ ↦ c) :
    ∫ ω, f ω ∂P ≤ c := by
  have hm := integral_mono_ae integrable_condExp (integrable_const c) h
  rwa [integral_condExp (ℱ.le t), integral_const, probReal_univ, one_smul] at hm

private lemma memLp_lip_pair {Ω E H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {P : Measure Ω} [IsFiniteMeasure P] {g : E → H → K} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖g x₁ y₁ - g x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → E} {y : Ω → H} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    MemLp (fun ω ↦ g (x ω) (y ω)) 2 P := by
  refine memLp_uncurry_of_lipschitz hL (fun x₁ x₂ y ↦ ?_) (fun x y₁ y₂ ↦ ?_) hx hy
  · have hsq := hlip x₁ x₂ y y; rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [norm_nonneg (g x₁ y - g x₂ y), mul_nonneg hL (norm_nonneg (x₁ - x₂))]
  · have hsq := hlip x x y₁ y₂; rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [norm_nonneg (g x y₁ - g x y₂), mul_nonneg hL (norm_nonneg (y₁ - y₂))]

private lemma memLp_lip_unary {Ω E H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P]
    {f : E → H} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖)
    {x : Ω → E} (hx : MemLp x 2 P) : MemLp (fun ω ↦ f (x ω)) 2 P := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun a b ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip a b).continuous
  refine ((memLp_const ‖f 0‖).add (hx.norm.const_mul L)).mono'
    (hcont.comp_aestronglyMeasurable hx.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  have h0 := hlip (x ω) 0; rw [sub_zero] at h0
  change ‖f (x ω)‖ ≤ ‖f 0‖ + L * ‖x ω‖
  linarith [norm_le_insert' (f (x ω)) (f 0)]

/-! ### Theorem 6 (`thm:6`): Convergence of SBMA -/

section TheoremSix

/-- Logarithmic Neumann iteration count bound ensuring the Frobenius-norm Neumann bias contribution
satisfies `32 * C_3 * (d' / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4`. -/
theorem sbma_neumann_tail_le_of_log {d' : ℕ} {C_3 C_gyy lam ε : ℝ} {k : ℕ}
    (hd' : 1 ≤ d') (hC3 : 0 < C_3) (hlam : 0 < lam) (hlamC : lam ≤ C_gyy) (hε : 0 < ε)
    (hk : (C_gyy / lam) * Real.log (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2)) ≤ 2 * (k : ℝ)) :
    32 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4 := by
  have hC_pos : 0 < C_gyy := hlam.trans_le hlamC
  have hr_nn : 0 ≤ 1 - lam / C_gyy := sub_nonneg.mpr ((div_le_one hC_pos).mpr hlamC)
  have hexp_step : 1 - lam / C_gyy ≤ Real.exp (-lam / C_gyy) := by
    have h := Real.add_one_le_exp (-lam / C_gyy)
    linarith [show -lam / C_gyy + 1 = 1 - lam / C_gyy by ring]
  have hpow : (1 - lam / C_gyy) ^ (2 * k) ≤ Real.exp (-(2 * (k : ℝ) * lam / C_gyy)) := by
    calc (1 - lam / C_gyy) ^ (2 * k)
        ≤ Real.exp (-lam / C_gyy) ^ (2 * k) := pow_le_pow_left₀ hr_nn hexp_step (2 * k)
      _ = Real.exp ((2 * k : ℕ) * (-lam / C_gyy)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(2 * (k : ℝ) * lam / C_gyy)) := by push_cast; ring_nf
  have harg_pos : 0 < 128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2) := by
    have hd'_pos : (0 : ℝ) < d' := Nat.cast_pos.mpr (by omega)
    positivity
  have hlog_le : Real.log (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2)) ≤
      2 * (k : ℝ) * lam / C_gyy := by
    rw [le_div_iff₀ hC_pos]
    have hm := mul_le_mul_of_nonneg_right hk hlam.le
    have hcancel : (C_gyy / lam) * Real.log (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2)) * lam =
        Real.log (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2)) * C_gyy := by
      field_simp [hlam.ne']
    linarith
  have hexp_le : Real.exp (-(2 * (k : ℝ) * lam / C_gyy)) ≤
      lam ^ 2 * ε ^ 2 / (128 * C_3 * (d' : ℝ)) := by
    calc Real.exp (-(2 * (k : ℝ) * lam / C_gyy))
        ≤ Real.exp (-Real.log (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2))) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = (Real.exp (Real.log (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2))))⁻¹ :=
          Real.exp_neg _
      _ = (128 * C_3 * (d' : ℝ) / (lam ^ 2 * ε ^ 2))⁻¹ := by rw [Real.exp_log harg_pos]
      _ = lam ^ 2 * ε ^ 2 / (128 * C_3 * (d' : ℝ)) := inv_div _ _
  have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc 32 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k)
      ≤ 32 * C_3 * ((d' : ℝ) / lam ^ 2) * (lam ^ 2 * ε ^ 2 / (128 * C_3 * (d' : ℝ))) :=
        mul_le_mul_of_nonneg_left (hpow.trans hexp_le) (by positivity)
    _ = ε ^ 2 / 4 := by field_simp [hC3.ne', hd'_ne, hlam.ne']; ring

private lemma sbma_step_z_sq_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {C_fy C_gxy lam C_gyy : ℝ} {k : ℕ} (hC_fy : 0 ≤ C_fy) (hC_gxy : 0 ≤ C_gxy) (hlam : 0 < lam)
    {u₀ x₀ u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {v₀ y₀ v y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ V : ℕ → Ω → FrobMat d d'} {H₀ H : ℕ → Ω → FrobMat d' d'}
    {β η_x η_y : ℝ}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {O_fy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ} {O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hseq : ∀ s ω, (u s ω, v s ω, V s ω, H s ω, x s ω, y s ω) =
      sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω)
        β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) s) :
    (∀ s ω, ‖v (s + 1) ω‖ ≤ C_fy ∧ ‖frobMatToCLM (V (s + 1) ω)‖ ≤ C_gxy ∧
      ‖frobMatToCLM (H (s + 1) ω)‖ ≤ 1 / lam) ∧
    (∀ s, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ 2 ∂P =
      η_x ^ 2 * ∫ ω, ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)‖ ^ 2 ∂P) := by
  have hu_eq : ∀ s ω, u s ω = (sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω)
      (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
      (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) s).1 :=
    fun s ω ↦ congrArg Prod.fst (hseq s ω)
  have hv_eq : ∀ s ω, v s ω = (sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω)
      (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
      (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) s).2.1 :=
    fun s ω ↦ congrArg (fun q ↦ q.2.1) (hseq s ω)
  have hV_eq : ∀ s ω, V s ω = (sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω)
      (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
      (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) s).2.2.1 :=
    fun s ω ↦ congrArg (fun q ↦ q.2.2.1) (hseq s ω)
  have hH_eq : ∀ s ω, H s ω = (sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω)
      (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
      (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω)
      (fun j ↦ O_gy j ω) s).2.2.2.1 :=
    fun s ω ↦ congrArg (fun q ↦ q.2.2.2.1) (hseq s ω)
  have hx_eq : ∀ s ω, x s ω = (sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω)
      (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
      (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω)
      (fun j ↦ O_gy j ω) s).2.2.2.2.1 :=
    fun s ω ↦ congrArg (fun q ↦ q.2.2.2.2.1) (hseq s ω)
  refine ⟨fun s ω ↦ ⟨?_, ?_, ?_⟩, fun s ↦ ?_⟩
  · rw [hv_eq (s + 1) ω]; exact sbmaSeq_v_norm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC_fy s
  · rw [hV_eq (s + 1) ω]; exact sbmaSeq_V_opNorm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC_gxy s
  · rw [hH_eq (s + 1) ω]; exact sbmaSeq_H_opNorm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlam s
  · have hfun : (fun ω ↦ ‖x (s + 1) ω - x s ω‖ ^ 2) = fun ω ↦
        η_x ^ 2 * ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)‖ ^ 2 :=
      funext fun ω ↦ by
        rw [hx_eq (s + 1) ω, sbmaSeq_x_succ, ← hx_eq s ω, ← hu_eq (s + 1) ω, ← hv_eq (s + 1) ω,
          ← hV_eq (s + 1) ω, ← hH_eq (s + 1) ω, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hfun, integral_const_mul]

private lemma sbma_rhs_le
    {C_0 C_1 C_2 C_3 C_4 C_5 L_fx L_fy L_gxy L_gyy lam C_gyy σ ε γ η_y η_x Δ_F : ℝ}
    {d' k T : ℕ} {Δ_fx0 Δ_fy0 Δ_gxy0 Δ_gyy0 δ_y0 : ℝ}
    (hlam : 0 < lam) (hC0_nn : 0 ≤ C_0) (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2)
    (hC3_nn : 0 ≤ C_3) (hC4_nn : 0 ≤ C_4) (hηy_pos : 0 < η_y)
    (hηx_pos : 0 < η_x) (hδ0_nn : 0 ≤ δ_y0)
    (hγ_eps : γ * (64 * (C_1 * σ ^ 2 + C_4 * σ ^ 2 + C_2 * σ ^ 2 + C_3 * C_5)) ≤ ε ^ 2)
    (hηy_eps : η_y * (8 * (4 * C_0 + 160 *
      (C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4))) * σ ^ 2) ≤
      lam * ε ^ 2)
    (hT_F : 8 * Δ_F ≤ ((T : ℝ) + 1) * (η_x * ε ^ 2))
    (hT_init : 8 * ((2 / γ) * (C_1 * Δ_fx0 + C_2 * Δ_gxy0 + C_3 * Δ_gyy0 + C_4 * Δ_fy0)) ≤
      ((T : ℝ) + 1) * ε ^ 2)
    (hT_y : 8 * (4 * C_0 + 80 *
      (C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4))) * δ_y0 ≤
      ((T : ℝ) + 1) * (η_y * lam * ε ^ 2))
    (hk_neumann : 32 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4) :
    let L_mix := C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4)
    let V_mix := C_1 * σ ^ 2 + C_4 * σ ^ 2 + C_2 * σ ^ 2 + C_3 * C_5
    let I_0 := (2 / γ) * (C_1 * Δ_fx0 + C_2 * Δ_gxy0 + C_3 * Δ_gyy0 + C_4 * Δ_fy0)
    let B_neu := 16 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k)
    2 * Δ_F / η_x + I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) + B_neu * ((T : ℝ) + 1) +
      (C_0 + 20 * L_mix) * (2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1)) ≤
      ((T : ℝ) + 1) * ε ^ 2 := by
  intro L_mix V_mix I_0 B_neu
  have hLmix_nn : 0 ≤ L_mix := by dsimp only [L_mix]; positivity
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have h1' : 2 * Δ_F / η_x ≤ (1 / 4) * (((T : ℝ) + 1) * ε ^ 2) := by
    rw [div_le_iff₀ hηx_pos]
    linarith [show ((T : ℝ) + 1) * (η_x * ε ^ 2) =
      4 * ((1 / 4) * (((T : ℝ) + 1) * ε ^ 2) * η_x) by ring]
  have h2' : I_0 ≤ (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) := by
    calc I_0
        = (1 / 8) *
            (8 * ((2 / γ) * (C_1 * Δ_fx0 + C_2 * Δ_gxy0 + C_3 * Δ_gyy0 + C_4 * Δ_fy0))) := by
            dsimp only [I_0]; ring
      _ ≤ (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hT_init (by norm_num)
  have h3' : (C_0 + 20 * L_mix) * (2 * δ_y0 / (η_y * lam)) ≤
      (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) := by
    have hm : (C_0 + 20 * L_mix) * (2 * δ_y0) ≤ (4 * C_0 + 80 * L_mix) * δ_y0 := by
      linarith [mul_nonneg hC0_nn hδ0_nn, mul_nonneg hLmix_nn hδ0_nn,
        show (4 * C_0 + 80 * L_mix) * δ_y0 - (C_0 + 20 * L_mix) * (2 * δ_y0) =
          2 * (C_0 * δ_y0) + 40 * (L_mix * δ_y0) by ring]
    calc (C_0 + 20 * L_mix) * (2 * δ_y0 / (η_y * lam))
        = ((C_0 + 20 * L_mix) * (2 * δ_y0)) / (η_y * lam) := by ring
      _ ≤ ((4 * C_0 + 80 * L_mix) * δ_y0) / (η_y * lam) :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = (1 / 8) * ((8 * (4 * C_0 + 80 * L_mix) * δ_y0) / (η_y * lam)) := by ring
      _ ≤ (1 / 8) * (((T : ℝ) + 1) * (η_y * lam * ε ^ 2) / (η_y * lam)) := by gcongr
      _ = (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) := by
          have hmul : ((T : ℝ) + 1) * (η_y * lam * ε ^ 2) =
              (((T : ℝ) + 1) * ε ^ 2) * (η_y * lam) := by ring
          rw [hmul, mul_div_cancel_right₀ _ (mul_ne_zero hηy_pos.ne' hlam.ne')]
  have h4' : 4 * γ * V_mix * ((T : ℝ) + 1) ≤ (1 / 16) * (((T : ℝ) + 1) * ε ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right hγ_eps hT1_pos.le
    linarith [show 4 * γ * V_mix * ((T : ℝ) + 1) =
      (1 / 16) * (γ * (64 * V_mix) * ((T : ℝ) + 1)) by ring]
  have h5' : (C_0 + 20 * L_mix) * ((4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1)) ≤
      (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) := by
    have hnum : (C_0 + 20 * L_mix) * (4 * η_y * σ ^ 2) ≤
        η_y * ((4 * C_0 + 160 * L_mix) * σ ^ 2) := by
      have h1_nn : 0 ≤ C_0 * (η_y * σ ^ 2) := mul_nonneg hC0_nn (by positivity)
      have h2_nn : 0 ≤ L_mix * (η_y * σ ^ 2) := mul_nonneg hLmix_nn (by positivity)
      linarith [show η_y * ((4 * C_0 + 160 * L_mix) * σ ^ 2) -
        (C_0 + 20 * L_mix) * (4 * η_y * σ ^ 2) = 80 * (L_mix * (η_y * σ ^ 2)) by ring]
    calc (C_0 + 20 * L_mix) * ((4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1))
        = ((C_0 + 20 * L_mix) * (4 * η_y * σ ^ 2)) / lam * ((T : ℝ) + 1) := by ring
      _ ≤ (η_y * ((4 * C_0 + 160 * L_mix) * σ ^ 2)) / lam * ((T : ℝ) + 1) := by gcongr
      _ = (1 / 8) * ((η_y * (8 * (4 * C_0 + 160 * L_mix) * σ ^ 2)) / lam * ((T : ℝ) + 1)) := by
          ring
      _ ≤ (1 / 8) * ((lam * ε ^ 2) / lam * ((T : ℝ) + 1)) := by gcongr
      _ = (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) := by rw [mul_div_cancel_left₀ _ hlam.ne']; ring
  have h6' : B_neu * ((T : ℝ) + 1) ≤ (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) := by
    have hBn : B_neu ≤ ε ^ 2 / 8 := by
      calc B_neu
          = (1 / 2) * (32 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k)) := by
              dsimp only [B_neu]; ring
        _ ≤ (1 / 2) * (ε ^ 2 / 4) := mul_le_mul_of_nonneg_left hk_neumann (by norm_num)
        _ = ε ^ 2 / 8 := by ring
    have hm := mul_le_mul_of_nonneg_right hBn hT1_pos.le
    linarith [show ε ^ 2 / 8 * ((T : ℝ) + 1) = (1 / 8) * (((T : ℝ) + 1) * ε ^ 2) by ring]
  have hdist : (C_0 + 20 * L_mix) *
      (2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1)) =
      (C_0 + 20 * L_mix) * (2 * δ_y0 / (η_y * lam)) +
      (C_0 + 20 * L_mix) * ((4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1)) := by ring
  have hsq : 0 ≤ ((T : ℝ) + 1) * ε ^ 2 := by positivity
  linarith

private lemma sbma_algebraic_combine
    {C_0 C_1 C_2 C_3 C_4 C_5 L_fx L_fy L_gxy L_gyy lam C_gyy L_y σ ε γ η_y η_x Δ_F : ℝ}
    {d' k T : ℕ} {Δ_fx0 Δ_fy0 Δ_gxy0 Δ_gyy0 δ_y0 : ℝ}
    {S_fx S_fy S_gxy S_gyy S_δy S_δy1 S_Z S_Δz S_G S_joint : ℝ}
    (hlam : 0 < lam) (_hlamC : lam ≤ C_gyy)
    (hC0_nn : 0 ≤ C_0) (hC1_nn : 0 ≤ C_1) (hC2_nn : 0 ≤ C_2) (hC3_nn : 0 ≤ C_3) (hC4_nn : 0 ≤ C_4)
    (_hL_y : 0 ≤ L_y) (hγ_pos : 0 < γ) (hηy_pos : 0 < η_y) (hηx_pos : 0 < η_x) (_hε : 0 < ε)
    (hΔF_nn : 0 ≤ Δ_F) (hδ0_nn : 0 ≤ δ_y0) (hδ1_nn : 0 ≤ S_δy1) (hZ_nn : 0 ≤ S_Z) (hG_nn : 0 ≤ S_G)
    (hS_joint_eq : S_joint = S_Δz + C_0 * S_δy) (hS_Δz_le_joint : S_Δz ≤ S_joint)
    (hS_Δz_le : S_Δz ≤ C_1 * S_fx + C_2 * S_gxy + C_3 * S_gyy + C_4 * S_fy)
    (hS_fx : S_fx ≤ Δ_fx0 / (γ / 2) + 1 / (γ / 2) * (4 * γ * L_fx ^ 2 * S_δy1 +
      2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) + 2 * L_fx ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z)))
    (hS_fy : S_fy ≤ Δ_fy0 / (γ / 2) + 1 / (γ / 2) * (4 * γ * L_fy ^ 2 * S_δy1 +
      2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) + 2 * L_fy ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z)))
    (hS_gxy : S_gxy ≤ Δ_gxy0 / (γ / 2) + 1 / (γ / 2) * (4 * γ * L_gxy ^ 2 * S_δy1 +
      2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) + 2 * L_gxy ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z)))
    (hS_gyy : S_gyy ≤ Δ_gyy0 / (γ / 2) + 1 / (γ / 2) * (8 * γ * (L_gyy ^ 2 / lam ^ 4) * S_δy1 +
      8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) * ((T : ℝ) + 1) +
      2 * γ ^ 2 * C_5 * ((T : ℝ) + 1) +
      2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z)))
    (hS_δy : S_δy ≤ 2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1) +
      (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * S_Z)
    (hS_δy1 : S_δy1 ≤ 2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1) +
      (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * S_Z)
    (hdesc : S_G + (1 / 2) * S_Z ≤ 2 * Δ_F / η_x + S_Δz)
    (hγ_eps : γ * (64 * (C_1 * σ ^ 2 + C_4 * σ ^ 2 + C_2 * σ ^ 2 + C_3 * C_5)) ≤ ε ^ 2)
    (hηy_eps : η_y * (8 * (4 * C_0 + 160 *
      (C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4))) * σ ^ 2) ≤
      lam * ε ^ 2)
    (hηx_y : η_x * (Real.sqrt (32 * C_0 + 1280 *
      (C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4))) * L_y) ≤
      η_y * lam)
    (hηx_γ : η_x * Real.sqrt (32 *
      (C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4)) *
      (1 + L_y ^ 2)) ≤ γ)
    (hT_F : 8 * Δ_F ≤ ((T : ℝ) + 1) * (η_x * ε ^ 2))
    (hT_init : 8 * ((2 / γ) * (C_1 * Δ_fx0 + C_2 * Δ_gxy0 + C_3 * Δ_gyy0 + C_4 * Δ_fy0)) ≤
      ((T : ℝ) + 1) * ε ^ 2)
    (hT_y : 8 * (4 * C_0 + 80 *
      (C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4))) * δ_y0 ≤
      ((T : ℝ) + 1) * (η_y * lam * ε ^ 2))
    (hk_neumann : 32 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4) :
    ((T : ℝ) + 1)⁻¹ * S_G ≤ ε ^ 2 ∧ ((T : ℝ) + 1)⁻¹ * S_joint ≤ 5 * ε ^ 2 := by
  set L_mix : ℝ := C_1 * L_fx ^ 2 + C_4 * L_fy ^ 2 + C_2 * L_gxy ^ 2 + C_3 * (L_gyy ^ 2 / lam ^ 4)
  set V_mix : ℝ := C_1 * σ ^ 2 + C_4 * σ ^ 2 + C_2 * σ ^ 2 + C_3 * C_5
  set I_0 : ℝ := (2 / γ) * (C_1 * Δ_fx0 + C_2 * Δ_gxy0 + C_3 * Δ_gyy0 + C_4 * Δ_fy0)
  set B_neu : ℝ := 16 * C_3 * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k)
  have hLmix_nn : 0 ≤ L_mix := by
    dsimp only [L_mix]; positivity
  have h1 := mul_le_mul_of_nonneg_left hS_fx hC1_nn
  have h2 := mul_le_mul_of_nonneg_left hS_gxy hC2_nn
  have h3 := mul_le_mul_of_nonneg_left hS_gyy hC3_nn
  have h4 := mul_le_mul_of_nonneg_left hS_fy hC4_nn
  have h20 : 8 * C_1 * L_fx ^ 2 + 8 * C_4 * L_fy ^ 2 + 8 * C_2 * L_gxy ^ 2 +
      16 * C_3 * (L_gyy ^ 2 / lam ^ 4) ≤ 20 * L_mix := by
    have ha : 0 ≤ 12 * C_1 * L_fx ^ 2 := by positivity
    have hb : 0 ≤ 12 * C_4 * L_fy ^ 2 := by positivity
    have hc : 0 ≤ 12 * C_2 * L_gxy ^ 2 := by positivity
    have hd : 0 ≤ 4 * C_3 * (L_gyy ^ 2 / lam ^ 4) := by positivity
    dsimp only [L_mix]; linarith
  have h20_mul := mul_le_mul_of_nonneg_right h20 hδ1_nn
  have hsimp :
      C_1 * (Δ_fx0 / (γ / 2) + 1 / (γ / 2) * (4 * γ * L_fx ^ 2 * S_δy1 +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) + 2 * L_fx ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z))) +
      C_2 * (Δ_gxy0 / (γ / 2) + 1 / (γ / 2) * (4 * γ * L_gxy ^ 2 * S_δy1 +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) + 2 * L_gxy ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z))) +
      C_3 * (Δ_gyy0 / (γ / 2) + 1 / (γ / 2) * (8 * γ * (L_gyy ^ 2 / lam ^ 4) * S_δy1 +
        8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) * ((T : ℝ) + 1) +
        2 * γ ^ 2 * C_5 * ((T : ℝ) + 1) +
        2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z))) +
      C_4 * (Δ_fy0 / (γ / 2) + 1 / (γ / 2) * (4 * γ * L_fy ^ 2 * S_δy1 +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) + 2 * L_fy ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * S_Z))) =
      I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) +
      (8 * C_1 * L_fx ^ 2 + 8 * C_4 * L_fy ^ 2 + 8 * C_2 * L_gxy ^ 2 +
        16 * C_3 * (L_gyy ^ 2 / lam ^ 4)) * S_δy1 +
      (4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2) * S_Z +
      B_neu * ((T : ℝ) + 1) := by
    dsimp only [I_0, V_mix, L_mix, B_neu]; field_simp [hγ_pos.ne']; ring
  have hsum_Δz : S_Δz ≤ I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) + 20 * L_mix * S_δy1 +
      (4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2) * S_Z + B_neu * ((T : ℝ) + 1) := by
    linarith
  clear hsimp h1 h2 h3 h4 h20 h20_mul
  have hcoeff_Z1 : (C_0 + 20 * L_mix) * (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) hηx_y 2
    have hrew : (η_x * (Real.sqrt (32 * C_0 + 1280 * L_mix) * L_y)) ^ 2 =
        η_x ^ 2 * ((32 * C_0 + 1280 * L_mix) * L_y ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hrew, mul_pow] at hsq
    rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < η_y ^ 2 * lam ^ 2)]
    have h1' : (C_0 + 20 * L_mix) * (8 * L_y ^ 2 * η_x ^ 2) * 4 ≤
        η_x ^ 2 * ((32 * C_0 + 1280 * L_mix) * L_y ^ 2) := by
      have ha : 0 ≤ C_0 * (η_x ^ 2 * L_y ^ 2) := mul_nonneg hC0_nn (by positivity)
      have hb : 0 ≤ L_mix * (η_x ^ 2 * L_y ^ 2) := mul_nonneg hLmix_nn (by positivity)
      linarith [show η_x ^ 2 * ((32 * C_0 + 1280 * L_mix) * L_y ^ 2) -
        (C_0 + 20 * L_mix) * (8 * L_y ^ 2 * η_x ^ 2) * 4 =
        640 * (L_mix * (η_x ^ 2 * L_y ^ 2)) by ring]
    linarith [sq_nonneg η_y, sq_nonneg lam]
  have hcoeff_Z2 : 4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2 ≤ 1 / 8 := by
    have hsq := pow_le_pow_left₀ (by positivity) hηx_γ 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity : 0 < γ ^ 2)]
    linarith [show η_x ^ 2 * (32 * L_mix * (1 + L_y ^ 2)) =
      8 * (4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2) by ring, sq_nonneg γ]
  set RHS_tot : ℝ := 2 * Δ_F / η_x + I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) +
    B_neu * ((T : ℝ) + 1) +
    (C_0 + 20 * L_mix) * (2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1))
  have hjoint_sum : 2 * Δ_F / η_x + S_joint ≤ RHS_tot + (3 / 8) * S_Z := by
    set X_y : ℝ := 2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1) +
      (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * S_Z
    have hC0_mul : C_0 * S_δy ≤ C_0 * X_y := mul_le_mul_of_nonneg_left hS_δy hC0_nn
    have h20_mul' : 20 * L_mix * S_δy1 ≤ 20 * L_mix * X_y :=
      mul_le_mul_of_nonneg_left hS_δy1 (by positivity : 0 ≤ 20 * L_mix)
    have hZ_comb : ((C_0 + 20 * L_mix) * (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) +
        4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2) * S_Z ≤ (3 / 8) * S_Z :=
      mul_le_mul_of_nonneg_right (by linarith) hZ_nn
    have hΔF_term : 0 ≤ 2 * Δ_F / η_x := by positivity
    calc 2 * Δ_F / η_x + S_joint
        = 2 * Δ_F / η_x + (S_Δz + C_0 * S_δy) := by rw [hS_joint_eq]
      _ ≤ 2 * Δ_F / η_x + ((I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) + 20 * L_mix * S_δy1 +
            4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2 * S_Z +
            B_neu * ((T : ℝ) + 1)) + C_0 * S_δy) := by gcongr
      _ ≤ 2 * Δ_F / η_x + ((I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) + 20 * L_mix * X_y +
            4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2 * S_Z +
            B_neu * ((T : ℝ) + 1)) + C_0 * X_y) := by
          gcongr
      _ = 2 * Δ_F / η_x + I_0 + 4 * γ * V_mix * ((T : ℝ) + 1) + B_neu * ((T : ℝ) + 1) +
            (C_0 + 20 * L_mix) *
              (2 * δ_y0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1)) +
            ((C_0 + 20 * L_mix) * (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) +
              4 * L_mix * (1 + L_y ^ 2) * η_x ^ 2 / γ ^ 2) * S_Z := by
          dsimp only [X_y]; ring
      _ ≤ RHS_tot + (3 / 8) * S_Z := by
          dsimp only [RHS_tot]; linarith
  clear hS_fx hS_fy hS_gxy hS_gyy hS_δy hS_δy1
  have hRHS_le : RHS_tot ≤ ((T : ℝ) + 1) * ε ^ 2 :=
    sbma_rhs_le hlam hC0_nn hC1_nn hC2_nn hC3_nn hC4_nn hηy_pos hηx_pos hδ0_nn
      hγ_eps hηy_eps hT_F hT_init hT_y hk_neumann
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hG_avg : ((T : ℝ) + 1)⁻¹ * S_G ≤ ε ^ 2 := by
    rw [inv_mul_le_iff₀ hT1_pos]
    have hSG_le : S_G ≤ RHS_tot := by linarith
    exact hSG_le.trans hRHS_le
  have hJ_avg : ((T : ℝ) + 1)⁻¹ * S_joint ≤ 5 * ε ^ 2 := by
    rw [inv_mul_le_iff₀ hT1_pos]
    have hΔF_term : 0 ≤ 2 * Δ_F / η_x := by positivity
    have hsq_nn : 0 ≤ ((T : ℝ) + 1) * ε ^ 2 := by positivity
    linarith [show ((T : ℝ) + 1) * (5 * ε ^ 2) = 5 * (((T : ℝ) + 1) * ε ^ 2) by ring]
  exact ⟨hG_avg, hJ_avg⟩

private lemma memLp_clmToFrobMat_Gyy_inv {Ω : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {L_gyy lam C_gyy L_y : ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    (hlam : 0 < lam) (hL_gyy : 0 ≤ L_gyy) (hL_y : 0 ≤ L_y)
    (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hGyy_right : ∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1)
    (hGyy_left : ∀ x' y', (Gyy_inv x' y').comp (Gyy x' y') = 1)
    (hlip_gyy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gyy x₁ y₁) - clmToFrobMat (Gyy x₂ y₂)‖ ^ 2 ≤
        L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {s : ℕ} (hx_2 : MemLp (x s) 2 P) :
    MemLp (fun ω ↦ clmToFrobMat (Gyy_inv (x s ω) (yStar (x s ω)))) 2 P := by
  have hyS_s := memLp_lip_unary hL_y hLy hx_2
  have hL_inv : 0 ≤ L_gyy / lam ^ 2 := by positivity
  refine memLp_lip_pair (g := fun a b ↦ clmToFrobMat (Gyy_inv a b))
    hL_inv (fun a b c e ↦ ?_) hx_2 hyS_s
  have h := norm_clmToFrobMat_inv_sub_inv_le (hGyy_loew a c) (hGyy_loew b e) hlam
    (hGyy_right a c) (hGyy_left a c) (hGyy_right b e)
  have hq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hql := hlip_gyy a b c e
  have hr : ((1 / lam ^ 2) * ‖clmToFrobMat (Gyy a c) - clmToFrobMat (Gyy b e)‖) ^ 2 =
      (1 / lam ^ 2) ^ 2 * ‖clmToFrobMat (Gyy a c) - clmToFrobMat (Gyy b e)‖ ^ 2 := by ring
  rw [hr] at hq
  calc ‖clmToFrobMat (Gyy_inv a c) - clmToFrobMat (Gyy_inv b e)‖ ^ 2
      ≤ (1 / lam ^ 2) ^ 2 * ‖clmToFrobMat (Gyy a c) - clmToFrobMat (Gyy b e)‖ ^ 2 := hq
    _ ≤ (1 / lam ^ 2) ^ 2 * (L_gyy ^ 2 * (‖a - b‖ ^ 2 + ‖c - e‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hql (sq_nonneg _)
    _ = (L_gyy / lam ^ 2) ^ 2 * (‖a - b‖ ^ 2 + ‖c - e‖ ^ 2) := by ring

private lemma sbma_pt_var_le {Ω : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {L_F L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy L_y : ℝ}
    {u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V : ℕ → Ω → FrobMat d d'} {H : ℕ → Ω → FrobMat d' d'}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hlam : 0 < lam)
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gxy : 0 ≤ L_gxy) (hL_gyy : 0 ≤ L_gyy)
    (hL_y : 0 ≤ L_y)
    (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hGyy_right : ∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1)
    (hGyy_left : ∀ x' y', (Gyy_inv x' y').comp (Gyy x' y') = 1)
    (hC_gxy_bd : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
    (hlip_fx : ∀ x₁ x₂ y₁ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 ≤ L_fx ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_fy : ∀ x₁ x₂ y₁ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 ≤ L_fy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_gxy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gxy x₁ y₁) - clmToFrobMat (Gxy x₂ y₂)‖ ^ 2 ≤
        L_gxy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_gyy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gyy x₁ y₁) - clmToFrobMat (Gyy x₂ y₂)‖ ^ 2 ≤
        L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖bilevelArgmin g Y x₁ - bilevelArgmin g Y x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (hgrad_eq : ∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Y) x')
    (s : ℕ)
    (hu_2 : MemLp (u (s + 1)) 2 P) (hv_2 : MemLp (v (s + 1)) 2 P)
    (hV_2 : MemLp (V (s + 1)) 2 P) (hH_2 : MemLp (H (s + 1)) 2 P)
    (hx_2 : MemLp (x s) 2 P)
    (hZ_2 : MemLp (fun ω ↦
      sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)) 2 P)
    (hfeas : ∀ ω, ‖v (s + 1) ω‖ ≤ C_fy ∧ ‖frobMatToCLM (V (s + 1) ω)‖ ≤ C_gxy ∧
      ‖frobMatToCLM (H (s + 1) ω)‖ ≤ 1 / lam) :
    ∫ ω, ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω) - gradF (x s ω)‖ ^ 2 ∂P ≤
      sbmaCu * ∫ ω, ‖u (s + 1) ω - gx_f (x s ω) (bilevelArgmin g Y (x s ω))‖ ^ 2 ∂P +
      sbmaCV C_fy lam *
        ∫ ω, ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (bilevelArgmin g Y (x s ω)))‖ ^ 2 ∂P +
      sbmaCH C_fy C_gxy *
        ∫ ω, ‖H (s + 1) ω - clmToFrobMat (Gyy_inv (x s ω) (bilevelArgmin g Y (x s ω)))‖ ^ 2 ∂P +
      sbmaCv C_gxy lam *
        ∫ ω, ‖v (s + 1) ω - gy_f (x s ω) (bilevelArgmin g Y (x s ω))‖ ^ 2 ∂P := by
  obtain ⟨yStar, hyStar_eq⟩ : ∃ f, f = bilevelArgmin g Y := ⟨_, rfl⟩
  have hLy' : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖ := hyStar_eq ▸ hLy
  have hyS_s := memLp_lip_unary hL_y hLy' hx_2
  have h1 : Integrable (fun ω ↦
      sbmaCu * ‖u (s + 1) ω - gx_f (x s ω) (yStar (x s ω))‖ ^ 2) P :=
    ((hu_2.sub (memLp_lip_pair hL_fx hlip_fx hx_2 hyS_s)).integrable_norm_pow
      (by norm_num)).const_mul sbmaCu
  have h2 : Integrable (fun ω ↦
      sbmaCV C_fy lam * ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (yStar (x s ω)))‖ ^ 2) P :=
    ((hV_2.sub (memLp_lip_pair hL_gxy hlip_gxy hx_2 hyS_s)).integrable_norm_pow
      (by norm_num)).const_mul (sbmaCV C_fy lam)
  have h3 : Integrable (fun ω ↦
      sbmaCH C_fy C_gxy *
        ‖H (s + 1) ω - clmToFrobMat (Gyy_inv (x s ω) (yStar (x s ω)))‖ ^ 2) P :=
    ((hH_2.sub (memLp_clmToFrobMat_Gyy_inv hlam hL_gyy hL_y hGyy_loew hGyy_right hGyy_left
      hlip_gyy hLy' hx_2)).integrable_norm_pow (by norm_num)).const_mul (sbmaCH C_fy C_gxy)
  have h4 : Integrable (fun ω ↦
      sbmaCv C_gxy lam * ‖v (s + 1) ω - gy_f (x s ω) (yStar (x s ω))‖ ^ 2) P :=
    ((hv_2.sub (memLp_lip_pair hL_fy hlip_fy hx_2 hyS_s)).integrable_norm_pow
      (by norm_num)).const_mul (sbmaCv C_gxy lam)
  have hL : Integrable (fun ω ↦
      ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω) - gradF (x s ω)‖ ^ 2) P :=
    (hZ_2.sub (memLp_grad_of_hasLipschitzGrad hF hx_2)).integrable_norm_pow (by norm_num)
  have h12 : Integrable (fun ω ↦
      sbmaCu * ‖u (s + 1) ω - gx_f (x s ω) (yStar (x s ω))‖ ^ 2 +
      sbmaCV C_fy lam * ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (yStar (x s ω)))‖ ^ 2) P :=
    Integrable.add h1 h2
  have h123 : Integrable (fun ω ↦
      sbmaCu * ‖u (s + 1) ω - gx_f (x s ω) (yStar (x s ω))‖ ^ 2 +
      sbmaCV C_fy lam * ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (yStar (x s ω)))‖ ^ 2 +
      sbmaCH C_fy C_gxy *
        ‖H (s + 1) ω - clmToFrobMat (Gyy_inv (x s ω) (yStar (x s ω)))‖ ^ 2) P :=
    Integrable.add h12 h3
  have hR : Integrable (fun ω ↦
      sbmaCu * ‖u (s + 1) ω - gx_f (x s ω) (yStar (x s ω))‖ ^ 2 +
      sbmaCV C_fy lam * ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (yStar (x s ω)))‖ ^ 2 +
      sbmaCH C_fy C_gxy * ‖H (s + 1) ω - clmToFrobMat (Gyy_inv (x s ω) (yStar (x s ω)))‖ ^ 2 +
      sbmaCv C_gxy lam * ‖v (s + 1) ω - gy_f (x s ω) (yStar (x s ω))‖ ^ 2) P :=
    Integrable.add h123 h4
  calc ∫ ω, ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω) -
          gradF (x s ω)‖ ^ 2 ∂P
      ≤ ∫ ω, (sbmaCu * ‖u (s + 1) ω - gx_f (x s ω) (yStar (x s ω))‖ ^ 2 +
          sbmaCV C_fy lam * ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (yStar (x s ω)))‖ ^ 2 +
          sbmaCH C_fy C_gxy *
            ‖H (s + 1) ω - clmToFrobMat (Gyy_inv (x s ω) (yStar (x s ω)))‖ ^ 2 +
          sbmaCv C_gxy lam * ‖v (s + 1) ω - gy_f (x s ω) (yStar (x s ω))‖ ^ 2) ∂P := by
        refine integral_mono hL hR fun ω ↦ ?_
        dsimp only
        rw [hgrad_eq (x s ω), ← hyStar_eq]
        obtain ⟨hv, _, hH⟩ := hfeas ω
        exact sbma_var_decomp_le (u := u (s + 1) ω) (V := V (s + 1) ω) (yStar := yStar)
          (gx_f := gx_f) (gy_f := gy_f) hlam hGyy_loew hGyy_right hC_gxy_bd hv hH (x s ω)
    _ = sbmaCu * ∫ ω, ‖u (s + 1) ω - gx_f (x s ω) (bilevelArgmin g Y (x s ω))‖ ^ 2 ∂P +
        sbmaCV C_fy lam *
          ∫ ω, ‖V (s + 1) ω - clmToFrobMat (Gxy (x s ω) (bilevelArgmin g Y (x s ω)))‖ ^ 2 ∂P +
        sbmaCH C_fy C_gxy *
          ∫ ω, ‖H (s + 1) ω - clmToFrobMat (Gyy_inv (x s ω) (bilevelArgmin g Y (x s ω)))‖ ^ 2 ∂P +
        sbmaCv C_gxy lam *
          ∫ ω, ‖v (s + 1) ω - gy_f (x s ω) (bilevelArgmin g Y (x s ω))‖ ^ 2 ∂P := by
        rw [MeasureTheory.integral_add h123 h4, MeasureTheory.integral_add h12 h3,
          MeasureTheory.integral_add h1 h2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          hyStar_eq]

private lemma sbma_dual_sum_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {L_gy C_fy C_gxy lam C_gyy L_y σ γ η_y η_x : ℝ} {k T : ℕ}
    {u₀ x₀ u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {v₀ y₀ v y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ V : ℕ → Ω → FrobMat d d'} {H₀ H : ℕ → Ω → FrobMat d' d'}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {O_fy O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (hlam : 0 < lam) (hL_gy : 0 ≤ L_gy) (hLy_ge : L_gy / lam ≤ L_y)
    (hηy_pos : 0 < η_y) (hηy_sc : η_y ≤ lam / L_gy ^ 2) (hηy_lam : η_y * lam ≤ 2)
    (hg_sc : ∀ x', StrongConvexOn Y lam (g x'))
    (hgy_deriv : ∀ x' y', HasFDerivAt (g x') (innerSL ℝ (gy x' y')) y')
    (hgy_lip_x : ∀ x₁ x₂ y', ‖gy x₁ y' - gy x₂ y'‖ ≤ L_gy * ‖x₁ - x₂‖)
    (hgy_lip_y : ∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_gy * ‖y₁ - y₂‖)
    (hmeas_all : ∀ t, StronglyMeasurable[ℱ t] (u t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (V t) ∧ StronglyMeasurable[ℱ t] (H t) ∧
      StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (y t))
    (h2_all : ∀ t, MemLp (u t) 2 P ∧ MemLp (v t) 2 P ∧ MemLp (V t) 2 P ∧
      MemLp (H t) 2 P ∧ MemLp (x t) 2 P ∧ MemLp (y t) 2 P)
    (hOgy_2 : ∀ t, MemLp (O_gy t) 2 P)
    (hOgy_cond : ∀ t, P[O_gy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω))
    (hOgy_var : ∀ t, P[fun ω ↦ ‖O_gy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hhy_mem : ∀ s ω, y s ω ∈ Y)
    (hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
      sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω)
        (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t)
    (hx_diff_sq : ∀ s, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ 2 ∂P =
      η_x ^ 2 * ∫ ω, ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)‖ ^ 2 ∂P) :
    let δ_y : ℕ → ℝ := fun t ↦ ∫ ω, ‖y t ω - bilevelArgmin g Y (x t ω)‖ ^ 2 ∂P
    let Z : ℕ → ℝ := fun t ↦
      ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω)‖ ^ 2 ∂P
    (∑ t ∈ Finset.range (T + 1), δ_y t ≤
      2 * δ_y 0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1) +
        (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * ∑ t ∈ Finset.range (T + 1), Z t) ∧
    (∑ t ∈ Finset.range (T + 1), δ_y (t + 1) ≤
      2 * δ_y 0 / (η_y * lam) + (4 * η_y * σ ^ 2 / lam) * ((T : ℝ) + 1) +
        (8 * L_y ^ 2 * η_x ^ 2 / (η_y ^ 2 * lam ^ 2)) * ∑ t ∈ Finset.range (T + 1), Z t) := by
  intro δ_y Z
  have hL_y : 0 ≤ L_y := (div_nonneg hL_gy hlam.le).trans hLy_ge
  have hy_step : ∀ s, δ_y (s + 1) ≤ (1 - η_y * lam / 2) * δ_y s + 2 * η_y ^ 2 * σ ^ 2 +
      (4 * L_y ^ 2 / (η_y * lam)) * (η_x ^ 2 * Z s) := fun s ↦ by
    have hstep := integral_pdada_dual_sc_step_le (ℱ := ℱ) (P := P) (t := s) (σ := σ)
      (y_next := y (s + 1))
      hYne hYcl hYconv hlam hL_gy hηy_pos hηy_sc (fun x' ↦ (hg_sc x').neg)
      (fun x' y' ↦ ((hgy_deriv x' y').neg).congr_fderiv (by rw [map_neg]))
      (fun a b c ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hgy_lip_x a b c)
      (fun a b c ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hgy_lip_y a b c)
      (hmeas_all s).2.2.2.2.1 (hmeas_all s).2.2.2.2.2
      (h2_all s).2.2.2.2.1 (h2_all (s + 1)).2.2.2.2.1
      (h2_all s).2.2.2.2.2 (hOgy_2 s).neg (hhy_mem s)
      (by
        filter_upwards [condExp_neg (O_gy s) (ℱ s), hOgy_cond s] with ω h1 h2
        rw [h1, Pi.neg_apply, h2])
      (by
        have hrew : (fun ω ↦ ‖(-O_gy s) ω - -gy (x s ω) (y s ω)‖ ^ 2) =
            fun ω ↦ ‖O_gy s ω - gy (x s ω) (y s ω)‖ ^ 2 :=
          funext fun ω ↦ by rw [Pi.neg_apply, neg_sub_neg, norm_sub_rev]
        rw [hrew]; exact integral_le_of_condExp_le_const (hOgy_var s))
      (Eventually.of_forall fun ω ↦ by
        have h := congrArg (fun q ↦ q.2.2.2.2.2) (hseq (s + 1) ω)
        have hy1 := congrArg (fun q ↦ q.2.2.2.2.2) (hseq s ω)
        dsimp only at h hy1
        rw [h, sbmaSeq_succ_y, ← hy1]; dsimp only; rw [Pi.neg_apply, smul_neg, sub_eq_add_neg])
    rw [← hx_diff_sq s]
    have hLy_sq : (L_gy / lam) ^ 2 ≤ L_y ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hL_gy hlam.le) hLy_ge 2
    have hx_eq_s : ∫ ω, ‖x s ω - x (s + 1) ω‖ ^ 2 ∂P = ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
    rw [hx_eq_s] at hstep
    have hcoeff : 4 * (L_gy / lam) ^ 2 / (η_y * lam) ≤ 4 * L_y ^ 2 / (η_y * lam) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLy_sq (by norm_num)) (by positivity)
    have hx_nn : 0 ≤ ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have heq_f : (fun x' y' ↦ -g x' y') = (fun x' ↦ -g x') := rfl
    dsimp only [δ_y] at *
    simp only [bilevelArgmin_def]
    rw [heq_f]
    exact hstep.trans (by nlinarith)
  have hηlam2_pos : 0 < η_y * lam / 2 := by positivity
  have hηlam2_le : η_y * lam / 2 ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · have h := sum_le_of_one_step_geom_decay (a := δ_y)
      (b := fun s ↦ 2 * η_y ^ 2 * σ ^ 2 + (4 * L_y ^ 2 / (η_y * lam)) * (η_x ^ 2 * Z s))
      (T := T) hηlam2_pos (integral_nonneg fun _ ↦ sq_nonneg _)
      (fun s _ ↦ (hy_step s).trans_eq (by ring))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Nat.cast_add, Nat.cast_one, nsmul_eq_mul, ← Finset.mul_sum] at h
    refine h.trans_eq ?_; field_simp [hηy_pos.ne', hlam.ne']; ring
  · have h := sum_succ_le_of_one_step_geom_decay (a := δ_y)
      (b := fun s ↦ 2 * η_y ^ 2 * σ ^ 2 + (4 * L_y ^ 2 / (η_y * lam)) * (η_x ^ 2 * Z s))
      (T := T) (α := η_y * lam / 2) (hα_pos := hηlam2_pos) (hα_le := hηlam2_le)
      (ha0 := integral_nonneg fun _ ↦ sq_nonneg _)
      (hstep := fun s _ ↦ (hy_step s).trans_eq (by ring))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Nat.cast_add, Nat.cast_one, nsmul_eq_mul, ← Finset.mul_sum] at h
    refine (h (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq ?_
    field_simp [hηy_pos.ne', hlam.ne']; ring

private lemma sbma_descent_sum_le {Ω : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_F C_fy C_gxy lam C_gyy γ η_y η_x F_min Δ_F : ℝ} {k T : ℕ}
    {u₀ x₀ u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {v₀ y₀ v y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ V : ℕ → Ω → FrobMat d d'} {H₀ H : ℕ → Ω → FrobMat d' d'}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {O_fy O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hF_lower : ∀ z, F_min ≤ F z) (hΔF : ∫ ω, (F (x 0 ω) - F_min) ∂P ≤ Δ_F)
    (hηx_pos : 0 < η_x) (hηx_LF : η_x * L_F ≤ 1 / 2)
    (hx_2 : ∀ t, MemLp (x t) 2 P)
    (hZ_2 : ∀ s, MemLp (fun ω ↦
      sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)) 2 P)
    (hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
      sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω)
        (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t) :
    ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P +
      (1 / 2) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω)‖ ^ 2 ∂P ≤
      2 * Δ_F / η_x + ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω) -
          gradF (x t ω)‖ ^ 2 ∂P := by
  let Z : ℕ → ℝ := fun t ↦
    ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω)‖ ^ 2 ∂P
  let Δ_z : ℕ → ℝ := fun t ↦
    ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω) - gradF (x t ω)‖ ^ 2 ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P
  have hstep_d : ∀ s, (η_x / 2) * G s + (η_x / 4) * Z s ≤
      (∫ ω, F (x s ω) ∂P - ∫ ω, F (x (s + 1) ω) ∂P) + (η_x / 2) * Δ_z s := fun s ↦ by
    have hd := integral_sbo_smooth_descent_le (P := P) (x_next := x (s + 1)) hF hηx_pos.le hηx_LF
      (hx_2 s) (hZ_2 s) (Eventually.of_forall fun ω ↦ by
        have h := congrArg (fun q ↦ q.2.2.2.2.1) (hseq (s + 1) ω)
        have hx1 := congrArg (fun q ↦ q.2.2.2.2.1) (hseq s ω)
        have hu1 := congrArg (fun q ↦ q.1) (hseq (s + 1) ω)
        have hv1 := congrArg (fun q ↦ q.2.1) (hseq (s + 1) ω)
        have hV1 := congrArg (fun q ↦ q.2.2.1) (hseq (s + 1) ω)
        have hH1 := congrArg (fun q ↦ q.2.2.2.1) (hseq (s + 1) ω)
        dsimp only at h hx1 hu1 hv1 hV1 hH1
        rw [h, sbmaSeq_x_succ, ← hx1, ← hu1, ← hv1, ← hV1, ← hH1])
    have hsym : Δ_z s = ∫ ω, ‖gradF (x s ω) -
        sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
    rw [← hsym] at hd; dsimp only [G, Z]; linarith
  have hsum_d := Finset.sum_le_sum fun s (_ : s ∈ Finset.range (T + 1)) ↦ hstep_d s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun s ↦ ∫ ω, F (x s ω) ∂P) (T + 1),
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_d
  have hF_tel : ∫ ω, F (x 0 ω) ∂P - ∫ ω, F (x (T + 1) ω) ∂P ≤ Δ_F := by
    have h0_int := integrable_comp_of_hasLipschitzGrad hF (hx_2 0)
    have hT_int := integrable_comp_of_hasLipschitzGrad hF (hx_2 (T + 1))
    have hT_ge : 0 ≤ ∫ ω, (F (x (T + 1) ω) - F_min) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hF_lower _)
    rw [integral_sub h0_int (integrable_const F_min)] at hΔF
    rw [integral_sub hT_int (integrable_const F_min)] at hT_ge
    linarith
  have hdiv := div_le_div_of_nonneg_right
    (by linarith : (η_x / 2) * ∑ t ∈ Finset.range (T + 1), G t +
      (η_x / 4) * ∑ t ∈ Finset.range (T + 1), Z t ≤
      Δ_F + (η_x / 2) * ∑ t ∈ Finset.range (T + 1), Δ_z t) (by positivity : 0 ≤ η_x / 2)
  refine hdiv.trans_eq' ?_ |>.trans_eq ?_
  · dsimp only [G, Z]; field_simp [hηx_pos.ne']; ring
  · dsimp only [Δ_z]; field_simp [hηx_pos.ne']

private lemma sbma_one_step_sum {Δ δ_y Z : ℕ → ℝ} {γ L L_y σ η_x : ℝ} {T : ℕ}
    (hγ2_pos : 0 < γ / 2) (hT1 : 0 ≤ Δ (T + 1))
    (hstep : ∀ s, Δ (s + 1) ≤ (1 - γ / 2) * Δ s + 4 * γ * L ^ 2 * δ_y (s + 1) +
      2 * γ ^ 2 * σ ^ 2 + (2 * L ^ 2 * (1 + L_y ^ 2) / γ) * (η_x ^ 2 * Z s)) :
    ∑ t ∈ Finset.range (T + 1), Δ t ≤ Δ 0 / (γ / 2) +
      1 / (γ / 2) * (4 * γ * L ^ 2 * ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) +
        2 * L ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t)) := by
  have h := sum_le_of_one_step_geom_decay (a := Δ)
    (b := fun s ↦ 4 * γ * L ^ 2 * δ_y (s + 1) + 2 * γ ^ 2 * σ ^ 2 +
      (2 * L ^ 2 * (1 + L_y ^ 2) / γ * η_x ^ 2) * Z s) (T := T) hγ2_pos hT1
    (fun s _ ↦ (hstep s).trans_eq (by ring))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, ← Finset.mul_sum] at h
  exact h.trans_eq (by ring)

private lemma sbma_one_step_sum_H {Δ δ_y Z : ℕ → ℝ} {γ L_gyy lam C_gyy L_y C_5 η_x : ℝ}
    {d' k T : ℕ} (hγ2_pos : 0 < γ / 2) (hT1 : 0 ≤ Δ (T + 1))
    (hstep : ∀ s, Δ (s + 1) ≤ (1 - γ / 2) * Δ s +
      8 * γ * (L_gyy ^ 2 / lam ^ 4) * δ_y (s + 1) +
      8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) + 2 * γ ^ 2 * C_5 +
      (2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ) * (η_x ^ 2 * Z s)) :
    ∑ t ∈ Finset.range (T + 1), Δ t ≤ Δ 0 / (γ / 2) +
      1 / (γ / 2) * (8 * γ * (L_gyy ^ 2 / lam ^ 4) * ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) +
        8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) * ((T : ℝ) + 1) +
        2 * γ ^ 2 * C_5 * ((T : ℝ) + 1) +
        2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ *
          (η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t)) := by
  have h := sum_le_of_one_step_geom_decay (a := Δ)
    (b := fun s ↦ 8 * γ * (L_gyy ^ 2 / lam ^ 4) * δ_y (s + 1) +
      8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) + 2 * γ ^ 2 * C_5 +
      (2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ * η_x ^ 2) * Z s) (T := T) hγ2_pos hT1
    (fun s _ ↦ (hstep s).trans_eq (by ring))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, ← Finset.mul_sum] at h
  exact h.trans_eq (by ring)

private lemma sbma_sema_sums_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy_f gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy L_y σ γ η_y η_x : ℝ} {k T : ℕ}
    {u₀ x₀ u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {v₀ y₀ v y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ V : ℕ → Ω → FrobMat d d'} {H₀ H : ℕ → Ω → FrobMat d' d'}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {O_fy O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hlam : 0 < lam) (hlamC : lam ≤ C_gyy)
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gxy : 0 ≤ L_gxy) (hL_gyy : 0 ≤ L_gyy)
    (hC_fy : 0 ≤ C_fy) (hC_gxy : 0 ≤ C_gxy) (hL_y : 0 ≤ L_y)
    (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hGyy_right : ∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1)
    (hGyy_left : ∀ x' y', (Gyy_inv x' y').comp (Gyy x' y') = 1)
    (hC_fy_bd : ∀ x' y', ‖gy_f x' y'‖ ≤ C_fy)
    (hC_gxy_bd : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
    (hlip_fx : ∀ x₁ x₂ y₁ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 ≤ L_fx ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_fy : ∀ x₁ x₂ y₁ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 ≤ L_fy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_gxy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gxy x₁ y₁) - clmToFrobMat (Gxy x₂ y₂)‖ ^ 2 ≤
        L_gxy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_gyy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gyy x₁ y₁) - clmToFrobMat (Gyy x₂ y₂)‖ ^ 2 ≤
        L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖bilevelArgmin g Y x₁ - bilevelArgmin g Y x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (hmeas_all : ∀ t, StronglyMeasurable[ℱ t] (u t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (V t) ∧ StronglyMeasurable[ℱ t] (H t) ∧
      StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (y t))
    (h2_all : ∀ t, MemLp (u t) 2 P ∧ MemLp (v t) 2 P ∧ MemLp (V t) 2 P ∧
      MemLp (H t) 2 P ∧ MemLp (x t) 2 P ∧ MemLp (y t) 2 P)
    (hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
      sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω)
        (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t)
    (hor : IsFilteredSbmaOracle P ℱ gx_f gy_f gy Gxy Gyy_inv
      x O_fx y O_fy O_gy O_gxy O_gyy p C_gyy lam σ (sbmaC5 d' C_gyy lam k) k)
    (hx_diff_sq : ∀ s, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ 2 ∂P =
      η_x ^ 2 * ∫ ω, ‖sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)‖ ^ 2 ∂P) :
    let yStar := bilevelArgmin g Y
    let δ_y : ℕ → ℝ := fun t ↦ ∫ ω, ‖y t ω - yStar (x t ω)‖ ^ 2 ∂P
    let Z : ℕ → ℝ := fun t ↦
      ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω)‖ ^ 2 ∂P
    let Δ_fx : ℕ → ℝ := fun t ↦ ∫ ω, ‖u (t + 1) ω - gx_f (x t ω) (yStar (x t ω))‖ ^ 2 ∂P
    let Δ_fy : ℕ → ℝ := fun t ↦ ∫ ω, ‖v (t + 1) ω - gy_f (x t ω) (yStar (x t ω))‖ ^ 2 ∂P
    let Δ_gxy : ℕ → ℝ := fun t ↦
      ∫ ω, ‖V (t + 1) ω - clmToFrobMat (Gxy (x t ω) (yStar (x t ω)))‖ ^ 2 ∂P
    let Δ_gyy : ℕ → ℝ := fun t ↦
      ∫ ω, ‖H (t + 1) ω - clmToFrobMat (Gyy_inv (x t ω) (yStar (x t ω)))‖ ^ 2 ∂P
    (∑ t ∈ Finset.range (T + 1), Δ_fx t ≤ Δ_fx 0 / (γ / 2) +
      1 / (γ / 2) * (4 * γ * L_fx ^ 2 * ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) +
        2 * L_fx ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t))) ∧
    (∑ t ∈ Finset.range (T + 1), Δ_fy t ≤ Δ_fy 0 / (γ / 2) +
      1 / (γ / 2) * (4 * γ * L_fy ^ 2 * ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) +
        2 * L_fy ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t))) ∧
    (∑ t ∈ Finset.range (T + 1), Δ_gxy t ≤ Δ_gxy 0 / (γ / 2) +
      1 / (γ / 2) * (4 * γ * L_gxy ^ 2 * ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) +
        2 * γ ^ 2 * σ ^ 2 * ((T : ℝ) + 1) +
        2 * L_gxy ^ 2 * (1 + L_y ^ 2) / γ * (η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t))) ∧
    (∑ t ∈ Finset.range (T + 1), Δ_gyy t ≤ Δ_gyy 0 / (γ / 2) +
      1 / (γ / 2) * (8 * γ * (L_gyy ^ 2 / lam ^ 4) * ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) +
        8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) * ((T : ℝ) + 1) +
        2 * γ ^ 2 * sbmaC5 d' C_gyy lam k * ((T : ℝ) + 1) +
        2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ *
          (η_x ^ 2 * ∑ t ∈ Finset.range (T + 1), Z t))) := by
  intro yStar δ_y Z Δ_fx Δ_fy Δ_gxy Δ_gyy
  obtain ⟨_, _, hor_t⟩ := hor
  have hγ2_pos : 0 < γ / 2 := half_pos hγ_pos
  refine ⟨sbma_one_step_sum hγ2_pos (integral_nonneg fun _ ↦ sq_nonneg _) fun s ↦ ?_,
    sbma_one_step_sum hγ2_pos (integral_nonneg fun _ ↦ sq_nonneg _) fun s ↦ ?_,
    sbma_one_step_sum hγ2_pos (integral_nonneg fun _ ↦ sq_nonneg _) fun s ↦ ?_,
    sbma_one_step_sum_H hγ2_pos (integral_nonneg fun _ ↦ sq_nonneg _) fun s ↦ ?_⟩
  · dsimp only [Δ_fx, δ_y, Z]; rw [← hx_diff_sq s]
    exact integral_sbma_u_step_le hγ_pos hγ_le hL_fx hL_y hlip_fx hLy
      ((hmeas_all s).2.2.2.2.1.mono (ℱ.mono (Nat.le_succ s))) (hmeas_all (s + 1)).2.2.2.2.1
      (hmeas_all (s + 1)).1 (hmeas_all (s + 1)).2.2.2.2.2
      (h2_all s).2.2.2.2.1 (h2_all (s + 1)).2.2.2.2.1
      (h2_all (s + 1)).1 (h2_all (s + 1)).2.2.2.2.2 (hor_t (s + 1)).1
      (hor_t (s + 1)).2.2.2.2.2.1
      (integral_le_of_condExp_le_const (hor_t (s + 1)).2.2.2.2.2.2.2.2.2.1)
      (Eventually.of_forall fun ω ↦ by
        have h := congrArg Prod.fst (hseq (s + 2) ω); rw [sbmaSeq_succ_u] at h
        have hu1 := congrArg Prod.fst (hseq (s + 1) ω); dsimp only at h hu1
        rw [h, ← hu1, show 1 - (1 - γ) = γ by ring])
  · dsimp only [Δ_fy, δ_y, Z]; rw [← hx_diff_sq s]
    exact integral_sbma_v_step_le hγ_pos hγ_le hC_fy hL_fy hL_y hC_fy_bd hlip_fy hLy
      ((hmeas_all s).2.2.2.2.1.mono (ℱ.mono (Nat.le_succ s))) (hmeas_all (s + 1)).2.2.2.2.1
      (hmeas_all (s + 1)).2.1 (hmeas_all (s + 1)).2.2.2.2.2
      (h2_all s).2.2.2.2.1 (h2_all (s + 1)).2.2.2.2.1
      (h2_all (s + 1)).2.1 (h2_all (s + 1)).2.2.2.2.2 (hor_t (s + 1)).2.1
      (hor_t (s + 1)).2.2.2.2.2.2.1
      (integral_le_of_condExp_le_const (hor_t (s + 1)).2.2.2.2.2.2.2.2.2.2.1)
      (Eventually.of_forall fun ω ↦ by
        have h := congrArg (fun q ↦ q.2.1) (hseq (s + 2) ω); rw [sbmaSeq_succ_v] at h
        have hv1 := congrArg (fun q ↦ q.2.1) (hseq (s + 1) ω); dsimp only at h hv1
        rw [h, ← hv1, show 1 - (1 - γ) = γ by ring])
  · dsimp only [Δ_gxy, δ_y, Z]; rw [← hx_diff_sq s]
    exact integral_sbma_V_step_le hγ_pos hγ_le hC_gxy hL_gxy hL_y hC_gxy_bd hlip_gxy hLy
      ((hmeas_all s).2.2.2.2.1.mono (ℱ.mono (Nat.le_succ s))) (hmeas_all (s + 1)).2.2.2.2.1
      (hmeas_all (s + 1)).2.2.1 (hmeas_all (s + 1)).2.2.2.2.2
      (h2_all s).2.2.2.2.1 (h2_all (s + 1)).2.2.2.2.1
      (h2_all (s + 1)).2.2.1 (h2_all (s + 1)).2.2.2.2.2 (hor_t (s + 1)).2.2.2.1
      (hor_t (s + 1)).2.2.2.2.2.2.2.2.1
      (integral_le_of_condExp_le_const (hor_t (s + 1)).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (Eventually.of_forall fun ω ↦ by
        have h := congrArg (fun q ↦ q.2.2.1) (hseq (s + 2) ω); rw [sbmaSeq_succ_V] at h
        have hV1 := congrArg (fun q ↦ q.2.2.1) (hseq (s + 1) ω); dsimp only at h hV1
        rw [h, ← hV1, show 1 - (1 - γ) = γ by ring])
  · dsimp only [Δ_gyy, δ_y, Z]; rw [← hx_diff_sq s]
    exact integral_sbma_H_step_le hγ_pos hγ_le hlam hlamC hL_gyy hL_y
      (sbmaC5_nonneg _ _ _ _) hGyy_loew hGyy_right hGyy_left hlip_gyy hLy
      ((hmeas_all s).2.2.2.2.1.mono (ℱ.mono (Nat.le_succ s)))
      (hmeas_all (s + 1)).2.2.2.2.1 (hmeas_all (s + 1)).2.2.2.1
      (h2_all s).2.2.2.2.1 (h2_all (s + 1)).2.2.2.2.1
      (h2_all (s + 1)).2.2.2.1 (h2_all (s + 1)).2.2.2.2.2 (hor_t (s + 1)).2.2.2.2.1
      (hor_t (s + 1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (integral_le_of_condExp_le_const (hor_t (s + 1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (Eventually.of_forall fun ω ↦ by
        have h := congrArg (fun q ↦ q.2.2.2.1) (hseq (s + 2) ω); rw [sbmaSeq_succ_H] at h
        have hH1 := congrArg (fun q ↦ q.2.2.2.1) (hseq (s + 1) ω); dsimp only at h hH1
        rw [h, ← hH1, show 1 - (1 - γ) = γ by ring])

/-- **Theorem 6 (`thm:6`, lines 2057–2088 & 2287–2472): Non-asymptotic convergence of SBMA.**
Under Assumption 5 (`ass:5_proj`) and the step-size / horizon / Neumann-truncation bounds, the
average squared hypergradient norm is `≤ ε ^ 2`, the average tracking residual
`E[Δ_{z,t} + C_0 δ_{y,t}]` is `≤ 5 * ε ^ 2`, and the uniform iterate distribution is
`ε`-stationary (`IsEpsStationary`). -/
theorem sbma_convergence {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {L_F L_fx L_fy L_gy L_gxy L_gyy C_fy C_gxy lam C_gyy L_y σ ε γ η_y η_x F_min Δ_F : ℝ}
    {k T : ℕ}
    {u₀ x₀ u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {v₀ y₀ v y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ V : ℕ → Ω → FrobMat d d'} {H₀ H : ℕ → Ω → FrobMat d' d'}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {O_fy O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hF_lower : ∀ z, F_min ≤ F z) (hΔF : ∫ ω, (F (x 0 ω) - F_min) ∂P ≤ Δ_F)
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (hlam : 0 < lam) (hlamC : lam ≤ C_gyy)
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gy : 0 ≤ L_gy)
    (hL_gxy : 0 ≤ L_gxy) (hL_gyy : 0 ≤ L_gyy)
    (hC_fy : 0 ≤ C_fy) (hC_gxy : 0 ≤ C_gxy) (hLy_ge : L_gy / lam ≤ L_y)
    (hε : 0 < ε) (hΔF_nn : 0 ≤ Δ_F)
    (hg_sc : ∀ x', StrongConvexOn Y lam (g x'))
    (hgy_deriv : ∀ x' y', HasFDerivAt (g x') (innerSL ℝ (gy x' y')) y')
    (hgy_lip_x : ∀ x₁ x₂ y', ‖gy x₁ y' - gy x₂ y'‖ ≤ L_gy * ‖x₁ - x₂‖)
    (hgy_lip_y : ∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_gy * ‖y₁ - y₂‖)
    (hGyy_loew : ∀ x' y', IsLoewnerBounds (Gyy x' y') lam C_gyy)
    (hGyy_right : ∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1)
    (hGyy_left : ∀ x' y', (Gyy_inv x' y').comp (Gyy x' y') = 1)
    (hC_fy_bd : ∀ x' y', ‖gy_f x' y'‖ ≤ C_fy)
    (hC_gxy_bd : ∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy)
    (hlip_fx : ∀ x₁ x₂ y₁ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 ≤ L_fx ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_fy : ∀ x₁ x₂ y₁ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 ≤ L_fy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_gxy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gxy x₁ y₁) - clmToFrobMat (Gxy x₂ y₂)‖ ^ 2 ≤
        L_gxy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_gyy : ∀ x₁ x₂ y₁ y₂,
      ‖clmToFrobMat (Gyy x₁ y₁) - clmToFrobMat (Gyy x₂ y₂)‖ ^ 2 ≤
        L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hgrad_eq : ∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Y) x')
    (hu₀_m : StronglyMeasurable[ℱ 0] (u₀ 0)) (hv₀_m : StronglyMeasurable[ℱ 0] (v₀ 0))
    (hV₀_m : StronglyMeasurable[ℱ 0] (V₀ 0)) (hH₀_m : StronglyMeasurable[ℱ 0] (H₀ 0))
    (hx₀_m : StronglyMeasurable[ℱ 0] (x₀ 0)) (hy₀_m : StronglyMeasurable[ℱ 0] (y₀ 0))
    (hOfx_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fx t))
    (hOfy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fy t))
    (hOgxy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gxy t))
    (hhEst_m : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))))
    (hOgy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gy t))
    (hu₀_2 : MemLp (u₀ 0) 2 P) (hv₀_2 : MemLp (v₀ 0) 2 P)
    (hV₀_2 : MemLp (V₀ 0) 2 P) (hH₀_2 : MemLp (H₀ 0) 2 P)
    (hx₀_2 : MemLp (x₀ 0) 2 P) (hy₀_2 : MemLp (y₀ 0) 2 P)
    (hy₀_mem : ∀ ω, y₀ 0 ω ∈ Y)
    (hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
      sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω)
        (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t)
    (hor : IsFilteredSbmaOracle P ℱ gx_f gy_f gy Gxy Gyy_inv
      x O_fx y O_fy O_gy O_gxy O_gyy p C_gyy lam σ (sbmaC5 d' C_gyy lam k) k)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hηy_pos : 0 < η_y) (hηy_sc : η_y ≤ lam / L_gy ^ 2) (hηy_lam : η_y * lam ≤ 2)
    (hηx_pos : 0 < η_x) (hηx_LF : η_x * L_F ≤ 1 / 2)
    (hγ_eps : γ * (64 * (sbmaCu * σ ^ 2 + sbmaCv C_gxy lam * σ ^ 2 +
      sbmaCV C_fy lam * σ ^ 2 + sbmaCH C_fy C_gxy * sbmaC5 d' C_gyy lam k)) ≤ ε ^ 2)
    (hηy_eps : η_y * (8 * (4 * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam +
      160 * (sbmaCu * L_fx ^ 2 + sbmaCv C_gxy lam * L_fy ^ 2 +
        sbmaCV C_fy lam * L_gxy ^ 2 + sbmaCH C_fy C_gxy * (L_gyy ^ 2 / lam ^ 4))) * σ ^ 2) ≤
      lam * ε ^ 2)
    (hηx_y : η_x * (Real.sqrt (32 * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam +
      1280 * (sbmaCu * L_fx ^ 2 + sbmaCv C_gxy lam * L_fy ^ 2 +
        sbmaCV C_fy lam * L_gxy ^ 2 + sbmaCH C_fy C_gxy * (L_gyy ^ 2 / lam ^ 4))) * L_y) ≤
      η_y * lam)
    (hηx_γ : η_x * Real.sqrt (32 * (sbmaCu * L_fx ^ 2 + sbmaCv C_gxy lam * L_fy ^ 2 +
      sbmaCV C_fy lam * L_gxy ^ 2 + sbmaCH C_fy C_gxy * (L_gyy ^ 2 / lam ^ 4)) *
      (1 + L_y ^ 2)) ≤ γ)
    (hk_neumann : 32 * sbmaCH C_fy C_gxy * ((d' : ℝ) / lam ^ 2) *
      (1 - lam / C_gyy) ^ (2 * k) ≤ ε ^ 2 / 4)
    (hT_F : 8 * Δ_F ≤ ((T : ℝ) + 1) * (η_x * ε ^ 2))
    (hT_y : 8 * (4 * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam +
      80 * (sbmaCu * L_fx ^ 2 + sbmaCv C_gxy lam * L_fy ^ 2 +
        sbmaCV C_fy lam * L_gxy ^ 2 + sbmaCH C_fy C_gxy * (L_gyy ^ 2 / lam ^ 4))) *
      (∫ ω, ‖y 0 ω - bilevelArgmin g Y (x 0 ω)‖ ^ 2 ∂P) ≤
      ((T : ℝ) + 1) * (η_y * lam * ε ^ 2))
    (hT_init : 8 * ((2 / γ) *
      (sbmaCu * ∫ ω, ‖u 1 ω - gx_f (x 0 ω) (bilevelArgmin g Y (x 0 ω))‖ ^ 2 ∂P +
       sbmaCV C_fy lam *
         ∫ ω, ‖V 1 ω - clmToFrobMat (Gxy (x 0 ω) (bilevelArgmin g Y (x 0 ω)))‖ ^ 2 ∂P +
       sbmaCH C_fy C_gxy *
         ∫ ω, ‖H 1 ω - clmToFrobMat (Gyy_inv (x 0 ω) (bilevelArgmin g Y (x 0 ω)))‖ ^ 2 ∂P +
       sbmaCv C_gxy lam * ∫ ω, ‖v 1 ω - gy_f (x 0 ω) (bilevelArgmin g Y (x 0 ω))‖ ^ 2 ∂P)) ≤
      ((T : ℝ) + 1) * ε ^ 2) :
    let yStar := bilevelArgmin g Y
    let C_0 := bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam
    (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ ε ^ 2) ∧
    (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1),
      ∫ ω, (‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω) -
        gradF (x t ω)‖ ^ 2 + C_0 * ‖y t ω - yStar (x t ω)‖ ^ 2) ∂P ≤ 5 * ε ^ 2) ∧
    IsEpsStationary (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (by omega))) gradF
      (fun p : Ω × Fin (T + 1) ↦ x p.2 p.1) ε := by
  intro yStar C_0
  have hL_y : 0 ≤ L_y := (div_nonneg hL_gy hlam.le).trans hLy_ge
  have hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
    (bilevelArgmin_lipschitz hYne hYcl hlam hg_sc hgy_deriv hgy_lip_x x₁ x₂).trans
      (mul_le_mul_of_nonneg_right hLy_ge (norm_nonneg _))
  have ⟨_, _, hor_t⟩ := hor
  obtain ⟨hmeas_all, h2_all⟩ := sbmaSeq_meas_and_memLp (ℱ := ℱ) (P := P) hC_fy hC_gxy hlam
    hu₀_m hv₀_m hV₀_m hH₀_m hx₀_m hy₀_m hOfx_m hOfy_m hOgxy_m hhEst_m hOgy_m
    hu₀_2 hv₀_2 hV₀_2 hH₀_2 hx₀_2 hy₀_2 (fun t ↦ (hor_t t).1) (fun t ↦ (hor_t t).2.1)
    (fun t ↦ (hor_t t).2.2.2.1) (fun t ↦ (hor_t t).2.2.2.2.1) (fun t ↦ (hor_t t).2.2.1) hseq
  obtain ⟨hfeas_all, hx_diff_sq⟩ := sbma_step_z_sq_le (P := P) hC_fy hC_gxy hlam hseq
  have hZ_2 : ∀ s, MemLp (fun ω ↦
      sbmaDir (u (s + 1) ω) (v (s + 1) ω) (V (s + 1) ω) (H (s + 1) ω)) 2 P := fun s ↦
    memLp_sbmaDir hlam hC_gxy (h2_all (s + 1)).1 (h2_all (s + 1)).2.1
      (h2_all (s + 1)).2.2.1 (h2_all (s + 1)).2.2.2.1 (fun ω ↦ hfeas_all s ω)
  have hhy_mem : ∀ s ω, y s ω ∈ Y := fun s ω ↦ by
    have hy_eq : y s ω = (sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω)
        (x₀ 0 ω) (y₀ 0 ω) (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
        (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω)
        (fun j ↦ O_gy j ω) s).2.2.2.2.2 :=
      congrArg (fun q ↦ q.2.2.2.2.2) (hseq s ω)
    rw [hy_eq]
    exact sbmaSeq_y_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hYne hYcl hYconv (hy₀_mem ω) s
  obtain ⟨hsum_fx, hsum_fy, hsum_gxy, hsum_gyy⟩ := sbma_sema_sums_le (T := T)
    hγ_pos hγ_le hlam hlamC hL_fx hL_fy hL_gxy hL_gyy hC_fy hC_gxy hL_y
    hGyy_loew hGyy_right hGyy_left hC_fy_bd hC_gxy_bd hlip_fx hlip_fy hlip_gxy hlip_gyy hLy
    hmeas_all h2_all hseq hor hx_diff_sq
  obtain ⟨hsum_δy, hsum_δy_succ⟩ := sbma_dual_sum_le (T := T)
    hYne hYcl hYconv hlam hL_gy hLy_ge hηy_pos hηy_sc hηy_lam
    hg_sc hgy_deriv hgy_lip_x hgy_lip_y hmeas_all h2_all
    (fun t ↦ (hor_t t).2.2.1) (fun t ↦ (hor_t t).2.2.2.2.2.2.2.1)
    (fun t ↦ (hor_t t).2.2.2.2.2.2.2.2.2.2.2.1) hhy_mem hseq hx_diff_sq
  have hdesc_sum := sbma_descent_sum_le (T := T) hF hF_lower hΔF hηx_pos hηx_LF
    (fun t ↦ (h2_all t).2.2.2.2.1) hZ_2 hseq
  let δ_y : ℕ → ℝ := fun t ↦ ∫ ω, ‖y t ω - yStar (x t ω)‖ ^ 2 ∂P
  let Z : ℕ → ℝ := fun t ↦
    ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω)‖ ^ 2 ∂P
  let Δ_fx : ℕ → ℝ := fun t ↦ ∫ ω, ‖u (t + 1) ω - gx_f (x t ω) (yStar (x t ω))‖ ^ 2 ∂P
  let Δ_fy : ℕ → ℝ := fun t ↦ ∫ ω, ‖v (t + 1) ω - gy_f (x t ω) (yStar (x t ω))‖ ^ 2 ∂P
  let Δ_gxy : ℕ → ℝ := fun t ↦
    ∫ ω, ‖V (t + 1) ω - clmToFrobMat (Gxy (x t ω) (yStar (x t ω)))‖ ^ 2 ∂P
  let Δ_gyy : ℕ → ℝ := fun t ↦
    ∫ ω, ‖H (t + 1) ω - clmToFrobMat (Gyy_inv (x t ω) (yStar (x t ω)))‖ ^ 2 ∂P
  let Δ_z : ℕ → ℝ := fun t ↦
    ∫ ω, ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω) - gradF (x t ω)‖ ^ 2 ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P
  have hΔz_pt : ∀ s, Δ_z s ≤ sbmaCu * Δ_fx s + sbmaCV C_fy lam * Δ_gxy s +
      sbmaCH C_fy C_gxy * Δ_gyy s + sbmaCv C_gxy lam * Δ_fy s := fun s ↦
    sbma_pt_var_le hF hlam hL_fx hL_fy hL_gxy hL_gyy hL_y hGyy_loew hGyy_right hGyy_left
      hC_gxy_bd hlip_fx hlip_fy hlip_gxy hlip_gyy hLy hgrad_eq s
      (h2_all (s + 1)).1 (h2_all (s + 1)).2.1 (h2_all (s + 1)).2.2.1 (h2_all (s + 1)).2.2.2.1
      (h2_all s).2.2.2.2.1 (hZ_2 s) (hfeas_all s)
  obtain ⟨hG_avg, hJ_avg⟩ := sbma_algebraic_combine
    (C_0 := C_0) (C_1 := sbmaCu) (C_2 := sbmaCV C_fy lam)
    (C_3 := sbmaCH C_fy C_gxy) (C_4 := sbmaCv C_gxy lam) (C_5 := sbmaC5 d' C_gyy lam k)
    (L_fx := L_fx) (L_fy := L_fy) (L_gxy := L_gxy) (L_gyy := L_gyy)
    (lam := lam) (C_gyy := C_gyy)
    (L_y := L_y) (σ := σ) (ε := ε) (γ := γ) (η_y := η_y) (η_x := η_x) (Δ_F := Δ_F)
    (d' := d') (k := k) (T := T)
    (Δ_fx0 := Δ_fx 0) (Δ_fy0 := Δ_fy 0) (Δ_gxy0 := Δ_gxy 0) (Δ_gyy0 := Δ_gyy 0) (δ_y0 := δ_y 0)
    (S_fx := ∑ t ∈ Finset.range (T + 1), Δ_fx t)
    (S_fy := ∑ t ∈ Finset.range (T + 1), Δ_fy t)
    (S_gxy := ∑ t ∈ Finset.range (T + 1), Δ_gxy t)
    (S_gyy := ∑ t ∈ Finset.range (T + 1), Δ_gyy t)
    (S_δy := ∑ t ∈ Finset.range (T + 1), δ_y t)
    (S_δy1 := ∑ t ∈ Finset.range (T + 1), δ_y (t + 1))
    (S_Z := ∑ t ∈ Finset.range (T + 1), Z t)
    (S_Δz := ∑ t ∈ Finset.range (T + 1), Δ_z t)
    (S_G := ∑ t ∈ Finset.range (T + 1), G t)
    (S_joint := ∑ t ∈ Finset.range (T + 1), (Δ_z t + C_0 * δ_y t))
    hlam hlamC (bilevelC0_nonneg _ _ _ _ _ _ _) (by norm_num [sbmaCu_def]) (sbmaCV_nonneg _ _)
    (sbmaCH_nonneg _ _) (sbmaCv_nonneg _ _) hL_y hγ_pos hηy_pos hηx_pos hε hΔF_nn
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (by rw [Finset.sum_add_distrib, Finset.mul_sum])
    (Finset.sum_le_sum fun t _ ↦
      le_add_of_nonneg_right (mul_nonneg (bilevelC0_nonneg _ _ _ _ _ _ _)
        (integral_nonneg fun _ ↦ sq_nonneg _)))
    (calc ∑ t ∈ Finset.range (T + 1), Δ_z t
        ≤ ∑ t ∈ Finset.range (T + 1), (sbmaCu * Δ_fx t + sbmaCV C_fy lam * Δ_gxy t +
            sbmaCH C_fy C_gxy * Δ_gyy t + sbmaCv C_gxy lam * Δ_fy t) :=
          Finset.sum_le_sum fun t _ ↦ hΔz_pt t
      _ = sbmaCu * ∑ t ∈ Finset.range (T + 1), Δ_fx t +
          sbmaCV C_fy lam * ∑ t ∈ Finset.range (T + 1), Δ_gxy t +
          sbmaCH C_fy C_gxy * ∑ t ∈ Finset.range (T + 1), Δ_gyy t +
          sbmaCv C_gxy lam * ∑ t ∈ Finset.range (T + 1), Δ_fy t := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum])
    hsum_fx hsum_fy hsum_gxy hsum_gyy
    hsum_δy hsum_δy_succ hdesc_sum hγ_eps hηy_eps hηx_y hηx_γ hT_F hT_init hT_y hk_neumann
  refine ⟨hG_avg, ?_, isEpsStationary_uniform_of_avg_sq_le hε.le
    (fun t _ ↦ memLp_grad_of_hasLipschitzGrad hF (h2_all t).2.2.2.2.1) hG_avg⟩
  refine hJ_avg.trans_eq' ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [Δ_z, δ_y]
  have h1 : Integrable (fun ω ↦
      ‖sbmaDir (u (t + 1) ω) (v (t + 1) ω) (V (t + 1) ω) (H (t + 1) ω) -
        gradF (x t ω)‖ ^ 2) P :=
    ((hZ_2 t).sub
      (memLp_grad_of_hasLipschitzGrad hF (h2_all t).2.2.2.2.1)).integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun ω ↦ C_0 * ‖y t ω - yStar (x t ω)‖ ^ 2) P :=
    (((h2_all t).2.2.2.2.2.sub
      (memLp_lip_unary hL_y hLy (h2_all t).2.2.2.2.1)).integrable_norm_pow
      (by norm_num)).const_mul C_0
  rw [MeasureTheory.integral_add h1 h2, integral_const_mul]

end TheoremSix

end Papers.arxiv_2104_14840

end
