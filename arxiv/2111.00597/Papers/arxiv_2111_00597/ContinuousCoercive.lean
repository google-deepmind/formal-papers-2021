module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

/-!
# Continuous Space-Time Parabolic Optimal Control Problem

Formalizes the continuous space-time parametrized parabolic optimal control problem `(P_e)`, its
affine parameter decompositions, infinite- and finite-horizon objectives `J_{e,∞}` and `J_e`,
space-time Lagrangian, coercive (`δ = 0`) state and adjoint PDE uniqueness, and first-order KKT
necessity and sufficiency on `TauCeti.EvolutionSpace` from Sections 1.1–1.3 of Dietze and Grepl
(`arXiv:2111.00597v2`, updated `2022-10-25`, `rb_mpc_arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_00597.ContControl`, `Papers.arxiv_2111_00597.contControlInner`,
  `Papers.arxiv_2111_00597.contAdmissibleSet`,
  `Papers.arxiv_2111_00597.memLp_affineDesiredState`.
- `Papers.arxiv_2111_00597.ContinuousParabolicOcp`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.contForm_eq_sum_smul`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.contInfiniteCost`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.contCostFunctional`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.contLagrangian`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.IsContOptimalityTriple`.
- `Papers.arxiv_2111_00597.ContinuousParabolicOcp.eq_of_isContStateSolution_of_delta_eq_zero`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.eq_of_isContAdjointSolution_of_delta_eq_zero`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.isContOptimalityTriple_iff_isMinOn`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.contControl_eq_of_isContOptimalityTriple`.

## Source correspondence

- `rb_mpc_arxiv.tex`: Sections 1.1–1.3 (`147–284`,
  `eq:Exact_ellipticity`, `eq:AffineRepr_a`, `eq:PDEConstraint`, `eq:Cost_func_infty`,
  `eq:ExactOCP`, `eq:Affine_DesiredState_infty`, `eq:ParamLagrangianFunc`, `eq:OCPSystem`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_2111_00597

/-! ### 1. Continuous Control Space and Affine Desired States -/

section ControlSpace

/-- The continuous control space $U_e(T) = L^2((0, T); \mathbb{R}^m)$. -/
abbrev ContControl (m : ℕ) (T : ℝ) : Type _ :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo 0 T))

variable {m : ℕ}

/-- The $L^2((0, T); \mathbb{R}^m)$ inner product `(u, v)_{U_e} = ∫ t in (0, T), ⟪u t, v t⟫_ℝ`. -/
def contControlInner (T : ℝ) (u v : ContControl m T) : ℝ := ∫ t in Ioo 0 T, ⟪u t, v t⟫_ℝ

theorem contControlInner_def (T : ℝ) (u v : ContControl m T) :
    contControlInner T u v = ∫ t in Ioo 0 T, ⟪u t, v t⟫_ℝ := by rfl

@[simp, grind =]
theorem contControlInner_eq_inner (T : ℝ) (u v : ContControl m T) :
    contControlInner T u v = ⟪u, v⟫_ℝ := by exact (MeasureTheory.L2.inner_def u v).symm

/-- Box-constrained admissible control set `U_{e,ad}(T)` on `(0, T)`. -/
def contAdmissibleSet (T : ℝ) (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)) : Set (ContControl m T) :=
  {u | ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i : Fin m, u_a t i ≤ u t i ∧ u t i ≤ u_b t i}

theorem contAdmissibleSet_def (T : ℝ) (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)) :
    contAdmissibleSet T u_a u_b =
      {u | ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i : Fin m, u_a t i ≤ u t i ∧ u t i ≤ u_b t i} := by
  rfl

@[simp, grind =]
theorem mem_contAdmissibleSet_iff (T : ℝ) (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m))
    (u : ContControl m T) : u ∈ contAdmissibleSet T u_a u_b ↔
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i : Fin m, u_a t i ≤ u t i ∧ u t i ≤ u_b t i := by
  exact Iff.rfl

/-- `contAdmissibleSet T u_a u_b` is convex in `ContControl m T`. -/
theorem convex_contAdmissibleSet (T : ℝ) (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (contAdmissibleSet T u_a u_b) := by
  intro u hu v hv a b ha hb hab; rw [mem_contAdmissibleSet_iff]
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
    with t htu htv hadd hsu hsv i
  have hcoord : (a • u + b • v) t i = a * u t i + b * v t i := by
    rw [hadd, Pi.add_apply, hsu, hsv, Pi.smul_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hcoord]
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_left (htu i).1 ha)
      (mul_le_mul_of_nonneg_left (htv i).1 hb)).trans' (by rw [← add_mul, hab, one_mul]),
    (add_le_add (mul_le_mul_of_nonneg_left (htu i).2 ha)
      (mul_le_mul_of_nonneg_left (htv i).2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

/-- `u_a` yields an element of `contAdmissibleSet T u_a u_b` when `u_a ∈ L²` and `u_a ≤ u_b` a.e. -/
theorem nonempty_contAdmissibleSet {T : ℝ} {u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_a : MemLp u_a 2 (volume.restrict (Ioo 0 T)))
    (hle : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i : Fin m, u_a t i ≤ u_b t i) :
    (contAdmissibleSet T u_a u_b).Nonempty := by
  refine ⟨hu_a.toLp u_a, ?_⟩
  filter_upwards [hu_a.coeFn_toLp, hle] with t ht hle_t i; exact ⟨ht ▸ le_rfl, ht ▸ hle_t i⟩

/-- Pointwise multiplication by a continuous scalar function preserves `MemLp` on `(0, T)`. -/
theorem memLp_continuous_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) {f : ℝ → F}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ ψ t • f t) 2 (volume.restrict (Ioo 0 T)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]; exact memLp_measure_zero
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
    refine (memLp_top_of_bound hψ.aestronglyMeasurable C ?_).smul hf
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)

/-- Any affine-in-parameter desired state `t ↦ ∑ q, Θ_yd q t • y_d_q q` with continuous temporal
coefficients belongs to `L²((0, T); H)` (`eq:Affine_DesiredState`). -/
theorem memLp_affineDesiredState {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q_yd : ℕ} {T : ℝ} {Θ_yd : Fin Q_yd → ℝ → ℝ} (hΘ : ∀ q, Continuous (Θ_yd q))
    (y_d_q : Fin Q_yd → H) :
    MemLp (fun t ↦ ∑ q : Fin Q_yd, Θ_yd q t • y_d_q q) 2 (volume.restrict (Ioo 0 T)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]; exact memLp_measure_zero
  · have : Fact (volume (Ioo 0 T) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
    have hsum : ∀ s : Finset (Fin Q_yd),
        MemLp (fun t ↦ ∑ q ∈ s, Θ_yd q t • y_d_q q) 2 (volume.restrict (Ioo 0 T)) := by
      intro s; classical
      refine Finset.induction_on s MemLp.zero' fun q s hq ih ↦ ?_
      exact ((memLp_continuous_smul (hΘ q) (memLp_const (y_d_q q))).add ih).ae_eq
        (Filter.Eventually.of_forall fun t ↦ by simp [Finset.sum_insert hq])
    exact hsum Finset.univ

end ControlSpace

private lemma integrableOn_continuous_mul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} {w : ℝ → ℝ} (hw : Continuous w) {f g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ w t * ⟪f t, g t⟫_ℝ) (Ioo 0 T) := by
  have hw_f := memLp_continuous_smul hw hf
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hw_f.toLp _) (hg.toLp g)).congr ?_
  filter_upwards [hw_f.coeFn_toLp, hg.coeFn_toLp] with t h1 h2; rw [h1, h2, real_inner_smul_left]

private lemma integrableOn_continuous_mul_norm_sq {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    {w : ℝ → ℝ} (hw : Continuous w) {f : ℝ → F} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ w t * ‖f t‖ ^ 2) (Ioo 0 T) :=
  (integrableOn_continuous_mul_inner hw hf.norm hf.norm).congr <| by
    filter_upwards with t; simp [sq]

private lemma integral_mul_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {w : ℝ → ℝ} (hw : Continuous w) {e1 e2 d12 : ℝ → E}
    (h1 : MemLp e1 2 (volume.restrict (Ioo 0 T))) (h2 : MemLp e2 2 (volume.restrict (Ioo 0 T)))
    (h12 : MemLp d12 2 (volume.restrict (Ioo 0 T)))
    (hsplit : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), e1 t = e2 t + d12 t) :
    (∫ t in Ioo 0 T, w t * ‖e1 t‖ ^ 2) - (∫ t in Ioo 0 T, w t * ‖e2 t‖ ^ 2) =
      2 * (∫ t in Ioo 0 T, w t * ⟪e2 t, d12 t⟫_ℝ) + (∫ t in Ioo 0 T, w t * ‖d12 t‖ ^ 2) := by
  rw [← integral_sub (integrableOn_continuous_mul_norm_sq hw h1)
      (integrableOn_continuous_mul_norm_sq hw h2), ← integral_const_mul,
    ← integral_add ((integrableOn_continuous_mul_inner hw h2 h12).const_mul 2)
      (integrableOn_continuous_mul_norm_sq hw h12)]
  refine integral_congr_ae ?_; filter_upwards [hsplit] with t ht; rw [ht, norm_add_sq_real]; ring

private lemma intervalIntegral_zero_eq_Ioo {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    (∫ t in (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) T).1..(⟨T, hT.le, le_rfl⟩ : Icc (0 : ℝ) T).1,
      f t) = ∫ t in Ioo 0 T, f t := by
  change (∫ t in (0 : ℝ)..T, f t) = ∫ t in Ioo 0 T, f t
  rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma lagrangian_state_alg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J Ia Itd Ib : ℝ} {y0 y₀ p0 : H} (hy0 : y0 = y₀) (hint : Ia + Itd = Ib) :
    J + Ia + Itd - Ib + ⟪y0 - y₀, p0⟫_ℝ = J := by rw [hy0, sub_self, inner_zero_left]; linarith

private lemma ia_nonpos_of_init_zero {H : Type*} [NormedAddCommGroup H] {zT z0 : H}
    {Itd Ioo_td Ia : ℝ} (hnorm : ‖zT‖ ^ 2 - ‖z0‖ ^ 2 = 2 * Itd) (hIoo : Itd = Ioo_td)
    (hz0 : z0 = 0) (htd : Ioo_td = -Ia) : Ia ≤ 0 := by
  rw [hz0, norm_zero, zero_pow two_ne_zero, sub_zero, hIoo, htd] at hnorm; linarith [sq_nonneg ‖zT‖]

private lemma ia_nonpos_of_term_zero {H : Type*} [NormedAddCommGroup H] {wT w0 : H}
    {Itd Ioo_td Ia : ℝ} (hnorm : ‖wT‖ ^ 2 - ‖w0‖ ^ 2 = 2 * Itd) (hIoo : Itd = Ioo_td)
    (hwT : wT = 0) (htd : Ioo_td = Ia) : Ia ≤ 0 := by
  rw [hwT, norm_zero, zero_pow two_ne_zero, zero_sub, hIoo, htd] at hnorm; linarith [sq_nonneg ‖w0‖]

private lemma inner_sub_eq_zero_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e wT p2T p1T : H} {r c : ℝ} (hsub : wT = p2T - p1T) (h2 : ⟪e, p2T⟫_ℝ = r)
    (h1 : ⟪e, p1T⟫_ℝ = r) : ⟪e, wT⟫_ℝ = 0 * c := by
  rw [hsub, inner_sub_right, h2, h1, sub_self, zero_mul]

private lemma eq_zero_of_inner_self_eq_zero_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {wT : H} {c : ℝ} (h : ⟪wT, wT⟫_ℝ = 0 * c) : wT = 0 :=
  inner_self_eq_zero.mp (h.trans (zero_mul c))

private lemma hibp_from_integral_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I1 I2 I1' I2' : ℝ} {zT pT z0 p0 : H} (h0 : I1 = ⟪zT, pT⟫_ℝ - ⟪z0, p0⟫_ℝ - I2) (hz0 : z0 = 0)
    (h1 : I1 = I1') (h2 : I2 = I2') : I1' + I2' = ⟪zT, pT⟫_ℝ := by
  rw [hz0, inner_zero_left, sub_zero] at h0; linarith

private lemma ibp_dual_alg {a b c d e f g : ℝ} (h1 : a + b = c) (h2 : c = -d) (h3 : a + b = e + f)
    (h4 : g = e) : f + d = -g := by linarith

private lemma weightedContCost_sub_alg
    {I1' I1 l_obs q_obs T2' T2 l_term q_term I3' I3 l_u q_u c_adj vi : ℝ}
    (hdual : l_obs + l_term = -c_adj) (hobs : I1' - I1 = 2 * l_obs + q_obs)
    (hctrl : I3' - I3 = 2 * l_u + q_u) (hvi : vi = l_u - c_adj)
    (hterm : T2' - T2 = l_term + q_term) :
    ((1 / 2) * I1' + T2' + (1 / 2) * I3') - ((1 / 2) * I1 + T2 + (1 / 2) * I3) =
      vi + ((1 / 2) * q_obs + q_term + (1 / 2) * q_u) := by linarith

private lemma cost_le_of_quad_alg {J' J vi q1 q2 q3 : ℝ}
    (hexp : J' - J = vi + ((1 / 2) * q1 + q2 + (1 / 2) * q3))
    (hvi : 0 ≤ vi) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) : J ≤ J' := by linarith

private lemma lam_norm_sq_le_zero_alg {J J' vi q1 q2 q3 l : ℝ}
    (h2 : J' ≤ J) (hexp : J' - J = vi + ((1 / 2) * q1 + q2 + (1 / 2) * q3))
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hvi : 0 ≤ vi) (hint : q3 = l) : l ≤ 0 := by linarith

private lemma affine_comb_eq_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (x y : E) : (1 - θ) • x + θ • y = x + θ • (y - x) := by
  rw [sub_smul, one_smul, smul_sub]; abel

private lemma add_smul_zero_of_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] (θ : ℝ)
    {a b c : E} (ha : a = c) (hb : b = 0) : a + θ • b = c := by rw [ha, hb, smul_zero, add_zero]

private lemma lp_smul_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    (θ : ℝ) (g : Lp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (θ • g) t = θ • g t := by
  filter_upwards [Lp.coeFn_smul θ g] with t h; rw [h, Pi.smul_apply]

private lemma lp_add_smul_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    (θ : ℝ) (f g : Lp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (f + θ • g) t = f t + θ • g t := by
  filter_upwards [Lp.coeFn_add f (θ • g), lp_smul_ae θ g] with t h1 h2
  exact (h1.trans (Pi.add_apply _ _ _)).trans (congr_arg (f t + ·) h2)

private lemma lp_affine_comb_sub_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    (θ : ℝ) (u ψ : Lp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ((1 - θ) • u + θ • ψ) t - u t = θ • (ψ t - u t) := by
  have hdiff : ((1 - θ) • u + θ • ψ) - u = θ • (ψ - u) := by
    rw [affine_comb_eq_add_smul_sub, add_sub_cancel_left]
  filter_upwards [Lp.coeFn_sub ((1 - θ) • u + θ • ψ) u, lp_smul_ae θ (ψ - u),
    Lp.coeFn_sub ψ u] with t h1 h2 h3
  exact (h1.trans (Pi.sub_apply _ _ _)).symm.trans
    ((congr_arg (fun w : Lp F 2 _ ↦ w t) hdiff).trans
      (h2.trans (congr_arg (θ • ·) (h3.trans (Pi.sub_apply _ _ _)))))

private lemma norm_smul_sq_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) (x : F) : ‖θ • x‖ ^ 2 = θ ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma quad_scale_nonneg_alg {Jθ J viθ vi q1θ q1 q2θ q2 q3θ q3 θ : ℝ}
    (hmin : J ≤ Jθ) (hexp : Jθ - J = viθ + ((1 / 2) * q1θ + q2θ + (1 / 2) * q3θ))
    (hvi : viθ = θ * vi) (hq1 : q1θ = θ ^ 2 * q1) (hq2 : q2θ = θ ^ 2 * q2)
    (hq3 : q3θ = θ ^ 2 * q3) :
    0 ≤ θ * vi + θ ^ 2 * ((1 / 2) * q1 + q2 + (1 / 2) * q3) := by linarith

private lemma nonneg_of_forall_Ioo_quad {vi q : ℝ}
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ θ * vi + θ ^ 2 * q) : 0 ≤ vi := by
  by_contra hlt; push Not at hlt
  let θ : ℝ := min (1 / 2) (-vi / (2 * (|q| + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) (by positivity))
  have h0 := h θ ⟨hθ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have h1 : 0 ≤ vi + θ * q :=
    le_of_mul_le_mul_left (by linarith [show θ * (vi + θ * q) = θ * vi + θ ^ 2 * q by ring]) hθ_pos
  have h2 : θ * q ≤ θ * (|q| + 1) :=
    mul_le_mul_of_nonneg_left ((le_abs_self q).trans (by linarith)) hθ_pos.le
  have h3 : θ * (|q| + 1) ≤ -vi / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ |q| + 1)).trans_eq
      (by field_simp)
  linarith

/-! ### 2. Continuous Parabolic Optimal Control Problem Data and Operators -/

/-- Mathematical data of a continuous space-time parabolic optimal control problem on a Gelfand
triple `Y ↪ H` with `obs = obsH.comp embed`, Gårding form `a(v, v) + δ ‖embed v‖² ≥ αe ‖v‖²`
(`δ ≥ 0`; coercive when `δ = 0`), control functionals `b`, and weights `σ₁, σ₂ ≥ 0`, `λ > 0`. -/
structure ContinuousParabolicOcp (Y H H_D : Type*) (m : ℕ)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D] where
  /-- Continuous embedding `ι : Y →L[ℝ] H` into the pivot space $L^2(\Omega)$. -/
  embed : Y →L[ℝ] H
  /-- Observation restriction `ι_D : Y →L[ℝ] H_D` on `Y`. -/
  obs : Y →L[ℝ] H_D
  /-- Pivot observation restriction `H →L[ℝ] H_D` reflecting $L^2(\Omega) \to L^2(D)$. -/
  obsH : H →L[ℝ] H_D
  /-- Factorization `obs = obsH.comp embed`. -/
  hobs_eq : obs = obsH.comp embed
  /-- Subdomain contraction `‖obsH h‖ ≤ ‖h‖` reflecting $D \subseteq \Omega$. -/
  hobsH_le : ∀ h : H, ‖obsH h‖ ≤ ‖h‖
  /-- Continuous spatial bilinear form `a : Y →L[ℝ] Y →L[ℝ] ℝ`. -/
  a : Y →L[ℝ] Y →L[ℝ] ℝ
  /-- Gårding shift constant `δ ≥ 0` (`δ = 0` for strictly coercive problems). -/
  δ : ℝ
  /-- Nonnegativity of `δ`. -/
  hδ_nonneg : 0 ≤ δ
  /-- Gårding / coercivity constant `αe > 0`. -/
  αe : ℝ
  /-- Positivity of `αe`. -/
  hα_pos : 0 < αe
  /-- Gårding inequality `αe * ‖v‖² ≤ a v v + δ * ‖embed v‖²` (`eq:Garding_inequality`). -/
  ha_garding : ∀ v : Y, αe * ‖v‖ ^ 2 ≤ a v v + δ * ‖embed v‖ ^ 2
  /-- Control input linear functionals `b_1, ..., b_m ∈ Y'`. -/
  b : Fin m → StrongDual ℝ Y
  /-- Distributed state cost weight `σ₁ ≥ 0`. -/
  σ₁ : ℝ
  /-- Nonnegativity of `σ₁`. -/
  hσ₁_nonneg : 0 ≤ σ₁
  /-- Terminal state cost weight `σ₂ ≥ 0`. -/
  σ₂ : ℝ
  /-- Nonnegativity of `σ₂`. -/
  hσ₂_nonneg : 0 ≤ σ₂
  /-- Control regularization weight `λ > 0`. -/
  lam : ℝ
  /-- Positivity of `λ`. -/
  hlam_pos : 0 < lam

namespace ContinuousParabolicOcp

variable {Y H H_D : Type*} {m : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ContinuousParabolicOcp Y H H_D m)

/-- The observation norm on `Y` is bounded by `‖S.embed v‖`. -/
theorem hobs_le_embed (v : Y) : ‖S.obs v‖ ≤ ‖S.embed v‖ := by
  rw [S.hobs_eq, ContinuousLinearMap.comp_apply]; exact S.hobsH_le (S.embed v)

/-- Affine parameter decomposition of `S.a` (`eq:AffineRepr_a`). -/
theorem contForm_eq_sum_smul {Q_a : ℕ} {Θ_a : Fin Q_a → ℝ}
    {a_q : Fin Q_a → Y →L[ℝ] Y →L[ℝ] ℝ} (ha : S.a = ∑ q : Fin Q_a, Θ_a q • a_q q) (w v : Y) :
    S.a w v = ∑ q : Fin Q_a, Θ_a q * a_q q w v := by
  rw [ha]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- When `δ = 0`, `S.a` is strictly coercive (`IsCoercive S.a`). -/
theorem isCoercive_a_of_delta_eq_zero (hδ : S.δ = 0) : IsCoercive S.a := by
  exact ⟨S.αe, S.hα_pos, fun v ↦ by simpa [hδ, sq, mul_assoc] using S.ha_garding v⟩

/-- The pivot mass bilinear form `m(w, v) = ⟪S.embed w, S.embed v⟫_ℝ`. -/
def mass (w v : Y) : ℝ := ⟪S.embed w, S.embed v⟫_ℝ
theorem mass_def (w v : Y) : S.mass w v = ⟪S.embed w, S.embed v⟫_ℝ := by rfl

/-- Symmetry of `S.mass`. -/
theorem mass_comm (w v : Y) : S.mass w v = S.mass v w := by
  exact real_inner_comm (S.embed v) (S.embed w)

/-- The control input bilinear form `b(u, v) = ∑ i : Fin m, S.b i v * u i`. -/
def controlForm (u : EuclideanSpace ℝ (Fin m)) (v : Y) : ℝ := ∑ i : Fin m, S.b i v * u i
theorem controlForm_def (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm u v = ∑ i : Fin m, S.b i v * u i := by rfl

/-- Left homogeneity of `controlForm`. -/
theorem controlForm_smul_left (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm (c • u) v = c * S.controlForm u v := by
  simp only [controlForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right homogeneity of `controlForm`. -/
theorem controlForm_smul_right (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm u (c • v) = c * S.controlForm u v := by
  simp only [controlForm_def, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise control operator `u ↦ (v ↦ b(u, v))` in `EuclideanSpace ℝ (Fin m) →L[ℝ] Y'`. -/
def controlDualL : EuclideanSpace ℝ (Fin m) →L[ℝ] StrongDual ℝ Y :=
  ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (S.b i)
theorem controlDualL_def :
    S.controlDualL = ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (S.b i) := by rfl

@[simp, grind =]
theorem controlDualL_apply (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlDualL u v = S.controlForm u v := by
  simp only [controlDualL_def, controlForm_def, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Pointwise adjoint control operator `(B⋆ v)_i = b_i(v)` in `Y →L[ℝ] EuclideanSpace ℝ (Fin m)`. -/
def controlAdjointVecL : Y →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi S.b)
theorem controlAdjointVecL_def : S.controlAdjointVecL =
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi S.b) := by rfl

@[simp, grind =]
theorem controlAdjointVecL_apply (v : Y) (i : Fin m) : S.controlAdjointVecL v i = S.b i v := by rfl

/-- Pointwise adjointness of `controlAdjointVecL` and `controlForm`. -/
theorem inner_controlAdjointVecL (v : Y) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪S.controlAdjointVecL v, u⟫_ℝ = S.controlForm u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, controlForm_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Continuous space-time control operator `B_e : ContControl m T →L[ℝ] L²(0, T; Y')`. -/
def contControlOp (T : ℝ) :
    ContControl m T →L[ℝ] Lp (StrongDual ℝ Y) 2 (volume.restrict (Ioo 0 T)) :=
  S.controlDualL.compLpL 2 (volume.restrict (Ioo 0 T))
theorem contControlOp_def (T : ℝ) :
    S.contControlOp T = S.controlDualL.compLpL 2 (volume.restrict (Ioo 0 T)) := by rfl

/-- Almost-everywhere evaluation of `contControlOp`. -/
theorem contControlOp_ae (T : ℝ) (u : ContControl m T) :
    S.contControlOp T u =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ S.controlDualL (u t) := by
  exact S.controlDualL.coeFn_compLpL u

/-- Continuous space-time adjoint control operator `B_e⋆ : L²(0, T; Y) →L[ℝ] ContControl m T`. -/
def contControlAdjoint (T : ℝ) : Lp Y 2 (volume.restrict (Ioo 0 T)) →L[ℝ] ContControl m T :=
  S.controlAdjointVecL.compLpL 2 (volume.restrict (Ioo 0 T))
theorem contControlAdjoint_def (T : ℝ) :
    S.contControlAdjoint T = S.controlAdjointVecL.compLpL 2 (volume.restrict (Ioo 0 T)) := by rfl

/-- Almost-everywhere evaluation of `contControlAdjoint`. -/
theorem contControlAdjoint_ae (T : ℝ) (φ : Lp Y 2 (volume.restrict (Ioo 0 T))) :
    S.contControlAdjoint T φ =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ S.controlAdjointVecL (φ t) := by
  exact S.controlAdjointVecL.coeFn_compLpL φ

/-- Adjoint identity `(B_e⋆ φ, u)_{U_e} = ∫_0^T b(u(t), φ(t)) dt`. -/
theorem contControlInner_adjoint (T : ℝ) (φ : Lp Y 2 (volume.restrict (Ioo 0 T)))
    (u : ContControl m T) :
    contControlInner T (S.contControlAdjoint T φ) u =
      ∫ t in Ioo 0 T, S.controlForm (u t) (φ t) := by
  rw [contControlInner_def]; refine integral_congr_ae ?_
  filter_upwards [S.contControlAdjoint_ae T φ] with t ht; rw [ht, S.inner_controlAdjointVecL]

/-! ### 3. Cost Functionals, PDE Equations, Lagrangian, Uniqueness, and KKT Theory -/

/-- Infinite-horizon cost functional `J_{e,∞}` (`eq:Cost_func_infty`) in `ℝ≥0∞`. -/
def contInfiniteCost (y_d : ℝ → H) (u_d : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → Y) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
    ((S.σ₁ / 2) * ‖S.obsH (S.embed (y t) - y_d t)‖ ^ 2 + (S.lam / 2) * ‖u t - u_d t‖ ^ 2)

theorem contInfiniteCost_def (y_d : ℝ → H) (u_d : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → Y) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    S.contInfiniteCost y_d u_d y u = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
      ((S.σ₁ / 2) * ‖S.obsH (S.embed (y t) - y_d t)‖ ^ 2 + (S.lam / 2) * ‖u t - u_d t‖ ^ 2) := by
  rfl

open EvolutionSpace (value timeDeriv)

private lemma memLp_obsH_state_err {T : ℝ} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) (y : EvolutionSpace S.embed 0 T) :
    MemLp (fun t ↦ S.obsH (S.embed (value y t) - y_d t)) 2 (volume.restrict (Ioo 0 T)) := by
  refine (Lp.memLp (S.obsH.compLp (S.embed.compLp (value y) - hy_d.toLp y_d))).ae_eq ?_
  filter_upwards [S.obsH.coeFn_compLp (S.embed.compLp (value y) - hy_d.toLp y_d),
    Lp.coeFn_sub (S.embed.compLp (value y)) (hy_d.toLp y_d),
    S.embed.coeFn_compLp (value y), hy_d.coeFn_toLp] with t h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]

private lemma integrableOn_a_value_value {T : ℝ} (y p : EvolutionSpace S.embed 0 T) :
    IntegrableOn (fun t ↦ S.a (value y t) (value p t)) (Ioo 0 T) :=
  ((Lp.memLp (S.a.compLp (value y))).integrable_apply (Lp.memLp (value p))).congr <| by
    filter_upwards [S.a.coeFn_compLp (value y)] with t ht; rw [ht]

private lemma integrableOn_controlForm_value {T : ℝ} (u : ContControl m T)
    (p : EvolutionSpace S.embed 0 T) :
    IntegrableOn (fun t ↦ S.controlForm (u t) (value p t)) (Ioo 0 T) :=
  ((Lp.memLp (S.controlDualL.compLp u)).integrable_apply (Lp.memLp (value p))).congr <| by
    filter_upwards [S.controlDualL.coeFn_compLp u] with t ht; rw [ht, S.controlDualL_apply]

/-- Time-weighted control optimality variational inequality
(`eq:TransformedOCPOptimalityInequality`). -/
def IsWeightedContControlOptimal (lam_fn : ℝ → ℝ) (T : ℝ) (U_ad : Set (ContControl m T))
    (u_d : ContControl m T) (p : EvolutionSpace S.embed 0 T) (u : ContControl m T) : Prop :=
  u ∈ U_ad ∧ ∀ ψ ∈ U_ad, 0 ≤ ∫ t in Ioo 0 T,
    (lam_fn t * ⟪u t - u_d t, ψ t - u t⟫_ℝ - S.controlForm (ψ t - u t) (value p t))

theorem isWeightedContControlOptimal_iff (lam_fn : ℝ → ℝ) (T : ℝ) (U_ad : Set (ContControl m T))
    (u_d : ContControl m T) (p : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.IsWeightedContControlOptimal lam_fn T U_ad u_d p u ↔ u ∈ U_ad ∧ ∀ ψ ∈ U_ad,
      0 ≤ ∫ t in Ioo 0 T, (lam_fn t * ⟪u t - u_d t, ψ t - u t⟫_ℝ -
        S.controlForm (ψ t - u t) (value p t)) := by exact Iff.rfl

/-- Continuous control optimality variational inequality (`eq:OCPOptimalityInequality`). -/
def IsContControlOptimal (T : ℝ) (U_ad : Set (ContControl m T)) (u_d : ContControl m T)
    (p : EvolutionSpace S.embed 0 T) (u : ContControl m T) : Prop :=
  u ∈ U_ad ∧ ∀ ψ ∈ U_ad,
    0 ≤ contControlInner T (S.lam • (u - u_d) - S.contControlAdjoint T (value p)) (ψ - u)

theorem isContControlOptimal_iff (T : ℝ) (U_ad : Set (ContControl m T)) (u_d : ContControl m T)
    (p : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.IsContControlOptimal T U_ad u_d p u ↔ u ∈ U_ad ∧ ∀ ψ ∈ U_ad,
      0 ≤ contControlInner T (S.lam • (u - u_d) - S.contControlAdjoint T (value p)) (ψ - u) := by
  exact Iff.rfl

/-- Equivalence of `IsWeightedContControlOptimal` with constant `S.lam` and
`IsContControlOptimal`. -/
theorem isWeightedContControlOptimal_const_iff (T : ℝ) (U_ad : Set (ContControl m T))
    (u_d : ContControl m T) (p : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.IsWeightedContControlOptimal (fun _ ↦ S.lam) T U_ad u_d p u ↔
      S.IsContControlOptimal T U_ad u_d p u := by
  simp only [isWeightedContControlOptimal_iff, isContControlOptimal_iff]
  refine and_congr Iff.rfl (forall₂_congr fun ψ _ ↦ ?_)
  have hi1 : IntegrableOn (fun t ↦ ⟪(u - u_d) t, (ψ - u) t⟫_ℝ) (Ioo 0 T) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (u - u_d) (ψ - u)
  have heq : contControlInner T (S.lam • (u - u_d) - S.contControlAdjoint T (value p)) (ψ - u) =
      ∫ t in Ioo 0 T,
        (S.lam * ⟪u t - u_d t, ψ t - u t⟫_ℝ - S.controlForm (ψ t - u t) (value p t)) := by
    rw [contControlInner_eq_inner, inner_sub_left, real_inner_smul_left,
      ← contControlInner_eq_inner, ← contControlInner_eq_inner, S.contControlInner_adjoint,
      contControlInner_def, ← integral_const_mul,
      ← integral_sub (hi1.const_mul S.lam) (S.integrableOn_controlForm_value (ψ - u) p)]
    refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_sub u u_d, Lp.coeFn_sub ψ u] with t h1 h2
    change S.lam * ⟪(u - u_d) t, (ψ - u) t⟫_ℝ - S.controlForm ((ψ - u) t) (value p t) = _
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
  rw [heq]

section FiniteHorizon

variable [CompleteSpace H]

/-- Time-weighted finite-horizon quadratic cost functional (`eq:TransformedOCP` objective). -/
def weightedContCost (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) (lam_fn : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (y_d : ℝ → H) (u_d : ContControl m T) (y : EvolutionSpace S.embed 0 T)
    (u : ContControl m T) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2) +
    (σ₂_val / 2) * ‖S.obsH (EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ - y_d T)‖ ^ 2 +
    (1 / 2 : ℝ) * (∫ t in Ioo 0 T, lam_fn t * ‖u t - u_d t‖ ^ 2)

theorem weightedContCost_def (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) (lam_fn : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (y_d : ℝ → H) (u_d : ContControl m T) (y : EvolutionSpace S.embed 0 T)
    (u : ContControl m T) : S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u =
      (1 / 2 : ℝ) * (∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2) +
        (σ₂_val / 2) *
          ‖S.obsH (EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ - y_d T)‖ ^ 2 +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, lam_fn t * ‖u t - u_d t‖ ^ 2) := by rfl

/-- Finite-horizon quadratic cost functional `J_e(y, u; μ)` (Section 1.3). -/
def contCostFunctional {T : ℝ} (hT : 0 < T) (y_d : ℝ → H) (u_d : ContControl m T)
    (y : EvolutionSpace S.embed 0 T) (u : ContControl m T) : ℝ :=
  (S.σ₁ / 2) * (∫ t in Ioo 0 T, ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2) +
    (S.σ₂ / 2) * ‖S.obsH (EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ - y_d T)‖ ^ 2 +
    (S.lam / 2) * ‖u - u_d‖ ^ 2

theorem contCostFunctional_def {T : ℝ} (hT : 0 < T) (y_d : ℝ → H) (u_d : ContControl m T)
    (y : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.contCostFunctional hT y_d u_d y u =
      (S.σ₁ / 2) * (∫ t in Ioo 0 T, ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2) +
        (S.σ₂ / 2) *
          ‖S.obsH (EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ - y_d T)‖ ^ 2 +
        (S.lam / 2) * ‖u - u_d‖ ^ 2 := by rfl

private lemma norm_sq_contControl_sub_eq_integral {T : ℝ} (u v : ContControl m T) :
    ‖u - v‖ ^ 2 = ∫ t in Ioo 0 T, ‖u t - v t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v] with t ht; rw [ht, Pi.sub_apply, real_inner_self_eq_norm_sq]

/-- `contCostFunctional` is the constant-weight specialization of `weightedContCost`. -/
theorem contCostFunctional_eq_weightedContCost {T : ℝ} (hT : 0 < T) (y_d : ℝ → H)
    (u_d : ContControl m T) (y : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.contCostFunctional hT y_d u_d y u =
      S.weightedContCost (fun _ ↦ S.σ₁) S.σ₂ (fun _ ↦ S.lam) hT y_d u_d y u := by
  have h1 : (∫ t in Ioo 0 T, S.σ₁ * ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2) =
      S.σ₁ * ∫ t in Ioo 0 T, ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2 := integral_const_mul _ _
  have h2 : (∫ t in Ioo 0 T, S.lam * ‖u t - u_d t‖ ^ 2) =
      S.lam * ∫ t in Ioo 0 T, ‖u t - u_d t‖ ^ 2 := integral_const_mul _ _
  rw [contCostFunctional_def, weightedContCost_def, norm_sq_contControl_sub_eq_integral]
  generalize EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ = yT; rw [h1, h2]; ring

/-- Nonnegativity of `weightedContCost` for nonnegative weights. -/
theorem weightedContCost_nonneg {σ₁_fn : ℝ → ℝ} {σ₂_val : ℝ} {lam_fn : ℝ → ℝ} {T : ℝ}
    (hσ₁ : ∀ t ∈ Ioo 0 T, 0 ≤ σ₁_fn t) (hσ₂ : 0 ≤ σ₂_val) (hlam : ∀ t ∈ Ioo 0 T, 0 ≤ lam_fn t)
    (hT : 0 < T) (y_d : ℝ → H) (u_d : ContControl m T) (y : EvolutionSpace S.embed 0 T)
    (u : ContControl m T) : 0 ≤ S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u := by
  rw [weightedContCost_def]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (hσ₁ t ht) (sq_nonneg _)))
    (mul_nonneg (div_nonneg hσ₂ zero_le_two) (sq_nonneg _)))
    (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (hlam t ht) (sq_nonneg _)))

/-- Nonnegativity of `contCostFunctional`. -/
theorem contCostFunctional_nonneg {T : ℝ} (hT : 0 < T) (y_d : ℝ → H) (u_d : ContControl m T)
    (y : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    0 ≤ S.contCostFunctional hT y_d u_d y u := by
  rw [contCostFunctional_eq_weightedContCost]
  exact S.weightedContCost_nonneg (fun _ _ ↦ S.hσ₁_nonneg) S.hσ₂_nonneg
    (fun _ _ ↦ S.hlam_pos.le) hT y_d u_d y u

/-- Continuous parabolic state solution (`eq:OCPSystem_StateA`–`eq:OCPSystem_StateB`). -/
def IsContStateSolution {T : ℝ} (hT : 0 < T) (y₀ : H) (u : ContControl m T)
    (y : EvolutionSpace S.embed 0 T) : Prop :=
  EvolutionSpace.toContinuousMap hT y ⟨0, le_rfl, hT.le⟩ = y₀ ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
      timeDeriv y t φ + S.a (value y t) φ = S.controlForm (u t) φ

theorem isContStateSolution_iff {T : ℝ} (hT : 0 < T) (y₀ : H) (u : ContControl m T)
    (y : EvolutionSpace S.embed 0 T) : S.IsContStateSolution hT y₀ u y ↔
      EvolutionSpace.toContinuousMap hT y ⟨0, le_rfl, hT.le⟩ = y₀ ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
          timeDeriv y t φ + S.a (value y t) φ = S.controlForm (u t) φ := by exact Iff.rfl

/-- Time-weighted continuous adjoint equation (`eq:TransformedOCPSystem_AdjA`–`AdjB`). -/
def IsWeightedContAdjointSolution (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) {T : ℝ} (hT : 0 < T)
    (y_d : ℝ → H) (y p : EvolutionSpace S.embed 0 T) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y, -timeDeriv p t φ + S.a φ (value p t) =
    σ₁_fn t * ⟪S.obsH (y_d t - S.embed (value y t)), S.obs φ⟫_ℝ) ∧
  (∀ φ : Y, ⟪S.embed φ, EvolutionSpace.toContinuousMap hT p ⟨T, hT.le, le_rfl⟩⟫_ℝ =
    σ₂_val * ⟪S.obsH (y_d T - EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩), S.obs φ⟫_ℝ)

theorem isWeightedContAdjointSolution_iff (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) {T : ℝ} (hT : 0 < T)
    (y_d : ℝ → H) (y p : EvolutionSpace S.embed 0 T) :
    S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p ↔
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y, -timeDeriv p t φ + S.a φ (value p t) =
        σ₁_fn t * ⟪S.obsH (y_d t - S.embed (value y t)), S.obs φ⟫_ℝ) ∧
      (∀ φ : Y, ⟪S.embed φ, EvolutionSpace.toContinuousMap hT p ⟨T, hT.le, le_rfl⟩⟫_ℝ =
        σ₂_val * ⟪S.obsH (y_d T - EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩),
          S.obs φ⟫_ℝ) := by exact Iff.rfl

/-- Continuous adjoint equation (`eq:OCPSystem_AdjA`–`eq:OCPSystem_AdjB`). -/
def IsContAdjointSolution {T : ℝ} (hT : 0 < T) (y_d : ℝ → H)
    (y p : EvolutionSpace S.embed 0 T) : Prop :=
  S.IsWeightedContAdjointSolution (fun _ ↦ S.σ₁) S.σ₂ hT y_d y p

theorem isContAdjointSolution_def {T : ℝ} (hT : 0 < T) (y_d : ℝ → H)
    (y p : EvolutionSpace S.embed 0 T) : S.IsContAdjointSolution hT y_d y p =
      S.IsWeightedContAdjointSolution (fun _ ↦ S.σ₁) S.σ₂ hT y_d y p := by rfl

/-- Time-weighted continuous first-order optimality triple (`eq:TransformedOCPSystem`). -/
def IsWeightedContOptimalityTriple (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) (lam_fn : ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (U_ad : Set (ContControl m T)) (y₀ : H) (y_d : ℝ → H) (u_d : ContControl m T)
    (y p : EvolutionSpace S.embed 0 T) (u : ContControl m T) : Prop :=
  S.IsContStateSolution hT y₀ u y ∧ S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p ∧
    S.IsWeightedContControlOptimal lam_fn T U_ad u_d p u

theorem isWeightedContOptimalityTriple_iff (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) (lam_fn : ℝ → ℝ)
    {T : ℝ} (hT : 0 < T) (U_ad : Set (ContControl m T)) (y₀ : H) (y_d : ℝ → H)
    (u_d : ContControl m T) (y p : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.IsWeightedContOptimalityTriple σ₁_fn σ₂_val lam_fn hT U_ad y₀ y_d u_d y p u ↔
      S.IsContStateSolution hT y₀ u y ∧ S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p ∧
        S.IsWeightedContControlOptimal lam_fn T U_ad u_d p u := by exact Iff.rfl

/-- Continuous first-order optimality triple `(y*, p*, u*)` satisfying `eq:OCPSystem`. -/
def IsContOptimalityTriple {T : ℝ} (hT : 0 < T) (U_ad : Set (ContControl m T)) (y₀ : H)
    (y_d : ℝ → H) (u_d : ContControl m T) (y p : EvolutionSpace S.embed 0 T)
    (u : ContControl m T) : Prop :=
  S.IsContStateSolution hT y₀ u y ∧ S.IsContAdjointSolution hT y_d y p ∧
    S.IsContControlOptimal T U_ad u_d p u

theorem isContOptimalityTriple_iff {T : ℝ} (hT : 0 < T) (U_ad : Set (ContControl m T)) (y₀ : H)
    (y_d : ℝ → H) (u_d : ContControl m T) (y p : EvolutionSpace S.embed 0 T)
    (u : ContControl m T) : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y p u ↔
      S.IsContStateSolution hT y₀ u y ∧ S.IsContAdjointSolution hT y_d y p ∧
        S.IsContControlOptimal T U_ad u_d p u := by exact Iff.rfl

/-- `IsContOptimalityTriple` is the constant-weight case of `IsWeightedContOptimalityTriple`. -/
theorem isContOptimalityTriple_iff_weighted {T : ℝ} (hT : 0 < T) (U_ad : Set (ContControl m T))
    (y₀ : H) (y_d : ℝ → H) (u_d : ContControl m T) (y p : EvolutionSpace S.embed 0 T)
    (u : ContControl m T) : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y p u ↔
      S.IsWeightedContOptimalityTriple (fun _ ↦ S.σ₁) S.σ₂ (fun _ ↦ S.lam) hT
        U_ad y₀ y_d u_d y p u := by
  simp only [isContOptimalityTriple_iff, isWeightedContOptimalityTriple_iff,
    isContAdjointSolution_def, S.isWeightedContControlOptimal_const_iff]

/-- Continuous space-time Lagrangian functional `L_e((y, p, u); μ)` (`eq:ParamLagrangianFunc`). -/
def contLagrangian {T : ℝ} (hT : 0 < T) (y₀ : H) (y_d : ℝ → H) (u_d : ContControl m T)
    (y p : EvolutionSpace S.embed 0 T) (u : ContControl m T) : ℝ :=
  S.contCostFunctional hT y_d u_d y u + (∫ t in Ioo 0 T, S.a (value y t) (value p t)) +
    (∫ t in Ioo 0 T, timeDeriv y t (value p t)) -
    (∫ t in Ioo 0 T, S.controlForm (u t) (value p t)) +
    ⟪EvolutionSpace.toContinuousMap hT y ⟨0, le_rfl, hT.le⟩ - y₀,
      EvolutionSpace.toContinuousMap hT p ⟨0, le_rfl, hT.le⟩⟫_ℝ

theorem contLagrangian_def {T : ℝ} (hT : 0 < T) (y₀ : H) (y_d : ℝ → H) (u_d : ContControl m T)
    (y p : EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.contLagrangian hT y₀ y_d u_d y p u =
      S.contCostFunctional hT y_d u_d y u + (∫ t in Ioo 0 T, S.a (value y t) (value p t)) +
        (∫ t in Ioo 0 T, timeDeriv y t (value p t)) -
        (∫ t in Ioo 0 T, S.controlForm (u t) (value p t)) +
        ⟪EvolutionSpace.toContinuousMap hT y ⟨0, le_rfl, hT.le⟩ - y₀,
          EvolutionSpace.toContinuousMap hT p ⟨0, le_rfl, hT.le⟩⟫_ℝ := by rfl

/-- On any continuous state solution `(y, u)`, the Lagrangian equals the cost functional. -/
theorem contLagrangian_eq_costFunctional_of_isContStateSolution {T : ℝ} (hT : 0 < T) {y₀ : H}
    {y_d : ℝ → H} {u_d : ContControl m T} {y p : EvolutionSpace S.embed 0 T} {u : ContControl m T}
    (hy : S.IsContStateSolution hT y₀ u y) :
    S.contLagrangian hT y₀ y_d u_d y p u = S.contCostFunctional hT y_d u_d y u := by
  have hint : (∫ t in Ioo 0 T, S.a (value y t) (value p t)) +
      (∫ t in Ioo 0 T, timeDeriv y t (value p t)) =
      ∫ t in Ioo 0 T, S.controlForm (u t) (value p t) := by
    rw [← integral_add (S.integrableOn_a_value_value y p)
      (EvolutionSpace.integrableOn_timeDeriv_value y p)]
    refine integral_congr_ae ?_; filter_upwards [hy.2] with t ht; linarith [ht (value p t)]
  exact (S.contLagrangian_def hT y₀ y_d u_d y p u).trans (lagrangian_state_alg hy.1 hint)

private lemma toContinuousMap_mem_closure_range {T : ℝ} (hT : 0 < T)
    (z : EvolutionSpace S.embed 0 T) (t₀ : Icc (0 : ℝ) T) :
    EvolutionSpace.toContinuousMap hT z t₀ ∈ closure (Set.range S.embed) := by
  let f := EvolutionSpace.toContinuousMap hT z
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := t₀)) ε hε
  let a := max (0 : ℝ) ((t₀ : ℝ) - δ / 2); let b := min T ((t₀ : ℝ) + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hT, by linarith [t₀.2.2]⟩, ⟨by linarith [t₀.2.1], by linarith⟩⟩
  have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hpos : 0 < (volume.restrict (Ioo 0 T)) (Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hnull :
      (volume.restrict (Ioo 0 T)) {t | S.embed (value z t) ≠ f (projIcc 0 T hT.le t)} = 0 :=
    ae_iff.mp (EvolutionSpace.value_ae_eq_toContinuousMap hT z)
  obtain ⟨t, htI, hteq⟩ : ∃ t ∈ Ioo a b, S.embed (value z t) = f (projIcc 0 T hT.le t) := by
    by_contra hemp; push Not at hemp
    exact hpos.ne' (measure_mono_null (fun t ht ↦ hemp t ht) hnull)
  refine ⟨S.embed (value z t), ⟨value z t, rfl⟩, ?_⟩; rw [hteq, dist_comm]; refine hball ?_
  rw [Subtype.dist_eq, projIcc_of_mem hT.le (Ioo_subset_Icc_self (hsub htI)), Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_max_right (0 : ℝ) ((t₀ : ℝ) - δ / 2)).trans_lt htI.1],
    by linarith [htI.2.trans_le (min_le_right T ((t₀ : ℝ) + δ / 2))]⟩

private lemma terminal_inner_eq_obs_of_adjB {T : ℝ} (hT : 0 < T) (σ₂_val : ℝ)
    (y_d : ℝ → H) (y p z : EvolutionSpace S.embed 0 T)
    (hadjB : ∀ φ : Y, ⟪S.embed φ, EvolutionSpace.toContinuousMap hT p ⟨T, hT.le, le_rfl⟩⟫_ℝ =
      σ₂_val * ⟪S.obsH (y_d T - EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩),
        S.obs φ⟫_ℝ) :
    ⟪EvolutionSpace.toContinuousMap hT z ⟨T, hT.le, le_rfl⟩,
        EvolutionSpace.toContinuousMap hT p ⟨T, hT.le, le_rfl⟩⟫_ℝ =
      σ₂_val * ⟪S.obsH (y_d T - EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩),
        S.obsH (EvolutionSpace.toContinuousMap hT z ⟨T, hT.le, le_rfl⟩)⟫_ℝ := by
  let pT := EvolutionSpace.toContinuousMap hT p ⟨T, hT.le, le_rfl⟩
  let yT := EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩
  have hclosed : IsClosed {h : H | ⟪h, pT⟫_ℝ = σ₂_val * ⟪S.obsH (y_d T - yT), S.obsH h⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const)
      (continuous_const.mul (continuous_const.inner S.obsH.continuous))
  have hsub :
      Set.range S.embed ⊆ {h : H | ⟪h, pT⟫_ℝ = σ₂_val * ⟪S.obsH (y_d T - yT), S.obsH h⟫_ℝ} := by
    rintro h ⟨φ, rfl⟩; simpa [pT, yT, S.hobs_eq] using hadjB φ
  exact closure_minimal hsub hclosed (S.toContinuousMap_mem_closure_range hT z ⟨T, hT.le, le_rfl⟩)

private lemma contStateSolution_sub {T : ℝ} (hT : 0 < T) {y₀ : H} {u u' : ContControl m T}
    {y y' : EvolutionSpace S.embed 0 T}
    (hy : S.IsContStateSolution hT y₀ u y) (hy' : S.IsContStateSolution hT y₀ u' y') :
    EvolutionSpace.toContinuousMap hT (y' - y) ⟨0, le_rfl, hT.le⟩ = 0 ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
        timeDeriv (y' - y) t φ + S.a (value (y' - y) t) φ = S.controlForm ((u' - u) t) φ := by
  have hz0 : EvolutionSpace.toContinuousMap hT (y' - y) ⟨0, le_rfl, hT.le⟩ = 0 :=
    ((congr_arg (fun f : C(Icc (0 : ℝ) T, H) ↦ f ⟨0, le_rfl, hT.le⟩)
      ((EvolutionSpace.toContinuousMap hT).map_sub y' y)).trans
      (ContinuousMap.sub_apply _ _ _)).trans (congr_arg₂ Sub.sub hy'.1 hy.1 |>.trans (sub_self y₀))
  refine ⟨hz0, ?_⟩
  filter_upwards [hy'.2, hy.2, Lp.coeFn_sub (timeDeriv y') (timeDeriv y),
    Lp.coeFn_sub (value y') (value y), Lp.coeFn_sub u' u] with t ht1 ht2 htd hv hu φ
  have htd' : timeDeriv (y' - y) t φ = timeDeriv y' t φ - timeDeriv y t φ := by
    rw [EvolutionSpace.timeDeriv_sub, htd, Pi.sub_apply, sub_apply]
  have ha' : S.a (value (y' - y) t) φ = S.a (value y' t) φ - S.a (value y t) φ := by
    rw [EvolutionSpace.value_sub, hv, Pi.sub_apply, map_sub, sub_apply]
  have hb' : S.controlForm ((u' - u) t) φ = S.controlForm (u' t) φ - S.controlForm (u t) φ := by
    rw [hu, Pi.sub_apply, controlForm_def, controlForm_def, controlForm_def]
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  linarith [ht1 φ, ht2 φ]

omit [CompleteSpace H] in
private lemma eq_zero_of_integral_a_nonpos_of_delta_eq_zero (hδ : S.δ = 0) {T : ℝ}
    {z : EvolutionSpace S.embed 0 T}
    (hIa : (∫ t in Ioo 0 T, S.a (value z t) (value z t)) ≤ 0) : z = 0 := by
  have hnorm_int : ‖value z‖ ^ 2 = ∫ t in Ioo 0 T, ‖value z t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ real_inner_self_eq_norm_sq _)
  have hint_norm : IntegrableOn (fun t ↦ ‖value z t‖ ^ 2) (Ioo 0 T) :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (value z) (value z)).congr
      (Filter.Eventually.of_forall fun t ↦ real_inner_self_eq_norm_sq _)
  have hle : S.αe * ‖value z‖ ^ 2 ≤ ∫ t in Ioo 0 T, S.a (value z t) (value z t) := by
    rw [hnorm_int, ← integral_const_mul]
    refine integral_mono (hint_norm.const_mul S.αe) (S.integrableOn_a_value_value z z) fun t ↦ ?_
    have hg := S.ha_garding (value z t); rw [hδ, zero_mul, add_zero] at hg; exact hg
  have hv0 : value z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (hle.trans hIa) S.hα_pos) (sq_nonneg _)))
  exact EvolutionSpace.ext (hv0.trans EvolutionSpace.value_zero.symm)

/-- Uniqueness of continuous parabolic state solutions in the coercive case `δ = 0`. -/
theorem eq_of_isContStateSolution_of_delta_eq_zero (hδ : S.δ = 0) {T : ℝ} (hT : 0 < T)
    {y₀ : H} {u : ContControl m T} {y₁ y₂ : EvolutionSpace S.embed 0 T}
    (hy₁ : S.IsContStateSolution hT y₀ u y₁) (hy₂ : S.IsContStateSolution hT y₀ u y₂) :
    y₁ = y₂ := by
  obtain ⟨hz0, hz_pde⟩ := S.contStateSolution_sub hT hy₁ hy₂
  have htd : (∫ t in Ioo 0 T, timeDeriv (y₂ - y₁) t (value (y₂ - y₁) t)) =
      -(∫ t in Ioo 0 T, S.a (value (y₂ - y₁) t) (value (y₂ - y₁) t)) := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [hz_pde, sub_self u ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2
      (volume.restrict (Ioo 0 T))] with t ht hu0
    have h0 : S.controlForm ((u - u) t) (value (y₂ - y₁) t) = 0 := by
      rw [hu0, Pi.zero_apply, controlForm_def]; simp
    linarith [ht (value (y₂ - y₁) t)]
  have hIa := ia_nonpos_of_init_zero
    (EvolutionSpace.norm_sq_sub_norm_sq_eq_integral hT (y₂ - y₁) ⟨0, le_rfl, hT.le⟩
      ⟨T, hT.le, le_rfl⟩) (intervalIntegral_zero_eq_Ioo hT) hz0 htd
  exact (sub_eq_zero.mp (S.eq_zero_of_integral_a_nonpos_of_delta_eq_zero hδ hIa)).symm

/-- Uniqueness of time-weighted continuous adjoint solutions in the coercive case `δ = 0`. -/
theorem eq_of_isWeightedContAdjointSolution_of_delta_eq_zero (hδ : S.δ = 0) {σ₁_fn : ℝ → ℝ}
    {σ₂_val : ℝ} {T : ℝ} (hT : 0 < T) {y_d : ℝ → H} {y p₁ p₂ : EvolutionSpace S.embed 0 T}
    (hp₁ : S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p₁)
    (hp₂ : S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p₂) : p₁ = p₂ := by
  have htd : (∫ t in Ioo 0 T, timeDeriv (p₂ - p₁) t (value (p₂ - p₁) t)) =
      ∫ t in Ioo 0 T, S.a (value (p₂ - p₁) t) (value (p₂ - p₁) t) := by
    refine integral_congr_ae ?_
    filter_upwards [hp₂.1, hp₁.1, Lp.coeFn_sub (timeDeriv p₂) (timeDeriv p₁),
      Lp.coeFn_sub (value p₂) (value p₁)] with t ht2 ht1 htd_sub hv_sub
    have htd' : ∀ φ : Y, timeDeriv (p₂ - p₁) t φ = timeDeriv p₂ t φ - timeDeriv p₁ t φ := fun φ ↦ by
      rw [EvolutionSpace.timeDeriv_sub, htd_sub, Pi.sub_apply, sub_apply]
    have ha' : ∀ φ : Y, S.a φ (value (p₂ - p₁) t) =
        S.a φ (value p₂ t) - S.a φ (value p₁ t) := fun φ ↦ by
      rw [EvolutionSpace.value_sub, hv_sub, Pi.sub_apply, map_sub]
    linarith [htd' (value (p₂ - p₁) t), ha' (value (p₂ - p₁) t), ht2 (value (p₂ - p₁) t),
      ht1 (value (p₂ - p₁) t)]
  have hwT_sub := (congr_arg (fun f : C(Icc (0 : ℝ) T, H) ↦ f ⟨T, hT.le, le_rfl⟩)
    ((EvolutionSpace.toContinuousMap hT).map_sub p₂ p₁)).trans (ContinuousMap.sub_apply _ _ _)
  have hwT_orth : ∀ φ : Y,
      ⟪S.embed φ, EvolutionSpace.toContinuousMap hT (p₂ - p₁) ⟨T, hT.le, le_rfl⟩⟫_ℝ =
      (0 : ℝ) * ⟪S.obsH (y_d T - EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩),
        S.obs φ⟫_ℝ := fun φ ↦ inner_sub_eq_zero_mul hwT_sub (hp₂.2 φ) (hp₁.2 φ)
  have hwT := eq_zero_of_inner_self_eq_zero_mul
    (S.terminal_inner_eq_obs_of_adjB hT 0 y_d y (p₂ - p₁) (p₂ - p₁) hwT_orth)
  have hIa := ia_nonpos_of_term_zero
    (EvolutionSpace.norm_sq_sub_norm_sq_eq_integral hT (p₂ - p₁) ⟨0, le_rfl, hT.le⟩
      ⟨T, hT.le, le_rfl⟩) (intervalIntegral_zero_eq_Ioo hT) hwT htd
  exact (sub_eq_zero.mp (S.eq_zero_of_integral_a_nonpos_of_delta_eq_zero hδ hIa)).symm

/-- Uniqueness of continuous adjoint solutions in the coercive case `δ = 0`. -/
theorem eq_of_isContAdjointSolution_of_delta_eq_zero (hδ : S.δ = 0) {T : ℝ} (hT : 0 < T)
    {y_d : ℝ → H} {y p₁ p₂ : EvolutionSpace S.embed 0 T}
    (hp₁ : S.IsContAdjointSolution hT y_d y p₁) (hp₂ : S.IsContAdjointSolution hT y_d y p₂) :
    p₁ = p₂ := by exact S.eq_of_isWeightedContAdjointSolution_of_delta_eq_zero hδ hT hp₁ hp₂

omit [CompleteSpace H] in
private lemma ht_from_adjB {σ₂_val : ℝ} {yT zT pT dT : H}
    (ht0 : ⟪zT, pT⟫_ℝ = σ₂_val * ⟪S.obsH (dT - yT), S.obsH zT⟫_ℝ) :
    ⟪zT, pT⟫_ℝ = -(σ₂_val * ⟪S.obsH (yT - dT), S.obsH zT⟫_ℝ) := by
  have hneg : S.obsH (dT - yT) = -S.obsH (yT - dT) := by rw [← map_neg]; congr 1; abel
  rw [ht0, hneg, inner_neg_left, mul_neg]

/-- Continuous integration-by-parts dual identity relating the linear variation of the state
objective to `-(B_e^\star p, h)_{U_e}`. -/
theorem integral_obsH_eq_controlInner_of_eq {σ₁_fn : ℝ → ℝ} {σ₂_val : ℝ} {T : ℝ} (hT : 0 < T)
    (hσ₁ : Continuous σ₁_fn) {y_d : ℝ → H} (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T)))
    {y p z : EvolutionSpace S.embed 0 T} {h : ContControl m T}
    (hz0 : EvolutionSpace.toContinuousMap hT z ⟨0, le_rfl, hT.le⟩ = 0)
    (hz_pde : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
      timeDeriv z t φ + S.a (value z t) φ = S.controlForm (h t) φ)
    (hp_adj : S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p) :
    (∫ t in Ioo 0 T, σ₁_fn t *
        ⟪S.obsH (S.embed (value y t) - y_d t), S.obsH (S.embed (value z t))⟫_ℝ) +
      σ₂_val * ⟪S.obsH (EvolutionSpace.toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ - y_d T),
        S.obsH (EvolutionSpace.toContinuousMap hT z ⟨T, hT.le, le_rfl⟩)⟫_ℝ =
      -contControlInner T (S.contControlAdjoint T (value p)) h := by
  have hibp := hibp_from_integral_sub
    (EvolutionSpace.integral_timeDeriv_value_eq_sub hT z p ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩)
    hz0 (intervalIntegral_zero_eq_Ioo hT) (intervalIntegral_zero_eq_Ioo hT)
  have ht := S.ht_from_adjB (S.terminal_inner_eq_obs_of_adjB hT σ₂_val y_d y p z hp_adj.2)
  have hi_obs : IntegrableOn (fun t ↦ σ₁_fn t *
      ⟪S.obsH (S.embed (value y t) - y_d t), S.obsH (S.embed (value z t))⟫_ℝ) (Ioo 0 T) := by
    refine (integrableOn_continuous_mul_inner hσ₁ (S.memLp_obsH_state_err hy_d y)
      (Lp.memLp (S.obs.compLp (value z)))).congr ?_
    filter_upwards [S.obs.coeFn_compLp (value z)] with t htz
    rw [htz, S.hobs_eq, ContinuousLinearMap.comp_apply]
  have hsum_td : (∫ t in Ioo 0 T, timeDeriv z t (value p t)) +
      (∫ t in Ioo 0 T, timeDeriv p t (value z t)) =
      (∫ t in Ioo 0 T, S.controlForm (h t) (value p t)) + ∫ t in Ioo 0 T, σ₁_fn t *
        ⟪S.obsH (S.embed (value y t) - y_d t), S.obsH (S.embed (value z t))⟫_ℝ := by
    rw [← integral_add (EvolutionSpace.integrableOn_timeDeriv_value z p)
        (EvolutionSpace.integrableOn_timeDeriv_value p z),
      ← integral_add (S.integrableOn_controlForm_value h p) hi_obs]
    refine integral_congr_ae ?_; filter_upwards [hz_pde, hp_adj.1] with t hzt hpt
    have hneg : ⟪S.obsH (y_d t - S.embed (value y t)), S.obs (value z t)⟫_ℝ =
        -⟪S.obsH (S.embed (value y t) - y_d t), S.obsH (S.embed (value z t))⟫_ℝ := by
      rw [show y_d t - S.embed (value y t) = -(S.embed (value y t) - y_d t) by abel,
        map_neg, inner_neg_left, S.hobs_eq, ContinuousLinearMap.comp_apply]
    have hpt' := hpt (value z t); rw [hneg, mul_neg] at hpt'
    linarith [hzt (value p t), hpt']
  exact ibp_dual_alg hibp ht hsum_td (S.contControlInner_adjoint T (value p) h)

omit [CompleteSpace H] in
private lemma obsH_term_quad (σ₂_val : ℝ) (yT' yT zT dT : H) (hzT : zT = yT' - yT) :
    (σ₂_val / 2) * ‖S.obsH (yT' - dT)‖ ^ 2 - (σ₂_val / 2) * ‖S.obsH (yT - dT)‖ ^ 2 =
      σ₂_val * ⟪S.obsH (yT - dT), S.obsH zT⟫_ℝ + (σ₂_val / 2) * ‖S.obsH zT‖ ^ 2 := by
  rw [show S.obsH (yT' - dT) = S.obsH (yT - dT) + S.obsH zT by
    rw [hzT, ← map_add]; congr 1; abel, norm_add_sq_real]; ring

/-- Quadratic expansion of `weightedContCost` between `(y', u')` and `(y, u)`. -/
theorem weightedContCost_sub_eq_of_eq {σ₁_fn : ℝ → ℝ} {σ₂_val : ℝ} {lam_fn : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hσ₁ : Continuous σ₁_fn) (hlam : Continuous lam_fn) {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u u' : ContControl m T}
    {y y' p : EvolutionSpace S.embed 0 T}
    (hz0 : EvolutionSpace.toContinuousMap hT (y' - y) ⟨0, le_rfl, hT.le⟩ = 0)
    (hz_pde : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
      timeDeriv (y' - y) t φ + S.a (value (y' - y) t) φ = S.controlForm ((u' - u) t) φ)
    (hp_adj : S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p) :
    S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y' u' -
        S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u =
      (∫ t in Ioo 0 T, (lam_fn t * ⟪u t - u_d t, u' t - u t⟫_ℝ -
          S.controlForm (u' t - u t) (value p t))) +
        ((1 / 2 : ℝ) * (∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (value (y' - y) t))‖ ^ 2) +
          (σ₂_val / 2) *
            ‖S.obsH (EvolutionSpace.toContinuousMap hT (y' - y) ⟨T, hT.le, le_rfl⟩)‖ ^ 2 +
          (1 / 2 : ℝ) * (∫ t in Ioo 0 T, lam_fn t * ‖u' t - u t‖ ^ 2)) := by
  have hdual := S.integral_obsH_eq_controlInner_of_eq hT hσ₁ hy_d (y := y) (p := p)
    (z := y' - y) (h := u' - u) hz0 hz_pde hp_adj
  have hz_obs : MemLp (fun t ↦ S.obsH (S.embed (value (y' - y) t))) 2 (volume.restrict (Ioo 0 T)) :=
    (Lp.memLp (S.obs.compLp (value (y' - y)))).ae_eq <| by
      filter_upwards [S.obs.coeFn_compLp (value (y' - y))] with t ht
      rw [ht, S.hobs_eq, ContinuousLinearMap.comp_apply]
  have hobs_int := integral_mul_norm_sq_sub hσ₁ (S.memLp_obsH_state_err hy_d y')
    (S.memLp_obsH_state_err hy_d y) hz_obs (by
      filter_upwards [Lp.coeFn_sub (value y') (value y)] with t ht
      rw [← map_add]; congr 1; rw [EvolutionSpace.value_sub, ht, Pi.sub_apply, map_sub]; abel)
  have hu_err : ∀ v w : ContControl m T, MemLp (fun t ↦ v t - w t) 2 (volume.restrict (Ioo 0 T)) :=
    fun v w ↦ (Lp.memLp (v - w)).ae_eq <| by
      filter_upwards [Lp.coeFn_sub v w] with t ht; rw [ht]; rfl
  have hctrl_int := integral_mul_norm_sq_sub hlam (hu_err u' u_d) (hu_err u u_d) (hu_err u' u)
    (Filter.Eventually.of_forall fun t ↦ by abel)
  have hzT := (congr_arg (fun f : C(Icc (0 : ℝ) T, H) ↦ f ⟨T, hT.le, le_rfl⟩)
    ((EvolutionSpace.toContinuousMap hT).map_sub y' y)).trans (ContinuousMap.sub_apply _ _ _)
  have hvi_split : (∫ t in Ioo 0 T, (lam_fn t * ⟪u t - u_d t, u' t - u t⟫_ℝ -
      S.controlForm (u' t - u t) (value p t))) =
      (∫ t in Ioo 0 T, lam_fn t * ⟪u t - u_d t, u' t - u t⟫_ℝ) -
        contControlInner T (S.contControlAdjoint T (value p)) (u' - u) := by
    have hi2 : IntegrableOn (fun t ↦ S.controlForm (u' t - u t) (value p t)) (Ioo 0 T) :=
      (S.integrableOn_controlForm_value (u' - u) p).congr <| by
        filter_upwards [Lp.coeFn_sub u' u] with t ht; rw [ht, Pi.sub_apply]
    rw [integral_sub (integrableOn_continuous_mul_inner hlam (hu_err u u_d) (hu_err u' u)) hi2,
      S.contControlInner_adjoint T (value p) (u' - u)]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u' u] with t ht; rw [ht, Pi.sub_apply]
  have hterm_quad := S.obsH_term_quad σ₂_val _ _ _ (y_d T) hzT
  exact (congr_arg₂ Sub.sub (S.weightedContCost_def _ _ _ _ _ _ _ _)
    (S.weightedContCost_def _ _ _ _ _ _ _ _)).trans
    (weightedContCost_sub_alg hdual hobs_int hctrl_int hvi_split hterm_quad)

/-- **KKT sufficiency** for time-weighted continuous parabolic optimal control. -/
theorem weightedContCost_le_of_isWeightedContOptimalityTriple
    {σ₁_fn : ℝ → ℝ} {σ₂_val : ℝ} {lam_fn : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσ₁_cont : Continuous σ₁_fn) (hσ₁_nn : ∀ t ∈ Ioo 0 T, 0 ≤ σ₁_fn t) (hσ₂_nn : 0 ≤ σ₂_val)
    (hlam_cont : Continuous lam_fn) (hlam_nn : ∀ t ∈ Ioo 0 T, 0 ≤ lam_fn t)
    {U_ad : Set (ContControl m T)} {y₀ : H} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u u' : ContControl m T}
    {y y' p : EvolutionSpace S.embed 0 T}
    (hopt : S.IsWeightedContOptimalityTriple σ₁_fn σ₂_val lam_fn hT U_ad y₀ y_d u_d y p u)
    (hy' : S.IsContStateSolution hT y₀ u' y') (hu' : u' ∈ U_ad) :
    S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u ≤
      S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y' u' := by
  obtain ⟨hz0, hz_pde⟩ := S.contStateSolution_sub hT hopt.1 hy'
  have hexp := S.weightedContCost_sub_eq_of_eq hT hσ₁_cont hlam_cont hy_d (u_d := u_d)
    (u := u) (u' := u') (y := y) (y' := y') (p := p) hz0 hz_pde hopt.2.1
  exact cost_le_of_quad_alg hexp (hopt.2.2.2 u' hu')
    (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (hσ₁_nn t ht) (sq_nonneg _))
    (mul_nonneg (div_nonneg hσ₂_nn zero_le_two) (sq_nonneg _))
    (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (hlam_nn t ht) (sq_nonneg _))

/-- **KKT sufficiency** for `(P_e)` (`eq:OCPSystem`). -/
theorem contCostFunctional_le_of_isContOptimalityTriple {T : ℝ} (hT : 0 < T)
    {U_ad : Set (ContControl m T)} {y₀ : H} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u u' : ContControl m T}
    {y y' p : EvolutionSpace S.embed 0 T}
    (hopt : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y p u)
    (hy' : S.IsContStateSolution hT y₀ u' y') (hu' : u' ∈ U_ad) :
    S.contCostFunctional hT y_d u_d y u ≤ S.contCostFunctional hT y_d u_d y' u' := by
  rw [S.contCostFunctional_eq_weightedContCost, S.contCostFunctional_eq_weightedContCost]
  exact S.weightedContCost_le_of_isWeightedContOptimalityTriple hT continuous_const
    (fun _ _ ↦ S.hσ₁_nonneg) S.hσ₂_nonneg continuous_const (fun _ _ ↦ S.hlam_pos.le) hy_d
    ((S.isContOptimalityTriple_iff_weighted hT U_ad y₀ y_d u_d y p u).mp hopt) hy' hu'

private lemma isContStateSolution_add_smul_sub {T : ℝ} (hT : 0 < T) (θ : ℝ) {y₀ : H}
    {u ψ : ContControl m T} {y y_ψ : EvolutionSpace S.embed 0 T}
    (hy : S.IsContStateSolution hT y₀ u y) (hy_ψ : S.IsContStateSolution hT y₀ ψ y_ψ) :
    S.IsContStateSolution hT y₀ ((1 - θ) • u + θ • ψ) (y + θ • (y_ψ - y)) := by
  obtain ⟨hz0, hz_pde⟩ := S.contStateSolution_sub hT hy hy_ψ
  have hm := ((congr_arg (fun f : C(Icc (0 : ℝ) T, H) ↦ f ⟨0, le_rfl, hT.le⟩)
    ((EvolutionSpace.toContinuousMap hT).map_add y (θ • (y_ψ - y)))).trans
    (ContinuousMap.add_apply _ _ _)).trans
    (congr_arg (EvolutionSpace.toContinuousMap hT y ⟨0, le_rfl, hT.le⟩ + ·)
      ((congr_arg (fun f : C(Icc (0 : ℝ) T, H) ↦ f ⟨0, le_rfl, hT.le⟩)
        ((EvolutionSpace.toContinuousMap hT).map_smul θ (y_ψ - y))).trans
        (ContinuousMap.smul_apply _ _ _)))
  refine ⟨hm.trans (add_smul_zero_of_eq θ hy.1 hz0), ?_⟩
  clear hm hz0
  have htd0 : timeDeriv (y + θ • (y_ψ - y)) = timeDeriv y + θ • timeDeriv (y_ψ - y) :=
    (EvolutionSpace.timeDeriv_add _ _).trans
      (congr_arg (timeDeriv y + ·) (EvolutionSpace.timeDeriv_smul θ _))
  have hv0 : value (y + θ • (y_ψ - y)) = value y + θ • value (y_ψ - y) :=
    (EvolutionSpace.value_add _ _).trans
      (congr_arg (value y + ·) (EvolutionSpace.value_smul θ _))
  have hu_eq : (1 - θ) • u + θ • ψ = u + θ • (ψ - u) := affine_comb_eq_add_smul_sub θ u ψ
  have hclm : ∀ d1 d2 : StrongDual ℝ Y, ∀ φ : Y, (d1 + θ • d2) φ = d1 φ + θ * d2 φ :=
    fun d1 d2 φ ↦ by simp
  have ha_lin : ∀ v1 v2 φ : Y, S.a (v1 + θ • v2) φ = S.a v1 φ + θ * S.a v2 φ :=
    fun v1 v2 φ ↦ by simp
  have hb_lin : ∀ u1 u2 : EuclideanSpace ℝ (Fin m), ∀ φ : Y,
      S.controlForm (u1 + θ • u2) φ = S.controlForm u1 φ + θ * S.controlForm u2 φ :=
    fun u1 u2 φ ↦ by
      simp only [controlForm_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      exact congr_arg₂ Add.add rfl (Finset.sum_congr rfl fun i _ ↦ by ring)
  filter_upwards [hy.2, hz_pde, lp_add_smul_ae θ (timeDeriv y) (timeDeriv (y_ψ - y)),
    lp_add_smul_ae θ (value y) (value (y_ψ - y)), lp_add_smul_ae θ u (ψ - u)]
    with t ht_y ht_z htd_a hv_a hu_a φ
  have htd := (congr_arg (fun d : Lp (StrongDual ℝ Y) 2 _ ↦ d t φ) htd0).trans
    ((congr_arg (· φ) htd_a).trans (hclm _ _ φ))
  have ha := (congr_arg (fun v : Lp Y 2 _ ↦ S.a (v t) φ) hv0).trans
    ((congr_arg (fun x ↦ S.a x φ) hv_a).trans (ha_lin _ _ φ))
  have hb := (congr_arg (fun w : ContControl m T ↦ S.controlForm (w t) φ) hu_eq).trans
    ((congr_arg (fun x ↦ S.controlForm x φ) hu_a).trans (hb_lin _ _ φ))
  linarith [htd, ha, hb, ht_y φ, congr_arg (θ * ·) (ht_z φ)]

omit [CompleteSpace H] in
private lemma vi_affine_comb_scale {lam_fn : ℝ → ℝ} {T : ℝ} (θ : ℝ)
    (u_d u ψ : ContControl m T) (p : EvolutionSpace S.embed 0 T) :
    (∫ t in Ioo 0 T, (lam_fn t * ⟪u t - u_d t, ((1 - θ) • u + θ • ψ) t - u t⟫_ℝ -
        S.controlForm (((1 - θ) • u + θ • ψ) t - u t) (value p t))) =
      θ * ∫ t in Ioo 0 T,
        (lam_fn t * ⟪u t - u_d t, ψ t - u t⟫_ℝ - S.controlForm (ψ t - u t) (value p t)) := by
  have hl : ∀ c : ℝ, ∀ a b : EuclideanSpace ℝ (Fin m), ∀ pt : Y,
      c * ⟪a, θ • b⟫_ℝ - S.controlForm (θ • b) pt = θ * (c * ⟪a, b⟫_ℝ - S.controlForm b pt) :=
    fun c a b pt ↦ by rw [real_inner_smul_right, S.controlForm_smul_left]; ring
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [lp_affine_comb_sub_ae θ u ψ] with t ht
  exact (congr_arg (fun x ↦ lam_fn t * ⟪u t - u_d t, x⟫_ℝ - S.controlForm x (value p t))
    ht).trans (hl _ _ _ _)

omit [CompleteSpace H] in
private lemma obs_quad_smul_sub {σ₁_fn : ℝ → ℝ} {T : ℝ} (θ : ℝ)
    (y z : EvolutionSpace S.embed 0 T) :
    (∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (value ((y + θ • z) - y) t))‖ ^ 2) =
      θ ^ 2 * ∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (value z t))‖ ^ 2 := by
  have hq : ∀ c : ℝ, ∀ x : H, c * ‖S.obsH (θ • x)‖ ^ 2 = θ ^ 2 * (c * ‖S.obsH x‖ ^ 2) :=
    fun c x ↦ by rw [map_smul, norm_smul_sq_real]; ring
  have hv_eq : value ((y + θ • z) - y) = θ • value z :=
    (congr_arg value (add_sub_cancel_left y (θ • z))).trans (EvolutionSpace.value_smul θ z)
  refine (congr_arg (fun v : Lp Y 2 _ ↦
      ∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (v t))‖ ^ 2) hv_eq).trans ?_
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [lp_smul_ae θ (value z)] with t ht
  exact (congr_arg (fun x ↦ σ₁_fn t * ‖S.obsH (S.embed x)‖ ^ 2) ht).trans
    ((congr_arg (fun h ↦ σ₁_fn t * ‖S.obsH h‖ ^ 2) (S.embed.map_smul θ _)).trans (hq _ _))

private lemma term_quad_smul_sub (σ₂_val : ℝ) {T : ℝ} (hT : 0 < T) (θ : ℝ)
    (y z : EvolutionSpace S.embed 0 T) :
    (σ₂_val / 2) *
        ‖S.obsH (EvolutionSpace.toContinuousMap hT ((y + θ • z) - y) ⟨T, hT.le, le_rfl⟩)‖ ^ 2 =
      θ ^ 2 * ((σ₂_val / 2) *
        ‖S.obsH (EvolutionSpace.toContinuousMap hT z ⟨T, hT.le, le_rfl⟩)‖ ^ 2) := by
  have hq : ∀ c : ℝ, ∀ x : H, c * ‖S.obsH (θ • x)‖ ^ 2 = θ ^ 2 * (c * ‖S.obsH x‖ ^ 2) :=
    fun c x ↦ by rw [map_smul, norm_smul_sq_real]; ring
  have htr := ((congr_arg (fun w ↦ EvolutionSpace.toContinuousMap hT w ⟨T, hT.le, le_rfl⟩)
    (add_sub_cancel_left y (θ • z))).trans
    (congr_arg (fun f : C(Icc (0 : ℝ) T, H) ↦ f ⟨T, hT.le, le_rfl⟩)
      ((EvolutionSpace.toContinuousMap hT).map_smul θ z))).trans
    (ContinuousMap.smul_apply _ _ _)
  exact (congr_arg (fun x ↦ (σ₂_val / 2) * ‖S.obsH x‖ ^ 2) htr).trans (hq _ _)

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D] [CompleteSpace H] in
private lemma ctrl_quad_affine_comb_sub {lam_fn : ℝ → ℝ} {T : ℝ} (θ : ℝ)
    (u ψ : ContControl m T) :
    (∫ t in Ioo 0 T, lam_fn t * ‖((1 - θ) • u + θ • ψ) t - u t‖ ^ 2) =
      θ ^ 2 * ∫ t in Ioo 0 T, lam_fn t * ‖ψ t - u t‖ ^ 2 := by
  have hlu : ∀ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), c * ‖θ • x‖ ^ 2 = θ ^ 2 * (c * ‖x‖ ^ 2) :=
    fun c x ↦ by rw [norm_smul_sq_real]; ring
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [lp_affine_comb_sub_ae θ u ψ] with t ht
  exact (congr_arg (fun x ↦ lam_fn t * ‖x‖ ^ 2) ht).trans (hlu _ _)

/-- **KKT necessity** for time-weighted continuous parabolic optimal control. -/
theorem isWeightedContControlOptimal_of_isMinOn
    {σ₁_fn : ℝ → ℝ} {σ₂_val : ℝ} {lam_fn : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσ₁_cont : Continuous σ₁_fn) (hlam_cont : Continuous lam_fn) {U_ad : Set (ContControl m T)}
    (hconv : Convex ℝ U_ad) {y₀ : H} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u : ContControl m T}
    {y p : EvolutionSpace S.embed 0 T} (hu : u ∈ U_ad)
    (hy : S.IsContStateSolution hT y₀ u y)
    (hp : S.IsWeightedContAdjointSolution σ₁_fn σ₂_val hT y_d y p)
    (hex : ∀ ψ ∈ U_ad, ∃ y_ψ, S.IsContStateSolution hT y₀ ψ y_ψ)
    (hmin : ∀ u' ∈ U_ad, ∀ y', S.IsContStateSolution hT y₀ u' y' →
      S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u ≤
        S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y' u') :
    S.IsWeightedContControlOptimal lam_fn T U_ad u_d p u := by
  refine ⟨hu, fun ψ hψ ↦ ?_⟩
  obtain ⟨y_ψ, hy_ψ⟩ := hex ψ hψ
  refine nonneg_of_forall_Ioo_quad (q :=
      (1 / 2) * (∫ t in Ioo 0 T, σ₁_fn t * ‖S.obsH (S.embed (value (y_ψ - y) t))‖ ^ 2) +
        (σ₂_val / 2) *
          ‖S.obsH (EvolutionSpace.toContinuousMap hT (y_ψ - y) ⟨T, hT.le, le_rfl⟩)‖ ^ 2 +
        (1 / 2) * (∫ t in Ioo 0 T, lam_fn t * ‖ψ t - u t‖ ^ 2)) fun θ hθ ↦ ?_
  have hu_θ : (1 - θ) • u + θ • ψ ∈ U_ad :=
    hconv hu hψ (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
  have hy_θ := S.isContStateSolution_add_smul_sub hT θ hy hy_ψ
  obtain ⟨hz0, hz_pde⟩ := S.contStateSolution_sub hT hy hy_θ
  exact quad_scale_nonneg_alg (hmin _ hu_θ _ hy_θ)
    (S.weightedContCost_sub_eq_of_eq hT hσ₁_cont hlam_cont hy_d (u_d := u_d)
      (u := u) (u' := (1 - θ) • u + θ • ψ) (y := y) (y' := y + θ • (y_ψ - y)) (p := p)
      hz0 hz_pde hp)
    (S.vi_affine_comb_scale θ u_d u ψ p)
    (S.obs_quad_smul_sub θ y (y_ψ - y))
    (S.term_quad_smul_sub σ₂_val hT θ y (y_ψ - y))
    (ctrl_quad_affine_comb_sub θ u ψ)

/-- **KKT necessity** for `(P_e)` (`eq:OCPOptimalityInequality`). -/
theorem isContControlOptimal_of_isMinOn {T : ℝ} (hT : 0 < T) {U_ad : Set (ContControl m T)}
    (hconv : Convex ℝ U_ad) {y₀ : H} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u : ContControl m T}
    {y p : EvolutionSpace S.embed 0 T} (hu : u ∈ U_ad)
    (hy : S.IsContStateSolution hT y₀ u y) (hp : S.IsContAdjointSolution hT y_d y p)
    (hex : ∀ ψ ∈ U_ad, ∃ y_ψ, S.IsContStateSolution hT y₀ ψ y_ψ)
    (hmin : ∀ u' ∈ U_ad, ∀ y', S.IsContStateSolution hT y₀ u' y' →
      S.contCostFunctional hT y_d u_d y u ≤ S.contCostFunctional hT y_d u_d y' u') :
    S.IsContControlOptimal T U_ad u_d p u := by
  rw [← S.isWeightedContControlOptimal_const_iff]
  refine S.isWeightedContControlOptimal_of_isMinOn hT continuous_const continuous_const
    hconv hy_d hu hy hp hex fun u' hu' y' hy' ↦ ?_
  simpa only [← S.contCostFunctional_eq_weightedContCost] using hmin u' hu' y' hy'

/-- **First-order KKT necessity and sufficiency** for `(P_e)` (`eq:OCPSystem`). -/
theorem isContOptimalityTriple_iff_isMinOn {T : ℝ} (hT : 0 < T) {U_ad : Set (ContControl m T)}
    (hconv : Convex ℝ U_ad) {y₀ : H} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u : ContControl m T}
    {y p : EvolutionSpace S.embed 0 T}
    (hex : ∀ ψ ∈ U_ad, ∃ y_ψ, S.IsContStateSolution hT y₀ ψ y_ψ) :
    S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y p u ↔
      u ∈ U_ad ∧ S.IsContStateSolution hT y₀ u y ∧ S.IsContAdjointSolution hT y_d y p ∧
        ∀ u' ∈ U_ad, ∀ y', S.IsContStateSolution hT y₀ u' y' →
          S.contCostFunctional hT y_d u_d y u ≤ S.contCostFunctional hT y_d u_d y' u' := by
  refine ⟨fun hopt ↦ ⟨hopt.2.2.1, hopt.1, hopt.2.1, fun u' hu' y' hy' ↦
    S.contCostFunctional_le_of_isContOptimalityTriple hT hy_d hopt hy' hu'⟩, ?_⟩
  rintro ⟨hu, hy, hp, hmin⟩
  exact ⟨hy, hp, S.isContControlOptimal_of_isMinOn hT hconv hy_d hu hy hp hex hmin⟩

/-- Uniqueness of the optimal control in `(P_e)`: any two optimality triples have `u = u'`. -/
theorem contControl_eq_of_isContOptimalityTriple {T : ℝ} (hT : 0 < T)
    {U_ad : Set (ContControl m T)} {y₀ : H} {y_d : ℝ → H}
    (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T))) {u_d u u' : ContControl m T}
    {y y' p p' : EvolutionSpace S.embed 0 T}
    (hopt : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y p u)
    (hopt' : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y' p' u') : u = u' := by
  have h2 := S.contCostFunctional_le_of_isContOptimalityTriple hT hy_d hopt' hopt.1 hopt.2.2.1
  obtain ⟨hz0, hz_pde⟩ := S.contStateSolution_sub hT hopt.1 hopt'.1
  have hw := (S.isContOptimalityTriple_iff_weighted hT U_ad y₀ y_d u_d y p u).mp hopt
  have hexp := S.weightedContCost_sub_eq_of_eq (σ₁_fn := fun _ ↦ S.σ₁) (σ₂_val := S.σ₂)
    (lam_fn := fun _ ↦ S.lam) hT continuous_const continuous_const hy_d
    (u_d := u_d) (u := u) (u' := u') (y := y) (y' := y') (p := p) hz0 hz_pde hw.2.1
  rw [← S.contCostFunctional_eq_weightedContCost,
    ← S.contCostFunctional_eq_weightedContCost] at hexp
  have hint : (∫ t in Ioo 0 T, S.lam * ‖u' t - u t‖ ^ 2) = S.lam * ‖u' - u‖ ^ 2 := by
    rw [integral_const_mul, norm_sq_contControl_sub_eq_integral]
  have hle : S.lam * ‖u' - u‖ ^ 2 ≤ 0 :=
    lam_norm_sq_le_zero_alg h2 hexp
      (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ mul_nonneg S.hσ₁_nonneg (sq_nonneg _))
      (mul_nonneg (div_nonneg S.hσ₂_nonneg zero_le_two) (sq_nonneg _))
      (hw.2.2.2 u' hopt'.2.2.1) hint
  have hnorm : ‖u' - u‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle S.hlam_pos) (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

end FiniteHorizon

end ContinuousParabolicOcp

end Papers.arxiv_2111_00597
