module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.RetractionBounds
public import Papers.arxiv_2104_14957.TCgKrylov

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Superlinear Convergence of Riemannian Newton Trust-Region (Theorem 6)

This module formalizes **Theorem 6** (`\label{Th: local convergence}`, `Chapters/RNTR.tex`,
eq. (14)), proving local superlinear convergence of Algorithm 1 (`IsRTRSequence`) coupled with
the preconditioned truncated Conjugate Gradient solver (`tcgRun`, Algorithm 2) near a
nondegenerate local minimizer $v = (S^*, \eta^*) \in \mathcal{M}$ of
$f = -\hat{\mathcal{L}}_{\mathrm{pen}}$:
$$\|\mathrm{grad}\, \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^{t+1})\|_{\theta^{t+1}} \le
  c \|\mathrm{grad}\,
  \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t)\|_{\theta^t}^{\delta_{\mathrm{tCG}} + 1}.$$
It also proves the first- and second-order optimality bridges between `IsNondegenerateLocalMin`
and Hessian coercivity (`riemGradPenalized_eq_zero_of_isNondegenerateLocalMin`,
`exists_hessPos_of_isNondegenerateLocalMin`, `isLocalMinOn_of_grad_eq_zero_of_hess_pos`).
A concrete non-stationary $d = 1, K = 2, m = 2$ non-vacuity trajectory witnessing both
Theorem 5 and Theorem 6 (`rtr_nonvacuity_witness`) is provided in `RTRNonvacuity.lean`.
-/

public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### First- and Second-Order Conditions at a Nondegenerate Local Minimizer -/

section NondegenerateLocalMin

private lemma isLocalMin_ray_of_isLocalMinOn {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hSStar : IsReformulatedParam SStar)
    (ηStar : Fin (K - 1) → ℝ)
    (hloc : IsLocalMinOn
      (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2)
      {θ | IsReformulatedParam θ.1} (SStar, ηStar))
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hξS : IsTangentVec ξS)
    (ξη : Fin (K - 1) → ℝ) :
    IsLocalMin
      (fun t : ℝ ↦ -penalizedLogLik ρ β ζ Ψ x
        (expRetraction SStar ηStar (t • ξS) (t • ξη)).1
        (expRetraction SStar ηStar (t • ξS) (t • ξη)).2) 0 := by
  have hray : Tendsto (fun t : ℝ ↦ ((SStar, ηStar), (t • ξS, t • ξη)))
      (𝓝 0) (𝓝 ((SStar, ηStar), (0, 0))) := by
    have ht : Continuous (fun t : ℝ ↦ ((SStar, ηStar), (t • ξS, t • ξη))) :=
      continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk
        (continuous_id.smul continuous_const))
    have ht0 := ht.continuousAt (x := (0 : ℝ))
    simpa only [zero_smul] using ht0.tendsto
  have h0 : expRetraction SStar ηStar 0 0 = (SStar, ηStar) := expRetraction_zero SStar ηStar
  have hcont_ret : Tendsto (fun t : ℝ ↦ expRetraction SStar ηStar (t • ξS) (t • ξη))
      (𝓝 0) (𝓝 (SStar, ηStar)) := by
    rw [← h0]
    exact (contDiffAt_expRetraction
      (q := ((SStar, ηStar), (0, 0))) hSStar).continuousAt.tendsto.comp hray
  have htend : Tendsto (fun t : ℝ ↦ expRetraction SStar ηStar (t • ξS) (t • ξη))
      (𝓝 0) (𝓝[{θ | IsReformulatedParam θ.1}] (SStar, ηStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont_ret
      (Filter.Eventually.of_forall fun t ↦
        posDef_expRetraction hSStar ηStar (fun j ↦ (hξS j).smul t) (t • ξη))
  have h0' : expRetraction SStar ηStar ((0 : ℝ) • ξS) ((0 : ℝ) • ξη) = (SStar, ηStar) := by
    simpa only [zero_smul] using h0
  simpa only [IsLocalMin, IsMinFilter, h0'] using htend.eventually hloc

/-- Any nondegenerate local minimizer `(SStar, ηStar)` of `f = -penalizedLogLik` on the
manifold `IsReformulatedParam` is stationary: `riemGradPenalized ρ β ζ Ψ x SStar ηStar = 0`. -/
theorem riemGradPenalized_eq_zero_of_isNondegenerateLocalMin {d K m : ℕ} (hK : 1 ≤ K)
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {ηStar : Fin (K - 1) → ℝ}
    (hmin : IsNondegenerateLocalMin ρ β ζ Ψ x SStar ηStar) :
    riemGradPenalized ρ β ζ Ψ x SStar ηStar = 0 := by
  have hSStar : IsReformulatedParam SStar := hmin.1
  have hΨ_symm : Ψ.IsSymm := hΨ.isHermitian.eq
  let g := riemGradPenalized ρ β ζ Ψ x SStar ηStar
  let ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -g.1 l
  let ξη : Fin (K - 1) → ℝ := fun r ↦ -g.2 r
  have hξS : IsTangentVec ξS := fun j ↦
    (isTangentVec_riemGradPenalized ρ β ζ hΨ_symm x hSStar ηStar j).neg
  have hmin_ray := isLocalMin_ray_of_isLocalMinOn ρ β ζ Ψ x hSStar ηStar hmin.2.1 hξS ξη
  obtain ⟨φ', hφ'_all, hφ'_0, _⟩ :=
    exists_ray_deriv_and_second_deriv_at_zero hK ρ β ζ Ψ x hSStar ηStar hξS ξη
  have hzero := hmin_ray.hasDerivAt_eq_zero (hφ'_all 0)
  rw [hφ'_0] at hzero
  obtain ⟨hξ0, hη0⟩ := (riemInner_eq_zero_iff hSStar hξS ξη).mp hzero
  ext l a b
  · exact neg_eq_zero.mp (congrFun (congrFun (congrFun hξ0 l) a) b)
  · exact neg_eq_zero.mp (congrFun hη0 l)

/-- At any nondegenerate local minimizer `(SStar, ηStar)` of `f = -penalizedLogLik`, the negated
Riemannian Hessian quadratic form is uniformly positive definite on $T_{(S^*,\eta^*)}\mathcal{M}$.
-/
theorem exists_hessPos_of_isNondegenerateLocalMin {d K m : ℕ} (hK : 1 ≤ K)
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {ηStar : Fin (K - 1) → ℝ}
    (hmin : IsNondegenerateLocalMin ρ β ζ Ψ x SStar ηStar) :
    ∃ μH : ℝ, 0 < μH ∧
      ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
        IsTangentVec ξS →
        μH * riemNorm SStar ξS ξη ^ 2 ≤
          let h := riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη
          riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη := by
  have hSStar : IsReformulatedParam SStar := hmin.1
  have hΨ_symm : Ψ.IsSymm := hΨ.isHermitian.eq
  have hhess_nonneg : ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (ξη : Fin (K - 1) → ℝ), IsTangentVec ξS →
      0 ≤ let h := riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη
        riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη := by
    intro ξS ξη hξS
    have hmin_ray := isLocalMin_ray_of_isLocalMinOn ρ β ζ Ψ x hSStar ηStar hmin.2.1 hξS ξη
    obtain ⟨φ', hφ'_all, hφ'_0, hφ''_0⟩ :=
      exists_ray_deriv_and_second_deriv_at_zero hK ρ β ζ Ψ x hSStar ηStar hξS ξη
    have hφ'0_eq : φ' 0 = 0 := hmin_ray.hasDerivAt_eq_zero (hφ'_all 0)
    by_contra hneg
    have hc2_neg : (let h := riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη
        riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) < 0 := not_le.mp hneg
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin_ray
    obtain ⟨δ, hδ_pos, hδ_min⟩ := hmin_ray
    have htend : Tendsto (slope φ' 0) (𝓝[≠] 0) (𝓝 _) :=
      hasDerivAt_iff_tendsto_slope.mp hφ''_0
    have hev_neg : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope φ' 0 s < 0 :=
      (tendsto_order.1 htend).2 0 hc2_neg
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
    obtain ⟨δ₁, hδ₁_pos, hδ₁_neg⟩ := hev_neg
    set t : ℝ := min δ δ₁ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ_pos hδ₁_pos)
    have ht_lt_δ : |t - 0| < δ := by
      rw [sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ_pos hδ₁_pos)) (min_le_left _ _)
    have hle_t := hδ_min ht_lt_δ
    have hcont : ContinuousOn
        (fun s : ℝ ↦ -penalizedLogLik ρ β ζ Ψ x
          (expRetraction SStar ηStar (s • ξS) (s • ξη)).1
          (expRetraction SStar ηStar (s • ξS) (s • ξη)).2) (Set.Icc 0 t) :=
      fun s _ ↦ (hφ'_all s).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt
          (fun r : ℝ ↦ -penalizedLogLik ρ β ζ Ψ x
            (expRetraction SStar ηStar (r • ξS) (r • ξη)).1
            (expRetraction SStar ηStar (r • ξS) (r • ξη)).2) (φ' s) s :=
      fun s _ ↦ hφ'_all s
    obtain ⟨s, hs_mem, hs_slope⟩ := exists_hasDerivAt_eq_slope _ φ' ht_pos hcont hderiv
    have hs_nonneg : 0 ≤ φ' s := by
      rw [hs_slope]
      exact div_nonneg (sub_nonneg.mpr hle_t) (sub_pos.mpr ht_pos).le
    have hs_ball : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_mem.1]
      exact lt_of_lt_of_le hs_mem.2
        (le_trans (half_le_self (lt_min hδ_pos hδ₁_pos).le) (min_le_right _ _))
    have hneg_s := hδ₁_neg hs_ball hs_mem.1.ne'
    rw [slope_def_field, hφ'0_eq, sub_zero, sub_zero, div_lt_iff₀ hs_mem.1, zero_mul] at hneg_s
    linarith
  let V := RiemTangent hSStar
  let H_star := riemHessNegOp hK β ζ Ψ hΨ_symm x hSStar ηStar
  have hH_nn : ∀ u : V, 0 ≤ @inner ℝ V _ u (H_star u) := by
    intro u
    rw [← riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hSStar ηStar u u, riemTangent_inner_eq,
      riemHessNegOp_val]
    exact hhess_nonneg u.val.1 u.val.2 u.htan
  have hH_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (H_star u) := by
    intro u hu
    refine lt_of_le_of_ne (hH_nn u) ?_
    intro heq
    set v : V := H_star u
    have hv0 : v = 0 := by
      by_contra hv_ne
      set a : ℝ := @inner ℝ V _ v v
      have ha_pos : 0 < a := real_inner_self_pos.mpr hv_ne
      set c : ℝ := @inner ℝ V _ v (H_star v)
      have hc_nn : 0 ≤ c := hH_nn v
      set t : ℝ := -a / (c + 1)
      have hquad := hH_nn (u + t • v)
      have hVu : @inner ℝ V _ v (H_star u) = a := rfl
      have huV : @inner ℝ V _ u (H_star v) = a := by
        rw [← riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hSStar ηStar u v]
      have hexp : @inner ℝ V _ (u + t • v) (H_star (u + t • v)) =
          @inner ℝ V _ u (H_star u) + 2 * t * a + t ^ 2 * c := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        rw [huV, hVu]
        dsimp only [c]
        ring
      rw [hexp, ← heq, zero_add] at hquad
      have hcalc : 2 * t * a + t ^ 2 * c = -(a ^ 2 / (c + 1) ^ 2) * (c + 2) := by
        dsimp only [t]; field_simp [(by positivity : c + 1 ≠ 0)]; ring
      rw [hcalc] at hquad
      have hstrict : 0 < (a ^ 2 / (c + 1) ^ 2) * (c + 2) := by positivity
      linarith
    have hhess0 : riemHessPenalized β ζ Ψ x SStar ηStar u.val.1 u.val.2 = 0 := by
      have hv_val : (H_star u).val = 0 := by
        change v.val = 0; rw [hv0, riemTangent_zero_val]
      change (riemHessNegOp hK β ζ Ψ hΨ_symm x hSStar ηStar u).val = 0 at hv_val
      rw [riemHessNegOp_val] at hv_val
      ext l a b
      · exact neg_eq_zero.mp (congrFun (congrFun (congrFun (congrArg Prod.fst hv_val) l) a) b)
      · exact neg_eq_zero.mp (congrFun (congrArg Prod.snd hv_val) l)
    obtain ⟨h1, h2⟩ := hmin.2.2 u.val.1 u.val.2 u.htan hhess0
    exact hu (RiemTangent.ext (Prod.ext h1 h2))
  have hdim_pos : 0 < Module.finrank ℝ V := by
    rw [finrank_riemTangent hSStar]
    exact finrank_tangentSubmodule_pos hK
  have : Nontrivial V := Module.finrank_pos_iff.mp hdim_pos
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : V)
  have hsphere_ne : (Metric.sphere (0 : V) 1).Nonempty := by
    refine ⟨‖u₀‖⁻¹ • u₀, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  let qf : V → ℝ := fun u ↦ @inner ℝ V _ u (H_star u)
  have hqf_cont : Continuous qf := continuous_id.inner H_star.toContinuousLinearMap.continuous
  obtain ⟨u_min, hu_mem, hu_min⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn hsphere_ne hqf_cont.continuousOn
  have hu_norm : ‖u_min‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
  have hu_ne : u_min ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  refine ⟨qf u_min, hH_pos u_min hu_ne, fun ξS ξη hξS ↦ ?_⟩
  let u : V := ⟨(ξS, ξη), hξS⟩
  have hscale : qf u_min * ‖u‖ ^ 2 ≤ qf u := by
    by_cases hu0 : u = 0
    · simp [hu0, qf]
    · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let w : V := ‖u‖⁻¹ • u
      have hw_mem : w ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hunorm_pos.le), inv_mul_cancel₀ hunorm_pos.ne']
      have hw_ge : qf u_min ≤ qf w := hu_min hw_mem
      have hqf_w : qf w = (‖u‖ ^ 2)⁻¹ * qf u := by
        simp only [qf, w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      rw [hqf_w, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hunorm_pos)] at hw_ge
      exact hw_ge
  rw [riemTangent_norm_eq] at hscale
  have hqf_u : qf u =
      let h := riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη
      riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη := by
    dsimp only [qf]
    rw [← riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hSStar ηStar u u, riemTangent_inner_eq,
      riemHessNegOp_val]
  rwa [← hqf_u]

private lemma isReformulatedParam_convex_comb {d K : ℕ}
    {S₀ S₁ : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS₀ : IsReformulatedParam S₀) (hS₁ : IsReformulatedParam S₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsReformulatedParam (S₀ + t • (S₁ - S₀)) := by
  intro j
  have heq : (S₀ + t • (S₁ - S₀)) j = (1 - t) • S₀ j + t • S₁ j := by
    ext a b; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [heq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, star_trivial,
      smul_eq_mul]
    rw [(hS₀ j).isHermitian.isSymm.apply a b, (hS₁ j).isHermitian.isSymm.apply a b]
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h0 := (Matrix.posDef_iff_dotProduct_mulVec.mp (hS₀ j)).2 hz
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp (hS₁ j)).2 hz
    simp only [star_trivial] at h0 h1
    by_cases ht_eq : t = 1
    · subst ht_eq; linarith
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq
      have ha_pos : 0 < (1 - t) * (z ⬝ᵥ S₀ j *ᵥ z) := mul_pos (sub_pos.mpr ht_lt1) h0
      have hb_nn : 0 ≤ t * (z ⬝ᵥ S₁ j *ᵥ z) := mul_nonneg ht0 h1.le
      linarith

private abbrev ParamSpace (d K : ℕ) :=
  (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)

/-- Sufficient second-order optimality on the reformulated manifold: any stationary point
`(SStar, ηStar)` with uniformly positive-definite `-riemHessPenalized` is a local minimizer of
`f = -penalizedLogLik` on `{θ | IsReformulatedParam θ.1}`. -/
theorem isLocalMinOn_of_grad_eq_zero_of_hess_pos {d K m : ℕ} (hK : 1 ≤ K)
    {ρ β ζ : ℝ} (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hSStar : IsReformulatedParam SStar)
    (ηStar : Fin (K - 1) → ℝ)
    (hstat : riemGradPenalized ρ β ζ Ψ x SStar ηStar = 0)
    {μH : ℝ} (hμH : 0 < μH)
    (hpos : ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
      IsTangentVec ξS →
      μH * riemNorm SStar ξS ξη ^ 2 ≤
        let h := riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη
        riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) :
    IsLocalMinOn
      (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2)
      {θ | IsReformulatedParam θ.1} (SStar, ηStar) := by
  have : NeZero K := ⟨by omega⟩
  let f : ParamSpace d K → ℝ := fun θ ↦ -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2
  let G : ParamSpace d K → ParamSpace d K := fun θ ↦ -riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
  obtain ⟨_, _, _, r₀, c_n, C_n, _, _, hr₀_pos, hcn_pos, hCn_pos, _, _, hnbhd⟩ :=
    local_neighborhood_strong_convexity hK β ζ Ψ x hSStar ηStar hμH hpos
  have hnorm_eqv : ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
      IsTangentVec ξS →
        c_n * ‖(ξS, ξη)‖ ≤ riemNorm SStar ξS ξη ∧ riemNorm SStar ξS ξη ≤ C_n * ‖(ξS, ξη)‖ :=
    fun ξS ξη hξS ↦
      (hnbhd (SStar, ηStar) hSStar (Metric.mem_closedBall_self hr₀_pos.le)).2.1 ξS ξη hξS
  let emb : RiemTangent hSStar →L[ℝ] ParamSpace d K :=
    ({ toFun := fun u ↦ u.val
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : RiemTangent hSStar →ₗ[ℝ] ParamSpace d K).mkContinuous
      (1 / c_n) fun u ↦ by
        have h1 := (hnorm_eqv u.val.1 u.val.2 u.htan).1
        rw [← riemTangent_norm_eq u] at h1
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀' hcn_pos).mpr h1
  let aff : RiemTangent hSStar → ParamSpace d K := fun u ↦ (SStar, ηStar) + emb u
  let fT : RiemTangent hSStar → ℝ := fun u ↦ f (aff u)
  have haff_cd : ContDiff ℝ 3 aff := contDiff_const.add emb.contDiff
  have hf_cd : ContDiffAt ℝ 3 f (SStar, ηStar) :=
    (contDiffAt_penalizedLogLik hK ρ β ζ Ψ x hSStar).neg
  have haff0 : aff (0 : RiemTangent hSStar) = (SStar, ηStar) := by
    dsimp only [aff]; rw [map_zero, add_zero]
  have hfT_cd : ContDiffAt ℝ 3 fT (0 : RiemTangent hSStar) := by
    have h1 : ContDiffAt ℝ 3 f (aff (0 : RiemTangent hSStar)) := by rwa [haff0]
    exact h1.comp (0 : RiemTangent hSStar) haff_cd.contDiffAt
  obtain ⟨U, hU_nhds, hU_cd⟩ := hfT_cd.contDiffOn (m := 3) (by decide) (by decide)
  rw [Metric.nhds_basis_ball.mem_iff] at hU_nhds
  obtain ⟨r_u, hru_pos, hru_sub⟩ := hU_nhds
  have hfT_ball_cd : ContDiffOn ℝ 3 fT (Metric.ball (0 : RiemTangent hSStar) r_u) :=
    hU_cd.mono hru_sub
  have hdfT_on : ContDiffOn ℝ 2 (fderiv ℝ fT) (Metric.ball (0 : RiemTangent hSStar) r_u) := by
    refine (hfT_ball_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn
      (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)).congr ?_
    intro p hp; exact (fderivWithin_of_isOpen Metric.isOpen_ball hp).symm
  have hdfT_cd : ContDiffAt ℝ 2 (fderiv ℝ fT) (0 : RiemTangent hSStar) :=
    hdfT_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hru_pos))
  obtain ⟨r_lip, M, hrlip_pos, hM_nn, hlip⟩ := local_c2_lipschitz hdfT_cd
  set rT : ℝ := min r_u (min r_lip (μH / (2 * (M + 1))))
  have hrT_pos : 0 < rT :=
    lt_min hru_pos (lt_min hrlip_pos (div_pos hμH (by positivity)))
  set r₁ : ℝ := rT / C_n
  have hr₁_pos : 0 < r₁ := div_pos hrT_pos hCn_pos
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (SStar, ηStar) hr₁_pos] with θ hθ_ball hθ_pd
  let v : ParamSpace d K := θ - (SStar, ηStar)
  have hv_tan : IsTangentVec v.1 :=
    fun j ↦ (hθ_pd j).isHermitian.isSymm.sub (hSStar j).isHermitian.isSymm
  let u : RiemTangent hSStar := ⟨v, hv_tan⟩
  have hv_norm_lt : ‖v‖ < r₁ := by simpa [v, dist_eq_norm] using Metric.mem_ball.mp hθ_ball
  have hu_norm_lt : ‖u‖ < rT := by
    have h1 := (hnorm_eqv v.1 v.2 hv_tan).2
    have h2 : ‖u‖ = riemNorm SStar v.1 v.2 := riemTangent_norm_eq u
    rw [h2]
    calc riemNorm SStar v.1 v.2 ≤ C_n * ‖v‖ := h1
      _ < C_n * r₁ := mul_lt_mul_of_pos_left hv_norm_lt hCn_pos
      _ = rT := mul_div_cancel₀ rT hCn_pos.ne'
  have hline_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • u ∈ Metric.ball (0 : RiemTangent hSStar) rT := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hu_norm_lt
  let g : ℝ → ℝ := fun t ↦ fT (t • u)
  let g₁ : ℝ → ℝ := fun t ↦ fderiv ℝ fT (t • u) u
  let g₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ fT) (t • u) u u
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • u) u t := fun t ↦ by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const u
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g₁ t) t := by
    intro t ht
    have hball_u := Metric.ball_subset_ball (min_le_left _ _) (hline_ball t ht)
    have hdiff : DifferentiableAt ℝ fT (t • u) :=
      (hfT_ball_cd.differentiableOn (by decide)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hball_u)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have hball_u := Metric.ball_subset_ball (min_le_left _ _) (hline_ball t ht)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ fT) (t • u) :=
      (hdfT_on.differentiableOn (by decide)).differentiableAt (Metric.isOpen_ball.mem_nhds hball_u)
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t
      (hdiff.hasFDerivAt.comp_hasDerivAt t (hline_deriv t))
  have haff_ray : ∀ t : ℝ, aff (t • u) = (SStar, ηStar) + t • v := fun t ↦ by
    dsimp only [aff]; rw [map_smul]; rfl
  have hagree : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g₁ t = riemInner ((SStar, ηStar) + t • v).1 (G ((SStar, ηStar) + t • v)).1 v.1
        (G ((SStar, ηStar) + t • v)).2 v.2 := by
    intro t ht
    have hpd_t : IsReformulatedParam ((SStar, ηStar) + t • v).1 :=
      isReformulatedParam_convex_comb hSStar hθ_pd ht.1 ht.2
    have hd_pos := (contDiffAt_penalizedLogLik hK ρ β ζ Ψ x hpd_t).differentiableAt (by decide)
    have hd_f : DifferentiableAt ℝ f (aff (t • u)) := by
      rw [haff_ray t]; exact hd_pos.neg
    have hcomp_fd : HasFDerivAt fT ((fderiv ℝ f (aff (t • u))).comp emb) (t • u) := by
      have haff_fd : HasFDerivAt aff emb (t • u) := emb.hasFDerivAt.const_add (SStar, ηStar)
      exact hd_f.hasFDerivAt.comp (t • u) haff_fd
    have hg1_eq : g₁ t = fderiv ℝ f ((SStar, ηStar) + t • v) v := by
      dsimp only [g₁]
      rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_apply, haff_ray t]
      rfl
    rw [hg1_eq]
    have hfderiv_neg : fderiv ℝ f ((SStar, ηStar) + t • v) v =
        -(fderiv ℝ (fun p : ParamSpace d K ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2)
          ((SStar, ηStar) + t • v) v) :=
      DFunLike.congr_fun hd_pos.hasFDerivAt.neg.fderiv v
    rw [hfderiv_neg, ← riemInner_riemGradPenalized_eq_fderiv hK ρ β ζ Ψ x hpd_t _ v.1 v.2]
    simp only [G, riemInner_def, spdInner_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Matrix.mul_neg,
      Matrix.trace_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hg₁_0 : g₁ 0 = 0 := by
    rw [hagree 0 (Set.left_mem_Icc.mpr zero_le_one)]
    simp [G, hstat, riemInner_def, spdInner_def]
  have hg₂_0 : μH * ‖u‖ ^ 2 ≤ g₂ 0 := by
    let ψ : ℝ → ℝ := fun t ↦
      riemInner ((SStar, ηStar) + t • v).1 (G ((SStar, ηStar) + t • v)).1 v.1
        (G ((SStar, ηStar) + t • v)).2 v.2
    let rayV : ℝ → ParamSpace d K := fun t ↦ (SStar, ηStar) + t • v
    let rayV_clm : ℝ →L[ℝ] ParamSpace d K := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    have hrayV_fd : HasFDerivAt rayV rayV_clm 0 := by
      have h2_eq : (⇑rayV_clm : ℝ → ParamSpace d K) = fun t : ℝ ↦ t • v :=
        funext fun t ↦ by simp [rayV_clm]
      have h2 : HasFDerivAt (fun t : ℝ ↦ t • v) rayV_clm 0 := by
        rw [← h2_eq]; exact rayV_clm.hasFDerivAt
      exact h2.const_add (SStar, ηStar)
    have hrayV_0 : rayV 0 = (SStar, ηStar) := by simp [rayV]
    have hG_diff : DifferentiableAt ℝ G (SStar, ηStar) :=
      ((contDiffAt_riemGradPenalized hK ρ β ζ Ψ x (θ := (SStar, ηStar)) hSStar).differentiableAt
        (by decide)).neg
    have hG_fd_ray : HasFDerivAt (fun t : ℝ ↦ G (rayV t))
        ((fderiv ℝ G (SStar, ηStar)).comp rayV_clm) 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G (SStar, ηStar)) (rayV 0) := by
        rw [hrayV_0]; exact hG_diff.hasFDerivAt
      exact h1.comp 0 hrayV_fd
    have hG0 : G (SStar, ηStar) = 0 := by simp [G, hstat]
    have hψ_deriv : HasDerivAt ψ
        (riemInner SStar (fderiv ℝ G (SStar, ηStar) v).1 v.1
          (fderiv ℝ G (SStar, ηStar) v).2 v.2) 0 := by
      dsimp only [ψ, riemInner_def, spdInner_def]
      refine HasDerivAt.add (HasDerivAt.fun_sum fun l _ ↦ ?_) (HasDerivAt.fun_sum fun r _ ↦ ?_)
      · have hS_fd : HasFDerivAt (fun t : ℝ ↦ ((rayV t).1 l)⁻¹)
            ((fderiv ℝ (fun p : ParamSpace d K ↦ (p.1 l)⁻¹) (SStar, ηStar)).comp rayV_clm) 0 := by
          have h1 : DifferentiableAt ℝ (fun p : ParamSpace d K ↦ p.1 l) (SStar, ηStar) :=
            differentiableAt_pi.mp differentiableAt_fst l
          have hinv_diff : DifferentiableAt ℝ (fun p : ParamSpace d K ↦ (p.1 l)⁻¹)
              (SStar, ηStar) :=
            ((contDiffAt_matrix_inv_of_posDef (hSStar l)).differentiableAt (by decide)).comp
              (SStar, ηStar) h1
          have hinv_fd : HasFDerivAt (fun p : ParamSpace d K ↦ (p.1 l)⁻¹)
              (fderiv ℝ (fun p : ParamSpace d K ↦ (p.1 l)⁻¹) (SStar, ηStar)) (rayV 0) := by
            rw [hrayV_0]; exact hinv_diff.hasFDerivAt
          exact hinv_fd.comp 0 hrayV_fd
        let proj1l : ParamSpace d K →L[ℝ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) l).comp
            (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
              (Fin (K - 1) → ℝ))
        have hG1_fd : HasFDerivAt (fun t : ℝ ↦ (G (rayV t)).1 l)
            (proj1l.comp ((fderiv ℝ G (SStar, ηStar)).comp rayV_clm)) 0 :=
          proj1l.hasFDerivAt.comp 0 hG_fd_ray
        let entryCLM : Fin (d + 1) → Fin (d + 1) →
            Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ := fun a b ↦
          ({ toFun := fun M ↦ M a b
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } :
            Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
        have hS_entry : ∀ a b : Fin (d + 1),
            ∃ dS : ℝ, HasDerivAt (fun t : ℝ ↦ ((rayV t).1 l)⁻¹ a b) dS 0 := fun a b ↦
          ⟨_, ((entryCLM a b).hasFDerivAt.comp 0 hS_fd).hasDerivAt⟩
        have hG_entry : ∀ a b : Fin (d + 1),
            HasDerivAt (fun t : ℝ ↦ (G (rayV t)).1 l a b)
              ((fderiv ℝ G (SStar, ηStar) v).1 l a b) 0 := fun a b ↦ by
          refine ((entryCLM a b).hasFDerivAt.comp 0 hG1_fd).hasDerivAt.congr_deriv ?_
          change ((fderiv ℝ G (SStar, ηStar)) ((1 : ℝ) • v)).1 l a b = _
          rw [one_smul]
        have hG1_0 : ∀ a b : Fin (d + 1), (G (rayV 0)).1 l a b = 0 := fun a b ↦ by
          rw [hrayV_0, hG0]; rfl
        have hS_0 : ∀ a b : Fin (d + 1), ((rayV 0).1 l)⁻¹ a b = (SStar l)⁻¹ a b := fun a b ↦ by
          rw [hrayV_0]
        have hexpand : ∀ (A B C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
            (A * B * A * C).trace =
              ∑ a : Fin (d + 1), ∑ e : Fin (d + 1), ∑ c : Fin (d + 1), ∑ b : Fin (d + 1),
                A a b * B b c * A c e * C e a := fun A B C ↦ by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
        have hfun_eq : (fun t : ℝ ↦
            ((((SStar, ηStar) + t • v).1 l)⁻¹ * (G ((SStar, ηStar) + t • v)).1 l *
              (((SStar, ηStar) + t • v).1 l)⁻¹ * v.1 l).trace) =
            (fun t : ℝ ↦ ∑ a : Fin (d + 1), ∑ e : Fin (d + 1), ∑ c : Fin (d + 1),
              ∑ b : Fin (d + 1),
                ((rayV t).1 l)⁻¹ a b * (G (rayV t)).1 l b c *
                  ((rayV t).1 l)⁻¹ c e * v.1 l e a) :=
          funext fun t ↦ hexpand _ _ _
        rw [hfun_eq, hexpand]
        refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun e _ ↦
          HasDerivAt.fun_sum fun c _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
        obtain ⟨dS1, hdS1⟩ := hS_entry a b
        obtain ⟨dS2, hdS2⟩ := hS_entry c e
        have hp1 : HasDerivAt (fun t : ℝ ↦ ((rayV t).1 l)⁻¹ a b * (G (rayV t)).1 l b c)
            ((SStar l)⁻¹ a b * (fderiv ℝ G (SStar, ηStar) v).1 l b c) 0 :=
          (hdS1.fun_mul (hG_entry b c)).congr_deriv (by
            rw [hG1_0, hS_0, mul_zero, zero_add])
        have hp2 : HasDerivAt
            (fun t : ℝ ↦ ((rayV t).1 l)⁻¹ a b * (G (rayV t)).1 l b c * ((rayV t).1 l)⁻¹ c e)
            ((SStar l)⁻¹ a b * (fderiv ℝ G (SStar, ηStar) v).1 l b c * (SStar l)⁻¹ c e) 0 :=
          (hp1.fun_mul hdS2).congr_deriv (by
            rw [hS_0, hG1_0, mul_zero, zero_mul, add_zero])
        exact hp2.mul_const (v.1 l e a)
      · let proj2r : ParamSpace d K →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) r).comp
            (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
              (Fin (K - 1) → ℝ))
        have hG2_fd : HasFDerivAt (fun t : ℝ ↦ (G (rayV t)).2 r)
            (proj2r.comp ((fderiv ℝ G (SStar, ηStar)).comp rayV_clm)) 0 :=
          proj2r.hasFDerivAt.comp 0 hG_fd_ray
        have hG2_der : HasDerivAt (fun t : ℝ ↦ (G ((SStar, ηStar) + t • v)).2 r)
            ((fderiv ℝ G (SStar, ηStar) v).2 r) 0 := by
          refine hG2_fd.hasDerivAt.congr_deriv ?_
          simp only [ContinuousLinearMap.comp_apply, rayV_clm, ContinuousLinearMap.smulRight_apply,
            one_apply_eq_self, one_smul, proj2r, ContinuousLinearMap.proj_apply,
            ContinuousLinearMap.coe_snd']
        exact hG2_der.mul_const (v.2 r)
    have hg₁_w : HasDerivWithinAt g₁ (g₂ 0) (Set.Icc 0 1) 0 :=
      (hg₁_deriv 0 (Set.left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
    have hψ_w : HasDerivWithinAt g₁
        (riemInner SStar (fderiv ℝ G (SStar, ηStar) v).1 v.1
          (fderiv ℝ G (SStar, ηStar) v).2 v.2) (Set.Icc 0 1) 0 :=
      (hψ_deriv.hasDerivWithinAt).congr (fun t ht ↦ hagree t ht)
        (hagree 0 (Set.left_mem_Icc.mpr zero_le_one))
    have hg2_eq := UniqueDiffWithinAt.eq_deriv (Set.Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one)) hg₁_w hψ_w
    have hlc := riemHessPenalized_eq_leviCivita hK ρ β ζ Ψ x hSStar ηStar v.1 v.2
    have hF_diff : DifferentiableAt ℝ
        (fun p : ParamSpace d K ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2) (SStar, ηStar) :=
      (contDiffAt_riemGradPenalized hK ρ β ζ Ψ x (θ := (SStar, ηStar)) hSStar).differentiableAt
        (by decide)
    have hDG_eq : fderiv ℝ G (SStar, ηStar) v =
        (fun l ↦ -(riemHessPenalized β ζ Ψ x SStar ηStar v.1 v.2).1 l,
         fun r ↦ -(riemHessPenalized β ζ Ψ x SStar ηStar v.1 v.2).2 r) := by
      have hG_fd : fderiv ℝ G (SStar, ηStar) v =
          -(fderiv ℝ (fun p : ParamSpace d K ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2)
            (SStar, ηStar) v) :=
        DFunLike.congr_fun hF_diff.hasFDerivAt.neg.fderiv v
      refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
      · have hcomp := ((ContinuousLinearMap.proj (R := ℝ) l).comp
            (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
              (Fin (K - 1) → ℝ))).hasFDerivAt.comp (SStar, ηStar) hF_diff.hasFDerivAt
        have hproj :
            (fderiv ℝ (fun p : ParamSpace d K ↦ (riemGradPenalized ρ β ζ Ψ x p.1 p.2).1 l)
              (SStar, ηStar)) (v.1, v.2) =
            (fderiv ℝ (fun p : ParamSpace d K ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2)
              (SStar, ηStar) v).1 l :=
          DFunLike.congr_fun hcomp.fderiv v
        have hl := hlc.1 l
        rw [hproj, hstat] at hl
        simp only [Prod.fst_zero, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
          smul_zero, sub_zero] at hl
        rw [hG_fd]
        change -((fderiv ℝ (fun p : ParamSpace d K ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2)
          (SStar, ηStar) v).1 l) = _
        rw [← hl]
      · have hcomp := ((ContinuousLinearMap.proj (R := ℝ) r).comp
            (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
              (Fin (K - 1) → ℝ))).hasFDerivAt.comp (SStar, ηStar) hF_diff.hasFDerivAt
        have hproj :
            (fderiv ℝ (fun p : ParamSpace d K ↦ (riemGradPenalized ρ β ζ Ψ x p.1 p.2).2 r)
              (SStar, ηStar)) (v.1, v.2) =
            (fderiv ℝ (fun p : ParamSpace d K ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2)
              (SStar, ηStar) v).2 r :=
          DFunLike.congr_fun hcomp.fderiv v
        have hr := hlc.2 r
        rw [hproj] at hr
        rw [hG_fd]
        change -((fderiv ℝ (fun p : ParamSpace d K ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2)
          (SStar, ηStar) v).2 r) = _
        rw [← hr]
    rw [hg2_eq, hDG_eq]
    have hbound := hpos v.1 v.2 hv_tan
    rwa [← riemTangent_norm_eq u] at hbound
  have hg₂_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g₂ t := by
    intro t ht
    have hpt_ball := Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))
      (hline_ball t ht)
    have h0_ball : (0 : RiemTangent hSStar) ∈ Metric.ball (0 : RiemTangent hSStar) r_lip :=
      Metric.mem_ball_self hrlip_pos
    have hdiff_op := hlip (0 : RiemTangent hSStar) h0_ball (t • u) hpt_ball
    have hnorm_diff : ‖t • u - (0 : RiemTangent hSStar)‖ ≤ rT := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.1]
      exact (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hu_norm_lt).le
    have hop1 := ContinuousLinearMap.le_opNorm
      ((fderiv ℝ (fderiv ℝ fT) (t • u) - fderiv ℝ (fderiv ℝ fT) (0 : RiemTangent hSStar)) u) u
    have hop2 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fderiv ℝ fT) (t • u) - fderiv ℝ (fderiv ℝ fT) (0 : RiemTangent hSStar)) u
    have hg2_diff : |g₂ t - g₂ 0| ≤ (μH / 2) * ‖u‖ ^ 2 := by
      dsimp only [g₂]
      rw [zero_smul, ← Real.norm_eq_abs, ← sub_apply, ← sub_apply]
      have hMrT : M * rT ≤ μH / 2 := by
        have hr_le : rT ≤ μH / (2 * (M + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
        calc M * rT ≤ M * (μH / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hr_le hM_nn
          _ ≤ (M + 1) * (μH / (2 * (M + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = μH / 2 := by field_simp [(by linarith : M + 1 ≠ 0)]
      calc ‖(fderiv ℝ (fderiv ℝ fT) (t • u) -
              fderiv ℝ (fderiv ℝ fT) (0 : RiemTangent hSStar)) u u‖
          ≤ (‖fderiv ℝ (fderiv ℝ fT) (t • u) -
                fderiv ℝ (fderiv ℝ fT) (0 : RiemTangent hSStar)‖ * ‖u‖) * ‖u‖ :=
              le_trans hop1 (mul_le_mul_of_nonneg_right hop2 (norm_nonneg _))
        _ ≤ (M * rT * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (le_trans hdiff_op (mul_le_mul_of_nonneg_left hnorm_diff hM_nn))
                (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ((μH / 2) * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMrT (norm_nonneg _))
              (norm_nonneg _)
        _ = (μH / 2) * ‖u‖ ^ 2 := by ring
    have hnonneg : 0 ≤ μH * ‖u‖ ^ 2 := by positivity
    linarith [(abs_le.mp hg2_diff).1, hg₂_0, hnonneg]
  have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg₁_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hg₁_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg₁_deriv t (interior_subset ht)).deriv]
        exact hg₂_nn t (interior_subset ht))
  have hg₁_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g₁ t := fun t ht ↦ by
    rw [← hg₁_0]; exact hg₁_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        exact hg₁_nn t (interior_subset ht))
  have h01 := hg_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have h0_eq : g 0 = -penalizedLogLik ρ β ζ Ψ x SStar ηStar := by
    simp [g, fT, haff0, f]
  have h1_eq : g 1 = -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2 := by
    simp [g, fT, haff_ray, f, v]
  rwa [h0_eq, h1_eq] at h01

end NondegenerateLocalMin

/-! ### Local Superlinear Convergence of Algorithm 1 with tCG
-/

section LocalSuperlinearConvergence

private lemma riemNorm_neg_eq {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    riemNorm S (fun l ↦ -ξS l) (fun r ↦ -ξη r) = riemNorm S ξS ξη := by
  simp only [riemNorm_def, riemInner_def, spdInner_def, neg_mul, mul_neg, neg_neg]

private lemma riemHessNegOp_symm_pos {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hcoer : ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
      IsTangentVec ξS →
      μ₀ * riemNorm S ξS ξη ^ 2 ≤
        let h := riemHessPenalized β ζ Ψ x S η ξS ξη
        riemInner S (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) :
    ∀ u : RiemTangent hS,
      u ≠ 0 → 0 < @inner ℝ (RiemTangent hS) _ u (riemHessNegOp hK β ζ Ψ hΨ x hS η u) := by
  intro u hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hlow := hcoer u.val.1 u.val.2 u.htan
  rw [← riemTangent_norm_eq u] at hlow
  have hin : @inner ℝ (RiemTangent hS) _ u (riemHessNegOp hK β ζ Ψ hΨ x hS η u) =
      let h := riemHessPenalized β ζ Ψ x S η u.val.1 u.val.2
      riemInner S (fun l ↦ -h.1 l) u.val.1 (fun r ↦ -h.2 r) u.val.2 := by
    rw [← riemHessNegOp_symm hK β ζ Ψ hΨ x hS η u u, riemTangent_inner_eq, riemHessNegOp_val]
  rw [hin]
  exact lt_of_lt_of_le (mul_pos hμ₀ (sq_pos_of_pos hu_pos)) hlow

/-- **Theorem 6 (`\label{Th: local convergence}`, `Chapters/RNTR.tex`, eq. (14))**:
Near a nondegenerate local minimizer `(SStar, ηStar)` of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$,
there exists $c > 1$ such that every Algorithm 1 sequence (`IsRTRSequence` with `p.rhoPrime <
p.omega1 < 1`) whose subproblems are solved by `nSteps t ≥ finrank T_{\theta^t}\mathcal{M}`
iterations of preconditioned `tcgRun` with termination exponent `expTCG ∈ (0, 1)` and converging
to `(SStar, ηStar)` satisfies
$$\|\mathrm{grad}\,\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^{t+1})\|_{\theta^{t+1}} \le
  c \|\mathrm{grad}\,\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t)\|_{\theta^t}^{\mathrm{expTCG} + 1}$$
for all sufficiently large $t$. -/
theorem local_superlinear_convergence_rtr_tcg {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (ηStar : Fin (K - 1) → ℝ)
    (hmin : IsNondegenerateLocalMin ρ β ζ Ψ x SStar ηStar)
    (expTCG : ℝ) (hexp_pos : 0 < expTCG) (hexp_lt : expTCG < 1) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {p : RTRParams}, p.rhoPrime < p.omega1 → p.omega1 < 1 →
        ∀ {cCauchy : ℝ}
          {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
          {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
          {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
          {sηSeq : ℕ → Fin (K - 1) → ℝ},
          IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq →
          ∀ (tcgPrm : ℕ → TCgParams),
            (∀ t : ℕ, (tcgPrm t).delta = deltaSeq t) →
            (∀ t : ℕ, (tcgPrm t).exponent = expTCG) →
            ∀ (MOp : ∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)),
              RiemTangent hS_t →ₗ[ℝ] RiemTangent hS_t),
              (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)) (u v : RiemTangent hS_t),
                @inner ℝ (RiemTangent hS_t) _ (MOp t hS_t u) v =
                  @inner ℝ (RiemTangent hS_t) _ u (MOp t hS_t v)) →
              (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)) (u : RiemTangent hS_t),
                u ≠ 0 → 0 < @inner ℝ (RiemTangent hS_t) _ u (MOp t hS_t u)) →
              ∀ (nSteps : ℕ → ℕ),
                (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)),
                  Module.finrank ℝ (RiemTangent hS_t) ≤ nSteps t) →
                (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)),
                  let gNeg : RiemTangent hS_t := -riemGradVec ρ β ζ hΨ x hS_t (ηSeq t)
                  let st := tcgRun (tcgPrm t)
                    (riemHessNegOp hK β ζ Ψ hΨ.isHermitian.eq x hS_t (ηSeq t))
                    (MOp t hS_t) gNeg (nSteps t)
                  (sSSeq t, sηSeq t) = st.s.val) →
                Tendsto (fun t ↦ (SSeq t, ηSeq t)) atTop (𝓝 (SStar, ηStar)) →
                ∃ T : ℕ, ∀ t : ℕ, T < t →
          let gCur := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
          let gNext := riemGradPenalized ρ β ζ Ψ x (SSeq (t + 1)) (ηSeq (t + 1))
          riemNorm (SSeq (t + 1)) gNext.1 gNext.2 ≤
            c * riemNorm (SSeq t) gCur.1 gCur.2 ^ (expTCG + 1) := by
  have hΨ_symm : Ψ.IsSymm := hΨ.isHermitian.eq
  have hSStar : IsReformulatedParam SStar := hmin.1
  have hstat : riemGradPenalized ρ β ζ Ψ x SStar ηStar = 0 :=
    riemGradPenalized_eq_zero_of_isNondegenerateLocalMin hK hΨ hmin
  obtain ⟨μH, hμH, hnondeg⟩ := exists_hessPos_of_isNondegenerateLocalMin hK hΨ hmin
  obtain ⟨C_l, B_S, B_η, r₀, c_n, C_n, μ₀, hCl_pos, hr₀_pos, hcn_pos, hCn_pos, hμ₀_pos,
      hSStar_mem, hnbhd⟩ :=
    local_neighborhood_strong_convexity hK β ζ Ψ x hSStar ηStar hμH hnondeg
  obtain ⟨r_loc, L₃, C_lip, C_grad, hrloc_pos, hL₃_pos, hClip_pos, hCgrad_pos, hret_bounds⟩ :=
    local_c3_retraction_bounds hK ρ β ζ Ψ hΨ x (C_l := C_l) (B_S := B_S) (B_η := B_η) hCl_pos
  set c : ℝ := max 2 (C_lip * (1 + C_grad * ((1 / μ₀) ^ 2 + 1 / μ₀)))
  have hc_gt1 : 1 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c, hc_gt1, ?_⟩
  intro p homega1_gt homega1_lt cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq hrtr tcgPrm htcg_delta
    htcg_exp MOp hM_symm hM_pos nSteps hnSteps htcg_step hconv
  let K₀ := rtrIterateRegion d K C_l B_S B_η
  let gnorm : ℕ → ℝ := fun t ↦
    let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
    riemNorm (SSeq t) g.1 g.2
  have hS_all : ∀ t : ℕ, IsReformulatedParam (SSeq t) := fun t ↦ (hrtr.2.2 t).1
  have hev_ball : ∀ᶠ t in atTop, (SSeq t, ηSeq t) ∈ Metric.closedBall (SStar, ηStar) r₀ :=
    hconv.eventually (Metric.closedBall_mem_nhds (SStar, ηStar) hr₀_pos)
  have hcont_gnorm : ContinuousOn
      (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        let g := riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
        riemNorm θ.1 g.1 g.2) K₀ :=
    continuousOn_riemGradPenalized_norm hK ρ β ζ Ψ x K₀
      (fun θ hθ ↦ isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ)
  have hgnorm_star :
      (let g := riemGradPenalized ρ β ζ Ψ x SStar ηStar; riemNorm SStar g.1 g.2) = 0 := by
    simp only [hstat, riemNorm_def, riemInner_def, spdInner_def]
    simp
  have htend_K₀ : Tendsto (fun t ↦ (SSeq t, ηSeq t)) atTop (𝓝[K₀] (SStar, ηStar)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv ?_
    filter_upwards [hev_ball] with t ht
    exact (hnbhd (SSeq t, ηSeq t) (hS_all t) ht).1
  have hgnorm_tendsto : Tendsto gnorm atTop (𝓝 0) := by
    have h1 := (hcont_gnorm (SStar, ηStar) hSStar_mem).tendsto.comp htend_K₀
    dsimp only [gnorm]
    simpa only [Function.comp_def, hgnorm_star] using h1
  set B_step : ℝ := min r_loc ((1 - p.omega1) * μ₀ / (2 * L₃))
  have hBstep_pos : 0 < B_step :=
    lt_min hrloc_pos (div_pos (mul_pos (sub_pos.mpr homega1_lt) hμ₀_pos) (by positivity))
  have hev_small : ∀ᶠ t in atTop, gnorm t < min 1 (μ₀ * (B_step / 2)) :=
    hgnorm_tendsto.eventually
      (Iio_mem_nhds (lt_min zero_lt_one (mul_pos hμ₀_pos (half_pos hBstep_pos))))
  obtain ⟨T₁, hT₁⟩ := (hev_ball.and hev_small).exists_forall_of_atTop
  have hstep_le_gnorm : ∀ k : ℕ, T₁ ≤ k →
      let hS_k := hS_all k
      let s_k : RiemTangent hS_k :=
        (tcgRun (tcgPrm k) (riemHessNegOp hK β ζ Ψ hΨ_symm x hS_k (ηSeq k))
          (MOp k hS_k) (-riemGradVec ρ β ζ hΨ x hS_k (ηSeq k)) (nSteps k)).s
      ‖s_k‖ ≤ gnorm k / μ₀ := by
    intro k hk
    dsimp only
    set hS_k := hS_all k
    set H_k := riemHessNegOp hK β ζ Ψ hΨ_symm x hS_k (ηSeq k)
    set gNeg_k : RiemTangent hS_k := -riemGradVec ρ β ζ hΨ x hS_k (ηSeq k)
    set s_k : RiemTangent hS_k := (tcgRun (tcgPrm k) H_k (MOp k hS_k) gNeg_k (nSteps k)).s
    have hnb := (hnbhd (SSeq k, ηSeq k) hS_k (hT₁ k hk).1).2.2
    have hH_pos := riemHessNegOp_symm_pos hK β ζ Ψ hΨ_symm x hS_k (ηSeq k) hμ₀_pos hnb
    have hquad := tcgRun_inner_quad_le (tcgPrm k)
      (riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_k (ηSeq k))
      hH_pos (hM_symm k hS_k) (hM_pos k hS_k) gNeg_k (nSteps k)
    have hm0 : tcgQuadModel gNeg_k H_k 0 = 0 := by simp [tcgQuadModel_def]
    rw [hm0, zero_sub, tcgQuadModel_def] at hquad
    have hle_inner : @inner ℝ (RiemTangent hS_k) _ s_k (H_k s_k) ≤
        -@inner ℝ (RiemTangent hS_k) _ gNeg_k s_k := by linarith
    have hcoer : μ₀ * ‖s_k‖ ^ 2 ≤ @inner ℝ (RiemTangent hS_k) _ s_k (H_k s_k) := by
      have h1 := hnb s_k.val.1 s_k.val.2 s_k.htan
      rw [← riemTangent_norm_eq s_k] at h1
      have hin : @inner ℝ (RiemTangent hS_k) _ s_k (H_k s_k) =
          let h := riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) s_k.val.1 s_k.val.2
          riemInner (SSeq k) (fun l ↦ -h.1 l) s_k.val.1 (fun r ↦ -h.2 r) s_k.val.2 := by
        rw [← riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_k (ηSeq k) s_k s_k,
          riemTangent_inner_eq, riemHessNegOp_val]
      rwa [hin]
    have hcs : -@inner ℝ (RiemTangent hS_k) _ gNeg_k s_k ≤ ‖gNeg_k‖ * ‖s_k‖ := by
      rw [← inner_neg_left]
      simpa only [norm_neg] using real_inner_le_norm (-gNeg_k) s_k
    have hg_norm : ‖gNeg_k‖ = gnorm k := by
      rw [riemTangent_norm_eq]
      change riemNorm (SSeq k) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r) = gnorm k
      exact riemNorm_neg_eq _ _ _
    by_cases hs0 : ‖s_k‖ = 0
    · rw [hs0]
      exact div_nonneg (by rw [← hg_norm]; exact norm_nonneg _) hμ₀_pos.le
    · have hs_pos : 0 < ‖s_k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
      have hmul : μ₀ * ‖s_k‖ ^ 2 ≤ gnorm k * ‖s_k‖ := by rw [← hg_norm]; linarith
      rw [le_div_iff₀ hμ₀_pos]
      nlinarith only [hmul, hs_pos]
  have hzero_stay : ∀ k : ℕ, gnorm k = 0 →
      (SSeq (k + 1), ηSeq (k + 1)) = (SSeq k, ηSeq k) := by
    intro k hgk0
    set hS_k := hS_all k
    set gNeg_k : RiemTangent hS_k := -riemGradVec ρ β ζ hΨ x hS_k (ηSeq k)
    have hgNeg0 : gNeg_k = 0 := by
      rw [← norm_eq_zero, riemTangent_norm_eq]
      change riemNorm (SSeq k) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r) = 0
      rwa [riemNorm_neg_eq]
    have htcg_zero : ∀ m : ℕ,
        tcgRun (tcgPrm k) (riemHessNegOp hK β ζ Ψ hΨ_symm x hS_k (ηSeq k))
          (MOp k hS_k) gNeg_k m =
          { s := 0, r := 0, z := 0, p := 0, halted := true, truncated := false } := by
      intro m
      induction m with
      | zero =>
        rw [tcgRun_def, hgNeg0, norm_zero, map_zero, neg_zero]
        dsimp only [Nat.repeat]
        rw [decide_eq_true rfl]
      | succ j ihj =>
        change tcgStep (tcgPrm k) _ _ ‖gNeg_k‖ (tcgRun (tcgPrm k) _ _ gNeg_k j) = _
        rw [ihj, tcgStep_def]
        simp
    have hs_eq : (sSSeq k, sηSeq k) = (0, 0) := by
      have h1 : (sSSeq k, sηSeq k) = (tcgRun (tcgPrm k)
          (riemHessNegOp hK β ζ Ψ hΨ_symm x hS_k (ηSeq k)) (MOp k hS_k) gNeg_k (nSteps k)).s.val :=
        htcg_step k hS_k
      rw [htcg_zero (nSteps k), riemTangent_zero_val] at h1
      exact h1
    have hsS0 : sSSeq k = 0 := congrArg Prod.fst hs_eq
    have hsη0 : sηSeq k = 0 := congrArg Prod.snd hs_eq
    have hret0 : expRetraction (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k) = (SSeq k, ηSeq k) := by
      rw [hsS0, hsη0]; exact expRetraction_zero _ _
    have hupd := (hrtr.2.2 k).2.2.2.2.2
    rw [hret0] at hupd
    rw [hupd]
    split_ifs <;> rfl
  have hzero_mono : ∀ k t : ℕ, k ≤ t → gnorm k = 0 → gnorm t = 0 := by
    intro k t hkt hgk0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkt
    induction m with
    | zero => simpa using hgk0
    | succ j ihj =>
      have hstep := hzero_stay (k + j) (ihj (by omega))
      rw [← Nat.add_assoc]
      have h1 : SSeq (k + j + 1) = SSeq (k + j) := congrArg Prod.fst hstep
      have h2 : ηSeq (k + j + 1) = ηSeq (k + j) := congrArg Prod.snd hstep
      dsimp only [gnorm]
      rw [h1, h2]
      exact ihj (by omega)
  have hstep_acc : ∀ k : ℕ, T₁ ≤ k → 0 < gnorm k →
      let g := riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)
      let h := riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)
      let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)
      let ms := rtrQuadModel fCur (SSeq k) (fun l ↦ -g.1 l) (fun l ↦ -h.1 l)
        (sSSeq k) (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) (sηSeq k)
      let predRed := fCur - ms
      let nextCand := expRetraction (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)
      let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
      let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
      p.omega1 < rhoT ∧ p.rhoPrime < rhoT ∧ deltaSeq k ≤ deltaSeq (k + 1) ∧
        (SSeq (k + 1), ηSeq (k + 1)) = nextCand := by
    intro k hk hgk_pos
    dsimp only
    set hS_k := hS_all k
    set H_k := riemHessNegOp hK β ζ Ψ hΨ_symm x hS_k (ηSeq k)
    set gNeg_k : RiemTangent hS_k := -riemGradVec ρ β ζ hΨ x hS_k (ηSeq k)
    set st_k := tcgRun (tcgPrm k) H_k (MOp k hS_k) gNeg_k (nSteps k)
    set s_k : RiemTangent hS_k := st_k.s
    have hs_eq : (sSSeq k, sηSeq k) = s_k.val := htcg_step k hS_k
    have hs_fst : s_k.val.1 = sSSeq k := (congrArg Prod.fst hs_eq).symm
    have hs_snd : s_k.val.2 = sηSeq k := (congrArg Prod.snd hs_eq).symm
    have hs_norm_eq : riemNorm (SSeq k) (sSSeq k) (sηSeq k) = ‖s_k‖ := by
      rw [riemTangent_norm_eq, hs_fst, hs_snd]
    have hs_lt_B : ‖s_k‖ < B_step := by
      have h1 : ‖s_k‖ ≤ gnorm k / μ₀ := hstep_le_gnorm k hk
      have h2 : gnorm k < μ₀ * (B_step / 2) := lt_of_lt_of_le (hT₁ k hk).2 (min_le_right _ _)
      have h3 : gnorm k / μ₀ < B_step / 2 := (div_lt_iff₀ hμ₀_pos).mpr (by linarith)
      linarith [hBstep_pos]
    have hs_lt_rloc : riemNorm (SSeq k) (sSSeq k) (sηSeq k) < r_loc := by
      rw [hs_norm_eq]
      exact lt_of_lt_of_le hs_lt_B (min_le_left _ _)
    rcases hrtr.2.2 k with ⟨_, htan_k, _, hcauchy_k, hdelta_k, hnext_k⟩
    have hdelta_pos := (deltaSeq_pos_of_isRTRSequence hrtr k).1
    have hdelta_le := (deltaSeq_pos_of_isRTRSequence hrtr k).2
    have hgnorm_eq_neg :
        riemNorm (SSeq k) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
          (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r) = gnorm k :=
      riemNorm_neg_eq _ _ _
    have hpred_pos : 0 <
        -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k) -
          rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)) (SSeq k)
            (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
            (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 l)
            (sSSeq k) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r)
            (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).2 r)
            (sηSeq k) := by
      rw [hgnorm_eq_neg] at hcauchy_k
      have hh_pos : 0 < riemHessOpNorm β ζ Ψ x (SSeq k) (ηSeq k) + 1 := by
        linarith only [riemHessOpNorm_nonneg β ζ Ψ x (SSeq k) (ηSeq k)]
      have hmin_pos : 0 < min (deltaSeq k)
          (gnorm k / (riemHessOpNorm β ζ Ψ x (SSeq k) (ηSeq k) + 1)) :=
        lt_min hdelta_pos (div_pos hgk_pos hh_pos)
      exact lt_of_lt_of_le (mul_pos (mul_pos hrtr.1 hgk_pos) hmin_pos) hcauchy_k
    have hs_pos : 0 < ‖s_k‖ := by
      by_contra hnot
      have hs0 : ‖s_k‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg _)
      rw [norm_eq_zero] at hs0
      have hsS0 : sSSeq k = 0 := by
        rw [← hs_fst, hs0, riemTangent_zero_val]; rfl
      have hsη0 : sηSeq k = 0 := by
        rw [← hs_snd, hs0, riemTangent_zero_val]; rfl
      simp [hsS0, hsη0, rtrQuadModel_def, riemInner_def, spdInner_def] at hpred_pos
    have hnb := (hnbhd (SSeq k, ηSeq k) hS_k (hT₁ k hk).1).2.2
    have hH_pos := riemHessNegOp_symm_pos hK β ζ Ψ hΨ_symm x hS_k (ηSeq k) hμ₀_pos hnb
    have hquad := tcgRun_inner_quad_le (tcgPrm k)
      (riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_k (ηSeq k))
      hH_pos (hM_symm k hS_k) (hM_pos k hS_k) gNeg_k (nSteps k)
    have hm0 : tcgQuadModel gNeg_k H_k 0 = 0 := by simp [tcgQuadModel_def]
    rw [hm0, zero_sub] at hquad
    have hpred_eq :
        tcgQuadModel gNeg_k H_k 0 - tcgQuadModel gNeg_k H_k s_k =
          -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k) -
            rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)) (SSeq k)
              (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
              (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 l)
              (sSSeq k) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r)
              (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).2 r)
              (sηSeq k) := by
      simp only [tcgQuadModel_def, inner_zero_right, inner_zero_left, rtrQuadModel_def]
      have hg_in : @inner ℝ (RiemTangent hS_k) _ gNeg_k s_k =
          riemInner (SSeq k) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
            (sSSeq k) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r) (sηSeq k) := by
        rw [riemTangent_inner_eq, hs_fst, hs_snd]
        rfl
      have hH_in : @inner ℝ (RiemTangent hS_k) _ s_k (H_k s_k) =
          riemInner (SSeq k)
            (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 l)
            (sSSeq k)
            (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).2 r)
            (sηSeq k) := by
        rw [← riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_k (ηSeq k) s_k s_k,
          riemTangent_inner_eq, riemHessNegOp_val]
        dsimp only
        rw [hs_fst, hs_snd]
      rw [hg_in, hH_in]
      ring
    have hpred_low : (1 / 2 : ℝ) * μ₀ * ‖s_k‖ ^ 2 ≤
        -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k) -
          rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)) (SSeq k)
            (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
            (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 l)
            (sSSeq k) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r)
            (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).2 r)
            (sηSeq k) := by
      have h1 := hnb s_k.val.1 s_k.val.2 s_k.htan
      rw [← riemTangent_norm_eq s_k] at h1
      have h2 : μ₀ * ‖s_k‖ ^ 2 ≤ @inner ℝ (RiemTangent hS_k) _ s_k (H_k s_k) := by
        rw [← riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_k (ηSeq k) s_k s_k,
          riemTangent_inner_eq, riemHessNegOp_val]
        exact h1
      rw [← hpred_eq, hm0, zero_sub]
      nlinarith only [hquad, h2]
    have hmem_K₀ : (SSeq k, ηSeq k) ∈ K₀ := (hnbhd (SSeq k, ηSeq k) hS_k (hT₁ k hk).1).1
    have htay := (hret_bounds (SSeq k, ηSeq k) hmem_K₀ (sSSeq k) (sηSeq k) htan_k hs_lt_rloc).1
    rw [hs_norm_eq] at htay
    have h2L₃ : 2 * L₃ * ‖s_k‖ < (1 - p.omega1) * μ₀ := by
      have hle : B_step ≤ (1 - p.omega1) * μ₀ / (2 * L₃) := min_le_right _ _
      have hlt' : ‖s_k‖ < (1 - p.omega1) * μ₀ / (2 * L₃) := lt_of_lt_of_le hs_lt_B hle
      exact (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * L₃)).mp hlt'
    set predRed :=
      -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k) -
        rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)) (SSeq k)
          (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
          (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 l)
          (sSSeq k) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r)
          (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).2 r)
          (sηSeq k)
    set nextCand := expRetraction (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)
    set fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)
    set fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
    set ms := rtrQuadModel fCur (SSeq k)
      (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).1 l)
      (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 l)
      (sSSeq k) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)).2 r)
      (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).2 r)
      (sηSeq k)
    have herr_lt : fNext - ms < (1 - p.omega1) * predRed := by
      have h1 : fNext - ms ≤ L₃ * ‖s_k‖ ^ 3 := (abs_le.mp htay).2
      have h2 : L₃ * ‖s_k‖ ^ 3 < (1 - p.omega1) * ((1 / 2 : ℝ) * μ₀ * ‖s_k‖ ^ 2) := by
        have hsq_pos : 0 < ‖s_k‖ ^ 2 := sq_pos_of_pos hs_pos
        nlinarith only [h2L₃, hsq_pos]
      have h3 : (1 - p.omega1) * ((1 / 2 : ℝ) * μ₀ * ‖s_k‖ ^ 2) ≤ (1 - p.omega1) * predRed :=
        mul_le_mul_of_nonneg_left hpred_low (sub_nonneg.mpr homega1_lt.le)
      linarith only [h1, h2, h3]
    have hrho_gt : p.omega1 < if predRed = 0 then 0 else (fCur - fNext) / predRed := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpred_pos.ne']
      rw [lt_div_iff₀ hpred_pos]
      change p.omega1 * predRed < fCur - fNext
      have hpred_def : predRed = fCur - ms := rfl
      linarith only [herr_lt, hpred_def]
    have hacc_gt : p.rhoPrime < if predRed = 0 then 0 else (fCur - fNext) / predRed :=
      lt_trans homega1_gt hrho_gt
    have hdelta_up : deltaSeq k ≤ deltaSeq (k + 1) := by
      have htau2_le : deltaSeq k ≤ min (p.tau2 * deltaSeq k) p.deltaBar :=
        le_min (by nlinarith only [p.htau2_gt_one, hdelta_pos]) hdelta_le
      rw [hdelta_k, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hrho_gt.le)]
      by_cases hcond :
          (p.omega2 < if predRed = 0 then 0 else (fCur - fNext) / predRed) ∧
            riemNorm (SSeq k) (sSSeq k) (sηSeq k) = deltaSeq k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        exact htau2_le
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    have hnext_up : (SSeq (k + 1), ηSeq (k + 1)) = nextCand := by
      rw [hnext_k]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hacc_gt h
    exact ⟨hrho_gt, hacc_gt, hdelta_up, hnext_up⟩
  have hdelta_ge : ∀ t : ℕ, T₁ ≤ t → 0 < gnorm t → deltaSeq T₁ ≤ deltaSeq t := by
    intro t ht hgt_pos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction m with
    | zero => simp
    | succ j ihj =>
      have hprev_pos : 0 < gnorm (T₁ + j) := by
        by_contra hnot
        have h0 : gnorm (T₁ + j) = 0 := by
          refine le_antisymm (not_lt.mp hnot) ?_
          dsimp only [gnorm, riemNorm_def]; exact Real.sqrt_nonneg _
        have ht0 := hzero_mono (T₁ + j) (T₁ + (j + 1)) (by omega) h0
        linarith
      have hstep := hstep_acc (T₁ + j) (by omega) hprev_pos
      rw [← Nat.add_assoc]
      exact le_trans (ihj (by omega) hprev_pos) hstep.2.2.1
  have hδ₁_pos : 0 < deltaSeq T₁ := (deltaSeq_pos_of_isRTRSequence hrtr T₁).1
  have hev_final : ∀ᶠ t in atTop, gnorm t < min 1 (μ₀ * deltaSeq T₁) :=
    hgnorm_tendsto.eventually (Iio_mem_nhds (lt_min zero_lt_one (mul_pos hμ₀_pos hδ₁_pos)))
  obtain ⟨T₂, hT₂⟩ := hev_final.exists_forall_of_atTop
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have ht_T₁ : T₁ ≤ t := le_trans (le_max_left _ _) ht.le
  have ht_T₂ : T₂ ≤ t := le_trans (le_max_right _ _) ht.le
  change gnorm (t + 1) ≤ c * gnorm t ^ (expTCG + 1)
  by_cases hgt0 : gnorm t = 0
  · have hnext_eq := hzero_stay t hgt0
    have hgnext0 : gnorm (t + 1) = 0 := by
      have h1 : SSeq (t + 1) = SSeq t := congrArg Prod.fst hnext_eq
      have h2 : ηSeq (t + 1) = ηSeq t := congrArg Prod.snd hnext_eq
      dsimp only [gnorm]
      rw [h1, h2]
      exact hgt0
    rw [hgnext0, hgt0, Real.zero_rpow (by linarith), mul_zero]
  · have hgn_nn : 0 ≤ gnorm t := by dsimp only [gnorm, riemNorm_def]; exact Real.sqrt_nonneg _
    have hgt_pos : 0 < gnorm t := lt_of_le_of_ne hgn_nn (Ne.symm hgt0)
    have hgt_lt1 : gnorm t < 1 := lt_of_lt_of_le (hT₂ t ht_T₂) (min_le_left _ _)
    have hgt_lt_del : gnorm t < μ₀ * deltaSeq T₁ :=
      lt_of_lt_of_le (hT₂ t ht_T₂) (min_le_right _ _)
    set hS_t := hS_all t
    set H_t := riemHessNegOp hK β ζ Ψ hΨ_symm x hS_t (ηSeq t)
    set gNeg_t : RiemTangent hS_t := -riemGradVec ρ β ζ hΨ x hS_t (ηSeq t)
    set st_t := tcgRun (tcgPrm t) H_t (MOp t hS_t) gNeg_t (nSteps t)
    set s_t : RiemTangent hS_t := st_t.s
    have hs_eq : (sSSeq t, sηSeq t) = s_t.val := htcg_step t hS_t
    have hs_fst : s_t.val.1 = sSSeq t := (congrArg Prod.fst hs_eq).symm
    have hs_snd : s_t.val.2 = sηSeq t := (congrArg Prod.snd hs_eq).symm
    have hs_norm_eq : riemNorm (SSeq t) (sSSeq t) (sηSeq t) = ‖s_t‖ := by
      rw [riemTangent_norm_eq, hs_fst, hs_snd]
    have hs_le_g : ‖s_t‖ ≤ gnorm t / μ₀ := hstep_le_gnorm t ht_T₁
    have hs_lt_delta : ‖s_t‖ < (tcgPrm t).delta := by
      have hdel_le : deltaSeq T₁ ≤ deltaSeq t := hdelta_ge t ht_T₁ hgt_pos
      have h1 : gnorm t / μ₀ < deltaSeq T₁ := (div_lt_iff₀ hμ₀_pos).mpr (by linarith)
      rw [htcg_delta t]
      exact lt_of_le_of_lt hs_le_g (lt_of_lt_of_le h1 hdel_le)
    have hnb := (hnbhd (SSeq t, ηSeq t) hS_t (hT₁ t ht_T₁).1).2.2
    have hH_pos := riemHessNegOp_symm_pos hK β ζ Ψ hΨ_symm x hS_t (ηSeq t) hμ₀_pos hnb
    have hhalt_t : st_t.halted = true :=
      tcgRun_halted_of_finrank_le (tcgPrm t)
        (riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_t (ηSeq t))
        hH_pos (hM_symm t hS_t) (hM_pos t hS_t) gNeg_t (hnSteps t hS_t)
    have hntrunc_t : st_t.truncated = false := by
      by_contra htr
      have htr_t : st_t.truncated = true := Bool.eq_true_of_not_eq_false htr
      have heq_norm := tcgRun_truncated_imp_norm_eq (tcgPrm t)
        (riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_t (ηSeq t))
        hH_pos (hM_symm t hS_t) (hM_pos t hS_t) gNeg_t (nSteps t) htr_t
      change ‖s_t‖ = (tcgPrm t).delta at heq_norm
      linarith
    have hres_le := tcgRun_residual_le_of_not_truncated (tcgPrm t) (H := H_t)
      (hM_pos t hS_t) gNeg_t (nSteps t) hhalt_t hntrunc_t
    have hg_norm : ‖gNeg_t‖ = gnorm t := by
      rw [riemTangent_norm_eq]
      change riemNorm (SSeq t) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 l)
        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 r) = gnorm t
      exact riemNorm_neg_eq _ _ _
    have hres_norm_eq : ‖gNeg_t + H_t s_t‖ =
        let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
        let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
        riemNorm (SSeq t) (fun l ↦ -g.1 l - h.1 l) (fun r ↦ -g.2 r - h.2 r) := by
      rw [riemTangent_norm_eq]
      have h1 : (gNeg_t + H_t s_t).val.1 =
          fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 l -
            (riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1 l := by
        rw [riemTangent_add_val, Prod.fst_add, riemTangent_neg_val, riemGradVec_val,
          riemHessNegOp_val]
        dsimp only
        rw [hs_fst, hs_snd]
        funext l; exact sub_eq_add_neg _ _
      have h2 : (gNeg_t + H_t s_t).val.2 =
          fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 r -
            (riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2 r := by
        rw [riemTangent_add_val, Prod.snd_add, riemTangent_neg_val, riemGradVec_val,
          riemHessNegOp_val]
        dsimp only
        rw [hs_fst, hs_snd]
        funext r; exact sub_eq_add_neg _ _
      rw [h1, h2]
    have hres_pow :
        (let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
         let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
         riemNorm (SSeq t) (fun l ↦ -g.1 l - h.1 l) (fun r ↦ -g.2 r - h.2 r)) ≤
          gnorm t ^ (expTCG + 1) := by
      rw [← hres_norm_eq]
      have hmin_le : min (‖gNeg_t‖ ^ (tcgPrm t).exponent) (tcgPrm t).kappa ≤
          gnorm t ^ expTCG := by
        rw [hg_norm, htcg_exp t]; exact min_le_left _ _
      have h1 : ‖gNeg_t‖ * min (‖gNeg_t‖ ^ (tcgPrm t).exponent) (tcgPrm t).kappa ≤
          gnorm t * gnorm t ^ expTCG := by
        calc ‖gNeg_t‖ * min (‖gNeg_t‖ ^ (tcgPrm t).exponent) (tcgPrm t).kappa
            ≤ ‖gNeg_t‖ * gnorm t ^ expTCG := mul_le_mul_of_nonneg_left hmin_le (norm_nonneg _)
          _ = gnorm t * gnorm t ^ expTCG := by rw [hg_norm]
      have hpow : gnorm t * gnorm t ^ expTCG = gnorm t ^ (expTCG + 1) := by
        rw [add_comm, Real.rpow_add hgt_pos, Real.rpow_one]
      exact le_trans hres_le (h1.trans_eq hpow)
    have hstep_t := hstep_acc t ht_T₁ hgt_pos
    have hmem_K₀ : (SSeq t, ηSeq t) ∈ K₀ := (hnbhd (SSeq t, ηSeq t) hS_t (hT₁ t ht_T₁).1).1
    have hs_lt_B : ‖s_t‖ < B_step := by
      have h2 : gnorm t < μ₀ * (B_step / 2) := lt_of_lt_of_le (hT₁ t ht_T₁).2 (min_le_right _ _)
      have h3 : gnorm t / μ₀ < B_step / 2 := (div_lt_iff₀ hμ₀_pos).mpr (by linarith)
      linarith [hBstep_pos]
    have hs_lt_rloc : riemNorm (SSeq t) (sSSeq t) (sηSeq t) < r_loc := by
      rw [hs_norm_eq]; exact lt_of_lt_of_le hs_lt_B (min_le_left _ _)
    have hgrad_bd := (hret_bounds (SSeq t, ηSeq t) hmem_K₀ (sSSeq t) (sηSeq t)
      (hrtr.2.2 t).2.1 hs_lt_rloc).2
    have hnext_eq := hstep_t.2.2.2
    have hgn_next : gnorm (t + 1) =
        let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
        let gNext := riemGradPenalized ρ β ζ Ψ x nextCand.1 nextCand.2
        riemNorm nextCand.1 (fun l ↦ -gNext.1 l) (fun r ↦ -gNext.2 r) := by
      have h1 : SSeq (t + 1) = (expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1 :=
        congrArg Prod.fst hnext_eq
      have h2 : ηSeq (t + 1) = (expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2 :=
        congrArg Prod.snd hnext_eq
      dsimp only [gnorm]
      rw [h1, h2]
      exact (riemNorm_neg_eq _ _ _).symm
    have hquad_le : riemNorm (SSeq t) (sSSeq t) (sηSeq t) ^ 2 +
        riemNorm (SSeq t) (sSSeq t) (sηSeq t) *
          riemNorm (SSeq t) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 l)
            (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 r) ≤
        ((1 / μ₀) ^ 2 + 1 / μ₀) * gnorm t ^ (expTCG + 1) := by
      rw [riemNorm_neg_eq, hs_norm_eq]
      have hs_le' : ‖s_t‖ ≤ (1 / μ₀) * gnorm t := by simpa [one_div, div_eq_inv_mul] using hs_le_g
      have hsq1 : ‖s_t‖ ^ 2 ≤ (1 / μ₀) ^ 2 * gnorm t ^ 2 := by
        calc ‖s_t‖ ^ 2 ≤ ((1 / μ₀) * gnorm t) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (mul_nonneg (by positivity) hgn_nn)]
                exact hs_le')
          _ = (1 / μ₀) ^ 2 * gnorm t ^ 2 := by ring
      have hsq2 : ‖s_t‖ * gnorm t ≤ (1 / μ₀) * gnorm t ^ 2 := by
        calc ‖s_t‖ * gnorm t ≤ ((1 / μ₀) * gnorm t) * gnorm t :=
              mul_le_mul_of_nonneg_right hs_le' hgn_nn
          _ = (1 / μ₀) * gnorm t ^ 2 := by ring
      have hrpow_sq : gnorm t ^ 2 ≤ gnorm t ^ (expTCG + 1) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hgt_pos hgt_lt1.le (by linarith)
      have hcomb : ‖s_t‖ ^ 2 + ‖s_t‖ * gnorm t ≤ ((1 / μ₀) ^ 2 + 1 / μ₀) * gnorm t ^ 2 := by
        linarith
      have hcoeff_nn : 0 ≤ (1 / μ₀) ^ 2 + 1 / μ₀ := by positivity
      exact le_trans hcomb (mul_le_mul_of_nonneg_left hrpow_sq hcoeff_nn)
    rw [hgn_next]
    refine le_trans hgrad_bd ?_
    have hsum_le :
        (let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
         let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
         riemNorm (SSeq t) (fun l ↦ -g.1 l - h.1 l) (fun r ↦ -g.2 r - h.2 r) +
           C_grad * (riemNorm (SSeq t) (sSSeq t) (sηSeq t) ^ 2 +
             riemNorm (SSeq t) (sSSeq t) (sηSeq t) *
               riemNorm (SSeq t) (fun l ↦ -g.1 l) (fun r ↦ -g.2 r))) ≤
          (1 + C_grad * ((1 / μ₀) ^ 2 + 1 / μ₀)) * gnorm t ^ (expTCG + 1) := by
      have h1 := add_le_add hres_pow (mul_le_mul_of_nonneg_left hquad_le hCgrad_pos.le)
      linarith
    have hc_le : C_lip * (1 + C_grad * ((1 / μ₀) ^ 2 + 1 / μ₀)) ≤ c := le_max_right _ _
    calc C_lip * _
        ≤ C_lip * ((1 + C_grad * ((1 / μ₀) ^ 2 + 1 / μ₀)) * gnorm t ^ (expTCG + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le hClip_pos.le
      _ = (C_lip * (1 + C_grad * ((1 / μ₀) ^ 2 + 1 / μ₀))) * gnorm t ^ (expTCG + 1) := by ring
      _ ≤ c * gnorm t ^ (expTCG + 1) :=
          mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hgn_nn _)

end LocalSuperlinearConvergence

end Papers.arxiv_2104_14957
