module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04918.ConvergenceCorollaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pathwise Fixed-Radius Witness and Joint Non-Vacuity Witness

Provides the fixed-radius `cubicBowl2D` analysis for Corollary `cor:convergence2` (d) (`main.tex`
lines 1746–1780) and the joint intended-domain non-vacuity witness on a non-Lipschitzian
directionally Lipschitz function:

1. `erratum4_fixed_radius_cluster_not_clarke_stationary` (`cor:convergence2` (d), Section 3.1,
   lines 1746–1780): on `f(x₁, x₂) = ((2 x₁ - 1) ^ 3 + 1) / 6 + 100 x₂ ^ 2` (`C^∞` on `ℝ²`) with
   `ε_{opt} = ε_0 = 1`, `ν_{opt} = ν_0 = 0`, `θ_ν = 0`, `θ_ε = 1`, `m = 3`, a deterministic
   measure-zero `GSRun f univ P` (sampling along `x₁ = 1/2`) has `x^k = (0, 2^{-(k+2)}) → (0, 0)`,
   `‖g^k‖ → 0`, and `(0, 0) ∈ ⋂_{δ > 0} G_{1 + δ}(0, 0)` with `(0, 0) ∉ ∂_C f(0, 0) = {(1, 0)}`
   (showing why the proof at line 1779 cannot argue deterministically from `ε_k → 0`), whereas for
   every adapted run `IsAdaptedGSRun R_ad`, `gsProductMeasure`-almost surely every bounded-below
   infinite trajectory with `inf_k ‖g^k‖ = 0` satisfies `(0, 0) ∈ ∂_C f(x̄)` at every cluster point.
2. `joint_nonvacuity_nonlipschitz_witness`: on `f(x) = if x ≤ 0 then x else √x` (`D = {0}ᶜ`),
   `SatisfiesHypothesisH f D`, `IsDirectionallyLipschitz f`, `IsACOnSegmentsOn f univ`, and all
   three regularity conditions in `(11)` at `x̄ = 0` hold simultaneously.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace Pointwise ENNReal NNReal

namespace Papers.arxiv_2107_04918

section NonVacuityWitness

private lemma innerErealClarkeSubdiff_coe_eq_singleton_of_contDiff_nw {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : ContDiff ℝ 1 f) (x : H) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) x = {gradient f x} := by
  have hstrict : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x := by
    have h1 :=
      hf.contDiffAt.hasStrictFDerivAt (hf.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
    have hgrad : fderiv ℝ f x = innerSL ℝ (gradient f x) := by
      ext v
      rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
    rwa [hgrad] at h1
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf.locallyLipschitz x
  rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip,
    hstrict.clarkeGradSubdiff_eq_singleton]

/-! ### Pathwise vs. Almost-Sure Fixed-Radius Behavior (`cor:convergence2` (d)) -/

private noncomputable def cubicBowl2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2

private noncomputable def coord2DCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toFun x := x.ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))

private lemma coord2DCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coord2DCLM i x = x.ofLp i := rfl

private lemma cubicBowl2D_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cubicBowl2D
      (((2 * x.ofLp 0 - 1) ^ 2) • coord2DCLM 0 + (200 * x.ofLp 1) • coord2DCLM 1) x := by
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) (coord2DCLM 0) x :=
    (coord2DCLM 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) (coord2DCLM 1) x :=
    (coord2DCLM 1).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((2 * z.ofLp 0 - 1) ^ 3 + 1) / 6)
      (((2 * x.ofLp 0 - 1) ^ 2) • coord2DCLM 0) x := by
    have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z.ofLp 0 - 1)
        ((2 : ℝ) • coord2DCLM 0) x :=
      (hp0.const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hb := ((ha.pow 3).add_const (1 : ℝ)).mul_const ((1 / 6 : ℝ))
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((2 * z.ofLp 0 - 1) ^ 3 + 1) * (1 / 6 : ℝ)) =
        fun z ↦ ((2 * z.ofLp 0 - 1) ^ 3 + 1) / 6 := by
      funext z; ring
    rw [hfun] at hb
    convert hb using 1
    ext v; simp [coord2DCLM_apply]; ring
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 100 * (z.ofLp 1) ^ 2)
      ((200 * x.ofLp 1) • coord2DCLM 1) x := by
    have hb := (hp1.pow 2).const_mul (100 : ℝ)
    convert hb using 1
    ext v; simp [coord2DCLM_apply]; ring
  exact h1.add h2

private lemma cubicBowl2D_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient cubicBowl2D x = !₂[(2 * x.ofLp 0 - 1) ^ 2, 200 * x.ofLp 1] := by
  rw [(cubicBowl2D_hasFDerivAt x).hasGradientAt.gradient]
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  simp [coord2DCLM_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma cubicBowl2D_contDiff : ContDiff ℝ 1 cubicBowl2D := by
  have hp0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
    (coord2DCLM 0).contDiff
  have hp1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) :=
    (coord2DCLM 1).contDiff
  have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((2 * z.ofLp 0 - 1) ^ 3 + 1) / 6) := by
    have h : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (((2 : ℝ) * z.ofLp 0 - (1 : ℝ)) ^ 3 + (1 : ℝ)) * (1 / 6 : ℝ)) :=
      (((((contDiff_const (c := (2 : ℝ))).mul hp0).sub
        (contDiff_const (c := (1 : ℝ)))).pow 3).add
        (contDiff_const (c := (1 : ℝ)))).mul (contDiff_const (c := (1 / 6 : ℝ)))
    convert h using 1
    funext z; ring
  exact h1.add ((contDiff_const (c := (100 : ℝ))).mul (hp1.pow 2))

/-- **Deterministic vs. Almost-Sure Fixed-Radius Behavior (`cor:convergence2` (d),
`main.tex` lines 1746–1780)**: for `f(x₁, x₂) = ((2 x₁ - 1) ^ 3 + 1) / 6 + 100 x₂ ^ 2` on `ℝ²`
(`C^∞` everywhere) with `ε_{opt} = ε_0 = 1`, `ν_{opt} = ν_0 = 0`, `θ_ν = 0`, `θ_ε = 1`, `m = 3`,
`β = γ = 1/2`:
1. There exists a deterministic measure-zero `GSRun f univ P` (sampling along `x₁ = 1/2`) with
   `x^k = (0, 2^{-(k+2)}) → (0, 0)`, `‖g^k‖ → 0`, and `(0, 0) ∈ ⋂_{δ > 0} G_{1 + δ}(0, 0)` yet
   `(0, 0) ∉ ∂_C f(0, 0) = {(1, 0)}` (demonstrating why the proof at line 1779 requires
   almost-sure Borel–Cantelli sampling at fixed radius rather than `ε_k → 0`).
2. For every adapted run `IsAdaptedGSRun R_ad`, `gsProductMeasure`-almost surely every
   bounded-below infinite trajectory with `inf_k ‖g^k‖ = 0` satisfies `(0, 0) ∈ ∂_C f(x̄)` at
   every cluster point `x̄`. -/
theorem erratum4_fixed_radius_cluster_not_clarke_stationary :
    ∃ P : GSParams (EuclideanSpace ℝ (Fin 2)),
      Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2) ∧
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2) ∧
      IsACOnSegmentsOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2) univ ∧
      P.nuOpt = 0 ∧ P.nu0 = 0 ∧ 0 < P.epsOpt ∧ P.eps0 = P.epsOpt ∧
      P.thetaNu = 0 ∧ P.thetaEps = 1 ∧
      (∃ R : GSRun (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2) univ P,
        (∀ k, k ∈ R.active) ∧
        (∀ k, R.x (k + 1) ≠ R.x k) ∧
        (¬ ∃ nubar > 0, ∀ k, nubar ≤ ‖R.g k‖) ∧
        Tendsto R.x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈
          (⋂ δ > 0, gradHull (fun x : EuclideanSpace ℝ (Fin 2) ↦
            ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2) univ
            (P.epsOpt + δ) 0) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ VariationalAnalysis.innerErealClarkeSubdiff
          (fun z : EuclideanSpace ℝ (Fin 2) ↦
            ((((2 * z.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (z.ofLp 1) ^ 2 : ℝ) : EReal)) 0) ∧
      (∀ [MeasureSpace (EuclideanSpace ℝ (Fin 2))] [BorelSpace (EuclideanSpace ℝ (Fin 2))]
          [(volume : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure]
          (R_ad : (ℕ → StepSample (EuclideanSpace ℝ (Fin 2)) P.m) →
            GSRun (fun x : EuclideanSpace ℝ (Fin 2) ↦
              ((2 * x.ofLp 0 - 1) ^ 3 + 1) / 6 + 100 * (x.ofLp 1) ^ 2) univ P),
        IsAdaptedGSRun R_ad →
        ∀ᵐ ω ∂(gsProductMeasure (H := EuclideanSpace ℝ (Fin 2)) P.m),
          BddBelow (range (fun k ↦
            ((2 * ((R_ad ω).x k).ofLp 0 - 1) ^ 3 + 1) / 6 +
              100 * (((R_ad ω).x k).ofLp 1) ^ 2)) →
          (∀ k, k ∈ (R_ad ω).active) →
          (¬ ∃ nubar > 0, ∀ k, nubar ≤ ‖(R_ad ω).g k‖) →
          ∀ xbar : EuclideanSpace ℝ (Fin 2), MapClusterPt xbar atTop (R_ad ω).x →
            (0 : EuclideanSpace ℝ (Fin 2)) ∈ VariationalAnalysis.innerErealClarkeSubdiff
              (fun z : EuclideanSpace ℝ (Fin 2) ↦
                ((((2 * z.ofLp 0 - 1) ^ 3 + 1) / 6 +
                  100 * (z.ofLp 1) ^ 2 : ℝ) : EReal)) xbar) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let xSeq : ℕ → H := fun k ↦ !₂[0, (1 / 2 : ℝ) ^ (k + 2)]
  let sSeq : ℕ → H := fun k ↦ !₂[1 / 2, (1 / 2 : ℝ) ^ (k + 2)]
  let gSeq : ℕ → H := fun k ↦ !₂[0, 200 * (1 / 2 : ℝ) ^ (k + 2)]
  let tSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3)
  have hg_norm : ∀ k, ‖gSeq k‖ = 200 * (1 / 2 : ℝ) ^ (k + 2) := by
    intro k
    rw [EuclideanSpace.norm_eq]
    simp only [gSeq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq (by positivity)
  have hdir : ∀ k, -‖gSeq k‖⁻¹ • gSeq k = (!₂[0, -1] : H) := by
    intro k
    rw [hg_norm k]
    have hpos : (0 : ℝ) < 200 * (1 / 2 : ℝ) ^ (k + 2) := by positivity
    ext i; fin_cases i
    · change -(200 * (1 / 2 : ℝ) ^ (k + 2))⁻¹ * 0 = 0
      ring
    · change -(200 * (1 / 2 : ℝ) ^ (k + 2))⁻¹ * (200 * (1 / 2 : ℝ) ^ (k + 2)) = -1
      field_simp [hpos.ne']
  let P : GSParams H := {
    epsOpt := 1, nuOpt := 0, eps0 := 1, nu0 := 0, m := 3,
    beta := 1 / 2, gamma := 1 / 2, thetaEps := 1, thetaNu := 0,
    hm := by simp [H],
    hepsOpt := by norm_num, hnuOpt := by norm_num,
    heps0 := by norm_num, heps0_pos := by norm_num, hnu0 := by norm_num,
    hbeta := ⟨by norm_num, by norm_num⟩, hgamma := ⟨by norm_num, by norm_num⟩,
    hthetaEps := ⟨by norm_num, by norm_num⟩, hthetaNu := ⟨by norm_num, by norm_num⟩
  }
  let R : GSRun cubicBowl2D univ P := {
    x := xSeq
    sample := fun k _ ↦ sSeq k
    g := gSeq
    eps := fun _ ↦ 1
    nu := fun _ ↦ 0
    t := tSeq
    active := univ
    hx0 := mem_univ _
    heps0 := rfl
    hnu0 := rfl
    hactive0 := mem_univ 0
    hsample_ball := fun k _ _ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      simp [sSeq, xSeq, Fin.sum_univ_two]
      norm_num
    hg_def := fun k _ ↦ by
      have hgx : gradient cubicBowl2D (xSeq k) = !₂[1, 200 * (1 / 2 : ℝ) ^ (k + 2)] := by
        rw [cubicBowl2D_gradient]; simp [xSeq]
      have hgs : gradient cubicBowl2D (sSeq k) = gSeq k := by
        rw [cubicBowl2D_gradient]; simp [sSeq, gSeq]
      have hset : insert (gradient cubicBowl2D (xSeq k))
          (range (fun _ : Fin P.m ↦ gradient cubicBowl2D (sSeq k))) =
          {!₂[1, 200 * (1 / 2 : ℝ) ^ (k + 2)], gSeq k} := by
        ext v; simp [hgx, hgs]
      rw [hset]
      set S : Set H := {!₂[1, 200 * (1 / 2 : ℝ) ^ (k + 2)], gSeq k}
      have hfin : S.Finite := (Set.finite_singleton _).insert _
      have hcl : IsClosed (convexHull ℝ S) := (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      have hne : (convexHull ℝ S).Nonempty :=
        ⟨gSeq k, subset_convexHull ℝ S (by simp [S])⟩
      have hg_mem_ch : gSeq k ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      refine eq_projConvex_of_norm_le_infDist hcl hconv hg_mem_ch ?_
      have hle_ball : convexHull ℝ S ⊆ {w : H | ‖gSeq k‖ ≤ ‖w‖} := by
        have hconv_half : Convex ℝ {w : H | ⟪gSeq k, w⟫_ℝ ≥ ‖gSeq k‖ ^ 2} := by
          intro u hu v hv a b ha hb hab
          dsimp at hu hv ⊢
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          nlinarith
        have hsub_half : convexHull ℝ S ⊆ {w : H | ⟪gSeq k, w⟫_ℝ ≥ ‖gSeq k‖ ^ 2} := by
          refine convexHull_min ?_ hconv_half
          rintro w (rfl | rfl)
          · dsimp [gSeq]
            rw [hg_norm k, PiLp.inner_apply, Fin.sum_univ_two]
            change (200 * (1 / 2 : ℝ) ^ (k + 2)) ^ 2 ≤
              1 * 0 + (200 * (1 / 2 : ℝ) ^ (k + 2)) * (200 * (1 / 2 : ℝ) ^ (k + 2))
            exact le_of_eq (by ring)
          · dsimp; exact (real_inner_self_eq_norm_sq (gSeq k)).ge
        intro w hw
        have h1 : ‖gSeq k‖ ^ 2 ≤ ⟪gSeq k, w⟫_ℝ := hsub_half hw
        have hcs := real_inner_le_norm (gSeq k) w
        have hg_pos : 0 < ‖gSeq k‖ := by rw [hg_norm k]; positivity
        exact le_of_mul_le_mul_left (by rw [← sq]; exact h1.trans hcs) hg_pos
      exact (Metric.le_infDist hne).2 fun w hw ↦ by
        rw [dist_zero_left]; exact hle_ball hw
    hactive_succ := fun k ↦ by
      refine ⟨fun _ ↦ ⟨mem_univ _, fun _ ↦ mem_univ _, ?_⟩, fun _ ↦ mem_univ _⟩
      rintro (hgrad0 | ⟨hgn, _⟩)
      · have h0 := congr_arg (fun v : H ↦ v.ofLp 0) hgrad0
        rw [cubicBowl2D_gradient] at h0
        simp [xSeq] at h0
      · rw [hg_norm k] at hgn
        dsimp [P] at hgn
        linarith [show (0 : ℝ) < 200 * (1 / 2 : ℝ) ^ (k + 2) by positivity]
    hstep_null := fun k _ hgn ↦ by
      rw [hg_norm k] at hgn
      linarith [show (0 : ℝ) < 200 * (1 / 2 : ℝ) ^ (k + 2) by positivity]
    hstep_armijo := fun k _ _ ↦ by
      have hstep_eq : xSeq k + tSeq k • (-‖gSeq k‖⁻¹ • gSeq k) = xSeq (k + 1) := by
        rw [hdir k]
        ext i; fin_cases i
        · change (0 : ℝ) + (1 / 2 : ℝ) ^ (k + 3) * 0 = 0
          ring
        · change (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 3) * (-1) =
            (1 / 2 : ℝ) ^ (k + 1 + 2)
          rw [pow_succ']
          ring
      have hdec : cubicBowl2D (xSeq (k + 1)) <
          cubicBowl2D (xSeq k) - (1 / 2 : ℝ) * tSeq k * ‖gSeq k‖ := by
        rw [hg_norm k]
        change ((2 * (0 : ℝ) - 1) ^ 3 + 1) / 6 + 100 * ((1 / 2 : ℝ) ^ (k + 1 + 2)) ^ 2 <
          ((2 * (0 : ℝ) - 1) ^ 3 + 1) / 6 + 100 * ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 -
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * (200 * (1 / 2 : ℝ) ^ (k + 2))
        have h1 : (1 / 2 : ℝ) ^ (k + 1 + 2) = (1 / 2 : ℝ) ^ (k + 3) := by ring_nf
        have h2 : (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
          rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
        rw [h1, h2]
        have hp : 0 < ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 := sq_pos_of_pos (by positivity)
        linarith
      refine ⟨rfl, rfl, ⟨k + 3, rfl, ?_, fun j' hj' ↦ ?_⟩, mem_univ _,
        fun _ ↦ hstep_eq.symm, hdec, ?_⟩
      · rw [hstep_eq]; exact hdec
      · rw [hdir k, hg_norm k]
        change ((2 * (0 : ℝ) - 1) ^ 3 + 1) / 6 + 100 * ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 -
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j' * (200 * (1 / 2 : ℝ) ^ (k + 2)) ≤
          ((2 * ((0 : ℝ) + (1 / 2 : ℝ) ^ j' * 0) - 1) ^ 3 + 1) / 6 +
            100 * ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ j' * (-1)) ^ 2
        have hpow_ge : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ j' :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hsq_nn : 0 ≤ 100 * ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ j' * (-1)) ^ 2 := by
          positivity
        have hdiff_le : ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ j' * (1 / 2 : ℝ) ^ (k + 2) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)
        linarith
      · rw [hstep_eq, sub_self, norm_zero]
        dsimp [tSeq]; positivity
  }
  have hf_lip : LocallyLipschitz cubicBowl2D := fun x ↦ cubicBowl2D_contDiff.locallyLipschitz x
  have hf_ac : IsACOnSegmentsOn cubicBowl2D univ := LocallyLipschitz.isACOnSegmentsOn hf_lip
  refine ⟨P, cubicBowl2D_contDiff.continuous, cubicBowl2D_contDiff, hf_ac,
    rfl, rfl, zero_lt_one, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨R, fun _ ↦ trivial, fun k hne ↦ ?_, fun ⟨nubar, hnu_pos, hnu_le⟩ ↦ ?_, ?_, ?_, ?_⟩
    · have h1 : (1 / 2 : ℝ) ^ (k + 1 + 2) = (1 / 2 : ℝ) ^ (k + 2) :=
        congr_arg (fun v : H ↦ v.ofLp 1) hne
      rw [pow_succ'] at h1
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) by positivity]
    · have ht : Tendsto (fun k : ℕ ↦ 200 * (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 2)).const_mul 200
      obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hnu_pos)).exists
      have hle := hnu_le k
      dsimp [R] at hle; rw [hg_norm k] at hle
      linarith
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have ht : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 2)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hdist : dist (R.x k) (0 : H) = (1 / 2 : ℝ) ^ (k + 2) := by
        rw [dist_zero_right]
        dsimp [R, xSeq]
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          Real.norm_eq_abs, sq_abs]
        exact Real.sqrt_sq (by positivity)
      rw [hdist]
      have hN' := hN k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2))] at hN'
      exact hN'
    · rw [mem_iInter₂]
      intro δ hδ
      have hgrad_half : gradient cubicBowl2D (!₂[1 / 2, 0] : H) = 0 := by
        rw [cubicBowl2D_gradient]; ext i; fin_cases i <;> simp
      suffices gradient cubicBowl2D (!₂[1 / 2, 0] : H) ∈ gradHull cubicBowl2D univ (1 + δ) 0 by
        rwa [hgrad_half] at this
      refine gradient_mem_gradHull cubicBowl2D univ ?_ (mem_univ _)
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
      linarith
    · change (0 : H) ∉
        VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (cubicBowl2D z : EReal)) 0
      rw [innerErealClarkeSubdiff_coe_eq_singleton_of_contDiff_nw cubicBowl2D_contDiff (0 : H)]
      intro hmem
      rw [mem_singleton_iff] at hmem
      have hcoord := congr_arg (fun v : H ↦ v.ofLp 0) hmem
      rw [cubicBowl2D_gradient] at hcoord
      simp at hcoord
  · intro _ _ _ R_ad hR_ad
    have hH : SatisfiesHypothesisH cubicBowl2D univ :=
      ⟨cubicBowl2D_contDiff.continuous, isOpen_univ, cubicBowl2D_contDiff.contDiffOn, by simp⟩
    have hae := gs_convergence_fixed_radius_ae hH hf_ac
      (P := P) rfl rfl zero_lt_one rfl rfl rfl hR_ad
    filter_upwards [hae] with ω hω hbdd hall_act hnot_inf xbar hxbar
    rcases hω.2 with ⟨k₀, _, _, _, hk₀_not⟩ | ⟨_, _, hbot⟩ | ⟨_, _, hpos, _⟩ |
        ⟨_, _, _, hclust⟩
    · exact absurd (hall_act (k₀ + 1)) hk₀_not
    · obtain ⟨fbar, hfbar⟩ := hbdd
      obtain ⟨N, hN⟩ := (tendsto_atBot.1 hbot (fbar - 1)).exists
      have hle := hfbar (mem_range_self N)
      change cubicBowl2D ((R_ad ω).x N) ≤ fbar - 1 at hN
      change fbar ≤ cubicBowl2D ((R_ad ω).x N) at hle
      linarith
    · exact absurd hpos hnot_inf
    · exact (hclust xbar hxbar).2.2 hf_lip

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

private noncomputable def nonLipHingeSqrt (x : ℝ) : ℝ :=
  if x ≤ 0 then x else Real.sqrt x

private lemma nonLipHingeSqrt_continuous : Continuous nonLipHingeSqrt := by
  have heq : nonLipHingeSqrt = fun x : ℝ ↦ min x 0 + Real.sqrt (max x 0) := by
    funext x; dsimp [nonLipHingeSqrt]; split_ifs with hx
    · simp [min_eq_left hx, max_eq_right hx]
    · push Not at hx
      simp [min_eq_right hx.le, max_eq_left hx.le]
  rw [heq]
  exact (continuous_id.min continuous_const).add
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const))

private lemma nonLipHingeSqrt_hypothesisH :
    SatisfiesHypothesisH nonLipHingeSqrt ({0}ᶜ : Set ℝ) where
  continuous_f := nonLipHingeSqrt_continuous
  isOpen_D := isOpen_compl_singleton
  contDiffOn_D := by
    intro x hx
    rw [mem_compl_iff, mem_singleton_iff] at hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have heq : nonLipHingeSqrt =ᶠ[𝓝 x] fun z : ℝ ↦ z := by
        filter_upwards [Iio_mem_nhds hneg] with z hz
        simp [nonLipHingeSqrt, hz.le]
      have hid : ContDiffAt ℝ 1 (fun z : ℝ ↦ z) x := contDiffAt_id
      exact (hid.congr_of_eventuallyEq heq).contDiffWithinAt
    · exact absurd rfl hx
    · have heq : nonLipHingeSqrt =ᶠ[𝓝 x] fun z : ℝ ↦ Real.sqrt z := by
        filter_upwards [Ioi_mem_nhds hpos] with z hz
        simp [nonLipHingeSqrt, not_le.2 hz]
      have hsq : ContDiffAt ℝ 1 Real.sqrt x := (contDiffAt_id (x := x)).sqrt hpos.ne'
      exact (hsq.congr_of_eventuallyEq heq).contDiffWithinAt
  ae_mem_D := by simp

private lemma nonLipHingeSqrt_grad_ge_one {y : ℝ} (hy : y ≠ 0) (hy_lt : y < 1 / 4) :
    1 ≤ gradient nonLipHingeSqrt y := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have heq : nonLipHingeSqrt =ᶠ[𝓝 y] fun z : ℝ ↦ z := by
      filter_upwards [Iio_mem_nhds hneg] with z hz
      simp [nonLipHingeSqrt, hz.le]
    have hd := (hasDerivAt_id y).congr_of_eventuallyEq heq
    rw [hd.hasGradientAt.gradient]
    simp
  · exact absurd rfl hy
  · have heq : nonLipHingeSqrt =ᶠ[𝓝 y] fun z : ℝ ↦ Real.sqrt z := by
      filter_upwards [Ioi_mem_nhds hpos] with z hz
      simp [nonLipHingeSqrt, not_le.2 hz]
    have hd := ((hasDerivAt_id y).sqrt hpos.ne').congr_of_eventuallyEq heq
    rw [hd.hasGradientAt.gradient]
    simp only [id_eq, RCLike.conj_to_real]
    have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.2 hpos
    have hsq_lt : Real.sqrt y < 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt hpos.le (by norm_num; linarith)
    rw [one_le_div (by positivity)]
    linarith

private lemma nonLipHingeSqrt_ac_interval (u₀ u₁ : ℝ) :
    AbsolutelyContinuousOnInterval nonLipHingeSqrt u₀ u₁ := by
  have h1 : ∀ a b : ℝ, a ≤ b → nonLipHingeSqrt b - nonLipHingeSqrt a ≤
      (b - a) + (Real.sqrt (max b 0) - Real.sqrt (max a 0)) := by
    intro a b hab
    dsimp [nonLipHingeSqrt]
    split_ifs with hb ha ha
    · rw [max_eq_right hb, max_eq_right ha]; ring_nf; exact le_rfl
    · push Not at ha
      linarith
    · push Not at hb
      rw [max_eq_left hb.le, max_eq_right ha, Real.sqrt_zero, sub_zero]
      linarith
    · push Not at hb ha
      rw [max_eq_left hb.le, max_eq_left ha.le]
      linarith
  have hmono : Monotone nonLipHingeSqrt := by
    intro a b hab
    dsimp [nonLipHingeSqrt]
    split_ifs with hb ha ha
    · exact hab
    · exact hb.trans (Real.sqrt_nonneg b)
    · push Not at hb; linarith
    · exact Real.sqrt_le_sqrt hab
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  let r : ℝ := min (1 / 4 : ℝ) ((ε / 4) ^ 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
  have hsqrt_r : Real.sqrt r ≤ ε / 4 := by
    calc Real.sqrt r ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = ε / 4 := Real.sqrt_sq (by linarith)
  let δ : ℝ := min 1 ((ε / 4) * (2 * Real.sqrt r))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (mul_pos (by linarith) (by positivity))
  refine ⟨δ, hδ_pos, fun E hE hsum ↦ ?_⟩
  have hbound_interval : ∀ a b : ℝ, a ≤ b →
      nonLipHingeSqrt b - nonLipHingeSqrt a ≤
        (1 + 1 / (2 * Real.sqrt r)) * (b - a) +
          (Real.sqrt (min (max b 0) r) - Real.sqrt (min (max a 0) r)) := by
    intro a b hab
    have hsplit : Real.sqrt (max b 0) - Real.sqrt (max a 0) ≤
        (Real.sqrt (min (max b 0) r) - Real.sqrt (min (max a 0) r)) +
          (1 / (2 * Real.sqrt r)) * (b - a) := by
      let u := max a 0
      let v := max b 0
      have huv : u ≤ v := max_le_max_right 0 hab
      have hu_nn : 0 ≤ u := le_max_right a 0
      have hv_nn : 0 ≤ v := le_max_right b 0
      by_cases hv_le : v ≤ r
      · rw [min_eq_left hv_le, min_eq_left (huv.trans hv_le)]
        have : 0 ≤ (1 / (2 * Real.sqrt r)) * (b - a) := by positivity
        linarith
      · push Not at hv_le
        rw [min_eq_right hv_le.le]
        have hb_nn : 0 ≤ b := by
          by_contra h; push Not at h
          have hv0 : v = 0 := max_eq_right h.le
          linarith
        by_cases hu_le : u ≤ r
        · rw [min_eq_left hu_le]
          have hdiff_sqrt : Real.sqrt v - Real.sqrt r ≤ (v - r) / (2 * Real.sqrt r) := by
            have hprod : (Real.sqrt v - Real.sqrt r) * (Real.sqrt v + Real.sqrt r) = v - r := by
              nlinarith [Real.sq_sqrt hv_nn, Real.sq_sqrt hr_pos.le]
            rw [le_div_iff₀ (by positivity)]
            calc (Real.sqrt v - Real.sqrt r) * (2 * Real.sqrt r) ≤
                  (Real.sqrt v - Real.sqrt r) * (Real.sqrt v + Real.sqrt r) := by
                    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 (Real.sqrt_le_sqrt hv_le.le))
                    linarith [Real.sqrt_le_sqrt hv_le.le]
              _ = v - r := hprod
          have hvr : v - r ≤ b - a := by
            have hv_eq : v = b := max_eq_left hb_nn
            have ha_le : a ≤ r := (le_max_left a 0).trans hu_le
            linarith
          rw [div_eq_mul_inv] at hdiff_sqrt
          rw [one_div]
          have : (v - r) * (2 * Real.sqrt r)⁻¹ ≤ (2 * Real.sqrt r)⁻¹ * (b - a) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hvr (by positivity)
          linarith
        · push Not at hu_le
          rw [min_eq_right hu_le.le, sub_self, zero_add]
          have ha_nn : 0 ≤ a := by
            by_contra h; push Not at h
            have hu0 : u = 0 := max_eq_right h.le
            linarith
          have hdiff_sqrt : Real.sqrt v - Real.sqrt u ≤ (v - u) / (2 * Real.sqrt r) := by
            have hprod : (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = v - u := by
              nlinarith [Real.sq_sqrt hv_nn, Real.sq_sqrt hu_nn]
            rw [le_div_iff₀ (by positivity)]
            calc (Real.sqrt v - Real.sqrt u) * (2 * Real.sqrt r) ≤
                  (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
                    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 (Real.sqrt_le_sqrt huv))
                    linarith [Real.sqrt_le_sqrt hv_le.le, Real.sqrt_le_sqrt hu_le.le]
              _ = v - u := hprod
          have hvu : v - u = b - a := by
            rw [show v = b from max_eq_left hb_nn, show u = a from max_eq_left ha_nn]
          rw [div_eq_mul_inv, hvu] at hdiff_sqrt
          rw [one_div]
          have hcomm : (b - a) * (2 * Real.sqrt r)⁻¹ = (2 * Real.sqrt r)⁻¹ * (b - a) := mul_comm _ _
          linarith
    linarith [h1 a b hab]
  let g : ℝ → ℝ := fun z ↦ Real.sqrt (min (max z 0) r)
  have hg_mono : Monotone g := fun a b hab ↦
    Real.sqrt_le_sqrt (min_le_min_right r (max_le_max_right 0 hab))
  have hg_nonneg : ∀ z, 0 ≤ g z := fun _ ↦ Real.sqrt_nonneg _
  have hg_le_sqrt : ∀ z, g z ≤ Real.sqrt r := fun z ↦ Real.sqrt_le_sqrt (min_le_right _ _)
  have hg_sum_pos : ∀ (n : ℕ) (t : Finset (ℝ × ℝ)), t.card = n →
      ∀ (hne : t.Nonempty),
      (t : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Ioo p.1 p.2) →
      (∀ p ∈ t, p.1 < p.2) →
      ∑ p ∈ t, (g p.2 - g p.1) ≤ Real.sqrt r - g (t.inf' hne fun p ↦ p.1) := by
    intro n
    induction n with
    | zero =>
      intro t ht hne _ _
      exact absurd (Finset.card_eq_zero.1 ht) hne.ne_empty
    | succ n ih =>
      intro t ht hne hdisj_t hlt_t
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image t (fun p ↦ p.1) hne
      have hinf_eq : t.inf' hne (fun p ↦ p.1) = p₀.1 :=
        le_antisymm (Finset.inf'_le _ hp₀_mem)
          (Finset.le_inf' hne _ fun p hp ↦ hp₀_min p hp)
      rw [hinf_eq, ← Finset.add_sum_erase t _ hp₀_mem]
      let t' := t.erase p₀
      rcases t'.eq_empty_or_nonempty with ht'_empty | ht'_ne
      · simp [t', ht'_empty]
        linarith [hg_le_sqrt p₀.2]
      · have ht'_card : t'.card = n := by rw [Finset.card_erase_of_mem hp₀_mem, ht]; simp
        have hdisj_t' : (t' : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Ioo p.1 p.2) :=
          hdisj_t.subset (Finset.coe_subset.2 (Finset.erase_subset _ _))
        have hlt_t' : ∀ p ∈ t', p.1 < p.2 := fun p hp ↦ hlt_t p (Finset.mem_of_mem_erase hp)
        have hih := ih t' ht'_card ht'_ne hdisj_t' hlt_t'
        have hp₀_le_inf : p₀.2 ≤ t'.inf' ht'_ne (fun p ↦ p.1) := by
          refine Finset.le_inf' ht'_ne _ fun q hq ↦ ?_
          have hq_mem : q ∈ t := Finset.mem_of_mem_erase hq
          have hdisj_pq := hdisj_t hp₀_mem hq_mem (Finset.ne_of_mem_erase hq).symm
          have hpq1 : p₀.1 ≤ q.1 := hp₀_min q hq_mem
          have hp₀_lt : p₀.1 < p₀.2 := hlt_t p₀ hp₀_mem
          have hq_lt : q.1 < q.2 := hlt_t q hq_mem
          by_contra hnot
          push Not at hnot
          let m := (q.1 + min p₀.2 q.2) / 2
          have hm1 : m ∈ Ioo p₀.1 p₀.2 := by
            dsimp [m]
            exact ⟨by linarith [lt_min hnot hq_lt], by linarith [min_le_left p₀.2 q.2]⟩
          have hm2 : m ∈ Ioo q.1 q.2 := by
            dsimp [m]
            exact ⟨by linarith [lt_min hnot hq_lt], by linarith [min_le_right p₀.2 q.2]⟩
          exact Set.disjoint_left.1 hdisj_pq hm1 hm2
        have hg_mono_inf : g p₀.2 ≤ g (t'.inf' ht'_ne (fun p ↦ p.1)) := hg_mono hp₀_le_inf
        linarith
  let idx := (Finset.range E.1).filter (fun i ↦ (E.2 i).1 ≠ (E.2 i).2)
  let mkPair : ℕ → ℝ × ℝ := fun i ↦ (min (E.2 i).1 (E.2 i).2, max (E.2 i).1 (E.2 i).2)
  have hmk_lt : ∀ i ∈ idx, (mkPair i).1 < (mkPair i).2 := by
    intro i hi
    have hne : (E.2 i).1 ≠ (E.2 i).2 := (Finset.mem_filter.1 hi).2
    rcases lt_trichotomy (E.2 i).1 (E.2 i).2 with hlt | heq | hgt
    · simp [mkPair, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
    · exact absurd heq hne
    · simp [mkPair, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
  have hmk_inj : Set.InjOn mkPair idx := by
    intro i hi j hj hij
    by_contra hne_ij
    have hdisj_ij := hE.2 (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 hne_ij
    have hlt_i := hmk_lt i hi
    let mid := ((mkPair i).1 + (mkPair i).2) / 2
    have hmid_in : ∀ k, mid ∈ Ioo (mkPair k).1 (mkPair k).2 → mid ∈ uIoc (E.2 k).1 (E.2 k).2 := by
      intro k hmk
      rw [Set.uIoc_eq_union, Set.mem_union]
      rcases le_total (E.2 k).1 (E.2 k).2 with hle | hge
      · left; dsimp [mkPair] at hmk; rw [min_eq_left hle, max_eq_right hle] at hmk
        exact ⟨hmk.1, hmk.2.le⟩
      · right; dsimp [mkPair] at hmk; rw [min_eq_right hge, max_eq_left hge] at hmk
        exact ⟨hmk.1, hmk.2.le⟩
    have hmid_ioo_i : mid ∈ Ioo (mkPair i).1 (mkPair i).2 :=
      ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hmid_ioo_j : mid ∈ Ioo (mkPair j).1 (mkPair j).2 := by
      rw [← hij]; exact hmid_ioo_i
    exact Set.disjoint_left.1 hdisj_ij (hmid_in i hmid_ioo_i) (hmid_in j hmid_ioo_j)
  let sPairs : Finset (ℝ × ℝ) := idx.image mkPair
  have hsPairs_disj : (sPairs : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Ioo p.1 p.2) := by
    intro p1 hp1 p2 hp2 hne_p
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp1)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp2)
    have hne_ij : i ≠ j := fun h ↦ hne_p (h ▸ rfl)
    have hdisj_ij := hE.2 (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 hne_ij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hsub_uIoc : ∀ k, x ∈ Ioo (mkPair k).1 (mkPair k).2 → x ∈ uIoc (E.2 k).1 (E.2 k).2 := by
      intro k hxk
      rw [Set.uIoc_eq_union, Set.mem_union]
      rcases le_total (E.2 k).1 (E.2 k).2 with hle | hge
      · left; dsimp [mkPair] at hxk; rw [min_eq_left hle, max_eq_right hle] at hxk
        exact ⟨hxk.1, hxk.2.le⟩
      · right; dsimp [mkPair] at hxk; rw [min_eq_right hge, max_eq_left hge] at hxk
        exact ⟨hxk.1, hxk.2.le⟩
    exact Set.disjoint_left.1 hdisj_ij (hsub_uIoc i hx1) (hsub_uIoc j hx2)
  have hg_sum : ∑ i ∈ Finset.range E.1, (g (max (E.2 i).1 (E.2 i).2) -
      g (min (E.2 i).1 (E.2 i).2)) ≤ Real.sqrt r := by
    have heq1 : ∑ i ∈ Finset.range E.1, (g (max (E.2 i).1 (E.2 i).2) -
        g (min (E.2 i).1 (E.2 i).2)) =
        ∑ i ∈ idx, (g (mkPair i).2 - g (mkPair i).1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range E.1)
        (fun i ↦ (E.2 i).1 ≠ (E.2 i).2)]
      have hzero : ∑ i ∈ (Finset.range E.1).filter (fun i ↦ ¬ (E.2 i).1 ≠ (E.2 i).2),
          (g (max (E.2 i).1 (E.2 i).2) - g (min (E.2 i).1 (E.2 i).2)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have heq : (E.2 i).1 = (E.2 i).2 := not_not.1 (Finset.mem_filter.1 hi).2
        simp [heq]
      linarith
    rw [heq1, ← Finset.sum_image (f := fun p : ℝ × ℝ ↦ g p.2 - g p.1)
      (fun i hi j hj h ↦ hmk_inj hi hj h)]
    rcases sPairs.eq_empty_or_nonempty with hemp | hne
    · dsimp [sPairs] at hemp
      rw [hemp]
      simp [Real.sqrt_nonneg]
    · have h1 := hg_sum_pos sPairs.card sPairs rfl hne hsPairs_disj
        (by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
          exact hmk_lt i hi)
      linarith [hg_nonneg (sPairs.inf' hne fun p ↦ p.1)]
  calc ∑ i ∈ Finset.range E.1, dist (nonLipHingeSqrt (E.2 i).1) (nonLipHingeSqrt (E.2 i).2)
      = ∑ i ∈ Finset.range E.1,
          (nonLipHingeSqrt (max (E.2 i).1 (E.2 i).2) -
            nonLipHingeSqrt (min (E.2 i).1 (E.2 i).2)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases le_total (E.2 i).1 (E.2 i).2 with hle | hge
        · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono hle)),
            max_eq_right hle, min_eq_left hle]
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono hge)),
            max_eq_left hge, min_eq_right hge]
    _ ≤ ∑ i ∈ Finset.range E.1,
          ((1 + 1 / (2 * Real.sqrt r)) * (max (E.2 i).1 (E.2 i).2 - min (E.2 i).1 (E.2 i).2) +
            (g (max (E.2 i).1 (E.2 i).2) - g (min (E.2 i).1 (E.2 i).2))) :=
        Finset.sum_le_sum fun i _ ↦ hbound_interval _ _ (min_le_max)
    _ = (1 + 1 / (2 * Real.sqrt r)) * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) +
          ∑ i ∈ Finset.range E.1,
            (g (max (E.2 i).1 (E.2 i).2) - g (min (E.2 i).1 (E.2 i).2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases le_total (E.2 i).1 (E.2 i).2 with hle | hge
        · rw [max_eq_right hle, min_eq_left hle, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 hle)]
        · rw [max_eq_left hge, min_eq_right hge, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]
    _ < (1 + 1 / (2 * Real.sqrt r)) * δ + Real.sqrt r := by
        have hpos_c : 0 < 1 + 1 / (2 * Real.sqrt r) := by positivity
        nlinarith
    _ ≤ ε := by
        have hδ_le2 : δ ≤ (ε / 4) * (2 * Real.sqrt r) := min_le_right _ _
        have h1 : (1 / (2 * Real.sqrt r)) * δ ≤ ε / 4 := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        have hr_le : r ≤ 1 / 4 := min_le_left _ _
        have hsqrt_le : Real.sqrt r ≤ 1 / 2 := by
          calc Real.sqrt r ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by linarith)
            _ = 1 / 2 := Real.sqrt_sq (by norm_num)
        have htwo_le : 2 * Real.sqrt r ≤ 1 := by linarith
        have hmul_le : (ε / 4) * (2 * Real.sqrt r) ≤ (ε / 4) * 1 :=
          mul_le_mul_of_nonneg_left htwo_le (by linarith)
        have hδ_le_quarter : δ ≤ ε / 4 := by linarith
        linarith

private lemma nonLipHingeSqrt_isACOnSegmentsOn : IsACOnSegmentsOn nonLipHingeSqrt univ := by
  intro x₀ x₁ _
  rcases eq_or_ne x₀ x₁ with rfl | hne
  · simp only [sub_self, smul_zero, add_zero]
    exact (LipschitzWith.const (nonLipHingeSqrt x₀)).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hscale : ∀ {a b : ℝ} (hab : a ≠ b),
        AbsolutelyContinuousOnInterval (fun s : ℝ ↦ nonLipHingeSqrt (a + s • (b - a))) 0 1 := by
      intro a b hab
      have hac := nonLipHingeSqrt_ac_interval a b
      rw [absolutelyContinuousOnInterval_iff] at hac ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hac ε hε
      have hdiff_pos : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
      refine ⟨δ₁ / |b - a|, div_pos hδ₁_pos hdiff_pos, fun E hE hsum ↦ ?_⟩
      let E' : ℕ × (ℕ → ℝ × ℝ) :=
        (E.1, fun i ↦ (a + (E.2 i).1 * (b - a), a + (E.2 i).2 * (b - a)))
      have hsub' : ∀ i ∈ Finset.range E'.1, (E'.2 i).1 ∈ uIcc a b ∧ (E'.2 i).2 ∈ uIcc a b := by
        intro i hi
        have hmem := hE.1 i hi
        rw [uIcc_of_le zero_le_one] at hmem
        refine ⟨?_, ?_⟩
        · rcases le_total a b with hle | hge
          · rw [uIcc_of_le hle]
            exact ⟨by nlinarith [hmem.1.1], by nlinarith [hmem.1.2]⟩
          · rw [uIcc_of_ge hge]
            exact ⟨by nlinarith [hmem.1.2], by nlinarith [hmem.1.1]⟩
        · rcases le_total a b with hle | hge
          · rw [uIcc_of_le hle]
            exact ⟨by nlinarith [hmem.2.1], by nlinarith [hmem.2.2]⟩
          · rw [uIcc_of_ge hge]
            exact ⟨by nlinarith [hmem.2.2], by nlinarith [hmem.2.1]⟩
      have hpair' : (Finset.range E'.1 : Set ℕ).PairwiseDisjoint
          fun i ↦ uIoc (E'.2 i).1 (E'.2 i).2 := by
        intro i hi j hj hij
        have hdisj_Ico : ∀ {p₁ q₁ p₂ q₂ : ℝ}, Disjoint (Ioc p₁ q₁) (Ioc p₂ q₂) →
            Disjoint (Ico p₁ q₁) (Ico p₂ q₂) := by
          intro p₁ q₁ p₂ q₂ hd
          rw [Set.disjoint_left] at hd ⊢
          intro z hz1 hz2
          rcases le_or_gt q₁ p₂ with hle | hlt1
          · linarith [hz1.2, hz2.1]
          · rcases le_or_gt q₂ p₁ with hle2 | hlt2
            · linarith [hz1.1, hz2.2]
            · exact hd (a := min q₁ q₂)
                ⟨lt_min (hz1.1.trans_lt hz1.2) hlt2, min_le_left _ _⟩
                ⟨lt_min hlt1 (hz2.1.trans_lt hz2.2), min_le_right _ _⟩
        have hne_ba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
        rcases lt_or_gt_of_ne hne_ba with hneg | hpos
        · rw [Function.onFun, Set.disjoint_left]
          intro y hy1 hy2
          have hpre_ico : ∀ k, y ∈ uIoc (E'.2 k).1 (E'.2 k).2 →
              (y - a) / (b - a) ∈ Ico (E.2 k).1 (E.2 k).2 ∪ Ico (E.2 k).2 (E.2 k).1 := by
            intro k hyk
            rw [Set.uIoc_eq_union, Set.mem_union] at hyk
            rcases hyk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; dsimp [E'] at h1 h2
              exact ⟨(le_div_iff_of_neg hneg).2 (by linarith [h2]),
                (div_lt_iff_of_neg hneg).2 (by linarith [h1])⟩
            · left; dsimp [E'] at h1 h2
              exact ⟨(le_div_iff_of_neg hneg).2 (by linarith [h2]),
                (div_lt_iff_of_neg hneg).2 (by linarith [h1])⟩
          have hd_orig := hE.2 hi hj hij
          rw [Function.onFun, Set.uIoc_eq_union, Set.uIoc_eq_union,
            Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right] at hd_orig
          have hd_ico : Disjoint (Ico (E.2 i).1 (E.2 i).2 ∪ Ico (E.2 i).2 (E.2 i).1)
              (Ico (E.2 j).1 (E.2 j).2 ∪ Ico (E.2 j).2 (E.2 j).1) := by
            rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hdisj_Ico hd_orig.1.1, hdisj_Ico hd_orig.1.2⟩,
              ⟨hdisj_Ico hd_orig.2.1, hdisj_Ico hd_orig.2.2⟩⟩
          exact Set.disjoint_left.1 hd_ico (hpre_ico i hy1) (hpre_ico j hy2)
        · rw [Function.onFun, Set.disjoint_left]
          intro y hy1 hy2
          have hpre : ∀ k, y ∈ uIoc (E'.2 k).1 (E'.2 k).2 →
              (y - a) / (b - a) ∈ uIoc (E.2 k).1 (E.2 k).2 := by
            intro k hyk
            rw [Set.uIoc_eq_union, Set.mem_union] at hyk ⊢
            rcases hyk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; dsimp [E'] at h1 h2
              exact ⟨(lt_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩
            · right; dsimp [E'] at h1 h2
              exact ⟨(lt_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩
          exact Set.disjoint_left.1 (hE.2 hi hj hij) (hpre i hy1) (hpre j hy2)
      have hsum_lt : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ₁ := by
        have heq : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 =
            (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) * |b - a| := by
          dsimp [E']; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.dist_eq, Real.dist_eq]
          have hsub_eq : (a + (E.2 i).1 * (b - a)) - (a + (E.2 i).2 * (b - a)) =
              ((E.2 i).1 - (E.2 i).2) * (b - a) := by ring
          rw [hsub_eq, abs_mul]
        rw [heq, ← lt_div_iff₀ hdiff_pos]
        exact hsum
      simpa [E', smul_eq_mul] using hδ₁ E' ⟨hsub', hpair'⟩ hsum_lt
    exact hscale hne

private lemma nonLipHingeSqrt_one_mem_frechet_zero :
    (1 : ℝ) ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 := by
  have hzero : nonLipHingeSqrt 0 = 0 := by simp [nonLipHingeSqrt]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
  simp only [hzero, EReal.coe_zero, EReal.toReal_zero, sub_zero,
    innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  rw [EReal.coe_le_coe_iff]
  have hge : z ≤ nonLipHingeSqrt z := by
    dsimp [nonLipHingeSqrt]; split_ifs with hle
    · exact le_rfl
    · push Not at hle
      calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hle.le).symm
        _ ≤ Real.sqrt z := by
          refine Real.sqrt_le_sqrt ?_
          rw [sq]
          nlinarith [hz.2, hle]
  have hnn : 0 ≤ c * ‖z‖ := mul_nonneg hc.le (norm_nonneg z)
  linarith

private lemma nonLipHingeSqrt_subdiff_zero :
    VariationalAnalysis.innerErealClarkeSubdiff
      (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 = Ici 1 := by
  have hzero : nonLipHingeSqrt 0 = 0 := by simp [nonLipHingeSqrt]
  have hlsc := isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ (0 : ℝ))
    nonLipHingeSqrt_continuous.continuousOn
  have h1_frechet := nonLipHingeSqrt_one_mem_frechet_zero
  have hsub_horiz : ∀ w ∈
      VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0,
        0 ≤ w := by
    intro w hw
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
      VariationalAnalysis.mem_horizonSubdiff_iff] at hw
    obtain ⟨_, _, xk, gk, tk, htk_pos, _, hgk_reg, hxk_lim, _, htg_lim⟩ := hw
    have hvec_lim :
        Tendsto (fun k ↦ tk k * (InnerProductSpace.toDual ℝ ℝ).symm (gk k)) atTop (𝓝 w) := by
      have h1 := ((InnerProductSpace.toDual ℝ ℝ).symm.continuous.tendsto
        (innerSL ℝ w)).comp htg_lim
      have h2 : (InnerProductSpace.toDual ℝ ℝ).symm (innerSL ℝ w) = w :=
        (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2 (by ext; simp [innerSL_apply_apply])
      simpa [Function.comp_def, map_smul, smul_eq_mul, h2] using h1
    refine ge_of_tendsto' hvec_lim fun k ↦ ?_
    refine mul_nonneg (htk_pos k).le ?_
    have hreg_vec : (InnerProductSpace.toDual ℝ ℝ).symm (gk k) ∈
        VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) (xk k) := by
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
      change (InnerProductSpace.toDual ℝ ℝ)
        ((InnerProductSpace.toDual ℝ ℝ).symm (gk k)) ∈ _
      rw [(InnerProductSpace.toDual ℝ ℝ).apply_symm_apply]
      exact hgk_reg k
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_iff] at hreg_vec
    obtain ⟨_, _, hlim⟩ := hreg_vec
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 (hlim ε hε)
    rcases le_or_gt (xk k) 0 with hle0 | hpos0
    · let r := δ₁ / 2
      have hr_pos : 0 < r := half_pos hδ₁_pos
      have hdist : dist (xk k - r) (xk k) < δ₁ := by
        rw [Real.dist_eq]; ring_nf; rw [abs_neg, abs_of_pos hr_pos]; dsimp [r]; linarith
      have hzin := hδ₁ hdist
      have hfx : nonLipHingeSqrt (xk k) = xk k := by simp [nonLipHingeSqrt, hle0]
      have hfz : nonLipHingeSqrt (xk k - r) = xk k - r := by
        dsimp [nonLipHingeSqrt]
        exact ite_eq_left_iff.2 (fun h ↦ by linarith)
      simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial] at hzin
      rw [EReal.coe_le_coe_iff, Real.norm_eq_abs] at hzin
      have habs : |(xk k - r) - xk k| = r := by
        ring_nf; rw [abs_neg, abs_of_pos hr_pos]
      rw [habs] at hzin
      nlinarith
    · let r := min (δ₁ / 2) (xk k / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos hpos0)
      have hr_lt_x : r < xk k := (min_le_right _ _).trans_lt (by linarith)
      have hdist : dist (xk k - r) (xk k) < δ₁ := by
        rw [Real.dist_eq]; ring_nf; rw [abs_neg, abs_of_pos hr_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hzin := hδ₁ hdist
      have hfx : nonLipHingeSqrt (xk k) = Real.sqrt (xk k) := by
        simp [nonLipHingeSqrt, not_le.2 hpos0]
      have hfz : nonLipHingeSqrt (xk k - r) = Real.sqrt (xk k - r) := by
        dsimp [nonLipHingeSqrt]
        exact ite_eq_right_iff.2 (fun h ↦ by linarith)
      simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial] at hzin
      rw [EReal.coe_le_coe_iff, Real.norm_eq_abs] at hzin
      have habs : |(xk k - r) - xk k| = r := by
        ring_nf; rw [abs_neg, abs_of_pos hr_pos]
      rw [habs] at hzin
      have hsq_le : Real.sqrt (xk k - r) ≤ Real.sqrt (xk k) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
  have h0_horiz : (0 : ℝ) ∈
      VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
    exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
      ⟨innerSL ℝ 1, VariationalAnalysis.mem_innerLimitingSubdiff_iff.1
        (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ h1_frechet)⟩
  have hsub :
      VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 ⊆
        Ici 1 := by
    have hpt : IsPointedCone
        (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0) := by
      refine ⟨⟨h0_horiz, fun g hg t ht ↦ ?_⟩, fun k x _ hx ↦ ?_⟩
      · rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simpa using h0_horiz
        · exact VariationalAnalysis.smul_mem_innerHorizonSubdiff ht_pos hg
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hsub_horiz (x i) (hx i)).trans
          ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
    have h_eq := innerErealClarkeSubdiff_eq_iInter_gradHull
      isOpen_univ (mem_univ (0 : ℝ)) nonLipHingeSqrt_continuous.continuousOn
      nonLipHingeSqrt_isACOnSegmentsOn
      (by simp : volume (univ \ ({0}ᶜ : Set ℝ)) = 0)
      (fun y hy ↦ nonLipHingeSqrt_hypothesisH.differentiableAt hy) hpt
    rw [h_eq]
    intro v hv
    rw [mem_iInter₂] at hv
    have hv8 := hv (1 / 8 : ℝ) (by norm_num)
    have hgh_sub : gradHull nonLipHingeSqrt ({0}ᶜ : Set ℝ) (1 / 8 : ℝ) 0 ⊆ Ici 1 := by
      rw [gradHull_def]
      refine isClosed_Ici.closure_subset_iff.2 (convexHull_min ?_ (convex_Ici (1 : ℝ)))
      rintro _ ⟨y, hy, rfl⟩
      have hy1 := hy.1
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hy1
      exact nonLipHingeSqrt_grad_ge_one hy.2 (by linarith)
    exact hgh_sub hv8
  have hsup : Ici (1 : ℝ) ⊆
      VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 := by
    intro v hv
    rw [mem_Ici] at hv
    let t := v - 1
    have ht_nn : 0 ≤ t := sub_nonneg.2 hv
    have ht_horiz : t ∈
        VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 := by
      rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
      · have htv : t = 0 := ht0.symm
        rw [htv]; exact h0_horiz
      · rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
          VariationalAnalysis.mem_horizonSubdiff_iff]
        let xk : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ 2
        let gk : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ innerSL ℝ (((n : ℝ) + 1) / 2)
        let tk : ℕ → ℝ := fun n ↦ 2 * t / ((n : ℝ) + 1)
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xk, gk, tk,
          fun n ↦ by dsimp [tk]; positivity, ?_, fun n ↦ ?_, ?_, ?_, ?_⟩
        · simpa [tk] using (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        · change (((n : ℝ) + 1) / 2) ∈
            VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) (xk n)
          rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
            VariationalAnalysis.mem_frechetSubdiff_iff]
          refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun c hc ↦ ?_⟩
          have hxk_pos : 0 < xk n := by dsimp [xk]; positivity
          have heq_f : nonLipHingeSqrt =ᶠ[𝓝 (xk n)] Real.sqrt := by
            filter_upwards [Ioi_mem_nhds hxk_pos] with z hz
            simp [nonLipHingeSqrt, not_le.2 hz]
          have hd : HasDerivAt nonLipHingeSqrt (((n : ℝ) + 1) / 2) (xk n) := by
            have hd0 := ((hasDerivAt_id (xk n)).sqrt hxk_pos.ne').congr_of_eventuallyEq heq_f
            have hsq_z : Real.sqrt (xk n) = 1 / ((n : ℝ) + 1) := by
              dsimp [xk]; exact Real.sqrt_sq (by positivity)
            have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hval : (Real.sqrt (xk n))⁻¹ * (2 : ℝ)⁻¹ = ((n : ℝ) + 1) / 2 := by
              rw [hsq_z]; field_simp [hpos_n.ne']
            simpa [hval] using hd0
          have hlo := Asymptotics.isLittleO_iff.1 hd.hasFDerivAt.isLittleO hc
          filter_upwards [hlo] with z hz
          rw [Real.norm_eq_abs] at hz
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hz
          simp only [EReal.toReal_coe, innerSL_apply_apply,
            RCLike.inner_apply, conj_trivial]
          rw [EReal.coe_le_coe_iff]
          linarith [neg_abs_le (nonLipHingeSqrt z - nonLipHingeSqrt (xk n) -
            (z - xk n) * (((n : ℝ) + 1) / 2))]
        · have ht1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [xk, sq] using ht1.mul ht1
        · have hfx_eq : (fun n : ℕ ↦ (nonLipHingeSqrt (xk n) : EReal).toReal) =
              fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
            funext n
            dsimp [nonLipHingeSqrt, xk]
            rw [ite_eq_right_iff.2 (fun h ↦ by
                linarith [show (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 by positivity]),
              Real.sqrt_sq (by positivity)]
          rw [hfx_eq, hzero]
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        · have heq : (fun n : ℕ ↦ tk n • gk n) = fun _ : ℕ ↦ innerSL ℝ t := by
            funext n
            ext
            dsimp [tk, gk]
            have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            simp only [smul_apply, innerSL_apply_apply,
              RCLike.inner_apply, conj_trivial, smul_eq_mul]
            field_simp [hpos_n.ne']
          rw [heq]
          exact tendsto_const_nhds
    rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hlsc]
    have hv_eq : v = 1 + t := by dsimp [t]; ring
    rw [hv_eq]
    exact subset_closure (Set.add_mem_add
      (subset_convexHull ℝ _ (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
        _ _ h1_frechet))
      (subset_convexHull ℝ _ ht_horiz))
  exact subset_antisymm hsub hsup

private lemma nonLipHingeSqrt_horizonSubdiff_zero :
    innerErealClarkeHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 = Ici 0 := by
  have hne : (VariationalAnalysis.innerErealClarkeSubdiff
      (fun z ↦ (nonLipHingeSqrt z : EReal)) 0).Nonempty := by
    rw [nonLipHingeSqrt_subdiff_zero]; exact ⟨1, le_rfl⟩
  rw [(horizonCone_innerErealClarkeSubdiff_eq hne).symm, nonLipHingeSqrt_subdiff_zero]
  ext w
  rw [mem_horizonCone_iff_exists_seq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, t, hx, ht_pos, ht_lim, htx⟩
    rw [mem_Ici]
    refine ge_of_tendsto' htx fun n ↦ ?_
    rw [smul_eq_mul]
    exact mul_nonneg (ht_pos n).le (le_trans zero_le_one (hx n))
  · intro hw
    rw [mem_Ici] at hw
    refine ⟨fun n : ℕ ↦ 1 + ((n : ℝ) + 1) * w, fun n : ℕ ↦ 1 / ((n : ℝ) + 1),
      fun n ↦ by rw [mem_Ici]; linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * w by positivity],
      fun n ↦ by positivity, ?_, ?_⟩
    · exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    · have heq : (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • (1 + ((n : ℝ) + 1) * w)) =
          fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + w := by
        funext n
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [smul_eq_mul]; field_simp [hpos.ne']
      rw [heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).add (tendsto_const_nhds (x := w))

/-- **Joint intended-domain non-vacuity witness**:
On `H = ℝ`, `D = {0}ᶜ`, and `f(x) = if x ≤ 0 then x else √x` (which is continuous on `ℝ`,
non-Lipschitz at `0`, and `C^∞` on `D`), `SatisfiesHypothesisH f D`,
`IsDirectionallyLipschitz f`, `IsACOnSegmentsOn f univ`, and all three regularity conditions in
`(11)` at `x̄ = 0` (`∂_C f(0) = [1, ∞) ≠ ∅`, `0 ∉ ∂_C f(0)`, and
`-proj_{∂_C f(0)}(0) = -1 ∈ (-∞, 0) = int((∂_C^∞ f(0))^*)`) hold simultaneously, together with
`IsProbabilityMeasure (gsProductMeasure 2)`. -/
theorem joint_nonvacuity_nonlipschitz_witness :
    SatisfiesHypothesisH (fun x : ℝ ↦ if x ≤ 0 then x else Real.sqrt x) ({0} : Set ℝ)ᶜ ∧
    IsDirectionallyLipschitz (fun z : ℝ ↦ ((if z ≤ 0 then z else Real.sqrt z : ℝ) : EReal)) ∧
    IsACOnSegmentsOn (fun x : ℝ ↦ if x ≤ 0 then x else Real.sqrt x) univ ∧
    (0 : ℝ) ∉ VariationalAnalysis.innerErealClarkeSubdiff
      (fun z : ℝ ↦ ((if z ≤ 0 then z else Real.sqrt z : ℝ) : EReal)) 0 ∧
    (VariationalAnalysis.innerErealClarkeSubdiff
      (fun z : ℝ ↦ ((if z ≤ 0 then z else Real.sqrt z : ℝ) : EReal)) 0).Nonempty ∧
    (-projConvex (VariationalAnalysis.innerErealClarkeSubdiff
      (fun z : ℝ ↦ ((if z ≤ 0 then z else Real.sqrt z : ℝ) : EReal)) 0) 0 ∈
      interior (polarSet (innerErealClarkeHorizonSubdiff
        (fun z : ℝ ↦ ((if z ≤ 0 then z else Real.sqrt z : ℝ) : EReal)) 0))) ∧
    IsProbabilityMeasure (gsProductMeasure (H := ℝ) 2) := by
  have hmain :
      SatisfiesHypothesisH nonLipHingeSqrt ({0}ᶜ : Set ℝ) ∧
      IsDirectionallyLipschitz (fun z ↦ (nonLipHingeSqrt z : EReal)) ∧
      IsACOnSegmentsOn nonLipHingeSqrt univ ∧
      (0 : ℝ) ∉ VariationalAnalysis.innerErealClarkeSubdiff
        (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 ∧
      (VariationalAnalysis.innerErealClarkeSubdiff
        (fun z ↦ (nonLipHingeSqrt z : EReal)) 0).Nonempty ∧
      (-projConvex (VariationalAnalysis.innerErealClarkeSubdiff
        (fun z ↦ (nonLipHingeSqrt z : EReal)) 0) 0 ∈
        interior (polarSet (innerErealClarkeHorizonSubdiff
          (fun z ↦ (nonLipHingeSqrt z : EReal)) 0))) ∧
      IsProbabilityMeasure (gsProductMeasure (H := ℝ) 2) := by
    refine ⟨nonLipHingeSqrt_hypothesisH, ?_, nonLipHingeSqrt_isACOnSegmentsOn, ?_, ?_, ?_,
      instIsProbabilityMeasureGSProduct 2⟩
    · intro x
      have hiff := isDirectionallyLipschitzAt_iff_isPointedCone
        (isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ x)
          nonLipHingeSqrt_continuous.continuousOn)
      rw [hiff]
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have h0 : VariationalAnalysis.innerHorizonSubdiff
            (fun z ↦ (nonLipHingeSqrt z : EReal)) x = {0} := by
          ext w
          simp only [mem_singleton_iff]
          refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ by
            rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
            exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
              ⟨innerSL ℝ 1, VariationalAnalysis.mem_innerLimitingSubdiff_iff.1
                (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
                  (by
                    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
                      VariationalAnalysis.mem_frechetSubdiff_iff]
                    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun c hc ↦ ?_⟩
                    filter_upwards [Iio_mem_nhds hneg] with z hz
                    have hfx : nonLipHingeSqrt x = x := by simp [nonLipHingeSqrt, hneg.le]
                    have hfz : nonLipHingeSqrt z = z := by simp [nonLipHingeSqrt, hz.le]
                    simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
                      RCLike.inner_apply, conj_trivial]
                    rw [EReal.coe_le_coe_iff]
                    have hnn : 0 ≤ c * ‖z - x‖ := mul_nonneg hc.le (norm_nonneg _)
                    linarith))⟩⟩
          rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
            VariationalAnalysis.mem_horizonSubdiff_iff] at hw
          obtain ⟨_, _, xk, gk, tk, htk_pos, htk_lim, hgk_reg, hxk_lim, _, htg_lim⟩ := hw
          have hvec_lim :
              Tendsto (fun k ↦ tk k * (InnerProductSpace.toDual ℝ ℝ).symm (gk k)) atTop (𝓝 w) := by
            have h1 := ((InnerProductSpace.toDual ℝ ℝ).symm.continuous.tendsto
              (innerSL ℝ w)).comp htg_lim
            have h2 : (InnerProductSpace.toDual ℝ ℝ).symm (innerSL ℝ w) = w :=
              (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2 (by ext; simp [innerSL_apply_apply])
            simpa [Function.comp_def, map_smul, smul_eq_mul, h2] using h1
          have hbdd : ∀ᶠ k in atTop,
              ‖tk k * (InnerProductSpace.toDual ℝ ℝ).symm (gk k)‖ ≤ tk k * 1 := by
            filter_upwards [hxk_lim.eventually (Iio_mem_nhds hneg)] with k hk
            have hreg_vec : (InnerProductSpace.toDual ℝ ℝ).symm (gk k) ∈
                VariationalAnalysis.innerFrechetSubdiff
                  (fun z ↦ (nonLipHingeSqrt z : EReal)) (xk k) := by
              rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
              change (InnerProductSpace.toDual ℝ ℝ)
                ((InnerProductSpace.toDual ℝ ℝ).symm (gk k)) ∈ _
              rw [(InnerProductSpace.toDual ℝ ℝ).apply_symm_apply]
              exact hgk_reg k
            rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
              VariationalAnalysis.mem_frechetSubdiff_iff] at hreg_vec
            obtain ⟨_, _, hlim⟩ := hreg_vec
            have hge1 : 1 ≤ (InnerProductSpace.toDual ℝ ℝ).symm (gk k) := by
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 (hlim ε hε)
              let r := δ₁ / 2
              have hr_pos : 0 < r := half_pos hδ₁_pos
              have hdist : dist (xk k - r) (xk k) < δ₁ := by
                rw [Real.dist_eq]; ring_nf; rw [abs_neg, abs_of_pos hr_pos]; dsimp [r]; linarith
              have hzin := hδ₁ hdist
              have hfx : nonLipHingeSqrt (xk k) = xk k := by simp [nonLipHingeSqrt, hk.le]
              have hfz : nonLipHingeSqrt (xk k - r) = xk k - r := by
                dsimp [nonLipHingeSqrt]; exact ite_eq_left_iff.2 (fun h ↦ by linarith)
              simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
                RCLike.inner_apply, conj_trivial] at hzin
              rw [EReal.coe_le_coe_iff, Real.norm_eq_abs] at hzin
              have habs : |(xk k - r) - xk k| = r := by
                ring_nf; rw [abs_neg, abs_of_pos hr_pos]
              rw [habs] at hzin
              nlinarith
            have hle1 : (InnerProductSpace.toDual ℝ ℝ).symm (gk k) ≤ 1 := by
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 (hlim ε hε)
              let r := min (δ₁ / 2) (-xk k / 2)
              have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos (neg_pos.2 hk))
              have hdist : dist (xk k + r) (xk k) < δ₁ := by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
                exact (min_le_left _ _).trans_lt (by linarith)
              have hxr_neg : xk k + r ≤ 0 := by
                have : r ≤ -xk k / 2 := min_le_right _ _
                linarith
              have hzin := hδ₁ hdist
              have hfx : nonLipHingeSqrt (xk k) = xk k := by simp [nonLipHingeSqrt, hk.le]
              have hfz : nonLipHingeSqrt (xk k + r) = xk k + r := by
                simp [nonLipHingeSqrt, hxr_neg]
              simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
                RCLike.inner_apply, conj_trivial] at hzin
              rw [EReal.coe_le_coe_iff, Real.norm_eq_abs, add_sub_cancel_left,
                abs_of_pos hr_pos] at hzin
              nlinarith
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (htk_pos k)]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, hle1⟩) (htk_pos k).le
          have hlim1 : Tendsto (fun k ↦ tk k * (1 : ℝ)) atTop (𝓝 0) := by
            simpa using htk_lim.mul_const (1 : ℝ)
          exact norm_eq_zero.1 (tendsto_nhds_unique (hvec_lim.norm)
            (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
              (Eventually.of_forall fun _ ↦ norm_nonneg _) hbdd))
        rw [h0]
        refine ⟨⟨mem_singleton 0, fun g hg t ht ↦ ?_⟩, fun k y _ hy ↦ ?_⟩
        · rw [mem_singleton_iff] at hg ⊢; rw [hg, smul_zero]
        · simp only [mem_singleton_iff] at hy ⊢
          simp [hy]
      · have hlsc0 := isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ
          (mem_univ (0 : ℝ)) nonLipHingeSqrt_continuous.continuousOn
        have h0_mem : (0 : ℝ) ∈
            VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 := by
          rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
          exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
            ⟨innerSL ℝ 1, VariationalAnalysis.mem_innerLimitingSubdiff_iff.1
              (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
                nonLipHingeSqrt_one_mem_frechet_zero)⟩
        refine ⟨⟨h0_mem, fun g hg t ht ↦ ?_⟩, fun k y _ hy ↦ ?_⟩
        · rcases eq_or_lt_of_le ht with rfl | ht_pos
          · rw [zero_smul]; exact h0_mem
          · rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
              VariationalAnalysis.mem_horizonSubdiff_iff] at hg ⊢
            obtain ⟨hb, ht', xk, gk, tk, htk_pos, htk_lim, hgk_reg, hxk_lim, hfx_lim, htg_lim⟩ := hg
            refine ⟨hb, ht', xk, gk, fun n ↦ t * tk n,
              fun n ↦ mul_pos ht_pos (htk_pos n),
              by simpa using htk_lim.const_mul t, hgk_reg, hxk_lim, hfx_lim, ?_⟩
            have hsmul_sl : t • (innerSL ℝ g : ℝ →L[ℝ] ℝ) = innerSL ℝ (t * g) := by
              ext; simp [innerSL_apply_apply]
            simpa [map_smul, mul_smul, hsmul_sl] using htg_lim.const_smul t
        · have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ by
            have hmem_cl : y i ∈
                innerErealClarkeHorizonSubdiff (fun z ↦ (nonLipHingeSqrt z : EReal)) 0 :=
              innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hlsc0 (hy i)
            rw [nonLipHingeSqrt_horizonSubdiff_zero, mem_Ici] at hmem_cl
            exact hmem_cl
          exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hy_nonneg i).trans
            ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
      · have h0 : VariationalAnalysis.innerHorizonSubdiff
            (fun z ↦ (nonLipHingeSqrt z : EReal)) x = {0} := by
          ext w
          simp only [mem_singleton_iff]
          refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ by
            rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
            exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
              ⟨innerSL ℝ (1 / (2 * Real.sqrt x)), VariationalAnalysis.mem_innerLimitingSubdiff_iff.1
                (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
                  (by
                    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
                      VariationalAnalysis.mem_frechetSubdiff_iff]
                    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun c hc ↦ ?_⟩
                    have heq_f : nonLipHingeSqrt =ᶠ[𝓝 x] Real.sqrt := by
                      filter_upwards [Ioi_mem_nhds hpos] with z hz
                      simp [nonLipHingeSqrt, not_le.2 hz]
                    have hd := ((hasDerivAt_id x).sqrt hpos.ne').congr_of_eventuallyEq heq_f
                    have hlo := Asymptotics.isLittleO_iff.1 hd.hasFDerivAt.isLittleO hc
                    filter_upwards [hlo] with z hz
                    rw [Real.norm_eq_abs] at hz
                    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_eq] at hz
                    simp only [EReal.toReal_coe, innerSL_apply_apply,
                      RCLike.inner_apply, conj_trivial]
                    rw [EReal.coe_le_coe_iff]
                    linarith [neg_abs_le (nonLipHingeSqrt z - nonLipHingeSqrt x -
                      (z - x) * (1 / (2 * Real.sqrt x)))]))⟩⟩
          rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
            VariationalAnalysis.mem_horizonSubdiff_iff] at hw
          obtain ⟨_, _, xk, gk, tk, htk_pos, htk_lim, hgk_reg, hxk_lim, _, htg_lim⟩ := hw
          have hvec_lim :
              Tendsto (fun k ↦ tk k * (InnerProductSpace.toDual ℝ ℝ).symm (gk k)) atTop (𝓝 w) := by
            have h1 := ((InnerProductSpace.toDual ℝ ℝ).symm.continuous.tendsto
              (innerSL ℝ w)).comp htg_lim
            have h2 : (InnerProductSpace.toDual ℝ ℝ).symm (innerSL ℝ w) = w :=
              (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2 (by ext; simp [innerSL_apply_apply])
            simpa [Function.comp_def, map_smul, smul_eq_mul, h2] using h1
          have hbdd : ∀ᶠ k in atTop,
              ‖tk k * (InnerProductSpace.toDual ℝ ℝ).symm (gk k)‖ ≤ tk k * (1 / Real.sqrt x) := by
            filter_upwards [hxk_lim.eventually (Ioi_mem_nhds (half_lt_self hpos))] with k hk
            have hxk_pos : 0 < xk k := (half_pos hpos).trans hk
            have hreg_vec : (InnerProductSpace.toDual ℝ ℝ).symm (gk k) ∈
                VariationalAnalysis.innerFrechetSubdiff
                  (fun z ↦ (nonLipHingeSqrt z : EReal)) (xk k) := by
              rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
              change (InnerProductSpace.toDual ℝ ℝ)
                ((InnerProductSpace.toDual ℝ ℝ).symm (gk k)) ∈ _
              rw [(InnerProductSpace.toDual ℝ ℝ).apply_symm_apply]
              exact hgk_reg k
            rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
              VariationalAnalysis.mem_frechetSubdiff_iff] at hreg_vec
            obtain ⟨_, _, hlim⟩ := hreg_vec
            have hge0 : 0 ≤ (InnerProductSpace.toDual ℝ ℝ).symm (gk k) := by
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 (hlim ε hε)
              let r := min (δ₁ / 2) (xk k / 2)
              have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos hxk_pos)
              have hdist : dist (xk k - r) (xk k) < δ₁ := by
                rw [Real.dist_eq]; ring_nf; rw [abs_neg, abs_of_pos hr_pos]
                exact (min_le_left _ _).trans_lt (by linarith)
              have hzin := hδ₁ hdist
              have hfx : nonLipHingeSqrt (xk k) = Real.sqrt (xk k) := by
                simp [nonLipHingeSqrt, not_le.2 hxk_pos]
              have hfz : nonLipHingeSqrt (xk k - r) = Real.sqrt (xk k - r) := by
                have hr_le : r ≤ xk k / 2 := min_le_right _ _
                dsimp [nonLipHingeSqrt]; exact ite_eq_right_iff.2 (fun h ↦ by linarith)
              simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
                RCLike.inner_apply, conj_trivial] at hzin
              rw [EReal.coe_le_coe_iff, Real.norm_eq_abs] at hzin
              have habs : |(xk k - r) - xk k| = r := by
                ring_nf; rw [abs_neg, abs_of_pos hr_pos]
              rw [habs] at hzin
              have hsq_le : Real.sqrt (xk k - r) ≤ Real.sqrt (xk k) :=
                Real.sqrt_le_sqrt (by linarith)
              nlinarith
            have hle_b : (InnerProductSpace.toDual ℝ ℝ).symm (gk k) ≤ 1 / Real.sqrt x := by
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 (hlim ε hε)
              let r := δ₁ / 2
              have hr_pos : 0 < r := half_pos hδ₁_pos
              have hdist : dist (xk k + r) (xk k) < δ₁ := by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; dsimp [r]; linarith
              have hzin := hδ₁ hdist
              have hfx : nonLipHingeSqrt (xk k) = Real.sqrt (xk k) := by
                simp [nonLipHingeSqrt, not_le.2 hxk_pos]
              have hfz : nonLipHingeSqrt (xk k + r) = Real.sqrt (xk k + r) := by
                simp [nonLipHingeSqrt, not_le.2 (by linarith : 0 < xk k + r)]
              simp only [hfx, hfz, EReal.toReal_coe, innerSL_apply_apply,
                RCLike.inner_apply, conj_trivial] at hzin
              rw [EReal.coe_le_coe_iff, Real.norm_eq_abs, add_sub_cancel_left,
                abs_of_pos hr_pos] at hzin
              have hsq_xk_pos : 0 < Real.sqrt (xk k) := Real.sqrt_pos.2 hxk_pos
              have hdiff_sq : Real.sqrt (xk k + r) - Real.sqrt (xk k) ≤
                  r / (2 * Real.sqrt (xk k)) := by
                have hprod : (Real.sqrt (xk k + r) - Real.sqrt (xk k)) *
                    (Real.sqrt (xk k + r) + Real.sqrt (xk k)) = r := by
                  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ xk k + r), Real.sq_sqrt hxk_pos.le]
                rw [le_div_iff₀ (by positivity)]
                calc (Real.sqrt (xk k + r) - Real.sqrt (xk k)) * (2 * Real.sqrt (xk k)) ≤
                      (Real.sqrt (xk k + r) - Real.sqrt (xk k)) *
                        (Real.sqrt (xk k + r) + Real.sqrt (xk k)) := by
                        apply mul_le_mul_of_nonneg_left _
                          (sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith)))
                        linarith [Real.sqrt_le_sqrt (by linarith : xk k ≤ xk k + r)]
                  _ = r := hprod
              have hsq_ge_half : Real.sqrt (x / 2) ≤ Real.sqrt (xk k) :=
                Real.sqrt_le_sqrt hk.le
              have h2sq : Real.sqrt x ≤ 2 * Real.sqrt (x / 2) := by
                have h1 : (Real.sqrt x) ^ 2 ≤ (2 * Real.sqrt (x / 2)) ^ 2 := by
                  rw [Real.sq_sqrt hpos.le, mul_pow, Real.sq_sqrt (by linarith)]
                  linarith
                nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg (x / 2)]
              have hinv_le : 1 / (2 * Real.sqrt (xk k)) ≤ 1 / Real.sqrt x :=
                one_div_le_one_div_of_le (Real.sqrt_pos.2 hpos) (by linarith)
              have hfrac_le : r / (2 * Real.sqrt (xk k)) ≤ r * (1 / Real.sqrt x) := by
                rw [div_eq_mul_inv, ← one_div]
                exact mul_le_mul_of_nonneg_left hinv_le hr_pos.le
              nlinarith
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (htk_pos k)]
            have hneg_le : -(1 / Real.sqrt x) ≤ (InnerProductSpace.toDual ℝ ℝ).symm (gk k) := by
              have : 0 ≤ 1 / Real.sqrt x := by positivity
              linarith
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hneg_le, hle_b⟩) (htk_pos k).le
          have hlim1 : Tendsto (fun k ↦ tk k * (1 / Real.sqrt x)) atTop (𝓝 0) := by
            simpa using htk_lim.mul_const (1 / Real.sqrt x)
          exact norm_eq_zero.1 (tendsto_nhds_unique (hvec_lim.norm)
            (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
              (Eventually.of_forall fun _ ↦ norm_nonneg _) hbdd))
        rw [h0]
        refine ⟨⟨mem_singleton 0, fun g hg t ht ↦ ?_⟩, fun k y _ hy ↦ ?_⟩
        · rw [mem_singleton_iff] at hg ⊢; rw [hg, smul_zero]
        · simp only [mem_singleton_iff] at hy ⊢
          simp [hy]
    · rw [nonLipHingeSqrt_subdiff_zero]; simp
    · rw [nonLipHingeSqrt_subdiff_zero]; exact ⟨1, le_rfl⟩
    · rw [nonLipHingeSqrt_subdiff_zero, nonLipHingeSqrt_horizonSubdiff_zero]
      have hp : projConvex (Ici (1 : ℝ)) (0 : ℝ) = 1 :=
        (eq_projConvex_of_norm_le_infDist (H := ℝ) isClosed_Ici (convex_Ici 1)
          (show (1 : ℝ) ∈ Ici 1 from le_rfl)
          (by
            rw [Real.norm_of_nonneg zero_le_one]
            exact (Metric.le_infDist ⟨1, le_rfl⟩).2 fun w hw ↦ by
              rw [mem_Ici] at hw; rw [dist_zero_left, Real.norm_of_nonneg (zero_le_one.trans hw)]
              exact hw)).symm
      have hpol : polarSet (Ici (0 : ℝ)) = Iic 0 := by
        ext v
        simp only [mem_polarSet_iff, mem_Ici, RCLike.inner_apply, conj_trivial, mem_Iic]
        refine ⟨fun h ↦ ?_, fun hv w hw ↦ (mul_nonpos_of_nonneg_of_nonpos hw hv).trans zero_le_one⟩
        by_contra hpos
        push Not at hpos
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / v)
        have hn_pos : (0 : ℝ) < n := (one_div_pos.2 hpos).trans hn
        have h1 := h n hn_pos.le
        have hgt : 1 < (n : ℝ) * v := (div_lt_iff₀ hpos).1 hn
        linarith
      rw [hp, hpol, interior_Iic]
      simp
  exact hmain

end NonVacuityWitness

end Papers.arxiv_2107_04918
