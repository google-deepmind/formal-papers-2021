module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2107_04999.Defs
public import Papers.arxiv_2107_04999.StabilityForm
import PaperLib.Analysis.PDE.HalfBallDivergence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# A Priori Energy Estimates for Stable Solutions in the Half-Space

Formalizes Proposition 1.1 and Remark 1.3 from
Mtiri–Selmi–Zaidi (`arXiv:2107.04999`).

## Main declarations

* `Papers.arxiv_2107_04999.integral_estimate_annulus_of_isStableOutsideCompact`,
  `Papers.arxiv_2107_04999.integral_estimate_radius_of_isStableOutsideCompact`,
  `Papers.arxiv_2107_04999.integral_estimate_annulus_of_isStableSol`,
  `Papers.arxiv_2107_04999.integral_estimate_radius_of_isStableSol`: a priori integral energy
  estimates on $B_R^+$ and $\Sigma_1 \cap B_R$.
* `Papers.arxiv_2107_04999.exists_l2_doubling_seq_of_bounded`,
  `Papers.arxiv_2107_04999.doubling_stable_eq_zero`,
  `Papers.arxiv_2107_04999.bounded_stable_eq_zero`: $L^2$-doubling sequence from $L^\infty$
  boundedness and Liouville rigidity for bounded stable solutions.

## Source correspondence

From `main.tex`:

* Proposition 1.1 (Eqs. (1.5)–(1.6)) —
  `integral_estimate_annulus_of_isStableOutsideCompact`,
  `integral_estimate_radius_of_isStableOutsideCompact`,
  `integral_estimate_annulus_of_isStableSol`,
  `integral_estimate_radius_of_isStableSol`.
* Remark 1.3 (Eq. (1.7)) — `exists_l2_doubling_seq_of_bounded`,
  `doubling_stable_eq_zero`, `bounded_stable_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04999

/-! ### Proposition 1.1: A Priori Integral Estimates -/

section Proposition1_1

private def rpowPosPart (m t : ℝ) : ℝ := max t 0 ^ m

private lemma hasDerivAt_rpowPosPart {m : ℝ} (hm : 1 < m) (t : ℝ) :
    HasDerivAt (rpowPosPart m) (m * max t 0 ^ (m - 1)) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : rpowPosPart m =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [rpowPosPart, max_eq_right hs.le, Real.zero_rpow (by linarith : m ≠ 0)]
    simpa [max_eq_right hlt.le, Real.zero_rpow (by linarith : m - 1 ≠ 0)] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, max_self,
      Real.zero_rpow (by linarith : m - 1 ≠ 0), mul_zero]
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous fun s : ℝ ↦ |s| ^ (m - 1) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : m - 1 ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun s : ℝ ↦ ?_) (fun s : ℝ ↦ ?_) hlim
    · simp only [zero_add, rpowPosPart, max_self, Real.zero_rpow (by linarith : m ≠ 0), sub_zero,
        smul_eq_mul]
      rcases le_total s 0 with hs0 | hs0
      · simp [max_eq_right hs0, Real.zero_rpow (by linarith : m ≠ 0)]
      · exact mul_nonneg (inv_nonneg.mpr hs0) (Real.rpow_nonneg (le_max_right s 0) _)
    · rcases le_total s 0 with hs0 | hs0
      · simp only [zero_add, rpowPosPart, max_self, max_eq_right hs0,
          Real.zero_rpow (by linarith : m ≠ 0), sub_self, smul_zero]
        exact Real.rpow_nonneg (abs_nonneg s) _
      · rcases eq_or_ne s 0 with rfl | hs
        · simp [rpowPosPart, Real.zero_rpow (by linarith : m ≠ 0),
            Real.zero_rpow (by linarith : m - 1 ≠ 0)]
        · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
          rw [smul_eq_mul, zero_add, rpowPosPart, rpowPosPart, max_self, max_eq_left hs0,
            Real.zero_rpow (by linarith : m ≠ 0), sub_zero, abs_of_pos hspos,
            ← Real.rpow_neg_one s, ← Real.rpow_add hspos]
          ring_nf; exact le_rfl
  · have hev : rpowPosPart m =ᶠ[𝓝 t] fun s ↦ s ^ m := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [rpowPosPart, max_eq_left hs.le]
    simpa [max_eq_left hgt.le] using
      (Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev

private lemma contDiff_one_rpowPosPart {m : ℝ} (hm : 1 < m) : ContDiff ℝ 1 (rpowPosPart m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_rpowPosPart hm t).differentiableAt, ?_⟩
  rw [show deriv (rpowPosPart m) = fun t ↦ m * max t 0 ^ (m - 1) from
    funext fun t ↦ (hasDerivAt_rpowPosPart hm t).deriv]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (by linarith))

private lemma contDiff_one_rpow_cutoff {N : ℕ} {m : ℝ} (hm : 1 < m)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) :
    ContDiff ℝ 1 (fun x ↦ ψ x ^ m) ∧
      ∀ x, gradient (fun y ↦ ψ y ^ m) x = (m * ψ x ^ (m - 1)) • gradient ψ x := by
  rw [show (fun x ↦ ψ x ^ m) = fun x ↦ rpowPosPart m (ψ x) from
    funext fun x ↦ by simp [rpowPosPart, max_eq_left (hψ_nonneg x)]]
  refine ⟨(contDiff_one_rpowPosPart hm).comp
    (hψ_cd.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))), fun x ↦ ?_⟩
  have hd : HasFDerivAt (fun y ↦ rpowPosPart m (ψ y))
      ((m * ψ x ^ (m - 1)) • fderiv ℝ ψ x) x := by
    refine (((hasDerivAt_rpowPosPart hm (ψ x)).hasFDerivAt).comp x
      (hψ_cd.differentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).hasFDerivAt).congr_fderiv ?_
    ext w; simp [max_eq_left (hψ_nonneg x), smul_eq_mul, mul_comm]
  simp only [_root_.gradient, hd.fderiv, map_smul]

private lemma pointwise_mul_rpow_grad_identity {N : ℕ}
    {u ψ : EuclideanSpace ℝ (Fin N) → ℝ} {m : ℝ} (hm : 1 < m)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    {x : EuclideanSpace ℝ (Fin N)} (hu_diff : DifferentiableAt ℝ u x) :
    ⟪gradient u x, gradient (fun y ↦ u y * ψ y ^ (2 * m)) x⟫_ℝ =
      ‖gradient (fun y ↦ u y * ψ y ^ m) x‖ ^ 2 -
        u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 := by
  obtain ⟨hpm_cd, hpm_grad⟩ := contDiff_one_rpow_cutoff hm hψ_cd hψ_nonneg
  obtain ⟨hp2m_cd, hp2m_grad⟩ := contDiff_one_rpow_cutoff (by linarith : 1 < 2 * m) hψ_cd hψ_nonneg
  have hg_um : gradient (fun y ↦ u y * ψ y ^ m) x =
      ψ x ^ m • gradient u x + u x • gradient (fun y ↦ ψ y ^ m) x := by
    simp only [_root_.gradient, fderiv_fun_mul hu_diff (hpm_cd.differentiable one_ne_zero x),
      map_add, map_smul]; abel
  have hg_u2m : gradient (fun y ↦ u y * ψ y ^ (2 * m)) x =
      ψ x ^ (2 * m) • gradient u x + u x • gradient (fun y ↦ ψ y ^ (2 * m)) x := by
    simp only [_root_.gradient, fderiv_fun_mul hu_diff (hp2m_cd.differentiable one_ne_zero x),
      map_add, map_smul]; abel
  have hpow_rel : (2 * m * ψ x ^ (2 * m - 1)) • gradient ψ x =
      (2 * ψ x ^ m) • gradient (fun y ↦ ψ y ^ m) x := by
    rw [hpm_grad x, smul_smul]; congr 1
    by_cases h0 : ψ x = 0
    · simp [h0, Real.zero_rpow (by linarith : 2 * m - 1 ≠ 0),
        Real.zero_rpow (by linarith : m ≠ 0)]
    · have hpos : 0 < ψ x := lt_of_le_of_ne (hψ_nonneg x) (Ne.symm h0)
      calc 2 * m * ψ x ^ (2 * m - 1) = 2 * m * ψ x ^ (m + (m - 1)) := by ring_nf
        _ = 2 * m * (ψ x ^ m * ψ x ^ (m - 1)) := by rw [Real.rpow_add hpos]
        _ = 2 * ψ x ^ m * (m * ψ x ^ (m - 1)) := by ring
  have h2m_sq : ψ x ^ (2 * m) = (ψ x ^ m) ^ 2 := by
    rw [← Real.rpow_natCast (ψ x ^ m) 2, ← Real.rpow_mul (hψ_nonneg x)]; ring_nf
  rw [hg_u2m, hp2m_grad x, hpow_rel, hg_um, h2m_sq, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private lemma energy_weighted_bound_of_cutoff {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpaceMixedSol hN p q lam u) {R : ℝ} (hR : 0 < R) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hψ_zero_out : ∀ x, 2 * R ≤ ‖x‖ → ψ x = 0)
    (hst_um : 0 ≤ stabilityForm hN p q lam u (fun x ↦ u x * ψ x ^ ((p + 1) / (p - 1)))) :
    let m := (p + 1) / (p - 1)
    let α := min p q
    (∫ x in halfBall hN (2 * R), ‖gradient (fun y ↦ u y * ψ y ^ m) x‖ ^ 2) +
      (∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * m)) +
      (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)) +
      (∫ x in sigmaOneBall hN (2 * R), |u x| ^ (q + 1) * ψ x ^ (2 * m) ∂μHE[N - 1]) ≤
      (2 * α / (α - 1)) *
        ∫ x in halfBall hN (2 * R), u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 := by
  intro m α
  have hm : 1 < m := by dsimp [m]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hα : 1 < α := lt_min hp hq
  obtain ⟨hpm_cd, _⟩ := contDiff_one_rpow_cutoff hm hψ_cd fun x ↦ (hψ_range x).1
  obtain ⟨hp2m_cd, _⟩ := contDiff_one_rpow_cutoff (by linarith : 1 < 2 * m) hψ_cd
    fun x ↦ (hψ_range x).1
  let w₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x * ψ x ^ m
  let w₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x * ψ x ^ (2 * m)
  have hw₁_c1 : ContDiffOn ℝ 1 w₁ (closedUpperHalfSpace hN) :=
    (hu.contDiffOn.of_le one_le_two).mul hpm_cd.contDiffOn
  have hw₂_c1 : ContDiffOn ℝ 1 w₂ (closedUpperHalfSpace hN) :=
    (hu.contDiffOn.of_le one_le_two).mul hp2m_cd.contDiffOn
  have hw₁_supp : ∀ x ∈ closedUpperHalfSpace hN, x ∉ Metric.ball 0 (2 * R) → w₁ x = 0 := by
    intro x _ hxb; rw [Metric.mem_ball, dist_zero_right, not_lt] at hxb
    simp [w₁, hψ_zero_out x hxb, Real.zero_rpow (by linarith : m ≠ 0)]
  have hw₂_supp : ∀ x ∈ closedUpperHalfSpace hN, x ∉ Metric.ball 0 (2 * R) → w₂ x = 0 := by
    intro x _ hxb; rw [Metric.mem_ball, dist_zero_right, not_lt] at hxb
    simp [w₂, hψ_zero_out x hxb, Real.zero_rpow (by linarith : 2 * m ≠ 0)]
  have hw₁_test : IsNeumannTestFun hN w₁ := by
    refine ⟨hw₁_c1, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).of_isClosed_subset
      isClosed_closure (isClosed_closedBall.closure_subset_iff.mpr ?_)⟩
    rintro x ⟨hxC, hne⟩; by_contra hnot
    exact hne (hw₁_supp x hxC fun hxb ↦ hnot (Metric.ball_subset_closedBall hxb))
  rw [stabilityForm_eq_halfBall_of_supp hN hp hq lam hu.contDiffOn hw₁_test hw₁_supp] at hst_um
  have hweak := halfBall_weak_identity hN hp hq hu hR hw₂_c1 hw₂_supp
    (fun huD x hx ↦ by simp [w₂, huD.2.2.2 x hx])
  have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
      closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
  obtain ⟨uExt, huExt, huExt_eq⟩ :=
    EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN)
      (hcl ▸ hu.contDiffOn)
  rw [hcl] at huExt_eq
  have hweak_lhs :
      (∫ x in halfBall hN (2 * R), (⟪gradient u x, gradient w₂ x⟫_ℝ + lam * u x * w₂ x)) =
      (∫ x in halfBall hN (2 * R), ‖gradient w₁ x‖ ^ 2) -
      (∫ x in halfBall hN (2 * R), u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2) +
      (∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * m)) := by
    have hcongr : (∫ x in halfBall hN (2 * R),
          (⟪gradient u x, gradient w₂ x⟫_ℝ + lam * u x * w₂ x)) =
        ∫ x in halfBall hN (2 * R),
          ((‖gradient w₁ x‖ ^ 2 - u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2) +
            lam * u x ^ 2 * ψ x ^ (2 * m)) := by
      refine setIntegral_congr_fun (measurableSet_halfBall hN (2 * R)) fun x hx ↦ ?_
      have hev : uExt =ᶠ[𝓝 x] u := by
        filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx.2] with y hy
        exact huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
      have hu_diff : DifferentiableAt ℝ u x :=
        (huExt.differentiable (by norm_num) x).congr_of_eventuallyEq hev.symm
      have hpt := pointwise_mul_rpow_grad_identity hm hψ_cd (fun y ↦ (hψ_range y).1) hu_diff
      simp only [w₁, w₂] at hpt ⊢; rw [hpt]; ring
    have hi1 := integrableOn_halfBall_gradient_sq hN (2 * R) hw₁_c1
    have hi2 : IntegrableOn (fun x ↦ u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2)
        (halfBall hN (2 * R)) := by
      obtain ⟨gpmExt, hgpm_cont, hgpm_eq⟩ := exists_continuous_gradient_ext hN hpm_cd.contDiffOn
      exact (integrableOn_halfBall_of_continuousOn hN (2 * R)
        ((hu.contDiffOn.continuousOn.pow 2).mul (hgpm_cont.norm.pow 2).continuousOn)).congr_fun
        (fun x hx ↦ show u x ^ 2 * ‖gpmExt x‖ ^ 2 = _ by rw [hgpm_eq x hx.2])
        (measurableSet_halfBall hN (2 * R))
    have hi3 := integrableOn_halfBall_of_continuousOn hN (2 * R)
      (((continuousOn_const (c := lam)).mul (hu.contDiffOn.continuousOn.pow 2)).mul
        hp2m_cd.continuous.continuousOn)
    rw [hcongr]
    exact (integral_add (hi1.sub hi2) hi3).trans
      (congrArg (· + ∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * m))
        (integral_sub hi1 hi2))
  have h2m : ∀ x, (ψ x ^ m) ^ 2 = ψ x ^ (2 * m) := fun x ↦ by
    rw [← Real.rpow_natCast (ψ x ^ m) 2, ← Real.rpow_mul (hψ_range x).1]; ring_nf
  have hup_base : ∀ r : ℝ, 1 < r → ∀ x, |u x| ^ (r - 1) * u x ^ 2 = |u x| ^ (r + 1) := by
    intro r hr x
    by_cases h0 : u x = 0
    · simp [h0, Real.zero_rpow (by linarith : r - 1 ≠ 0), Real.zero_rpow (by linarith : r + 1 ≠ 0)]
    · calc |u x| ^ (r - 1) * u x ^ 2 = |u x| ^ (r - 1) * |u x| ^ (2 : ℝ) := by simp [sq_abs]
        _ = |u x| ^ ((r - 1) + 2) := (Real.rpow_add (abs_pos.mpr h0) _ _).symm
        _ = |u x| ^ (r + 1) := by ring_nf
  have hpow_pair : ∀ r : ℝ, 1 < r → ∀ x,
      |u x| ^ (r - 1) * w₁ x ^ 2 = |u x| ^ (r + 1) * ψ x ^ (2 * m) ∧
      |u x| ^ (r - 1) * u x * w₂ x = |u x| ^ (r + 1) * ψ x ^ (2 * m) := fun r hr x ↦
    ⟨by simp only [w₁, mul_pow, h2m, ← mul_assoc, hup_base r hr x],
     by simp only [w₂, ← mul_assoc]
        have : |u x| ^ (r - 1) * u x * u x = |u x| ^ (r + 1) := by
          calc |u x| ^ (r - 1) * u x * u x = |u x| ^ (r - 1) * u x ^ 2 := by ring
            _ = |u x| ^ (r + 1) := hup_base r hr x
        rw [this]⟩
  set Ig := ∫ x in halfBall hN (2 * R), ‖gradient w₁ x‖ ^ 2
  set Im := ∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * m)
  set Ip := ∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)
  set Iq := ∫ x in sigmaOneBall hN (2 * R), |u x| ^ (q + 1) * ψ x ^ (2 * m) ∂μHE[N - 1]
  set J := ∫ x in halfBall hN (2 * R), u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2
  have hQ_rewritten : 0 ≤ Ig - q * Iq + Im - p * Ip := by
    have h1 := setIntegral_congr_fun (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN (2 * R))
      fun x _ ↦ (hpow_pair q hq x).1
    have h2 := setIntegral_congr_fun (μ := volume) (measurableSet_halfBall hN (2 * R))
      fun x _ ↦ show lam * w₁ x ^ 2 = lam * u x ^ 2 * ψ x ^ (2 * m) by
        simp only [w₁, mul_pow, h2m]; ring
    have h3 := setIntegral_congr_fun (μ := volume) (measurableSet_halfBall hN (2 * R))
      fun x _ ↦ (hpow_pair p hp x).1
    dsimp only [Ig, Iq, Im, Ip]
    rw [← h1, ← h2, ← h3, integral_const_mul]; exact hst_um
  have hweak_rewritten : Ig - J + Im = Ip + Iq := by
    have h1 := setIntegral_congr_fun (μ := volume) (measurableSet_halfBall hN (2 * R))
      fun x _ ↦ (hpow_pair p hp x).2
    have h2 := setIntegral_congr_fun (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN (2 * R))
      fun x _ ↦ (hpow_pair q hq x).2
    linarith [hweak, hweak_lhs, h1, h2]
  have hIp_nonneg : 0 ≤ Ip := setIntegral_nonneg (measurableSet_halfBall hN _) fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _)
  have hIq_nonneg : 0 ≤ Iq := setIntegral_nonneg (measurableSet_sigmaOneBall hN _) fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _)
  have hJ_nonneg : 0 ≤ J := setIntegral_nonneg (measurableSet_halfBall hN _) fun _ _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hα_le : α * (Ip + Iq) ≤ p * Ip + q * Iq := by nlinarith [min_le_left p q, min_le_right p q]
  have hGm : (α - 1) * (Ig + Im) ≤ α * J := by nlinarith
  have hGm_div : Ig + Im ≤ (α / (α - 1)) * J := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hα)]; linarith
  have hPQ_div : Ip + Iq ≤ (α / (α - 1)) * J := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hα)]
    nlinarith
  calc Ig + Im + Ip + Iq = (Ig + Im) + (Ip + Iq) := by ring
    _ ≤ (α / (α - 1)) * J + (α / (α - 1)) * J := add_le_add hGm_div hPQ_div
    _ = (2 * α / (α - 1)) * J := by ring

private lemma young_weighted_annulus_bound {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 1 < p)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContinuousOn u (closedUpperHalfSpace hN) →
      ∀ {R : ℝ}, 0 < R →
      ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ ∞ ψ →
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
        C₁ * R ^ (-2 : ℝ) *
          (∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * ((p + 1) / (p - 1)) - 2)) ≤
          1 / 2 * (∫ x in halfBall hN (2 * R),
            |u x| ^ (p + 1) * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
          C₂ * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p + 1 := by linarith
  let m : ℝ := (p + 1) / (p - 1)
  have hm : 1 < m := by dsimp [m]; rw [one_lt_div hp1]; linarith
  let r₁ : ℝ := (p + 1) / 2
  let r₂ : ℝ := m
  let w₁ : ℝ := 1 / r₁
  let w₂ : ℝ := 1 / r₂
  have hw₁_pos : 0 < w₁ := by dsimp [w₁, r₁]; positivity
  have hw₂_pos : 0 < w₂ := by dsimp [w₂, r₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂, r₁, r₂, m]; field_simp; ring
  let δ : ℝ := ((p + 1) / 4) ^ w₁
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  let K₂ : ℝ := w₂ * (δ⁻¹ * C₁) ^ r₂
  have hK₂_pos : 0 < K₂ := mul_pos hw₂_pos (Real.rpow_pos_of_pos (by positivity) _)
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := by
    dsimp [V₁]; rw [Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨K₂ * V₁ * (2 : ℝ) ^ N, by positivity, fun {u} hu_cont {R} hR {ψ} hψ_cd hψ_range ↦ ?_⟩
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      C₁ * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2)) ≤
        1 / 2 * (|u x| ^ (p + 1) * ψ x ^ (2 * m)) + K₂ * R ^ (-2 * m) := by
    intro x
    have hψ0 : 0 ≤ ψ x := (hψ_range x).1
    let a : ℝ := δ * (u x ^ 2 * ψ x ^ (2 * m - 2))
    let b : ℝ := δ⁻¹ * C₁ * R ^ (-2 : ℝ)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : C₁ * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2)) = a * b := by
      dsimp [a, b]
      calc C₁ * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2))
          = (δ * δ⁻¹) * (C₁ * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2))) := by
            rw [mul_inv_cancel₀ hδ_pos.ne', one_mul]
        _ = δ * (u x ^ 2 * ψ x ^ (2 * m - 2)) * (δ⁻¹ * C₁ * R ^ (-2 : ℝ)) := by ring
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
      (Real.rpow_nonneg ha r₁) (Real.rpow_nonneg hb r₂) hw_sum
    rw [← Real.rpow_mul ha, mul_one_div_cancel (by positivity), Real.rpow_one,
      ← Real.rpow_mul hb, mul_one_div_cancel (by positivity), Real.rpow_one] at hyoung
    have ha_r₁ : w₁ * a ^ r₁ = 1 / 2 * (|u x| ^ (p + 1) * ψ x ^ (2 * m)) := by
      dsimp [a]
      rw [Real.mul_rpow hδ_pos.le (by positivity),
        Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hψ0 _)]
      have hδ_r₁ : w₁ * δ ^ r₁ = 1 / 2 := by
        dsimp [δ]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
        dsimp [w₁, r₁]; field_simp; ring
      rw [← mul_assoc w₁, hδ_r₁]; congr 1
      have hu_part : (u x ^ 2) ^ r₁ = |u x| ^ (p + 1) := by
        by_cases h0 : u x = 0
        · simp [h0, Real.zero_rpow (by positivity : r₁ ≠ 0), Real.zero_rpow hp_pos.ne']
        · calc (u x ^ 2) ^ r₁ = (|u x| ^ (2 : ℝ)) ^ r₁ := by simp [sq_abs]
            _ = |u x| ^ (2 * r₁) := (Real.rpow_mul (abs_nonneg _) _ _).symm
            _ = |u x| ^ (p + 1) := by congr 1; dsimp [r₁]; ring
      have hψ_part : (ψ x ^ (2 * m - 2)) ^ r₁ = ψ x ^ (2 * m) := by
        rw [← Real.rpow_mul hψ0]; congr 1; dsimp [r₁, m]; field_simp; ring
      rw [hu_part, hψ_part]
    have hb_r₂ : w₂ * b ^ r₂ = K₂ * R ^ (-2 * m) := by
      dsimp [b, K₂]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← mul_assoc,
        ← Real.rpow_mul hR.le]
    linarith
  have hann_sub : halfAnnulus hN R ⊆ halfBall hN (2 * R) := fun x hx ↦
    ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx.2.2, hx.1⟩
  have hp2m2_cont : Continuous fun x ↦ ψ x ^ (2 * m - 2) :=
    hψ_cd.continuous.rpow_const fun _ ↦ Or.inr (by linarith)
  obtain ⟨hp2m_cd, _⟩ := contDiff_one_rpow_cutoff (by linarith : 1 < 2 * m) hψ_cd
    fun x ↦ (hψ_range x).1
  have hu2ψ_int : IntegrableOn (fun x ↦ u x ^ 2 * ψ x ^ (2 * m - 2)) (halfBall hN (2 * R)) :=
    integrableOn_halfBall_of_continuousOn hN (2 * R)
      ((hu_cont.pow 2).mul hp2m2_cont.continuousOn)
  have hup1ψ_int : IntegrableOn (fun x ↦ |u x| ^ (p + 1) * ψ x ^ (2 * m)) (halfBall hN (2 * R)) :=
    integrableOn_halfBall_of_continuousOn hN (2 * R)
      ((hu_cont.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le).mul hp2m_cd.continuous.continuousOn)
  have hfin_hb : volume (halfBall hN (2 * R)) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ K₂ * R ^ (-2 * m))
      (halfBall hN (2 * R)) := integrableOn_const (hs := hfin_hb.ne)
  calc C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2)
      = ∫ x in halfAnnulus hN R, C₁ * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2)) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x in halfBall hN (2 * R), C₁ * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2)) :=
        setIntegral_mono_set (hu2ψ_int.const_mul (C₁ * R ^ (-2 : ℝ)))
          (ae_of_all _ fun x ↦ by have := (hψ_range x).1; positivity) hann_sub.eventuallySubset
    _ ≤ ∫ x in halfBall hN (2 * R),
          (1 / 2 * (|u x| ^ (p + 1) * ψ x ^ (2 * m)) + K₂ * R ^ (-2 * m)) :=
        setIntegral_mono_on (hu2ψ_int.const_mul (C₁ * R ^ (-2 : ℝ)))
          ((hup1ψ_int.const_mul (1 / 2 : ℝ)).add hconst_int)
          (measurableSet_halfBall hN (2 * R)) fun x _ ↦ hpt x
    _ = 1 / 2 * (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)) +
          K₂ * R ^ (-2 * m) * volume.real (halfBall hN (2 * R)) := by
        rw [integral_add (hup1ψ_int.const_mul (1 / 2 : ℝ)) hconst_int, integral_const_mul,
          setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
    _ ≤ 1 / 2 * (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)) +
          (K₂ * V₁ * (2 : ℝ) ^ N) * R ^ ((N : ℝ) - 2 * m) := by
        have hvol_le : volume.real (halfBall hN (2 * R)) ≤
            V₁ * (2 : ℝ) ^ N * (R : ℝ) ^ (N : ℝ) := by
          have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
            ⟨⟨inwardUnitNormal hN, 0, fun h ↦ by
              have := congrArg norm h
              simp at this⟩⟩
          have hball_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)) =
              ENNReal.ofReal ((2 * R) ^ N) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
            simpa using
              MeasureTheory.Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin N)))
                (0 : EuclideanSpace ℝ (Fin N)) (by positivity : 0 ≤ 2 * R)
          have hreal_le := ENNReal.toReal_mono (measure_ball_lt_top (μ := volume)).ne
            (measure_mono (inter_subset_left : halfBall hN (2 * R) ⊆ Metric.ball 0 (2 * R)))
          rw [hball_vol, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)] at hreal_le
          calc volume.real (halfBall hN (2 * R)) ≤ (2 * R) ^ N * V₁ := hreal_le
            _ = V₁ * (2 : ℝ) ^ N * (R : ℝ) ^ (N : ℝ) := by
              rw [mul_pow, Real.rpow_natCast R N]; ring
        have hrpow_add : R ^ (-2 * m) * (R : ℝ) ^ (N : ℝ) = R ^ ((N : ℝ) - 2 * m) := by
          rw [← Real.rpow_add hR]; ring_nf
        have hnonneg_pref : 0 ≤ K₂ * R ^ (-2 * m) := by positivity
        calc 1 / 2 * (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)) +
              K₂ * R ^ (-2 * m) * volume.real (halfBall hN (2 * R))
            ≤ 1 / 2 * (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)) +
              K₂ * R ^ (-2 * m) * (V₁ * (2 : ℝ) ^ N * (R : ℝ) ^ (N : ℝ)) := by gcongr
          _ = 1 / 2 * (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m)) +
              (K₂ * V₁ * (2 : ℝ) ^ N) * R ^ ((N : ℝ) - 2 * m) := by
              rw [← hrpow_add]; ring

private lemma ball_inter_split_integral_le {N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : MeasurableSet S) {R₀ R : ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfiR : IntegrableOn f (Metric.ball 0 R ∩ S) μ)
    (hgi2R : IntegrableOn g (Metric.ball 0 (2 * R) ∩ S) μ)
    (hfi2R₀ : IntegrableOn f (Metric.ball 0 (2 * R₀) ∩ S) μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (heq_out : ∀ x ∈ (Metric.ball 0 R ∩ S) ∩ {x | 2 * R₀ ≤ ‖x‖}, f x = g x) :
    ∫ x in Metric.ball 0 R ∩ S, f x ∂μ ≤
      (∫ x in Metric.ball 0 (2 * R) ∩ S, g x ∂μ) +
      (∫ x in Metric.ball 0 (2 * R₀) ∩ S, f x ∂μ) := by
  have hmeas_R : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ S) :=
    measurableSet_ball.inter hS
  have hsplit : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ S =
      ((Metric.ball 0 R ∩ S) ∩ {x | 2 * R₀ ≤ ‖x‖}) ∪
      ((Metric.ball 0 R ∩ S) ∩ {x | ‖x‖ < 2 * R₀}) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases h : 2 * R₀ ≤ ‖x‖
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, lt_of_not_ge h⟩
  have hdisj : Disjoint ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ S) ∩ {x | 2 * R₀ ≤ ‖x‖})
      ((Metric.ball 0 R ∩ S) ∩ {x | ‖x‖ < 2 * R₀}) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    have h1 : 2 * R₀ ≤ ‖x‖ := hx1.2
    have h2 : ‖x‖ < 2 * R₀ := hx2.2
    linarith
  have hmeas_lt : MeasurableSet ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ S) ∩
      {x | ‖x‖ < 2 * R₀}) :=
    hmeas_R.inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hsub_outer : (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ S) ∩ {x | 2 * R₀ ≤ ‖x‖} ⊆
      Metric.ball 0 (2 * R) ∩ S := by
    intro x hx
    have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1.1
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg x], hx.1.2⟩
  have hsub_inner : (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ S) ∩ {x | ‖x‖ < 2 * R₀} ⊆
      Metric.ball 0 (2 * R₀) ∩ S := by
    intro x hx
    have hxlt : ‖x‖ < 2 * R₀ := hx.2
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hxlt, hx.1.2⟩
  rw [hsplit, setIntegral_union hdisj hmeas_lt
    (hfiR.mono_set inter_subset_left) (hfiR.mono_set inter_subset_left)]
  refine add_le_add ?_ (setIntegral_mono_set hfi2R₀ (ae_of_all _ hf_nn) hsub_inner.eventuallySubset)
  rw [setIntegral_congr_fun (hmeas_R.inter (isClosed_le continuous_const
    continuous_norm).measurableSet)
    heq_out]
  exact setIntegral_mono_set hgi2R (ae_of_all _ hg_nn) hsub_outer.eventuallySubset

private lemma weighted_grad_annulus_le {N : ℕ} (hN : 2 ≤ N) {m C_g R : ℝ}
    (hm : 1 < m) (hC_g : 0 < C_g) (hR : 0 < R)
    {u ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace hN))
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ_grad : ∀ x ∈ halfAnnulus hN R, ‖gradient ψ x‖ ≤ C_g / R) :
    ∫ x in halfAnnulus hN R, u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 ≤
      (m ^ 2 * C_g ^ 2 * R ^ (-2 : ℝ)) *
        ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2) := by
  obtain ⟨hpm_cd, hpm_grad⟩ := contDiff_one_rpow_cutoff hm hψ_cd fun x ↦ (hψ_range x).1
  have hp2m2_cont : Continuous fun x ↦ ψ x ^ (2 * m - 2) :=
    hψ_cd.continuous.rpow_const fun _ ↦ Or.inr (by linarith)
  obtain ⟨gpmExt, hgpm_cont, hgpm_eq⟩ := exists_continuous_gradient_ext hN hpm_cd.contDiffOn
  have hann_sub : halfAnnulus hN R ⊆ halfBall hN (2 * R) := fun x hx ↦
    ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx.2.2, hx.1⟩
  have hJ_int : IntegrableOn (fun x ↦ u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2)
      (halfAnnulus hN R) :=
    ((integrableOn_halfBall_of_continuousOn hN (2 * R)
      ((hu_cont.pow 2).mul (hgpm_cont.norm.pow 2).continuousOn)).congr_fun
      (fun x hx ↦ show u x ^ 2 * ‖gpmExt x‖ ^ 2 = _ by rw [hgpm_eq x hx.2])
      (measurableSet_halfBall hN (2 * R))).mono_set hann_sub
  have hu2ψ_ann : IntegrableOn (fun x ↦ u x ^ 2 * ψ x ^ (2 * m - 2)) (halfAnnulus hN R) :=
    (integrableOn_halfBall_of_continuousOn hN (2 * R)
      ((hu_cont.pow 2).mul hp2m2_cont.continuousOn)).mono_set hann_sub
  rw [← integral_const_mul]
  refine setIntegral_mono_on hJ_int (hu2ψ_ann.const_mul _)
    (measurableSet_halfAnnulus hN R) fun x hx ↦ ?_
  rw [hpm_grad x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq_pow : (ψ x ^ (m - 1)) ^ 2 = ψ x ^ (2 * m - 2) := by
    rw [← Real.rpow_natCast (ψ x ^ (m - 1)) 2, ← Real.rpow_mul (hψ_range x).1]; ring_nf
  have hg_sq : ‖gradient ψ x‖ ^ 2 ≤ C_g ^ 2 * R ^ (-2 : ℝ) := by
    calc ‖gradient ψ x‖ ^ 2 ≤ (C_g / R) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]
            exact hψ_grad x hx)
      _ = C_g ^ 2 * R ^ (-2 : ℝ) := by
          rw [div_pow, Real.rpow_neg hR.le, Real.rpow_two, div_eq_mul_inv]
  have hnonneg : 0 ≤ u x ^ 2 * ψ x ^ (2 * m - 2) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hψ_range x).1 _)
  calc u x ^ 2 * ((m * ψ x ^ (m - 1)) ^ 2 * ‖gradient ψ x‖ ^ 2)
      = u x ^ 2 * ψ x ^ (2 * m - 2) * (m ^ 2 * ‖gradient ψ x‖ ^ 2) := by rw [mul_pow, hsq_pow]; ring
    _ ≤ u x ^ 2 * ψ x ^ (2 * m - 2) * (m ^ 2 * (C_g ^ 2 * R ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_sq (sq_nonneg m)) hnonneg
    _ = m ^ 2 * C_g ^ 2 * R ^ (-2 : ℝ) * (u x ^ 2 * ψ x ^ (2 * m - 2)) := by ring

private lemma joint_estimate_from_weighted {N : ℕ} (hN : 2 ≤ N) {p q lam R C₁ C₂ C_in C_ann : ℝ}
    (hp : 1 < p) (hlam : 0 < lam) (hR : 0 < R)
    (hC₁ : 0 < C₁) (hC_ann : 0 ≤ C_ann)
    {u ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace hN))
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hstep1 :
      (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
        (∫ x in halfBall hN R, lam * u x ^ 2) +
        (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
        (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
        C_in +
        ((∫ x in halfBall hN (2 * R), ‖gradient (fun y ↦ u y * ψ y ^ ((p + 1) / (p - 1))) x‖ ^ 2) +
          (∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
          (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
          (∫ x in sigmaOneBall hN (2 * R),
            |u x| ^ (q + 1) * ψ x ^ (2 * ((p + 1) / (p - 1))) ∂μHE[N - 1])))
    (hstep2 :
      (∫ x in halfBall hN (2 * R), ‖gradient (fun y ↦ u y * ψ y ^ ((p + 1) / (p - 1))) x‖ ^ 2) +
        (∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
        (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
        (∫ x in sigmaOneBall hN (2 * R),
          |u x| ^ (q + 1) * ψ x ^ (2 * ((p + 1) / (p - 1))) ∂μHE[N - 1]) ≤
        C_ann + C₁ * R ^ (-2 : ℝ) *
          ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * ((p + 1) / (p - 1)) - 2))
    (hyoung :
      C₁ * R ^ (-2 : ℝ) *
        (∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * ((p + 1) / (p - 1)) - 2)) ≤
        1 / 2 * (∫ x in halfBall hN (2 * R),
          |u x| ^ (p + 1) * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
        C₂ * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1)))) :
    ((∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
      (∫ x in halfBall hN R, lam * u x ^ 2) +
      (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
      (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
      (C_in + 2 * C_ann) + max C₁ (2 * C₂) * R ^ (-2 : ℝ) *
        ∫ x in halfAnnulus hN R, u x ^ 2) ∧
    ((∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
      (∫ x in halfBall hN R, lam * u x ^ 2) +
      (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
      (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
      (C_in + 2 * C_ann) + max C₁ (2 * C₂) * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1)))) := by
  let m : ℝ := (p + 1) / (p - 1)
  have hm : 1 < m := by dsimp [m]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have h_ann_ψ_le :
      (∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2)) ≤
        ∫ x in halfAnnulus hN R, u x ^ 2 := by
    have hann_sub : halfAnnulus hN R ⊆ halfBall hN (2 * R) := fun x hx ↦
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx.2.2, hx.1⟩
    have hp2m2_cont : Continuous fun x ↦ ψ x ^ (2 * m - 2) :=
      hψ_cd.continuous.rpow_const fun _ ↦ Or.inr (by linarith)
    refine setIntegral_mono_on
      ((integrableOn_halfBall_of_continuousOn hN (2 * R)
        ((hu_cont.pow 2).mul hp2m2_cont.continuousOn)).mono_set hann_sub)
      ((integrableOn_halfBall_of_continuousOn hN (2 * R) (hu_cont.pow 2)).mono_set hann_sub)
      (measurableSet_halfAnnulus hN R) fun x _ ↦
        mul_le_of_le_one_right (sq_nonneg _)
          (Real.rpow_le_one (hψ_range x).1 (hψ_range x).2 (by linarith))
  refine ⟨?_, ?_⟩
  · have hmul_le := mul_le_mul_of_nonneg_left h_ann_ψ_le (by positivity : 0 ≤ C₁ * R ^ (-2 : ℝ))
    have hann_nn : 0 ≤ R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hR.le _)
        (setIntegral_nonneg (measurableSet_halfAnnulus hN R) fun _ _ ↦ sq_nonneg _)
    have hc_le : C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 ≤
        max C₁ (2 * C₂) * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 := by
      rw [mul_assoc C₁, mul_assoc (max C₁ (2 * C₂))]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hann_nn
    linarith
  · have h1_nn : 0 ≤ ∫ x in halfBall hN (2 * R), ‖gradient (fun y ↦ u y * ψ y ^ m) x‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_halfBall hN _) fun _ _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * m) :=
      setIntegral_nonneg (measurableSet_halfBall hN _) fun x _ ↦
        mul_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (Real.rpow_nonneg (hψ_range x).1 _)
    have h4_nn : 0 ≤ ∫ x in sigmaOneBall hN (2 * R),
        |u x| ^ (q + 1) * ψ x ^ (2 * m) ∂μHE[N - 1] :=
      setIntegral_nonneg (measurableSet_sigmaOneBall hN _) fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _)
    have h_ann_radius :
        C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2) ≤
          C_ann + 2 * C₂ * R ^ ((N : ℝ) - 2 * m) := by linarith
    have hrpow_nn : 0 ≤ R ^ ((N : ℝ) - 2 * m) := Real.rpow_nonneg hR.le _
    have hc2_le : 2 * C₂ * R ^ ((N : ℝ) - 2 * m) ≤
        max C₁ (2 * C₂) * R ^ ((N : ℝ) - 2 * m) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn
    linarith

private lemma exterior_joint_estimate {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam R₀ : ℝ}, 0 < lam → 0 < R₀ →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : Set (EuclideanSpace ℝ (Fin N))},
      IsStableOutsideCompact hN p q lam u K → K ⊆ Metric.ball 0 R₀ →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {R : ℝ}, 2 * R₀ < R →
        ((∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C₀ + C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2) ∧
        ((∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C₀ + C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1)))) := by
  let m : ℝ := (p + 1) / (p - 1)
  have hm : 1 < m := by dsimp [m]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  let α : ℝ := min p q
  have hα : 1 < α := lt_min hp hq
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  obtain ⟨C_cut, hC_cut_pos, hcut⟩ :=
    EllipticPDE.exists_annular_radial_cutoff (E := EuclideanSpace ℝ (Fin N))
  let C₁ : ℝ := (2 * α / (α - 1)) * (m ^ 2 * C_cut ^ 2)
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨C₂, hC₂_pos, hyoung_ann⟩ := young_weighted_annulus_bound hN hp hC₁_pos
  refine ⟨max C₁ (2 * C₂), lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    fun {lam R₀} hlam hR₀ {u K} hu hK_ball ↦ ?_⟩
  have hsol := hu.isHalfSpaceMixedSol
  have hu_cont := hsol.contDiffOn.continuousOn
  let R_in := 2 * R₀ + 1
  let C_inner : ℝ :=
    (∫ x in halfBall hN (2 * R₀), ‖gradient u x‖ ^ 2) +
    (∫ x in halfBall hN (2 * R₀), lam * u x ^ 2) +
    (∫ x in halfBall hN (2 * R₀), |u x| ^ (p + 1)) +
    (∫ x in sigmaOneBall hN (2 * R₀), |u x| ^ (q + 1) ∂μHE[N - 1])
  have hC_inner_nonneg : 0 ≤ C_inner := by
    have h1 := setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN (2 * R₀)) fun x _ ↦
      sq_nonneg ‖gradient u x‖
    have h2 := setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN (2 * R₀)) fun x _ ↦
      mul_nonneg hlam.le (sq_nonneg (u x))
    have h3 := setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN (2 * R₀)) fun x _ ↦
      Real.rpow_nonneg (abs_nonneg (u x)) (p + 1)
    have h4 := setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN (2 * R₀))
      fun x _ ↦ Real.rpow_nonneg (abs_nonneg (u x)) (q + 1)
    dsimp [C_inner]; linarith
  let C_ann₀ : ℝ := (2 * α / (α - 1)) * (m ^ 2 * (C_cut / R₀) ^ 2) *
    ∫ x in halfBall hN R_in, u x ^ 2
  have hC_ann₀_nonneg : 0 ≤ C_ann₀ :=
    mul_nonneg (by positivity)
      (setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN _) fun _ _ ↦ sq_nonneg _)
  refine ⟨C_inner + 2 * C_ann₀ + 1, by linarith, fun {R} hR₀R ↦ ?_⟩
  have hR : 0 < R := by linarith
  obtain ⟨ψ, hψ_cd, _, hψ_range, _, hψ_one, hψ_zero, hψ_gradR, hψ_gradR₀⟩ := hcut hR₀ hR₀R.le
  obtain ⟨hpm_cd, hpm_grad⟩ := contDiff_one_rpow_cutoff hm hψ_cd fun x ↦ (hψ_range x).1
  obtain ⟨hp2m_cd, _⟩ := contDiff_one_rpow_cutoff (by linarith : 1 < 2 * m) hψ_cd
    fun x ↦ (hψ_range x).1
  let w₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x * ψ x ^ m
  have hw₁_c1 : ContDiffOn ℝ 1 w₁ (closedUpperHalfSpace hN) :=
    (hsol.contDiffOn.of_le one_le_two).mul hpm_cd.contDiffOn
  have hw₁_test_out : IsNeumannTestFunOutside hN K w₁ := by
    have hsupp_sub : halfSpaceSupport hN w₁ ⊆ {x | R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R} := by
      refine ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).closure_subset_iff.mpr ?_
      rintro x ⟨_, hne⟩; by_contra hnot
      have hnot' : ¬ (R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R) := hnot
      rw [not_and_or, not_le, not_le] at hnot'
      have h0 : ψ x = 0 := hψ_zero x (hnot'.imp le_of_lt le_of_lt)
      dsimp only [w₁] at hne
      rw [h0, Real.zero_rpow (by linarith : m ≠ 0), mul_zero] at hne; exact hne rfl
    refine ⟨⟨hw₁_c1,
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).of_isClosed_subset
        isClosed_closure (hsupp_sub.trans fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2)⟩, ?_⟩
    rw [Set.disjoint_left]; intro x hxS hxK
    have hxb : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hK_ball hxK
    linarith [(hsupp_sub hxS).1]
  have hst_w₁ : 0 ≤ stabilityForm hN p q lam u w₁ := by
    rcases hu.2 with ⟨_, hstN⟩ | ⟨huD, hstD⟩
    · exact hstN w₁ hw₁_test_out
    · exact stabilityForm_nonneg_of_isMixedDirichletSol hN hp hq huD hstD hw₁_test_out
        (fun x hx ↦ by simp [w₁, huD.2.2.2 x hx])
  have hweighted := energy_weighted_bound_of_cutoff hN hp hq hsol hR hψ_cd hψ_range
    (fun x hx ↦ hψ_zero x (Or.inr hx)) hst_w₁
  dsimp only at hweighted
  have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
      closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
  obtain ⟨uExt, huExt, huExt_eq⟩ :=
    EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN)
      (hcl ▸ hsol.contDiffOn)
  rw [hcl] at huExt_eq
  have hev_ψ1 : ∀ x ∈ halfBall hN R ∩ {x | 2 * R₀ ≤ ‖x‖},
      ψ x = 1 ∧ gradient (fun y ↦ u y * ψ y ^ m) x = gradient u x := by
    intro x hx
    have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ upperHalfSpace hN := hx.1
    have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx'.1
    have hxge : 2 * R₀ ≤ ‖x‖ := hx.2
    have hψ1 : ψ x = 1 := hψ_one x hxge hxn.le
    refine ⟨hψ1, ?_⟩
    have hloc : IsLocalMax ψ x := Filter.Eventually.of_forall fun y ↦
      (hψ_range y).2.trans_eq hψ1.symm
    have hgψ0 : gradient ψ x = 0 := by simp [_root_.gradient, hloc.fderiv_eq_zero]
    have hgpm0 : gradient (fun y ↦ ψ y ^ m) x = 0 := by rw [hpm_grad x, hgψ0, smul_zero]
    have hev_u : uExt =ᶠ[𝓝 x] u := by
      filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx'.2] with y hy
      exact huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
    have hu_diff : DifferentiableAt ℝ u x :=
      (huExt.differentiable (by norm_num) x).congr_of_eventuallyEq hev_u.symm
    have hgrad_prod : gradient (fun y ↦ u y * ψ y ^ m) x =
        ψ x ^ m • gradient u x + u x • gradient (fun y ↦ ψ y ^ m) x := by
      simp only [_root_.gradient, fderiv_fun_mul hu_diff (hpm_cd.differentiable one_ne_zero x),
        map_add, map_smul]; abel
    rw [hgrad_prod, hψ1, Real.one_rpow, one_smul, hgpm0, smul_zero, add_zero]
  have h1_le := ball_inter_split_integral_le (measurableSet_upperHalfSpace hN)
    (integrableOn_halfBall_gradient_sq hN R (hsol.contDiffOn.of_le one_le_two))
    (integrableOn_halfBall_gradient_sq hN (2 * R) hw₁_c1)
    (integrableOn_halfBall_gradient_sq hN (2 * R₀) (hsol.contDiffOn.of_le one_le_two))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) fun x hx ↦ by
      dsimp only [w₁]; rw [(hev_ψ1 x hx).2]
  have h2_le := ball_inter_split_integral_le (measurableSet_upperHalfSpace hN)
    (integrableOn_halfBall_of_continuousOn hN R (continuousOn_const.mul (hu_cont.pow 2)))
    (integrableOn_halfBall_of_continuousOn hN (2 * R)
      ((continuousOn_const.mul (hu_cont.pow 2)).mul hp2m_cd.continuous.continuousOn))
    (integrableOn_halfBall_of_continuousOn hN (2 * R₀) (continuousOn_const.mul (hu_cont.pow 2)))
    (fun _ ↦ mul_nonneg hlam.le (sq_nonneg _))
    (fun x ↦ mul_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (Real.rpow_nonneg (hψ_range x).1 _))
    fun x hx ↦ show lam * u x ^ 2 = lam * u x ^ 2 * ψ x ^ (2 * m) by
      rw [(hev_ψ1 x hx).1, Real.one_rpow, mul_one]
  have hcont_p1 : ContinuousOn (fun x ↦ |u x| ^ (p + 1)) (closedUpperHalfSpace hN) :=
    hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have h3_le := ball_inter_split_integral_le (measurableSet_upperHalfSpace hN)
    (integrableOn_halfBall_of_continuousOn hN R hcont_p1)
    (integrableOn_halfBall_of_continuousOn hN (2 * R)
      (hcont_p1.mul hp2m_cd.continuous.continuousOn))
    (integrableOn_halfBall_of_continuousOn hN (2 * R₀) hcont_p1)
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _))
    fun x hx ↦ show |u x| ^ (p + 1) = |u x| ^ (p + 1) * ψ x ^ (2 * m) by
      rw [(hev_ψ1 x hx).1, Real.one_rpow, mul_one]
  have h4_le : ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] ≤
      (∫ x in sigmaOneBall hN (2 * R), |u x| ^ (q + 1) * ψ x ^ (2 * m) ∂μHE[N - 1]) +
      (∫ x in sigmaOneBall hN (2 * R₀), |u x| ^ (q + 1) ∂μHE[N - 1]) := by
    have hcont_q1 : Continuous fun x ↦ |uExt x| ^ (q + 1) :=
      huExt.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hi_base : ∀ r : ℝ, IntegrableOn (fun x ↦ |u x| ^ (q + 1)) (sigmaOneBall hN r) μHE[N - 1] :=
      fun r ↦ (integrableOn_sigmaOneBall_of_continuous hN r hcont_q1).congr_fun
        (fun x hx ↦ show |uExt x| ^ (q + 1) = |u x| ^ (q + 1) by
          rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN hx.2)])
        (measurableSet_sigmaOneBall hN r)
    have hcont2R : Continuous fun x ↦ |uExt x| ^ (q + 1) * ψ x ^ (2 * m) :=
      (huExt.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hp2m_cd.continuous
    have hi2R : IntegrableOn (fun x ↦ |u x| ^ (q + 1) * ψ x ^ (2 * m))
        (sigmaOneBall hN (2 * R)) μHE[N - 1] :=
      (integrableOn_sigmaOneBall_of_continuous hN (2 * R) hcont2R).congr_fun
        (fun x hx ↦ by dsimp only; rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN hx.2)])
        (measurableSet_sigmaOneBall hN (2 * R))
    refine ball_inter_split_integral_le (measurableSet_sigmaOne hN)
      (hi_base R) hi2R (hi_base (2 * R₀))
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _))
      fun x hx ↦ ?_
    have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1.1
    have hxge : 2 * R₀ ≤ ‖x‖ := hx.2
    rw [hψ_one x hxge hxn.le, Real.one_rpow, mul_one]
  have hJ_bound :
      (2 * α / (α - 1)) *
        (∫ x in halfBall hN (2 * R), u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2) ≤
      C_ann₀ + C₁ * R ^ (-2 : ℝ) *
        ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2) := by
    have hsplit_J : halfBall hN (2 * R) =
        halfAnnulus hN R ∪ (halfBall hN (2 * R) \ halfAnnulus hN R) := by
      ext x; simp only [mem_union, Set.mem_sdiff, halfAnnulus_def, halfBall_def, mem_inter_iff,
        Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.2.2, h1.1⟩) And.left⟩
      by_cases h : R < ‖x‖
      · exact Or.inl ⟨hx.2, h, hx.1⟩
      · exact Or.inr ⟨hx, fun h2 ↦ h h2.2.1⟩
    obtain ⟨gpmExt, hgpm_cont, hgpm_eq⟩ := exists_continuous_gradient_ext hN hpm_cd.contDiffOn
    have hJ_int : IntegrableOn (fun x ↦ u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2)
        (halfBall hN (2 * R)) :=
      (integrableOn_halfBall_of_continuousOn hN (2 * R)
        ((hu_cont.pow 2).mul (hgpm_cont.norm.pow 2).continuousOn)).congr_fun
        (fun x hx ↦ show u x ^ 2 * ‖gpmExt x‖ ^ 2 = _ by rw [hgpm_eq x hx.2])
        (measurableSet_halfBall hN (2 * R))
    have hJ_annR := weighted_grad_annulus_le hN hm hC_cut_pos hR hu_cont hψ_cd hψ_range
      fun x hx ↦ hψ_gradR x hx.2.1 hx.2.2
    have hJ_rem : ∫ x in halfBall hN (2 * R) \ halfAnnulus hN R,
        u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 ≤
        (m ^ 2 * (C_cut / R₀) ^ 2) * ∫ x in halfBall hN R_in, u x ^ 2 := by
      have hu2_Rin := integrableOn_halfBall_of_continuousOn hN R_in (hu_cont.pow 2)
      have hmeas_diff := (measurableSet_halfBall hN (2 * R)).diff (measurableSet_halfAnnulus hN R)
      have hind_int : Integrable
          ((halfBall hN R_in).indicator (fun y ↦ (m ^ 2 * (C_cut / R₀) ^ 2) * u y ^ 2)) :=
        IntegrableOn.integrable_indicator (hu2_Rin.const_mul (m ^ 2 * (C_cut / R₀) ^ 2))
          (measurableSet_halfBall hN R_in)
      have hpt_rem : ∀ x ∈ halfBall hN (2 * R) \ halfAnnulus hN R,
          u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 ≤
            (halfBall hN R_in).indicator (fun y ↦ (m ^ 2 * (C_cut / R₀) ^ 2) * u y ^ 2) x := by
        intro x hx
        have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ upperHalfSpace hN :=
          hx.1
        have hx_leR : ‖x‖ ≤ R := by
          by_contra hgt; push Not at hgt
          exact hx.2 ⟨hx'.2, hgt, by simpa [Metric.mem_ball, dist_zero_right] using hx'.1⟩
        by_cases hx_2R₀ : ‖x‖ ≤ 2 * R₀
        · have hx_mem : x ∈ halfBall hN R_in :=
            ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [R_in]; linarith, hx'.2⟩
          simp only [Set.indicator_of_mem hx_mem]
          by_cases hx_R₀ : R₀ < ‖x‖
          · by_cases hx_lt2R₀ : ‖x‖ < 2 * R₀
            · rw [hpm_grad x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              have hψ_le1 : ψ x ^ (m - 1) ≤ 1 :=
                Real.rpow_le_one (hψ_range x).1 (hψ_range x).2 (by linarith)
              have hψ_nonneg := Real.rpow_nonneg (hψ_range x).1 (m - 1)
              have hg_le := hψ_gradR₀ x hx_R₀ hx_lt2R₀
              calc u x ^ 2 * ((m * ψ x ^ (m - 1)) ^ 2 * ‖gradient ψ x‖ ^ 2)
                  ≤ u x ^ 2 * ((m * 1) ^ 2 * (C_cut / R₀) ^ 2) := by gcongr
                _ = m ^ 2 * (C_cut / R₀) ^ 2 * u x ^ 2 := by ring
            · have hloc : IsLocalMax ψ x := Filter.Eventually.of_forall fun y ↦
                (hψ_range y).2.trans_eq (hψ_one x (not_lt.mp hx_lt2R₀) hx_leR).symm
              have hg0 : gradient ψ x = 0 := by simp [_root_.gradient, hloc.fderiv_eq_zero]
              rw [hpm_grad x, hg0, smul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
              positivity
          · push Not at hx_R₀
            have hψ0 : ψ x = 0 := hψ_zero x (Or.inl hx_R₀)
            rw [hpm_grad x, hψ0, Real.zero_rpow (by linarith : m - 1 ≠ 0), mul_zero, zero_smul,
              norm_zero, zero_pow two_ne_zero, mul_zero]
            positivity
        · push Not at hx_2R₀
          have hloc : IsLocalMax ψ x := Filter.Eventually.of_forall fun y ↦
            (hψ_range y).2.trans_eq (hψ_one x hx_2R₀.le hx_leR).symm
          have hg0 : gradient ψ x = 0 := by simp [_root_.gradient, hloc.fderiv_eq_zero]
          have hzero_lhs : u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 = 0 := by
            rw [hpm_grad x, hg0, smul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
          rw [hzero_lhs]
          exact Set.indicator_nonneg (fun y _ ↦ by positivity) x
      calc ∫ x in halfBall hN (2 * R) \ halfAnnulus hN R,
            u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2
          ≤ ∫ x in halfBall hN (2 * R) \ halfAnnulus hN R,
              (halfBall hN R_in).indicator (fun y ↦ (m ^ 2 * (C_cut / R₀) ^ 2) * u y ^ 2) x :=
            setIntegral_mono_on (hJ_int.mono_set Set.sdiff_subset) hind_int.integrableOn
              hmeas_diff hpt_rem
        _ ≤ ∫ x, (halfBall hN R_in).indicator (fun y ↦ (m ^ 2 * (C_cut / R₀) ^ 2) * u y ^ 2) x :=
            setIntegral_le_integral hind_int
              (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) y)
        _ = (m ^ 2 * (C_cut / R₀) ^ 2) * ∫ x in halfBall hN R_in, u x ^ 2 := by
            rw [integral_indicator (measurableSet_halfBall hN R_in), integral_const_mul]
    rw [hsplit_J, setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_halfBall hN (2 * R)).diff (measurableSet_halfAnnulus hN R))
      (hJ_int.mono_set (hsplit_J ▸ subset_union_left))
      (hJ_int.mono_set Set.sdiff_subset)]
    calc (2 * α / (α - 1)) *
          ((∫ x in halfAnnulus hN R, u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2) +
            (∫ x in halfBall hN (2 * R) \ halfAnnulus hN R,
              u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2))
        ≤ (2 * α / (α - 1)) *
            ((m ^ 2 * C_cut ^ 2 * R ^ (-2 : ℝ)) *
              (∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2)) +
              (m ^ 2 * (C_cut / R₀) ^ 2) * (∫ x in halfBall hN R_in, u x ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hJ_annR hJ_rem) (by positivity)
      _ = C_ann₀ + C₁ * R ^ (-2 : ℝ) *
            ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2) := by
          dsimp [C_ann₀, C₁]; ring
  have hjoint := joint_estimate_from_weighted (C_in := C_inner) hN hp hlam hR hC₁_pos
    hC_ann₀_nonneg hu_cont hψ_cd hψ_range ?_ (hweighted.trans hJ_bound)
    (hyoung_ann hu_cont hR hψ_cd hψ_range)
  · exact ⟨le_trans hjoint.1 (by linarith), le_trans hjoint.2 (by linarith)⟩
  dsimp only [C_inner, w₁, m, Pi.mul_apply, Pi.pow_apply] at h1_le h2_le h3_le h4_le ⊢
  simp only [halfBall_def]
  linarith [h1_le, h2_le, h3_le, h4_le]

/-- **Proposition 1.1 (Eq. (1.5)), exterior stability.** There exists
$C = C(N, p, q) > 0$ such that for any classical solution $u$ of the mixed Neumann or
Dirichlet–Neumann problem that is stable outside a compact set $\mathcal{K} \subset B_{R_0}$
($R_0 > 0$), there exists $C_0 > 0$ independent of $R$ such that for all $R > 2R_0$,
$$\int_{B_R^+} |\nabla u|^2 + \int_{B_R^+} \lambda u^2 + \int_{B_R^+} |u|^{p+1}
  + \int_{\Sigma_1 \cap B_R} |u|^{q+1} \le C_0 + C R^{-2} \int_{A_R^+} u^2.$$ -/
theorem integral_estimate_annulus_of_isStableOutsideCompact {N : ℕ} (hN : 2 ≤ N)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam R₀ : ℝ}, 0 < lam → 0 < R₀ →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : Set (EuclideanSpace ℝ (Fin N))},
      IsStableOutsideCompact hN p q lam u K → K ⊆ Metric.ball 0 R₀ →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {R : ℝ}, 2 * R₀ < R →
        (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C₀ + C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 := by
  obtain ⟨C, hC, h⟩ := exterior_joint_estimate hN hp hq
  refine ⟨C, hC, fun {lam R₀} hlam hR₀ {u K} hu hK_ball ↦ ?_⟩
  obtain ⟨C₀, hC₀, hR⟩ := h hlam hR₀ hu hK_ball
  exact ⟨C₀, hC₀, fun hgt ↦ (hR hgt).1⟩

/-- **Proposition 1.1 (Eq. (1.6)), exterior stability.** There exists
$C = C(N, p, q) > 0$ such that under the assumptions of
`integral_estimate_annulus_of_isStableOutsideCompact`, there exists $C_0 > 0$ independent of $R$
such that for all $R > 2R_0$,
$$\int_{B_R^+} |\nabla u|^2 + \int_{B_R^+} \lambda u^2 + \int_{B_R^+} |u|^{p+1}
  + \int_{\Sigma_1 \cap B_R} |u|^{q+1} \le C_0 + C R^{N - 2\frac{p+1}{p-1}}.$$ -/
theorem integral_estimate_radius_of_isStableOutsideCompact {N : ℕ} (hN : 2 ≤ N)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam R₀ : ℝ}, 0 < lam → 0 < R₀ →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : Set (EuclideanSpace ℝ (Fin N))},
      IsStableOutsideCompact hN p q lam u K → K ⊆ Metric.ball 0 R₀ →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {R : ℝ}, 2 * R₀ < R →
        (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C₀ + C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) := by
  obtain ⟨C, hC, h⟩ := exterior_joint_estimate hN hp hq
  refine ⟨C, hC, fun {lam R₀} hlam hR₀ {u K} hu hK_ball ↦ ?_⟩
  obtain ⟨C₀, hC₀, hR⟩ := h hlam hR₀ hu hK_ball
  exact ⟨C₀, hC₀, fun hgt ↦ (hR hgt).2⟩

private lemma stable_joint_estimate {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsStableSol hN p q lam u →
      ∀ {R : ℝ}, 0 < R →
        ((∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2) ∧
        ((∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1)))) := by
  let m : ℝ := (p + 1) / (p - 1)
  have hm : 1 < m := by dsimp [m]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  let α : ℝ := min p q
  have hα : 1 < α := lt_min hp hq
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  obtain ⟨C_cut, hC_cut_pos, hcut⟩ :=
    EllipticPDE.exists_smooth_radial_ball_cutoff (E := EuclideanSpace ℝ (Fin N))
  let C₁ : ℝ := (2 * α / (α - 1)) * (m ^ 2 * C_cut ^ 2)
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨C₂, hC₂_pos, hyoung_ann⟩ := young_weighted_annulus_bound hN hp hC₁_pos
  refine ⟨max C₁ (2 * C₂), lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    fun {lam} hlam {u} hu {R} hR ↦ ?_⟩
  have hsol := hu.isHalfSpaceMixedSol
  have hu_cont := hsol.contDiffOn.continuousOn
  obtain ⟨ψ, hψ_cd, _, hψ_range, _, hψ_one, hψ_zero, hψ_grad⟩ := hcut hR
  obtain ⟨hpm_cd, hpm_grad⟩ := contDiff_one_rpow_cutoff hm hψ_cd fun x ↦ (hψ_range x).1
  obtain ⟨hp2m_cd, _⟩ := contDiff_one_rpow_cutoff (by linarith : 1 < 2 * m) hψ_cd
    fun x ↦ (hψ_range x).1
  let w₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x * ψ x ^ m
  have hw₁_c1 : ContDiffOn ℝ 1 w₁ (closedUpperHalfSpace hN) :=
    (hsol.contDiffOn.of_le one_le_two).mul hpm_cd.contDiffOn
  have hw₁_test_out : IsNeumannTestFunOutside hN ∅ w₁ := by
    refine ⟨⟨hw₁_c1,
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).of_isClosed_subset
        isClosed_closure (isClosed_closedBall.closure_subset_iff.mpr ?_)⟩, disjoint_empty _⟩
    rintro x ⟨_, hne⟩; by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have h0 : ψ x = 0 := hψ_zero x hnot.le
    dsimp only [w₁] at hne
    rw [h0, Real.zero_rpow (by linarith : m ≠ 0), mul_zero] at hne; exact hne rfl
  have hst_w₁ : 0 ≤ stabilityForm hN p q lam u w₁ := by
    rcases hu with ⟨_, hstN⟩ | ⟨huD, hstD⟩
    · exact hstN w₁ hw₁_test_out.1
    · exact stabilityForm_nonneg_of_isMixedDirichletSol hN hp hq huD
        (fun psi hpsi ↦ hstD psi hpsi.1) hw₁_test_out
        (fun x hx ↦ by simp [w₁, huD.2.2.2 x hx])
  have hweighted := energy_weighted_bound_of_cutoff hN hp hq hsol hR hψ_cd hψ_range
    hψ_zero hst_w₁
  dsimp only at hweighted
  have hsub_R_2R : halfBall hN R ⊆ halfBall hN (2 * R) := fun x hx ↦ by
    have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ upperHalfSpace hN := hx
    have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx'.1
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, hx'.2⟩
  have hev_ψ1 : ∀ x ∈ halfBall hN R,
      ψ x = 1 ∧ gradient (fun y ↦ u y * ψ y ^ m) x = gradient u x := by
    intro x hx
    have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ upperHalfSpace hN := hx
    have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx'.1
    refine ⟨hψ_one x hxn.le, ?_⟩
    have hev : (fun y ↦ u y * ψ y ^ m) =ᶠ[𝓝 x] u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx'.1] with y hy
      have hyn : ‖y‖ ≤ R := by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
      simp [hψ_one y hyn]
    simp [_root_.gradient, hev.fderiv_eq]
  have h1_le : ∫ x in halfBall hN R, ‖gradient u x‖ ^ 2 ≤
      ∫ x in halfBall hN (2 * R), ‖gradient (fun y ↦ u y * ψ y ^ m) x‖ ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_halfBall hN R)
      (g := fun x ↦ ‖gradient (fun y ↦ u y * ψ y ^ m) x‖ ^ 2) fun x hx ↦
      show ‖gradient u x‖ ^ 2 = ‖gradient (fun y ↦ u y * ψ y ^ m) x‖ ^ 2 by
        rw [(hev_ψ1 x hx).2]]
    exact setIntegral_mono_set (integrableOn_halfBall_gradient_sq hN (2 * R) hw₁_c1)
      (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_R_2R.eventuallySubset
  have h2_le : ∫ x in halfBall hN R, lam * u x ^ 2 ≤
      ∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * m) := by
    rw [setIntegral_congr_fun (measurableSet_halfBall hN R) fun x hx ↦
      show lam * u x ^ 2 = lam * u x ^ 2 * ψ x ^ (2 * m) by
        rw [(hev_ψ1 x hx).1, Real.one_rpow, mul_one]]
    exact setIntegral_mono_set
      (integrableOn_halfBall_of_continuousOn hN (2 * R)
        ((continuousOn_const.mul (hu_cont.pow 2)).mul hp2m_cd.continuous.continuousOn))
      (ae_of_all _ fun x ↦
        mul_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (Real.rpow_nonneg (hψ_range x).1 _))
      hsub_R_2R.eventuallySubset
  have hcont_p1 : ContinuousOn (fun x ↦ |u x| ^ (p + 1)) (closedUpperHalfSpace hN) :=
    hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have h3_le : ∫ x in halfBall hN R, |u x| ^ (p + 1) ≤
      ∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * m) := by
    rw [setIntegral_congr_fun (measurableSet_halfBall hN R) fun x hx ↦
      show |u x| ^ (p + 1) = |u x| ^ (p + 1) * ψ x ^ (2 * m) by
        rw [(hev_ψ1 x hx).1, Real.one_rpow, mul_one]]
    exact setIntegral_mono_set
      (integrableOn_halfBall_of_continuousOn hN (2 * R)
        (hcont_p1.mul hp2m_cd.continuous.continuousOn))
      (ae_of_all _ fun x ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _))
      hsub_R_2R.eventuallySubset
  have h4_le : ∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1] ≤
      ∫ x in sigmaOneBall hN (2 * R), |u x| ^ (q + 1) * ψ x ^ (2 * m) ∂μHE[N - 1] := by
    have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
        closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
    obtain ⟨uExt, huExt, huExt_eq⟩ :=
      EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN)
        (hcl ▸ hsol.contDiffOn)
    rw [hcl] at huExt_eq
    have hcont2R : Continuous fun x ↦ |uExt x| ^ (q + 1) * ψ x ^ (2 * m) :=
      (huExt.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hp2m_cd.continuous
    have hi2R : IntegrableOn (fun x ↦ |u x| ^ (q + 1) * ψ x ^ (2 * m))
        (sigmaOneBall hN (2 * R)) μHE[N - 1] :=
      (integrableOn_sigmaOneBall_of_continuous hN (2 * R) hcont2R).congr_fun
        (fun x hx ↦ by dsimp only; rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN hx.2)])
        (measurableSet_sigmaOneBall hN (2 * R))
    rw [setIntegral_congr_fun (measurableSet_sigmaOneBall hN R)
      (g := fun x ↦ |u x| ^ (q + 1) * ψ x ^ (2 * m)) fun x hx ↦ by
      have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ sigmaOne hN := hx
      have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx'.1
      change |u x| ^ (q + 1) = |u x| ^ (q + 1) * ψ x ^ (2 * m)
      rw [hψ_one x hxn.le, Real.one_rpow, mul_one]]
    have hsub_s1 : sigmaOneBall hN R ⊆ sigmaOneBall hN (2 * R) := fun x hx ↦ by
      have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ sigmaOne hN := hx
      have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx'.1
      exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, hx'.2⟩
    refine setIntegral_mono_set hi2R
      (ae_of_all _ fun x ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hψ_range x).1 _))
      hsub_s1.eventuallySubset
  have hJ_bound :
      (2 * α / (α - 1)) *
        (∫ x in halfBall hN (2 * R), u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2) ≤
      0 + C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2) := by
    have hsplit_J : halfBall hN (2 * R) =
        halfAnnulus hN R ∪ (halfBall hN (2 * R) \ halfAnnulus hN R) := by
      ext x; simp only [mem_union, Set.mem_sdiff, halfAnnulus_def, halfBall_def, mem_inter_iff,
        Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.2.2, h1.1⟩) And.left⟩
      by_cases h : R < ‖x‖
      · exact Or.inl ⟨hx.2, h, hx.1⟩
      · exact Or.inr ⟨hx, fun h2 ↦ h h2.2.1⟩
    obtain ⟨gpmExt, hgpm_cont, hgpm_eq⟩ := exists_continuous_gradient_ext hN hpm_cd.contDiffOn
    have hJ_int : IntegrableOn (fun x ↦ u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2)
        (halfBall hN (2 * R)) :=
      (integrableOn_halfBall_of_continuousOn hN (2 * R)
        ((hu_cont.pow 2).mul (hgpm_cont.norm.pow 2).continuousOn)).congr_fun
        (fun x hx ↦ show u x ^ 2 * ‖gpmExt x‖ ^ 2 = _ by rw [hgpm_eq x hx.2])
        (measurableSet_halfBall hN (2 * R))
    have hJ_annR := weighted_grad_annulus_le hN hm hC_cut_pos hR hu_cont hψ_cd hψ_range
      fun x _ ↦ hψ_grad x
    have hJ_rem_zero : ∫ x in halfBall hN (2 * R) \ halfAnnulus hN R,
        u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ upperHalfSpace hN :=
        hx.1
      have hx_leR : ‖x‖ ≤ R := by
        by_contra hgt; push Not at hgt
        exact hx.2 ⟨hx'.2, hgt, by simpa [Metric.mem_ball, dist_zero_right] using hx'.1⟩
      have hloc : IsLocalMax ψ x := Filter.Eventually.of_forall fun y ↦
        (hψ_range y).2.trans_eq (hψ_one x hx_leR).symm
      have hg0 : gradient ψ x = 0 := by simp [_root_.gradient, hloc.fderiv_eq_zero]
      rw [hpm_grad x, hg0, smul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [hsplit_J, setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_halfBall hN (2 * R)).diff (measurableSet_halfAnnulus hN R))
      (hJ_int.mono_set (hsplit_J ▸ subset_union_left))
      (hJ_int.mono_set Set.sdiff_subset), hJ_rem_zero, add_zero, zero_add]
    calc (2 * α / (α - 1)) * ∫ x in halfAnnulus hN R, u x ^ 2 * ‖gradient (fun y ↦ ψ y ^ m) x‖ ^ 2
        ≤ (2 * α / (α - 1)) *
            ((m ^ 2 * C_cut ^ 2 * R ^ (-2 : ℝ)) *
              ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2)) :=
          mul_le_mul_of_nonneg_left hJ_annR (by positivity)
      _ = C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 * ψ x ^ (2 * m - 2) := by
          dsimp [C₁]; ring
  have hsum_le :
      (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
        (∫ x in halfBall hN R, lam * u x ^ 2) +
        (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
        (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
      0 +
        ((∫ x in halfBall hN (2 * R), ‖gradient (fun y ↦ u y * ψ y ^ ((p + 1) / (p - 1))) x‖ ^ 2) +
          (∫ x in halfBall hN (2 * R), lam * u x ^ 2 * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
          (∫ x in halfBall hN (2 * R), |u x| ^ (p + 1) * ψ x ^ (2 * ((p + 1) / (p - 1)))) +
          (∫ x in sigmaOneBall hN (2 * R),
            |u x| ^ (q + 1) * ψ x ^ (2 * ((p + 1) / (p - 1))) ∂μHE[N - 1])) := by
    dsimp only [m, Pi.mul_apply, Pi.pow_apply] at h2_le h3_le ⊢
    linarith [h1_le, h2_le, h3_le, h4_le]
  simpa using joint_estimate_from_weighted (C_in := 0) hN hp hlam hR hC₁_pos le_rfl
    hu_cont hψ_cd hψ_range hsum_le (hweighted.trans hJ_bound)
    (hyoung_ann hu_cont hR hψ_cd hψ_range)

/-- **Proposition 1.1 (Eq. (1.5)), global stability.** There exists
$C = C(N, p, q) > 0$ such that for any globally stable classical solution $u$ of the mixed
Neumann or Dirichlet–Neumann problem with $\lambda > 0$ and all $R > 0$,
$$\int_{B_R^+} |\nabla u|^2 + \int_{B_R^+} \lambda u^2 + \int_{B_R^+} |u|^{p+1}
  + \int_{\Sigma_1 \cap B_R} |u|^{q+1} \le C R^{-2} \int_{A_R^+} u^2.$$ -/
theorem integral_estimate_annulus_of_isStableSol {N : ℕ} (hN : 2 ≤ N)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsStableSol hN p q lam u →
      ∀ {R : ℝ}, 0 < R →
        (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 := by
  obtain ⟨C, hC, h⟩ := stable_joint_estimate hN hp hq
  exact ⟨C, hC, fun {lam} hlam {u} hu {R} hR ↦ (h hlam hu hR).1⟩

/-- **Proposition 1.1 (Eq. (1.6)), global stability.** There exists
$C = C(N, p, q) > 0$ such that under the assumptions of
`integral_estimate_annulus_of_isStableSol`, for all $R > 0$,
$$\int_{B_R^+} |\nabla u|^2 + \int_{B_R^+} \lambda u^2 + \int_{B_R^+} |u|^{p+1}
  + \int_{\Sigma_1 \cap B_R} |u|^{q+1} \le C R^{N - 2\frac{p+1}{p-1}}.$$ -/
theorem integral_estimate_radius_of_isStableSol {N : ℕ} (hN : 2 ≤ N)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsStableSol hN p q lam u →
      ∀ {R : ℝ}, 0 < R →
        (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
          (∫ x in halfBall hN R, lam * u x ^ 2) +
          (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
          (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
          C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1))) := by
  obtain ⟨C, hC, h⟩ := stable_joint_estimate hN hp hq
  exact ⟨C, hC, fun {lam} hlam {u} hu {R} hR ↦ (h hlam hu hR).2⟩

end Proposition1_1

/-! ### Remark 1.3: Liouville Rigidity for Bounded and $L^2$-Doubling Stable Solutions -/

section Remark1_3

/-- **Remark 1.3 (Eq. (1.7) $\implies u \equiv 0$).** If $u$ is a globally stable classical
solution of the mixed Neumann or Dirichlet–Neumann problem with $\lambda > 0$, $p > 1$, $q > 1$,
and there exist $C > 0$ and radii $R_n \to \infty$ with $R_n > 0$ and
$\int_{B_{2R_n}^+} u^2 \le C \int_{B_{R_n}^+} u^2$ for all $n$, then $u \equiv 0$ on
$\overline{\mathbb{R}^N_+}$. -/
theorem doubling_stable_eq_zero {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsStableSol hN p q lam u)
    (hdoub : ∃ C : ℝ, 0 < C ∧ ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ (∀ n, 0 < R n) ∧
      ∀ n, ∫ x in halfBall hN (2 * R n), u x ^ 2 ≤ C * ∫ x in halfBall hN (R n), u x ^ 2) :
    ∀ x ∈ closedUpperHalfSpace hN, u x = 0 := by
  obtain ⟨C₁, _, hest_all⟩ := integral_estimate_annulus_of_isStableSol hN hp hq
  have hest : ∀ {R : ℝ}, 0 < R →
      (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
        (∫ x in halfBall hN R, lam * u x ^ 2) +
        (∫ x in halfBall hN R, |u x| ^ (p + 1)) +
        (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
        C₁ * R ^ (-2 : ℝ) * ∫ x in halfAnnulus hN R, u x ^ 2 :=
    fun {R} hR ↦ hest_all hlam hu hR
  obtain ⟨C, _, R, hR_lim, hR_pos, hR_doub⟩ := hdoub
  have hu_cont := hu.isHalfSpaceMixedSol.contDiffOn.continuousOn
  have h_small : ∀ᶠ n : ℕ in atTop, C₁ * C * (R n) ^ (-2 : ℝ) < lam / 2 := by
    have hpow : Tendsto (fun n : ℕ ↦ (R n) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop two_pos).comp hR_lim
    have hprod : Tendsto (fun n : ℕ ↦ C₁ * C * (R n) ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa using hpow.const_mul (C₁ * C)
    exact (tendsto_order.mp hprod).2 (lam / 2) (half_pos hlam)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_small
  have h_zero_ball : ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ halfBall hN (R n), u x = 0 := by
    intro n hn x hx
    have hRn : 0 < R n := hR_pos n
    have h1 := setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN (R n)) fun y _ ↦
      sq_nonneg ‖gradient u y‖
    have h3 := setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN (R n)) fun y _ ↦
      Real.rpow_nonneg (abs_nonneg (u y)) (p + 1)
    have h4 := setIntegral_nonneg (μ := μHE[N - 1]) (measurableSet_sigmaOneBall hN (R n))
      fun y _ ↦ Real.rpow_nonneg (abs_nonneg (u y)) (q + 1)
    have hann_le : ∫ y in halfAnnulus hN (R n), u y ^ 2 ≤
        ∫ y in halfBall hN (2 * R n), u y ^ 2 := by
      have hann_sub : halfAnnulus hN (R n) ⊆ halfBall hN (2 * R n) := fun y hy ↦
        ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hy.2.2, hy.1⟩
      exact setIntegral_mono_set
        (integrableOn_halfBall_of_continuousOn hN (2 * R n) (hu_cont.pow 2))
        (ae_of_all _ fun _ ↦ sq_nonneg _) hann_sub.eventuallySubset
    have hmass_le : lam * ∫ y in halfBall hN (R n), u y ^ 2 ≤
        (C₁ * C * (R n) ^ (-2 : ℝ)) * ∫ y in halfBall hN (R n), u y ^ 2 := by
      have hrpow_nn : 0 ≤ C₁ * (R n) ^ (-2 : ℝ) := by positivity
      calc lam * ∫ y in halfBall hN (R n), u y ^ 2
          = ∫ y in halfBall hN (R n), lam * u y ^ 2 := (integral_const_mul _ _).symm
        _ ≤ C₁ * (R n) ^ (-2 : ℝ) * ∫ y in halfAnnulus hN (R n), u y ^ 2 := by linarith [hest hRn]
        _ ≤ C₁ * (R n) ^ (-2 : ℝ) * (C * ∫ y in halfBall hN (R n), u y ^ 2) :=
            mul_le_mul_of_nonneg_left (hann_le.trans (hR_doub n)) hrpow_nn
        _ = (C₁ * C * (R n) ^ (-2 : ℝ)) * ∫ y in halfBall hN (R n), u y ^ 2 := by ring
    have hint_nn : 0 ≤ ∫ y in halfBall hN (R n), u y ^ 2 :=
      setIntegral_nonneg (μ := volume) (measurableSet_halfBall hN _) fun _ _ ↦ sq_nonneg _
    have hint_zero : ∫ y in halfBall hN (R n), u y ^ 2 = 0 := by nlinarith [hN₀ n hn]
    have hae : ∀ᵐ y ∂(volume.restrict (halfBall hN (R n))), u y ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrableOn_halfBall_of_continuousOn hN (R n) (hu_cont.pow 2))).mp hint_zero
    have hcont_on : ContinuousOn (fun y ↦ u y ^ 2) (halfBall hN (R n)) :=
      ((hu_cont.pow 2).mono inter_subset_right).mono
        (inter_subset_inter_right _ (upperHalfSpace_subset_closedUpperHalfSpace hN))
    exact sq_eq_zero_iff.mp
      ((Measure.eqOn_open_of_ae_eq hae (Metric.isOpen_ball.inter (isOpen_upperHalfSpace hN))
        hcont_on continuousOn_const) hx)
  intro x hxC
  have h_large : ∀ᶠ n : ℕ in atTop, ‖x‖ + 1 < R n :=
    ((tendsto_atTop.mp hR_lim) (‖x‖ + 2)).mono fun n hn ↦ by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h_large
  let n := max N₀ N₁
  have hn0 : N₀ ≤ n := le_max_left N₀ N₁
  have hnR : ‖x‖ + 1 < R n := hN₁ n (le_max_right N₀ N₁)
  have ht_lim : Tendsto (fun t : ℝ ↦ u (x + t • inwardUnitNormal hN)) (𝓝[>] 0) (𝓝 (u x)) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • inwardUnitNormal hN) :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine (hu_cont x hxC).tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mem_closedUpperHalfSpace_iff, ← inner_inwardUnitNormal, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_inwardUnitNormal,
      inner_inwardUnitNormal]
    linarith [(mem_closedUpperHalfSpace_iff hN).mp hxC]
  have ht_zero : (fun t : ℝ ↦ u (x + t • inwardUnitNormal hN)) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine h_zero_ball n hn0 _ ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖x + t • inwardUnitNormal hN‖
          ≤ ‖x‖ + ‖t • inwardUnitNormal hN‖ := norm_add_le _ _
        _ = ‖x‖ + |t| * 1 := by rw [norm_smul, Real.norm_eq_abs, norm_inwardUnitNormal]
        _ < ‖x‖ + 1 := by rw [abs_of_pos ht.1]; linarith [ht.2]
        _ < R n := hnR
    · rw [mem_upperHalfSpace_iff, ← inner_inwardUnitNormal, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_inwardUnitNormal,
        inner_inwardUnitNormal]
      linarith [(mem_closedUpperHalfSpace_iff hN).mp hxC, ht.1]
  exact tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' ht_zero.symm)

/-- **Remark 1.3 (Eq. (1.7) from $L^\infty$ boundedness).** Any continuous function $u$ on
$\overline{\mathbb{R}^N_+}$ belonging to $L^\infty(\mathbb{R}^N_+)$ admits a constant $C > 0$
and radii $R_n \to \infty$ with $R_n > 0$ such that
$$\int_{B_{2R_n}^+} u^2 \le C \int_{B_{R_n}^+} u^2 \qquad \text{for all } n.$$ -/
theorem exists_l2_doubling_seq_of_bounded {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace hN))
    (hlinf : eLpNorm u ⊤ (volume.restrict (upperHalfSpace hN)) ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ (∀ n, 0 < R n) ∧
      ∀ n, ∫ x in halfBall hN (2 * R n), u x ^ 2 ≤ C * ∫ x in halfBall hN (R n), u x ^ 2 := by
  let M : ℝ := (eLpNorm u ⊤ (volume.restrict (upperHalfSpace hN))).toReal
  have hu_aemeas : AEStronglyMeasurable u (volume.restrict (upperHalfSpace hN)) :=
    (hu_cont.mono (upperHalfSpace_subset_closedUpperHalfSpace hN)).aestronglyMeasurable
      (isOpen_upperHalfSpace hN).measurableSet
  have hae_le : ∀ᵐ x ∂(volume.restrict (upperHalfSpace hN)), |u x| ≤ M := by
    have h := ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (upperHalfSpace hN))
    refine h.mono fun x hx ↦ ?_
    rw [eLpNorm_exponent_top hu_aemeas] at hlinf
    dsimp [M]
    rw [eLpNorm_exponent_top hu_aemeas, ← Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_iff_le_toReal hlinf).mp ?_
    rwa [ofReal_norm]
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hI_bound : ∀ {r : ℝ}, 0 ≤ r →
      ∫ x in halfBall hN r, u x ^ 2 ≤ M ^ 2 * V₁ * r ^ N := by
    intro r hr
    have hu2_int : IntegrableOn (fun x ↦ u x ^ 2) (halfBall hN r) :=
      integrableOn_halfBall_of_continuousOn hN r (hu_cont.pow 2)
    have hfin : volume (halfBall hN r) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
    have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ M ^ 2) (halfBall hN r) :=
      integrableOn_const (hs := hfin.ne)
    have hae_hb : ∀ᵐ x ∂(volume.restrict (halfBall hN r)), u x ^ 2 ≤ M ^ 2 := by
      refine (ae_restrict_of_ae_restrict_of_subset inter_subset_right hae_le).mono fun x hx ↦ ?_
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
    have hle₁ : ∫ x in halfBall hN r, u x ^ 2 ≤ ∫ _ in halfBall hN r, M ^ 2 :=
      setIntegral_mono_ae_restrict hu2_int hc_int hae_hb
    rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real _)] at hle₁
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      ⟨⟨inwardUnitNormal hN, 0, fun h ↦ by have := congrArg norm h; simp at this⟩⟩
    have hball_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) =
        ENNReal.ofReal (r ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      simpa using MeasureTheory.Measure.addHaar_ball
        (volume : Measure (EuclideanSpace ℝ (Fin N))) (0 : EuclideanSpace ℝ (Fin N)) hr
    have hvol_le : volume.real (halfBall hN r) ≤ V₁ * r ^ N := by
      have hreal := ENNReal.toReal_mono (measure_ball_lt_top (μ := volume)).ne
        (measure_mono (inter_subset_left : halfBall hN r ⊆ Metric.ball 0 r))
      rw [hball_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr N)] at hreal
      calc volume.real (halfBall hN r) ≤ r ^ N * V₁ := hreal
        _ = V₁ * r ^ N := mul_comm _ _
    calc ∫ x in halfBall hN r, u x ^ 2 ≤ M ^ 2 * volume.real (halfBall hN r) := hle₁
      _ ≤ M ^ 2 * (V₁ * r ^ N) := mul_le_mul_of_nonneg_left hvol_le (sq_nonneg M)
      _ = M ^ 2 * V₁ * r ^ N := by ring
  by_cases hzero : ∀ r : ℝ, 0 < r → ∫ x in halfBall hN r, u x ^ 2 = 0
  · refine ⟨1, zero_lt_one, fun n ↦ (n : ℝ) + 1, ?_, fun n ↦ by positivity, fun n ↦ ?_⟩
    · refine tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨Nat.ceil b, fun n hn ↦ ?_⟩
      have : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)
      linarith
    · rw [hzero _ (by positivity), hzero _ (by positivity), mul_zero]
  · push Not at hzero
    obtain ⟨R₀, hR₀, hI₀_ne⟩ := hzero
    have hI_nn : ∀ r : ℝ, 0 ≤ ∫ x in halfBall hN r, u x ^ 2 := fun r ↦
      setIntegral_nonneg (measurableSet_halfBall hN r) fun _ _ ↦ sq_nonneg _
    have hI₀_pos : 0 < ∫ x in halfBall hN R₀, u x ^ 2 :=
      lt_of_le_of_ne (hI_nn R₀) (Ne.symm hI₀_ne)
    have hI_mono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
        ∫ x in halfBall hN r₁, u x ^ 2 ≤ ∫ x in halfBall hN r₂, u x ^ 2 := fun {r₁ r₂} hr ↦
      setIntegral_mono_set (integrableOn_halfBall_of_continuousOn hN r₂ (hu_cont.pow 2))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (inter_subset_inter_left _ (Metric.ball_subset_ball hr)).eventuallySubset
    let C : ℝ := (2 : ℝ) ^ (N + 1)
    have hC : 0 < C := by positivity
    have hstep : ∀ k₀ : ℕ, ∃ k ≥ k₀,
        ∫ x in halfBall hN ((2 : ℝ) ^ (k + 1) * R₀), u x ^ 2 ≤
          C * ∫ x in halfBall hN ((2 : ℝ) ^ k * R₀), u x ^ 2 := by
      intro k₀
      by_contra hno
      push Not at hno
      have hind : ∀ m : ℕ,
          C ^ m * ∫ x in halfBall hN ((2 : ℝ) ^ k₀ * R₀), u x ^ 2 ≤
            ∫ x in halfBall hN ((2 : ℝ) ^ (k₀ + m) * R₀), u x ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := (hno (k₀ + m) (Nat.le_add_right k₀ m)).le
          rw [show k₀ + (m + 1) = (k₀ + m) + 1 by ring]
          calc C ^ (m + 1) * ∫ x in halfBall hN ((2 : ℝ) ^ k₀ * R₀), u x ^ 2
              = C * (C ^ m * ∫ x in halfBall hN ((2 : ℝ) ^ k₀ * R₀), u x ^ 2) := by ring
            _ ≤ C * ∫ x in halfBall hN ((2 : ℝ) ^ (k₀ + m) * R₀), u x ^ 2 :=
                mul_le_mul_of_nonneg_left ih hC.le
            _ ≤ _ := h1
      have hI_k₀ : ∫ x in halfBall hN R₀, u x ^ 2 ≤
          ∫ x in halfBall hN ((2 : ℝ) ^ k₀ * R₀), u x ^ 2 :=
        hI_mono (le_mul_of_one_le_left hR₀.le (one_le_pow₀ (by norm_num)))
      have h_upper : ∀ m : ℕ,
          (2 : ℝ) ^ m * ∫ x in halfBall hN R₀, u x ^ 2 ≤
            M ^ 2 * V₁ * ((2 : ℝ) ^ k₀ * R₀) ^ N := by
        intro m
        have hbd := hI_bound (r := (2 : ℝ) ^ (k₀ + m) * R₀) (by positivity)
        have hC_eq : C ^ m = (2 : ℝ) ^ m * ((2 : ℝ) ^ N) ^ m := by
          dsimp [C]; rw [pow_add, mul_pow, pow_right_comm, pow_right_comm (2 : ℝ) m N]; ring
        have hpow_eq : ((2 : ℝ) ^ (k₀ + m) * R₀) ^ N =
            ((2 : ℝ) ^ N) ^ m * ((2 : ℝ) ^ k₀ * R₀) ^ N := by
          rw [pow_add, mul_pow, mul_pow, pow_right_comm (2 : ℝ) m N]; ring
        have h2N_pos : (0 : ℝ) < ((2 : ℝ) ^ N) ^ m := by positivity
        have hle_m :
            ((2 : ℝ) ^ N) ^ m * ((2 : ℝ) ^ m * ∫ x in halfBall hN R₀, u x ^ 2) ≤
              ((2 : ℝ) ^ N) ^ m * (M ^ 2 * V₁ * ((2 : ℝ) ^ k₀ * R₀) ^ N) := by
          calc ((2 : ℝ) ^ N) ^ m * ((2 : ℝ) ^ m * ∫ x in halfBall hN R₀, u x ^ 2)
              = C ^ m * ∫ x in halfBall hN R₀, u x ^ 2 := by rw [hC_eq]; ring
            _ ≤ C ^ m * ∫ x in halfBall hN ((2 : ℝ) ^ k₀ * R₀), u x ^ 2 :=
                mul_le_mul_of_nonneg_left hI_k₀ (by positivity)
            _ ≤ ∫ x in halfBall hN ((2 : ℝ) ^ (k₀ + m) * R₀), u x ^ 2 := hind m
            _ ≤ M ^ 2 * V₁ * ((2 : ℝ) ^ (k₀ + m) * R₀) ^ N := hbd
            _ = ((2 : ℝ) ^ N) ^ m * (M ^ 2 * V₁ * ((2 : ℝ) ^ k₀ * R₀) ^ N) := by
                rw [hpow_eq]; ring
        exact le_of_mul_le_mul_left hle_m h2N_pos
      have htend :
          Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * ∫ x in halfBall hN R₀, u x ^ 2) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hI₀_pos
      obtain ⟨m, hm⟩ :=
        (tendsto_atTop.mp htend (M ^ 2 * V₁ * ((2 : ℝ) ^ k₀ * R₀) ^ N + 1)).exists
      linarith [h_upper m]
    let k : ℕ → ℕ :=
      Nat.rec (Classical.choose (hstep 0)) (fun _ prev ↦ Classical.choose (hstep (prev + 1)))
    have hk_spec : ∀ n,
        ∫ x in halfBall hN ((2 : ℝ) ^ (k n + 1) * R₀), u x ^ 2 ≤
          C * ∫ x in halfBall hN ((2 : ℝ) ^ (k n) * R₀), u x ^ 2 := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hstep 0)).2
      | succ n => exact (Classical.choose_spec (hstep (k n + 1))).2
    have hk_mono : StrictMono k :=
      strictMono_nat_of_lt_succ fun n ↦
        Nat.lt_of_succ_le (Classical.choose_spec (hstep (k n + 1))).1
    refine ⟨C, hC, fun n ↦ (2 : ℝ) ^ (k n) * R₀, ?_, fun n ↦ by positivity, fun n ↦ ?_⟩
    · exact ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        hk_mono.tendsto_atTop).atTop_mul_const hR₀
    · rw [show 2 * ((2 : ℝ) ^ (k n) * R₀) = (2 : ℝ) ^ (k n + 1) * R₀ by ring]
      exact hk_spec n

/-- **Remark 1.3: Classification of bounded stable solutions.**
For all $N \ge 2$, $p > 1$, $q > 1$, and $\lambda > 0$, any globally stable classical solution
$u \in C^2(\overline{\mathbb{R}^N_+}) \cap L^\infty(\mathbb{R}^N_+)$ of Eq. (1.2) or
Eq. (1.3) satisfies $u \equiv 0$ on $\overline{\mathbb{R}^N_+}$. -/
theorem bounded_stable_eq_zero {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsStableSol hN p q lam u)
    (hlinf : eLpNorm u ⊤ (volume.restrict (upperHalfSpace hN)) ≠ ⊤) :
    ∀ x ∈ closedUpperHalfSpace hN, u x = 0 :=
  doubling_stable_eq_zero hN hp hq hlam hu
    (exists_l2_doubling_seq_of_bounded hN hu.isHalfSpaceMixedSol.contDiffOn.continuousOn hlinf)

end Remark1_3

end Papers.arxiv_2107_04999
