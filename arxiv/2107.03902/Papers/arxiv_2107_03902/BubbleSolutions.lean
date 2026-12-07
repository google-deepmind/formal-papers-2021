module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.KernelPDE
import Papers.arxiv_2107_03902.MovingPlanes
import Papers.arxiv_2107_03902.PDEEquivalence
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Explicit Anisotropic Bubble Solutions and Non-Vacuity

This module verifies that the explicit anisotropic bubble profiles from Theorems 1.1 and 1.2 of
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), genuinely satisfy both the anisotropic PDE and the integral equation
and system, and proves the counterexample showing that the quotient $g(t) = f(t)/t^{\tilde{\tau}}$
in Theorem 1.1 need only be constant on $(0, \sup u]$ rather than on all of $(0, +\infty)$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped Laplacian InnerProductSpace

variable {n : ℕ}

/-! ### Section 5: Explicit Anisotropic Bubble Solves Both PDE and Integral Equation -/

/-- The explicit anisotropic bubble profile $u_{a, x_0}(y) = \left(\frac{ca}{a^2 + |y - x_0|^2}
\right)^{(n+b-2)/2}$ with $c = \sqrt{(n+b)(n+b-2)/\bar{c}}$ and $x_0 \in \partial \mathbb{R}^n_+$
is a classical $C^2(\overline{\mathbb{R}^n_+})$ solution of the critical anisotropic PDE. -/
theorem isAnisotropicPDESolution_anisotropicBubble [NeZero n] (hn : 3 ≤ n) {b cBar a : ℝ}
    (hb : 0 < b) (hcBar : 0 < cBar) (ha : 0 < a) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    IsAnisotropicPDESolution b
      (fun y ↦ cBar * (anisotropicBubble b (bubbleScaleConst n b cBar) a x₀ y) ^ critExp n b)
      (anisotropicBubble b (bubbleScaleConst n b cBar) a x₀) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnb2 : 0 < (n : ℝ) + b - 2 := by linarith
  set c : ℝ := bubbleScaleConst n b cBar
  set α : ℝ := ((n : ℝ) + b - 2) / 2
  have hc_sq : c ^ 2 = ((n : ℝ) + b) * ((n : ℝ) + b - 2) / cBar := by
    dsimp only [c]; rw [bubbleScaleConst_def, Real.sq_sqrt (by positivity)]
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [bubbleScaleConst_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hca_pos : 0 < c * a := mul_pos hc_pos ha
  have hx₀d : x₀ (lastIdx n) = 0 := mem_boundaryUpperHalfSpace_iff.mp hx₀
  let ρ : ℝ → ℝ := fun s ↦ (c * a) ^ α * (a ^ 2 + s) ^ (-α)
  have hbub_eq : anisotropicBubble b c a x₀ = fun y ↦ ρ (‖y - x₀‖ ^ 2) := funext fun y ↦ by
    rw [anisotropicBubble_apply]; dsimp only [ρ]
    have hden : 0 < a ^ 2 + ‖y - x₀‖ ^ 2 := by positivity
    rw [div_eq_mul_inv, Real.mul_rpow hca_pos.le (inv_nonneg.mpr hden.le),
      Real.inv_rpow hden.le, ← Real.rpow_neg hden.le]
  have hρ_cd : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 ρ s := fun s hs ↦
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne
      (by nlinarith [sq_pos_of_pos ha] : a ^ 2 + s ≠ 0))
  have hρ_d1 : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt ρ (-α * (c * a) ^ α * (a ^ 2 + s) ^ (-α - 1)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add (a ^ 2)
    have h2 := (Real.hasDerivAt_rpow_const (p := -α) (x := a ^ 2 + s)
      (Or.inl (by nlinarith [sq_pos_of_pos ha] : a ^ 2 + s ≠ 0))).comp s h1
    exact (h2.const_mul ((c * a) ^ α)).congr_deriv (by ring)
  have hbub_cd : ContDiff ℝ 2 (anisotropicBubble b c a x₀) := by
    rw [hbub_eq, contDiff_iff_contDiffAt]
    intro y
    have hsub : ContDiffAt ℝ 2 (fun y' : EuclideanSpace ℝ (Fin n) ↦ ‖y' - x₀‖ ^ 2) y :=
      (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_id.sub contDiff_const)).contDiffAt
    change ContDiffAt ℝ 2 (ρ ∘ fun y' : EuclideanSpace ℝ (Fin n) ↦ ‖y' - x₀‖ ^ 2) y
    exact (hρ_cd (‖y - x₀‖ ^ 2) (sq_nonneg _)).comp y hsub
  have hbub_fderiv : ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (anisotropicBubble b c a x₀)
        ((-2 * α * (c * a) ^ α * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 1)) • innerSL ℝ (y - x₀)) y := by
    intro y
    rw [hbub_eq]
    have hsq : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ ‖y' - x₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (y - x₀)) y :=
      (TauCeti.hasFDerivAt_norm_sq_sub x₀ y).congr_fderiv (by ext v; simp [two_smul])
    refine ((hρ_d1 (‖y - x₀‖ ^ 2) (sq_nonneg _)).comp_hasFDerivAt y hsq).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hbub_lap : ∀ y : EuclideanSpace ℝ (Fin n),
      Laplacian.laplacian (anisotropicBubble b c a x₀) y =
        4 * ‖y - x₀‖ ^ 2 * (α * (α + 1) * (c * a) ^ α * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 2)) +
          2 * (n : ℝ) * (-α * (c * a) ^ α * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 1)) := by
    intro y
    have hfd_eq : fderiv ℝ (anisotropicBubble b c a x₀) =
        (fun y' ↦ -2 * α * (c * a) ^ α * (a ^ 2 + ‖y' - x₀‖ ^ 2) ^ (-α - 1)) •
          fun y' ↦ innerSL ℝ (y' - x₀) := funext fun y' ↦ (hbub_fderiv y').fderiv
    have hpos : 0 < a ^ 2 + ‖y - x₀‖ ^ 2 := by positivity
    have hsq : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ a ^ 2 + ‖y' - x₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (y - x₀)) y :=
      ((TauCeti.hasFDerivAt_norm_sq_sub x₀ y).const_add (a ^ 2)).congr_fderiv
        (by ext v; simp [two_smul])
    have hscal : HasFDerivAt
        (fun y' : EuclideanSpace ℝ (Fin n) ↦
          -2 * α * (c * a) ^ α * (a ^ 2 + ‖y' - x₀‖ ^ 2) ^ (-α - 1))
        ((4 * α * (α + 1) * (c * a) ^ α * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 2)) •
          innerSL ℝ (y - x₀)) y := by
      have hr := Real.hasDerivAt_rpow_const (p := -α - 1) (x := a ^ 2 + ‖y - x₀‖ ^ 2)
        (Or.inl hpos.ne')
      refine ((hr.comp_hasFDerivAt y hsq).const_mul (-2 * α * (c * a) ^ α)).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [show -α - 1 - 1 = -α - 2 by ring]; ring
    have hlin : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (y' - x₀))
        (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
      (innerSL ℝ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
    rw [TauCeti.laplacian_eq_traceL, hfd_eq, (hscal.smul hlin).fderiv, TauCeti.traceL_apply]
    set B := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    simp only [innerSL_apply_apply, mul_assoc]
    rw [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    have hs1 : (∑ i, ⟪y - x₀, B i⟫_ℝ * ⟪y - x₀, B i⟫_ℝ) = ‖y - x₀‖ ^ 2 := by
      simpa only [sq, real_inner_comm] using B.sum_sq_inner_right (y - x₀)
    have hs2 : (∑ i, innerSL ℝ (B i) (B i)) = (n : ℝ) := by
      have ho : ∀ i, innerSL ℝ (B i) (B i) = (1 : ℝ) := fun i ↦ by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, B.orthonormal.1 i, one_pow]
      simp only [ho, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast finrank_euclideanSpace_fin
    rw [hs1, hs2]; ring
  rw [isAnisotropicPDESolution_iff]
  refine ⟨hbub_cd.contDiffOn, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hyd : 0 < y (lastIdx n) := mem_upperHalfSpace_iff.mp hy
    have hpd : fderiv ℝ (anisotropicBubble b c a x₀) y (EuclideanSpace.single (lastIdx n) 1) =
        -2 * α * (c * a) ^ α * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 1) * y (lastIdx n) := by
      rw [(hbub_fderiv y).fderiv]
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, hx₀d]
    have hden_pos : 0 < a ^ 2 + ‖y - x₀‖ ^ 2 := by positivity
    have hpow_crit : (anisotropicBubble b c a x₀ y) ^ critExp n b =
        c ^ 2 * a ^ 2 * (c * a) ^ α * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 2) := by
      rw [hbub_eq]; dsimp only [ρ]
      rw [Real.mul_rpow (Real.rpow_nonneg hca_pos.le _) (Real.rpow_nonneg hden_pos.le _),
        ← Real.rpow_mul hca_pos.le, ← Real.rpow_mul hden_pos.le]
      have he1 : α * critExp n b = α + 2 := by
        dsimp only [α]; rw [critExp_def]; field_simp [hnb2.ne']; ring
      have he2 : (-α) * critExp n b = -α - 2 := by rw [neg_mul, he1]; ring
      rw [he1, he2, Real.rpow_add hca_pos, Real.rpow_two, mul_pow]; ring
    have hden_rel : (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 1) =
        (a ^ 2 + ‖y - x₀‖ ^ 2) * (a ^ 2 + ‖y - x₀‖ ^ 2) ^ (-α - 2) := by
      have h1 := (Real.rpow_add hden_pos 1 (-α - 2)).symm
      rw [Real.rpow_one] at h1; rw [h1]; congr 1; ring
    rw [hbub_lap, hpd, hpow_crit, hden_rel, hc_sq]
    field_simp [hyd.ne', hcBar.ne']; dsimp only [α]; ring
  · have hy0 : y (lastIdx n) = 0 := mem_boundaryUpperHalfSpace_iff.mp hy
    rw [(hbub_fderiv y).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace y (mem_closedUpperHalfSpace_iff.mpr hy0.ge))]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, hx₀d, hy0]

/-- The explicit anisotropic bubble profile $u_{a, x_0}$ is a strictly positive solution of the
critical anisotropic integral equation on $\mathbb{R}^n_+$. -/
theorem isPositiveIntegralSolution_anisotropicBubble [NeZero n] (hn : 3 ≤ n) {b cBar a : ℝ}
    (hb : 0 < b) (hcBar : 0 < cBar) (ha : 0 < a) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    IsPositiveIntegralSolution b (fun t ↦ cBar * t ^ critExp n b)
      (anisotropicBubble b (bubbleScaleConst n b cBar) a x₀) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hq : 0 < (n : ℝ) + b - 2 := by linarith
  set c : ℝ := bubbleScaleConst n b cBar
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [bubbleScaleConst_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hpde := isAnisotropicPDESolution_anisotropicBubble hn hb hcBar ha hx₀
  have hu_cont : ContinuousOn (anisotropicBubble b c a x₀) (closedUpperHalfSpace n) :=
    ((isAnisotropicPDESolution_iff _ _ _).mp hpde).1.continuousOn
  have hu_pos : ∀ y ∈ closedUpperHalfSpace n, 0 < anisotropicBubble b c a x₀ y := fun y _ ↦
    anisotropicBubble_pos hc_pos ha x₀ y
  have hp : 0 < critExp n b := critExp_pos hn hb
  have hpq : 2 < critExp n b * ((n : ℝ) + b - 2) := by
    rw [critExp_def, div_mul_cancel₀ _ hq.ne']; linarith
  have hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ y ∈ closedUpperHalfSpace n, R < ‖y‖ →
      anisotropicBubble b c a x₀ y ≤ C * ‖y‖ ^ (-((n : ℝ) + b - 2)) := by
    refine ⟨(4 * c * a) ^ (((n : ℝ) + b - 2) / 2), 2 * ‖x₀‖ + 1, by positivity, by positivity,
      fun y _ hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := by linarith [norm_nonneg x₀]
    have hdist : ‖y‖ / 2 ≤ ‖y - x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
      linarith
    have hden : ‖y‖ ^ 2 / 4 ≤ a ^ 2 + ‖y - x₀‖ ^ 2 := by nlinarith [sq_pos_of_pos ha]
    rw [anisotropicBubble_apply]
    have hfrac : c * a / (a ^ 2 + ‖y - x₀‖ ^ 2) ≤ (4 * c * a) * (‖y‖ ^ 2)⁻¹ := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ c * a) (by positivity) hden
      have h2 : c * a / (‖y‖ ^ 2 / 4) = (4 * c * a) * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
      linarith
    have hrp := Real.rpow_le_rpow (by positivity) hfrac (by linarith : 0 ≤ ((n : ℝ) + b - 2) / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (sq_nonneg _),
      ← Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le] at hrp
    have hexp : (2 : ℕ) * -(((n : ℝ) + b - 2) / 2) = -((n : ℝ) + b - 2) := by push_cast; ring
    rwa [hexp] at hrp
  have hF_cont : ContinuousOn
      (fun y ↦ cBar * (anisotropicBubble b c a x₀ y) ^ critExp n b) (closedUpperHalfSpace n) :=
    continuousOn_const.mul fun y hy ↦ (hu_cont y hy).rpow_const (Or.inl (hu_pos y hy).ne')
  have hF_int : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
        (cBar * (anisotropicBubble b c a x₀ y) ^ critExp n b)) (upperHalfSpace n) volume :=
    fun x hx ↦ integrableOn_greenKernel_mul_pow_of_decay hn hb hp hpq hcBar
      hu_cont hu_pos hdecay hx
  have hrep := pde_to_integral_general hn hb hpde hF_cont
    (fun y hy ↦ mul_nonneg hcBar.le (Real.rpow_nonneg
      (hu_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).le _)) hF_int
    (tendsto_zero_of_rpow_decay hq (fun y hy ↦ (hu_pos y hy).le) hdecay)
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def]
  exact ⟨⟨hu_cont, fun x hx ↦ (hu_pos x hx).le, fun x hx ↦ ⟨hF_int x hx, hrep x hx⟩⟩, hu_pos⟩

/-- Non-vacuity for Theorem 1.2 (`\label{thm1}`): the diagonal pair $(u_{a, x_0}, u_{a, x_0})$ of
explicit anisotropic bubbles is a strictly positive solution of the critical coupled integral
system (1.2) (`\eqref{p2}`). -/
theorem isPositiveIntegralSystemSolution_anisotropicBubble [NeZero n] (hn : 3 ≤ n)
    {b cBar a : ℝ} (hb : 0 < b) (hcBar : 0 < cBar) (ha : 0 < a)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    IsPositiveIntegralSystemSolution b
      (fun t ↦ cBar * t ^ critExp n b) (fun t ↦ cBar * t ^ critExp n b)
      (anisotropicBubble b (bubbleScaleConst n b cBar) a x₀)
      (anisotropicBubble b (bubbleScaleConst n b cBar) a x₀) := by
  have hu := isPositiveIntegralSolution_anisotropicBubble hn hb hcBar ha hx₀
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
  rcases hu with ⟨⟨hu_cont, hu_nn, hu_eq⟩, hu_pos⟩
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def]
  exact ⟨⟨hu_cont, hu_cont, fun x hx ↦ ⟨hu_nn x hx, hu_nn x hx⟩, hu_eq, hu_eq⟩,
    fun x hx ↦ ⟨hu_pos x hx, hu_pos x hx⟩⟩

/-- **Counterexample to global constancy of $g(t) = f(t)/t^{\tilde{\tau}}$ on $(0, +\infty)$ in
Theorem 1.1 (`\label{thm0}`, line 178)**:
Truncating the critical nonlinearity above the maximum value $M = (c/a)^{(n+b-2)/2}$ of the
anisotropic bubble via $f(t) = \bar{c} (\min(t, M))^{\tilde{\tau}}$ produces an admissible
nonlinearity for which the bubble $u_{a, x_0}$ is a strictly positive solution of (1.1), yet
$g(t) = f(t)/t^{\tilde{\tau}}$ is not constant on $(0, +\infty)$ (only on $(0, M]$). -/
theorem theorem_1_1_counterexample_global_constancy [NeZero n] (hn : 3 ≤ n) {b cBar a : ℝ}
    (hb : 1 < b) (hcBar : 0 < cBar) (ha : 0 < a) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace n) :
    ∃ f : ℝ → ℝ,
      IsAdmissibleNonlinearity n b f ∧
      IsPositiveIntegralSolution b f (anisotropicBubble b (bubbleScaleConst n b cBar) a x₀) ∧
      ¬ ∃ C : ℝ, ∀ t > 0, quotientNonlinearity n b f t = C := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hα_pos : 0 < ((n : ℝ) + b - 2) / 2 := by linarith
  have hτ_gt_one : 1 < critExp n b := one_lt_critExp hn hb0
  have hτ_pos : 0 < critExp n b := zero_lt_one.trans hτ_gt_one
  set c : ℝ := bubbleScaleConst n b cBar
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [bubbleScaleConst_def]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) hcBar)
  set M : ℝ := (c / a) ^ (((n : ℝ) + b - 2) / 2)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hc_pos ha) _
  let f : ℝ → ℝ := fun t ↦ cBar * (min t M) ^ critExp n b
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [isAdmissibleNonlinearity_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine continuousOn_const.mul ?_
      exact ((Real.continuous_rpow_const hτ_pos.le).comp
        (continuous_id.min continuous_const)).continuousOn
    · intro s hs t _ hst
      dsimp only [f]
      have hmin_nn : 0 ≤ min s M := le_min hs hM_pos.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hmin_nn (min_le_min_right M hst) hτ_pos.le) hcBar.le
    · intro s hs t ht hst
      have hs0 : 0 < s := hs
      have ht0 : 0 < t := ht
      have hq : ∀ x > 0, quotientNonlinearity n b f x =
          cBar * (min 1 (M / x)) ^ critExp n b := fun x hx ↦ by
        rw [quotientNonlinearity_apply]; dsimp only [f]
        have hmin_div : min x M / x = min 1 (M / x) := by
          rcases le_total x M with h | h
          · rw [min_eq_left h, div_self hx.ne', min_eq_left ((one_le_div hx).mpr h)]
          · rw [min_eq_right h, min_eq_right ((div_le_one hx).mpr h)]
        rw [mul_div_assoc, ← Real.div_rpow (le_min hx.le hM_pos.le) hx.le, hmin_div]
      rw [hq s hs0, hq t ht0]
      have hdiv : M / t ≤ M / s := div_le_div_of_nonneg_left hM_pos.le hs0 hst
      have hmin_nn : 0 ≤ min 1 (M / t) := le_min zero_le_one (div_pos hM_pos ht0).le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hmin_nn (min_le_min_left 1 hdiv) hτ_pos.le) hcBar.le
  · have hu := isPositiveIntegralSolution_anisotropicBubble hn hb0 hcBar ha hx₀
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu ⊢
    rcases hu with ⟨⟨hu_cont, hu_nn, hu_eq⟩, hu_pos⟩
    have hle_M : ∀ y : EuclideanSpace ℝ (Fin n), anisotropicBubble b c a x₀ y ≤ M := fun y ↦ by
      rw [anisotropicBubble_apply]
      have hden : a ^ 2 ≤ a ^ 2 + ‖y - x₀‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hfrac : c * a / (a ^ 2 + ‖y - x₀‖ ^ 2) ≤ c / a := by
        calc c * a / (a ^ 2 + ‖y - x₀‖ ^ 2)
            ≤ c * a / a ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) hden
          _ = c / a := by field_simp [ha.ne']
      exact Real.rpow_le_rpow (by positivity) hfrac hα_pos.le
    refine ⟨⟨hu_cont, hu_nn, fun x hx ↦ ?_⟩, hu_pos⟩
    obtain ⟨hint, hval⟩ := hu_eq x hx
    have hcongr : EqOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          (cBar * anisotropicBubble b c a x₀ y ^ critExp n b))
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (anisotropicBubble b c a x₀ y))
        (upperHalfSpace n) := fun y _ ↦ by
      dsimp only [f]
      rw [min_eq_left (hle_M y)]
    exact ⟨hint.congr_fun hcongr isOpen_upperHalfSpace.measurableSet,
      hval.trans (setIntegral_congr_fun isOpen_upperHalfSpace.measurableSet hcongr)⟩
  · rintro ⟨C, hC⟩
    have h1 := hC M hM_pos
    have h2 := hC (2 * M) (by positivity)
    rw [quotientNonlinearity_apply] at h1 h2
    dsimp only [f] at h1 h2
    rw [min_self, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hM_pos _).ne'] at h1
    rw [min_eq_right (by linarith : M ≤ 2 * M),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hM_pos.le,
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hM_pos _).ne'] at h2
    have h2pow : (1 : ℝ) < (2 : ℝ) ^ critExp n b :=
      Real.one_lt_rpow (by norm_num) hτ_pos
    have hlt : cBar / (2 : ℝ) ^ critExp n b < cBar :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith

end Papers.arxiv_2107_03902
