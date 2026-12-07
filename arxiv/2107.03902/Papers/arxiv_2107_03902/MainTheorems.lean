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
import Papers.arxiv_2107_03902.Case1Constancy
import Papers.arxiv_2107_03902.CriticalSymmetry
import Papers.arxiv_2107_03902.HorizontalSymmetry
import Papers.arxiv_2107_03902.RadialClassification
import Papers.arxiv_2107_03902.SystemSymmetry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Headline Classification and Regularity Theorems

This module establishes the headline regularity and Liouville-type classification results of
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), under standard Lean axioms:

- `lemma_3_1_regularity` (Lemma 3.1, `\label{lem8}`): $C^2(\overline{\mathbb{R}^n_+})$ regularity
  of positive critical-power solutions with decay $O(|x|^{-(n+b-2)})$ at infinity.
- `theorem_1_1_classification` (Theorem 1.1, `\label{thm0}`): complete classification of
  nonnegative continuous solutions of the scalar anisotropic integral equation (1.1), with the
  sharp constancy conclusion $g(t) = \bar{c}$ on $(0, \sup u]$.
- `theorem_1_2_system_classification` (Theorem 1.2, `\label{thm1}`): complete classification of
  nonnegative continuous solution pairs of the coupled anisotropic integral system (1.2).
-/

public section

namespace Papers.arxiv_2107_03902

open MeasureTheory Set

variable {n : ℕ}

private theorem bubbleScaleConst_pos {n : ℕ} {b cBar : ℝ} (hn : 3 ≤ n) (hb : 0 < b)
    (hcBar : 0 < cBar) :
    0 < bubbleScaleConst n b cBar := by
  rw [bubbleScaleConst_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) < (n : ℝ) + b := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) + b - 2 := by linarith
  exact Real.sqrt_pos.mpr (div_pos (mul_pos h1 h2) hcBar)

private theorem contDiff_anisotropicBubble (b : ℝ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (anisotropicBubble b c a x₀) := by
  have hfun : anisotropicBubble b c a x₀ =
      fun x ↦ (c * a / (a ^ 2 + ‖x - x₀‖ ^ 2)) ^ (((n : ℝ) + b - 2) / 2) :=
    funext fun x ↦ anisotropicBubble_apply b c a x₀ x
  rw [hfun]
  have hnorm_sq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hden : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ a ^ 2 + ‖x - x₀‖ ^ 2) :=
    contDiff_const.add hnorm_sq
  have hden_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < a ^ 2 + ‖x - x₀‖ ^ 2 := fun x ↦ by
    positivity
  have hquot :
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ c * a / (a ^ 2 + ‖x - x₀‖ ^ 2)) :=
    contDiff_const.div hden fun x ↦ (hden_pos x).ne'
  have hquot_ne : ∀ x : EuclideanSpace ℝ (Fin n), c * a / (a ^ 2 + ‖x - x₀‖ ^ 2) ≠ 0 :=
    fun x ↦ (div_pos (mul_pos hc ha) (hden_pos x)).ne'
  exact hquot.rpow_const_of_ne hquot_ne

private theorem horizLIE_symm_lastIdx [NeZero n]
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ x, Q x (lastIdx n) = x (lastIdx n)) (x : EuclideanSpace ℝ (Fin n)) :
    Q.symm x (lastIdx n) = x (lastIdx n) := by
  have h := hQ (Q.symm x)
  rw [Q.apply_symm_apply] at h
  exact h.symm

private theorem isPositiveIntegralSolution_congr_nonlinearity [NeZero n] {b : ℝ} {f₁ f₂ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f₁ u)
    (hfg : ∀ x ∈ closedUpperHalfSpace n, f₁ (u x) = f₂ (u x)) :
    IsPositiveIntegralSolution b f₂ u := by
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu ⊢
  rcases hu with ⟨⟨hu_cont, hu_nn, hu_eq⟩, hu_pos⟩
  refine ⟨⟨hu_cont, hu_nn, fun x hx ↦ ?_⟩, hu_pos⟩
  obtain ⟨hint, hval⟩ := hu_eq x hx
  have hcongr : EqOn
      (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f₁ (u y))
      (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f₂ (u y))
      (upperHalfSpace n) := fun y hy ↦ by
    dsimp only
    rw [hfg y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
  exact ⟨hint.congr_fun hcongr measurableSet_upperHalfSpace,
    hval.trans (setIntegral_congr_fun measurableSet_upperHalfSpace hcongr)⟩

private theorem isPositiveIntegralSystemSolution_congr_nonlinearities [NeZero n] {b : ℝ}
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f₁ g₁ u v)
    (hf : ∀ x ∈ closedUpperHalfSpace n, f₁ (v x) = f₂ (v x))
    (hg : ∀ x ∈ closedUpperHalfSpace n, g₁ (u x) = g₂ (u x)) :
    IsPositiveIntegralSystemSolution b f₂ g₂ u v := by
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv ⊢
  rcases huv with ⟨⟨hu_cont, hv_cont, huv_nn, hu_eq, hv_eq⟩, huv_pos⟩
  refine ⟨⟨hu_cont, hv_cont, huv_nn, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, huv_pos⟩
  · obtain ⟨hint, hval⟩ := hu_eq x hx
    have hcongr : EqOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f₁ (v y))
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f₂ (v y))
        (upperHalfSpace n) := fun y hy ↦ by
      dsimp only
      rw [hf y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
    exact ⟨hint.congr_fun hcongr measurableSet_upperHalfSpace,
      hval.trans (setIntegral_congr_fun measurableSet_upperHalfSpace hcongr)⟩
  · obtain ⟨hint, hval⟩ := hv_eq x hx
    have hcongr : EqOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g₁ (u y))
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g₂ (u y))
        (upperHalfSpace n) := fun y hy ↦ by
      dsimp only
      rw [hg y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
    exact ⟨hint.congr_fun hcongr measurableSet_upperHalfSpace,
      hval.trans (setIntegral_congr_fun measurableSet_upperHalfSpace hcongr)⟩

private theorem image_horizShift_comp_horizLIE_closedUpperHalfSpace [NeZero n]
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ boundaryUpperHalfSpace n)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ x, Q x (lastIdx n) = x (lastIdx n)) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (horizShift x₁ u ∘ Q) '' closedUpperHalfSpace n = u '' closedUpperHalfSpace n := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Q x + x₁, ?_, (horizShift_apply x₁ u (Q x)).symm⟩
    rw [mem_closedUpperHalfSpace_iff, PiLp.add_apply, hQ x,
      mem_boundaryUpperHalfSpace_iff.mp hx₁, add_zero]
    exact mem_closedUpperHalfSpace_iff.mp hx
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Q.symm (y - x₁), ?_, ?_⟩
    · rw [mem_closedUpperHalfSpace_iff, horizLIE_symm_lastIdx Q hQ, PiLp.sub_apply,
        mem_boundaryUpperHalfSpace_iff.mp hx₁, sub_zero]
      exact mem_closedUpperHalfSpace_iff.mp hy
    · simp [Function.comp_apply, horizShift_apply]

private theorem critical_solution_eq_bubble_of_decay [NeZero n] (hn : 3 ≤ n) {b cBar : ℝ}
    (hb : 1 < b) (hcBar : 0 < cBar) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsPositiveIntegralSolution b (fun t ↦ cBar * t ^ critExp n b) u)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) :
    ∃ x₀ ∈ boundaryUpperHalfSpace n, ∃ a > 0,
      ∀ x ∈ closedUpperHalfSpace n,
        u x = anisotropicBubble b (bubbleScaleConst n b cBar) a x₀ x := by
  obtain ⟨x₀, hx₀, hrad⟩ := exists_center_radial_of_critical_solution_decay hn hb hcBar hu hdecay
  obtain ⟨a, ha, hbub⟩ := radial_critical_solution_eq_bubble hn (by linarith) hcBar
    (isPositiveIntegralSolution_horizShift hx₀ hu) hrad
  refine ⟨x₀, hx₀, a, ha, fun x hx ↦ ?_⟩
  have hx_sub : x - x₀ ∈ closedUpperHalfSpace n := by
    rw [mem_closedUpperHalfSpace_iff, PiLp.sub_apply,
      mem_boundaryUpperHalfSpace_iff.mp hx₀, sub_zero]
    exact mem_closedUpperHalfSpace_iff.mp hx
  have h := hbub (x - x₀) hx_sub
  rw [horizShift_apply, sub_add_cancel, anisotropicBubble_apply, sub_zero,
    ← anisotropicBubble_apply] at h
  exact h

private theorem bubble_pullback_horizLIE_shift (b c a : ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    anisotropicBubble b c a x₂ (Q.symm (y - x₁)) = anisotropicBubble b c a (x₁ + Q x₂) y := by
  rw [anisotropicBubble_apply, anisotropicBubble_apply]
  have hnorm : ‖Q.symm (y - x₁) - x₂‖ = ‖y - (x₁ + Q x₂)‖ := by
    calc ‖Q.symm (y - x₁) - x₂‖
        = ‖Q (Q.symm (y - x₁) - x₂)‖ := (Q.norm_map _).symm
      _ = ‖y - (x₁ + Q x₂)‖ := by
          rw [map_sub, Q.apply_symm_apply, sub_sub]
  rw [hnorm]

/-- **Regularity of Critical Decaying Solutions**:
Any positive continuous solution $u$ of the critical anisotropic integral equation
$u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b \bar{c}\, u(y)^{\tilde{\tau}}\,dy$
($n \ge 3$, $b > 1$, $\bar{c} > 0$) satisfying the decay bound
$u(x) \le C |x|^{-(n+b-2)}$ for $|x| > R$ is $C^2$ on $\overline{\mathbb{R}^n_+}$. -/
theorem lemma_3_1_regularity [NeZero n] (hn : 3 ≤ n) {b cBar : ℝ} (hb : 1 < b) (hcBar : 0 < cBar)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsPositiveIntegralSolution b (fun t ↦ cBar * t ^ critExp n b) u)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) :
    ContDiffOn ℝ 2 u (closedUpperHalfSpace n) := by
  obtain ⟨x₀, _, a, ha, hbub⟩ := critical_solution_eq_bubble_of_decay hn hb hcBar hu hdecay
  have hc_pos : 0 < bubbleScaleConst n b cBar := bubbleScaleConst_pos hn (by linarith) hcBar
  exact (contDiff_anisotropicBubble b hc_pos ha x₀).contDiffOn.congr hbub

/-- **Classification of Solutions to the Scalar Anisotropic Integral Equation**:
For $n \ge 3$, $b > 1$, and an admissible nonlinearity $f$, every nonnegative continuous solution
$u$ of the anisotropic integral equation on $\overline{\mathbb{R}^n_+}$ is either identically zero
or an explicit anisotropic bubble
$$u(x) = \left(\frac{ca}{a^2 + |x - x_0|^2}\right)^{\frac{n+b-2}{2}}$$
centered at some $x_0 \in \partial \mathbb{R}^n_+$ with $c = \sqrt{(n+b)(n+b-2)/\bar{c}}$,
$a > 0$, $\bar{c} > 0$, and $f(t)/t^{\tilde{\tau}} = \bar{c}$ for all
$t \in (0, \sup_{\overline{\mathbb{R}^n_+}} u]$. -/
theorem theorem_1_1_classification [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsIntegralEquationSolution b f u) :
    (∀ x ∈ closedUpperHalfSpace n, u x = 0) ∨
      ∃ x₀ ∈ boundaryUpperHalfSpace n, ∃ cBar > 0, ∃ a > 0,
        (∀ x ∈ closedUpperHalfSpace n,
          u x = anisotropicBubble b (bubbleScaleConst n b cBar) a x₀ x) ∧
        ∀ t ∈ Set.Ioc 0 (sSup (u '' closedUpperHalfSpace n)),
          quotientNonlinearity n b f t = cBar := by
  rcases isIntegralEquationSolution_zero_or_pos hn hb hf hu with hzero | hu_pos
  · exact Or.inl hzero
  · right
    obtain ⟨x₁, Q, hx₁, hQ, hlam⟩ := exists_case1_critical_symmetry_scalar hn hb hf hu_pos
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := horizShift x₁ u ∘ Q
    have hu₁ : IsPositiveIntegralSolution b f u₁ :=
      isPositiveIntegralSolution_comp_horizLIE Q hQ
        (isPositiveIntegralSolution_horizShift hx₁ hu_pos)
    have hsym := lemma_2_3_critical_symmetry hn (by linarith) hf hu₁ hlam
    obtain ⟨hdecay₁, _, cBar, hcBar, hquot₁, hpower₁⟩ :=
      quotientNonlinearity_const_and_decay_of_critical_symmetry hn (by linarith) hlam hf hu₁ hsym
    have hu₁_crit : IsPositiveIntegralSolution b (fun t ↦ cBar * t ^ critExp n b) u₁ :=
      isPositiveIntegralSolution_congr_nonlinearity hu₁ hpower₁
    obtain ⟨x₂, hx₂, a, ha, hbub₁⟩ :=
      critical_solution_eq_bubble_of_decay hn hb hcBar hu₁_crit hdecay₁
    have hx₀ : x₁ + Q x₂ ∈ boundaryUpperHalfSpace n := by
      rw [mem_boundaryUpperHalfSpace_iff, PiLp.add_apply, hQ x₂,
        mem_boundaryUpperHalfSpace_iff.mp hx₁, mem_boundaryUpperHalfSpace_iff.mp hx₂, add_zero]
    refine ⟨x₁ + Q x₂, hx₀, cBar, hcBar, a, ha, fun y hy ↦ ?_, ?_⟩
    · have hy_pre : Q.symm (y - x₁) ∈ closedUpperHalfSpace n := by
        rw [mem_closedUpperHalfSpace_iff, horizLIE_symm_lastIdx Q hQ, PiLp.sub_apply,
          mem_boundaryUpperHalfSpace_iff.mp hx₁, sub_zero]
        exact mem_closedUpperHalfSpace_iff.mp hy
      have h := hbub₁ (Q.symm (y - x₁)) hy_pre
      have hu₁_eval : u₁ (Q.symm (y - x₁)) = u y := by
        simp [u₁, Function.comp_apply, horizShift_apply]
      rw [hu₁_eval, bubble_pullback_horizLIE_shift] at h
      exact h
    · rwa [image_horizShift_comp_horizLIE_closedUpperHalfSpace hx₁ Q hQ u] at hquot₁

/-- **Classification of Solutions to the Anisotropic Integral System**:
For $n \ge 3$, $b > 1$, and admissible nonlinearities $f, g$, every nonnegative continuous solution
pair $(u, v)$ of the coupled anisotropic integral system on $\overline{\mathbb{R}^n_+}$ is either
identically $(0, 0)$ or a pair of explicit anisotropic bubbles
$$u(x) = \left(\frac{ca}{a^2 + |x - x_0|^2}\right)^{\frac{n+b-2}{2}}, \qquad
  v(x) = \left(\frac{\tilde{c}a}{a^2 + |x - x_0|^2}\right)^{\frac{n+b-2}{2}}$$
sharing the same boundary center $x_0 \in \partial \mathbb{R}^n_+$ and scale $a > 0$, with
positive constants $c, \tilde{c} > 0$. -/
theorem theorem_1_2_system_classification [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f g : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : IsIntegralSystemSolution b f g u v) :
    (∀ x ∈ closedUpperHalfSpace n, u x = 0 ∧ v x = 0) ∨
      ∃ x₀ ∈ boundaryUpperHalfSpace n, ∃ c cTilde a,
        0 < c ∧ 0 < cTilde ∧ 0 < a ∧
        (∀ x ∈ closedUpperHalfSpace n, u x = anisotropicBubble b c a x₀ x) ∧
        (∀ x ∈ closedUpperHalfSpace n, v x = anisotropicBubble b cTilde a x₀ x) := by
  rcases isIntegralSystemSolution_zero_or_pos hn hb hf hg huv with hzero | huv_pos
  · exact Or.inl hzero
  · right
    obtain ⟨x₁, Q, hx₁, hQ, hlam⟩ := exists_case1_critical_symmetry_system hn hb hf hg huv_pos
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := horizShift x₁ u ∘ Q
    let v₁ : EuclideanSpace ℝ (Fin n) → ℝ := horizShift x₁ v ∘ Q
    have huv₁ : IsPositiveIntegralSystemSolution b f g u₁ v₁ :=
      isPositiveIntegralSystemSolution_comp_horizLIE Q hQ
        (isPositiveIntegralSystemSolution_horizShift hx₁ huv_pos)
    have hsym := lemma_4_3_system_critical_symmetry hn (by linarith) hf hg huv₁ hlam
    obtain ⟨hdecay₁, _, _, c₁, c₂, hc₁, hc₂, _, _, hpower_v₁, hpower_u₁⟩ :=
      system_quotientNonlinearity_const_and_decay_of_critical_symmetry hn (by linarith) hlam hf hg
        huv₁ hsym
    have huv₁_crit : IsPositiveIntegralSystemSolution b (fun t ↦ c₁ * t ^ critExp n b)
        (fun t ↦ c₂ * t ^ critExp n b) u₁ v₁ :=
      isPositiveIntegralSystemSolution_congr_nonlinearities huv₁ hpower_v₁ hpower_u₁
    obtain ⟨x₂, hx₂, hurad, hvrad⟩ :=
      exists_center_radial_of_critical_system_decay hn hb hc₁ hc₂ huv₁_crit hdecay₁
    obtain ⟨c, cTilde, a, hc, hcTilde, ha, hubub, hvbub⟩ :=
      radial_critical_system_eq_bubbles hn (by linarith) hc₁ hc₂
        (isPositiveIntegralSystemSolution_horizShift hx₂ huv₁_crit) hurad hvrad
    have hx₀ : x₁ + Q x₂ ∈ boundaryUpperHalfSpace n := by
      rw [mem_boundaryUpperHalfSpace_iff, PiLp.add_apply, hQ x₂,
        mem_boundaryUpperHalfSpace_iff.mp hx₁, mem_boundaryUpperHalfSpace_iff.mp hx₂, add_zero]
    have hpre : ∀ y ∈ closedUpperHalfSpace n, Q.symm (y - x₁) - x₂ ∈ closedUpperHalfSpace n :=
      fun y hy ↦ by
        rw [mem_closedUpperHalfSpace_iff, PiLp.sub_apply, horizLIE_symm_lastIdx Q hQ,
          PiLp.sub_apply, mem_boundaryUpperHalfSpace_iff.mp hx₁,
          mem_boundaryUpperHalfSpace_iff.mp hx₂, sub_zero, sub_zero]
        exact mem_closedUpperHalfSpace_iff.mp hy
    refine ⟨x₁ + Q x₂, hx₀, c, cTilde, a, hc, hcTilde, ha, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have h := hubub (Q.symm (y - x₁) - x₂) (hpre y hy)
      have heval : horizShift x₂ u₁ (Q.symm (y - x₁) - x₂) = u y := by
        simp [u₁, Function.comp_apply, horizShift_apply]
      rw [heval, anisotropicBubble_apply, sub_zero, ← anisotropicBubble_apply,
        bubble_pullback_horizLIE_shift] at h
      exact h
    · have h := hvbub (Q.symm (y - x₁) - x₂) (hpre y hy)
      have heval : horizShift x₂ v₁ (Q.symm (y - x₁) - x₂) = v y := by
        simp [v₁, Function.comp_apply, horizShift_apply]
      rw [heval, anisotropicBubble_apply, sub_zero, ← anisotropicBubble_apply,
        bubble_pullback_horizLIE_shift] at h
      exact h

end Papers.arxiv_2107_03902
