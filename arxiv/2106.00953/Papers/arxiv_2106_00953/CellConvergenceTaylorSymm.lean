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

public import Papers.arxiv_2106_00953.CellConvergenceSplittingPath
public import Papers.arxiv_2106_00953.ContinuousCell

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Symmetry Cancellation and Second-Order Kolmogorov PDE Expansion

Establishes odd-derivative cancellation (`integral_stepDiffFun_odd_deriv_eq_zero`) and the
exact second-order `s`-derivative Gaussian expectation identity
`integral_stepDiffFun_deriv2_eq_two_kolmogorovOp` for `stepDiffFun`, supporting the Taylor residual
analysis of Theorem 4.6 (`thm:disc-to-cont`) in Section 4.3 (`sec:ConvergenceDiscreteProblem`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».integral_stepDiffFun_odd_deriv_eq_zero`
* `Papers.«arxiv-2106.00953».integral_stepDiffFun_deriv2_eq_two_kolmogorovOp`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.3 (`sec:ConvergenceDiscreteProblem`), consistency expansion (lines 573–609).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section TaylorSymmetryAndPDE

private lemma stepDiffFun_neg_neg (v : VelocityField 2) (σ : ℝ) (f : SpaceTimeTorus 2 → ℝ)
    (q : STVec) (ζ : Fin 2 → ℝ) (s : ℝ) :
    stepDiffFun v σ f q (-ζ) (-s) = stepDiffFun v σ f q ζ s := by
  have h1 : stepPath1 v σ q (-ζ) (-s) = stepPath1 v σ q ζ s := by
    simp [stepPath1_apply]
  have h2 : stepPath2 q (-s) = stepPath2 q s := by
    simp [stepPath2_apply]
  rw [stepDiffFun_apply, stepDiffFun_apply, h1, h2]

private lemma iteratedDeriv_neg_arg {g : ℝ → ℝ} (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ g (-t)) s = (-1 : ℝ) ^ k * iteratedDeriv k g (-s) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : (iteratedDeriv k fun t : ℝ ↦ g (-t)) =
        fun u ↦ (-1 : ℝ) ^ k * iteratedDeriv k g (-u) := funext fun u ↦ ih u
    rw [hfun, deriv_const_mul_field']
    dsimp only
    rw [deriv_comp_neg (iteratedDeriv k g) s, pow_succ]
    ring

/-- Odd `s`-derivatives of `stepDiffFun` vanish after integrating against `stdGaussian2D`. -/
theorem integral_stepDiffFun_odd_deriv_eq_zero (v : VelocityField 2) (σ : ℝ)
    {f : SpaceTimeTorus 2 → ℝ} (q : STVec) {k : ℕ} (hk : Odd k) :
    ∫ ζ : Fin 2 → ℝ, iteratedDeriv k (stepDiffFun v σ f q ζ) 0 ∂stdGaussian2D = 0 := by
  have hneg := integral_stdGaussian2D_neg (fun ζ : Fin 2 → ℝ ↦
    iteratedDeriv k (stepDiffFun v σ f q ζ) 0)
  have hflip : ∀ ζ : Fin 2 → ℝ,
      iteratedDeriv k (stepDiffFun v σ f q (-ζ)) 0 =
        -iteratedDeriv k (stepDiffFun v σ f q ζ) 0 := fun ζ ↦ by
    have heq : stepDiffFun v σ f q (-ζ) = fun t ↦ stepDiffFun v σ f q ζ (-t) := funext fun t ↦ by
      simpa only [neg_neg] using stepDiffFun_neg_neg v σ f q ζ (-t)
    rw [heq, iteratedDeriv_neg_arg k 0, neg_zero, hk.neg_one_pow]
    ring
  simp_rw [hflip, integral_neg] at hneg
  linarith

private lemma iteratedDeriv_two_comp_path {g : STVec → ℝ} (hg : ContDiff ℝ ∞ g)
    {γ : ℝ → STVec} (hγ : ContDiff ℝ ∞ γ) :
    iteratedDeriv 2 (g ∘ γ) 0 =
      (fderiv ℝ (fderiv ℝ g) (γ 0) (deriv γ 0)) (deriv γ 0) +
        fderiv ℝ g (γ 0) (iteratedDeriv 2 γ 0) := by
  have hderiv1 : ∀ t : ℝ, deriv (g ∘ γ) t = fderiv ℝ g (γ t) (deriv γ t) := fun t ↦ by
    have hd := (hg.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by decide) t).hasDerivAt
    exact hd.deriv
  have hd_f : HasDerivAt (fun t ↦ fderiv ℝ g (γ t))
      (fderiv ℝ (fderiv ℝ g) (γ 0) (deriv γ 0)) 0 :=
    ((hg.fderiv_right (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).differentiable (by decide)
      (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ.differentiable (by decide) 0).hasDerivAt
  have hγ_d_cd : ContDiff ℝ ∞ (deriv γ) :=
    (hγ.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv'
  have hd_γ : HasDerivAt (deriv γ) (iteratedDeriv 2 γ 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hγ_d_cd.differentiable (by decide) 0).hasDerivAt
  have hprod := hd_f.clm_apply hd_γ
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (g ∘ γ) = fun t ↦ fderiv ℝ g (γ t) (deriv γ t) := funext hderiv1
  rw [hfun, hprod.deriv]

private lemma iteratedDeriv_two_stepPath1 (v : VelocityField 2) (σ : ℝ) (q : STVec)
    (ζ : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (stepPath1 v σ q ζ) ∧
      deriv (stepPath1 v σ q ζ) 0 = (0, σ • ζ) ∧
      iteratedDeriv 2 (stepPath1 v σ q ζ) 0 = (1, fun c ↦ 2 * liftFun2 (v.val c) q) := by
  let ψ : ℝ → STVec := fun s ↦ stepDetOffset v q s
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_stepDetOffset v).comp (contDiff_const.prodMk contDiff_id)
  have hγ_eq : stepPath1 v σ q ζ = fun s ↦ q + ψ s + (0, (σ * s) • ζ) := funext fun s ↦
    stepPath1_eq v σ q ζ s
  have hγ_cd : ContDiff ℝ ∞ (stepPath1 v σ q ζ) := by
    rw [hγ_eq]
    exact (contDiff_const.add hψ_cd).add
      (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).smul contDiff_const))
  let φ : ℝ → ℝ := fun s ↦
    v.val 1 (spaceTimeLift q.1 ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1])
  have hv1 : ContDiff ℝ ∞ φ := by
    have heq : φ = liftFun2 (v.val 1) ∘
        fun s : ℝ ↦ (q.1, ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1]) := funext fun s ↦ by
      conv_rhs => rw [Function.comp_apply, liftFun2_apply]
    rw [heq]
    refine (contDiff_liftFun2 (v.smooth 1)).comp
      (contDiff_const.prodMk (contDiff_pi.mpr fun c ↦ ?_))
    fin_cases c
    · dsimp only; exact contDiff_const.add ((contDiff_id.pow 2).mul contDiff_const)
    · dsimp only; exact contDiff_const
  have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := fun s ↦ by
    simpa [Nat.cast_ofNat, pow_one] using hasDerivAt_pow 2 s
  have hsq_φ : ∀ s : ℝ, deriv (fun t : ℝ ↦ t ^ 2 * φ t) s =
      2 * s * φ s + s ^ 2 * deriv φ s := fun s ↦ by
    have h1 := (hsq_deriv s).mul (hv1.differentiable (by decide) s).hasDerivAt
    have hfun : ((fun t : ℝ ↦ t ^ 2) * φ) = fun t ↦ t ^ 2 * φ t := rfl
    rw [← hfun, h1.deriv]
  have hd_sq_φ_0 : deriv (fun t : ℝ ↦ t ^ 2 * φ t) 0 = 0 := by
    rw [hsq_φ 0]; simp
  have hd2_sq_φ_0 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 * φ t) 0 = 2 * liftFun2 (v.val 1) q := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv (fun t : ℝ ↦ t ^ 2 * φ t) = fun s ↦ 2 * s * φ s + s ^ 2 * deriv φ s :=
      funext hsq_φ
    have hdφ_cd : ContDiff ℝ ∞ (deriv φ) :=
      (hv1.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv'
    have h2id : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
      simpa only [mul_one] using h
    have ht1 : HasDerivAt (fun s : ℝ ↦ 2 * s * φ s) (2 * φ 0 + 2 * 0 * deriv φ 0) 0 :=
      h2id.mul (hv1.differentiable (by decide) 0).hasDerivAt
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * deriv φ s)
        (2 * 0 * deriv φ 0 + 0 ^ 2 * deriv (deriv φ) 0) 0 :=
      (hsq_deriv 0).mul (hdφ_cd.differentiable (by decide) 0).hasDerivAt
    have hadd_fn : (fun s : ℝ ↦ 2 * s * φ s + s ^ 2 * deriv φ s) =
        (fun s ↦ 2 * s * φ s) + fun s ↦ s ^ 2 * deriv φ s := rfl
    rw [hfn, hadd_fn, (ht1.add ht2).deriv]
    have hφ0 : φ 0 = liftFun2 (v.val 1) q := by
      simp only [φ, liftFun2_apply, spaceTimeLift_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, add_zero]
      congr 2; ext c; fin_cases c <;> rfl
    rw [hφ0]; ring
  have hd_lin : ∀ c : Fin 2, HasDerivAt (fun s : ℝ ↦ q.2 c + (σ * s) * ζ c) (σ * ζ c) 0 :=
    fun c ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (σ * s) * ζ c) ((σ * 1) * ζ c) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_mul σ).mul_const (ζ c)
      simpa only [mul_one, one_mul] using h1.const_add (q.2 c)
  have hd_x2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) 0 0 := by
    have h := (hsq_deriv 0).div_const 2
    simpa only [mul_zero, zero_div] using h
  have hd_x0 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * liftFun2 (v.val 0) q) 0 0 := by
    have h := (hsq_deriv 0).mul_const (liftFun2 (v.val 0) q)
    simpa only [mul_zero, zero_mul] using h
  have hd_step1 : HasDerivAt (stepPath1 v σ q ζ) (0, σ • ζ) 0 := by
    have h_fst : HasDerivAt (fun s ↦ (stepPath1 v σ q ζ s).1) 0 0 := by
      have hfn : (fun s : ℝ ↦ (stepPath1 v σ q ζ s).1) =
          fun s ↦ q.1 + s ^ 2 / 2 := funext fun s ↦ by
        simp [stepPath1_apply]
      rw [hfn]
      simpa only [zero_add] using hd_x2.const_add q.1
    have h_snd : HasDerivAt (fun s ↦ (stepPath1 v σ q ζ s).2) (σ • ζ) 0 := by
      rw [hasDerivAt_pi]
      intro c; fin_cases c
      · change HasDerivAt (fun s ↦ (stepPath1 v σ q ζ s).2 0) ((σ • ζ) 0) 0
        have hsum : (fun s : ℝ ↦ (stepPath1 v σ q ζ s).2 0) =
            fun s ↦ s ^ 2 * liftFun2 (v.val 0) q + (q.2 0 + (σ * s) * ζ 0) := funext fun s ↦ by
          simp only [stepPath1_eq, stepDetOffset_apply, Prod.snd_add, Pi.add_apply,
            Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
          ring
        have heq : ((fun s : ℝ ↦ s ^ 2 * liftFun2 (v.val 0) q) +
            fun s : ℝ ↦ q.2 0 + (σ * s) * ζ 0) =
            fun s ↦ s ^ 2 * liftFun2 (v.val 0) q + (q.2 0 + (σ * s) * ζ 0) := rfl
        rw [hsum, ← heq]
        simpa only [Pi.smul_apply, smul_eq_mul, zero_add] using hd_x0.add (hd_lin 0)
      · change HasDerivAt (fun s ↦ (stepPath1 v σ q ζ s).2 1) ((σ • ζ) 1) 0
        have hsum : (fun s : ℝ ↦ (stepPath1 v σ q ζ s).2 1) =
            fun s ↦ s ^ 2 * φ s + (q.2 1 + (σ * s) * ζ 1) := funext fun s ↦ by
          simp only [stepPath1_eq, stepDetOffset_apply, φ, Prod.snd_add, Pi.add_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
          ring
        have hd_t : HasDerivAt (fun t : ℝ ↦ t ^ 2 * φ t) 0 0 := by
          have h1 := ((hsq_deriv 0).mul (hv1.differentiable (by decide) 0).hasDerivAt).congr_deriv
            (by simp : 2 * 0 * φ 0 + 0 ^ 2 * deriv φ 0 = 0)
          exact h1
        have heq : ((fun t : ℝ ↦ t ^ 2 * φ t) + fun s : ℝ ↦ q.2 1 + (σ * s) * ζ 1) =
            fun s ↦ s ^ 2 * φ s + (q.2 1 + (σ * s) * ζ 1) := rfl
        rw [hsum, ← heq]
        simpa only [Pi.smul_apply, smul_eq_mul, zero_add] using hd_t.add (hd_lin 1)
    exact h_fst.prodMk h_snd
  have hd2_step1 : iteratedDeriv 2 (stepPath1 v σ q ζ) 0 =
      (1, fun c ↦ 2 * liftFun2 (v.val c) q) := by
    have h_fst : iteratedDeriv 2 (fun s ↦ (stepPath1 v σ q ζ s).1) 0 = 1 := by
      have hfn : (fun s : ℝ ↦ (stepPath1 v σ q ζ s).1) =
          fun s ↦ q.1 + s ^ 2 / 2 := funext fun s ↦ by
        simp [stepPath1_apply]
      have hd1 : deriv (fun s : ℝ ↦ q.1 + s ^ 2 / 2) = fun s ↦ s := funext fun s ↦ by
        have h := ((hsq_deriv s).div_const 2).const_add q.1
        have heq : (fun t : ℝ ↦ q.1 + t ^ 2 / 2) = fun x ↦ q.1 + (fun y ↦ y ^ 2 / 2) x := rfl
        rw [heq, h.deriv]
        ring
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      simp
    have h_snd : (iteratedDeriv 2 (stepPath1 v σ q ζ) 0).2 =
        fun c ↦ 2 * liftFun2 (v.val c) q := by
      have h0 : iteratedDeriv 2 (fun s ↦ (stepPath1 v σ q ζ s).2 0) 0 =
          2 * liftFun2 (v.val 0) q := by
        have hfn : (fun s : ℝ ↦ (stepPath1 v σ q ζ s).2 0) =
            fun s ↦ s ^ 2 * liftFun2 (v.val 0) q + (q.2 0 + (σ * s) * ζ 0) := funext fun s ↦ by
          simp only [stepPath1_eq, stepDetOffset_apply, Prod.snd_add, Pi.add_apply,
            Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
          ring
        have hd1 : deriv (fun s ↦ s ^ 2 * liftFun2 (v.val 0) q + (q.2 0 + (σ * s) * ζ 0)) =
            fun s ↦ 2 * s * liftFun2 (v.val 0) q + σ * ζ 0 := funext fun s ↦ by
          have ha := (hsq_deriv s).mul_const (liftFun2 (v.val 0) q)
          have hb : HasDerivAt (fun x : ℝ ↦ q.2 0 + (σ * x) * ζ 0) (σ * ζ 0) s := by
            have h := (((hasDerivAt_id' s).const_mul σ).mul_const (ζ 0)).const_add (q.2 0)
            simpa only [mul_one, one_mul] using h
          have heq : (fun t ↦ t ^ 2 * liftFun2 (v.val 0) q + (q.2 0 + (σ * t) * ζ 0)) =
              (fun t ↦ t ^ 2 * liftFun2 (v.val 0) q) + fun x ↦ q.2 0 + (σ * x) * ζ 0 := rfl
          rw [heq, (ha.add hb).deriv]
        have hd2 : HasDerivAt (fun s ↦ 2 * s * liftFun2 (v.val 0) q + σ * ζ 0)
            (2 * liftFun2 (v.val 0) q) 0 := by
          have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const
            (liftFun2 (v.val 0) q)).add_const (σ * ζ 0)
          simpa only [mul_one, one_mul] using h
        rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
      have h1 : iteratedDeriv 2 (fun s ↦ (stepPath1 v σ q ζ s).2 1) 0 =
          2 * liftFun2 (v.val 1) q := by
        have hfn : (fun s : ℝ ↦ (stepPath1 v σ q ζ s).2 1) =
            fun s ↦ (s ^ 2 * φ s) + (q.2 1 + (σ * s) * ζ 1) := funext fun s ↦ by
          simp only [stepPath1_eq, stepDetOffset_apply, φ, Prod.snd_add, Pi.add_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
          ring
        have hc_lin : deriv (fun s : ℝ ↦ q.2 1 + (σ * s) * ζ 1) = fun _ ↦ σ * ζ 1 :=
          funext fun s ↦ by
            have h := (((hasDerivAt_id' s).const_mul σ).mul_const (ζ 1)).const_add (q.2 1)
            simpa only [mul_one, one_mul] using h.deriv
        have hcd_sq_φ : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2 * φ t) := (contDiff_id.pow 2).mul hv1
        have hd_add : deriv (fun s ↦ s ^ 2 * φ s + (q.2 1 + (σ * s) * ζ 1)) =
            fun s ↦ deriv (fun t : ℝ ↦ t ^ 2 * φ t) s + σ * ζ 1 := funext fun s ↦ by
          have heq : (fun t : ℝ ↦ t ^ 2 * φ t + (q.2 1 + (σ * t) * ζ 1)) =
              (fun t ↦ t ^ 2 * φ t) + fun t ↦ q.2 1 + (σ * t) * ζ 1 := rfl
          rw [heq, deriv_add (hcd_sq_φ.differentiable (by decide) s) (by fun_prop), hc_lin]
        rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, hd_add]
        have hd_f :=
          (((hcd_sq_φ.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv').differentiable
            (by decide) 0).hasDerivAt
        have hadd_f : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ t ^ 2 * φ t) s + σ * ζ 1) =
            deriv (fun t : ℝ ↦ t ^ 2 * φ t) + fun _ ↦ σ * ζ 1 := rfl
        rw [hadd_f, (hd_f.add (hasDerivAt_const 0 (σ * ζ 1))).deriv, add_zero]
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hd2_sq_φ_0
      ext c
      let hproj := (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
      have h1d : deriv (fun s ↦ hproj (stepPath1 v σ q ζ s)) =
          fun s ↦ hproj (deriv (stepPath1 v σ q ζ) s) := funext fun s ↦
        (hproj.hasFDerivAt.comp_hasDerivAt s (hγ_cd.differentiable (by decide) s).hasDerivAt).deriv
      have hγ_d_cd : ContDiff ℝ ∞ (deriv (stepPath1 v σ q ζ)) :=
        (hγ_cd.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv'
      have h2d := (hproj.hasFDerivAt.comp_hasDerivAt 0
        (hγ_d_cd.differentiable (by decide) 0).hasDerivAt).deriv
      have h2d' : iteratedDeriv 2 (fun s ↦ (stepPath1 v σ q ζ s).2 c) 0 =
          ((iteratedDeriv 2 (stepPath1 v σ q ζ) 0).2 c) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        change deriv (deriv (fun s ↦ hproj (stepPath1 v σ q ζ s))) 0 = _
        rw [h1d]
        exact h2d
      rw [← h2d']
      fin_cases c
      · exact h0
      · exact h1
    have hfst_d : iteratedDeriv 2 (fun s ↦ (stepPath1 v σ q ζ s).1) 0 =
        (iteratedDeriv 2 (stepPath1 v σ q ζ) 0).1 := by
      let hproj := ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)
      have h1d : deriv (fun s ↦ hproj (stepPath1 v σ q ζ s)) =
          fun s ↦ hproj (deriv (stepPath1 v σ q ζ) s) := funext fun s ↦
        (hproj.hasFDerivAt.comp_hasDerivAt s (hγ_cd.differentiable (by decide) s).hasDerivAt).deriv
      have hγ_d_cd : ContDiff ℝ ∞ (deriv (stepPath1 v σ q ζ)) :=
        (hγ_cd.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv'
      have h2d := (hproj.hasFDerivAt.comp_hasDerivAt 0
        (hγ_d_cd.differentiable (by decide) 0).hasDerivAt).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      change deriv (deriv (fun s ↦ hproj (stepPath1 v σ q ζ s))) 0 = _
      rw [h1d]
      exact h2d
    exact Prod.ext (hfst_d.symm.trans h_fst) h_snd
  exact ⟨hγ_cd, hd_step1.deriv, hd2_step1⟩

private lemma fderiv_liftFun2_tau {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f)
    (q : STVec) :
    fderiv ℝ (liftFun2 f) q (1, 0) = partialTau f (spaceTimeLift q.1 q.2) := by
  have hcd := contDiff_liftFun2 hf
  have hd_line : HasDerivAt (fun s : ℝ ↦ q + s • ((1 : ℝ), (0 : Fin 2 → ℝ))) (1, 0) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ), (0 : Fin 2 → ℝ))).const_add q
  have hcomp := (hcd.differentiable (by decide)
    (q + (0 : ℝ) • ((1 : ℝ), (0 : Fin 2 → ℝ)))).hasFDerivAt.comp_hasDerivAt 0 hd_line
  simp only [zero_smul, add_zero] at hcomp
  have htau : (fun s : ℝ ↦ f ((spaceTimeLift q.1 q.2).1 + (s : UnitAddCircle),
      (spaceTimeLift q.1 q.2).2)) =
      liftFun2 f ∘ fun s : ℝ ↦ q + s • ((1 : ℝ), (0 : Fin 2 → ℝ)) := funext fun s ↦ by
    simp only [Function.comp_apply, liftFun2_apply, spaceTimeLift_apply]
    congr 2
    · change (q.1 : UnitAddCircle) + (s : UnitAddCircle) = ((q.1 + s * 1 : ℝ) : UnitAddCircle)
      rw [mul_one, QuotientAddGroup.mk_add]
    · ext i; simp
  rw [partialTau_apply, htau, hcomp.deriv]

private lemma fderiv_liftFun2_space {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f)
    (c : Fin 2) (q : STVec) :
    fderiv ℝ (liftFun2 f) q (0, Pi.single c 1) = partialSpace c f (spaceTimeLift q.1 q.2) := by
  have hcd := contDiff_liftFun2 hf
  let e : STVec := (0, (Pi.single c (1 : ℝ) : Fin 2 → ℝ))
  have hd_line : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add q
  have hcomp := (hcd.differentiable (by decide) (q + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
    0 hd_line
  simp only [zero_smul, add_zero] at hcomp
  have hspace : (fun s : ℝ ↦ f ((spaceTimeLift q.1 q.2).1,
      fun i ↦ (spaceTimeLift q.1 q.2).2 i + if i = c then (s : UnitAddCircle) else 0)) =
      liftFun2 f ∘ fun s : ℝ ↦ q + s • e := funext fun s ↦ by
    simp only [Function.comp_apply, liftFun2_apply, spaceTimeLift_apply, e]
    congr 2
    · simp
    · ext i
      by_cases hi : i = c
      · subst hi; simp [QuotientAddGroup.mk_add]
      · simp [hi]
  rw [partialSpace_apply, hspace, hcomp.deriv]

private lemma fderiv2_liftFun2_space {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f)
    (c : Fin 2) (q : STVec) :
    (fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c 1)) (0, Pi.single c 1) =
      partialSpace c (partialSpace c f) (spaceTimeLift q.1 q.2) := by
  let e : STVec := (0, (Pi.single c (1 : ℝ) : Fin 2 → ℝ))
  let eval_e : (STVec →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hcd := contDiff_liftFun2 hf
  have hcd_fd : ContDiff ℝ ∞ (fderiv ℝ (liftFun2 f)) :=
    hcd.fderiv_right (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))
  have hfn : liftFun2 (partialSpace c f) = eval_e ∘ fderiv ℝ (liftFun2 f) := funext fun z ↦ by
    rw [liftFun2_apply, Function.comp_apply]
    exact (fderiv_liftFun2_space hf c z).symm
  have hcomp := (eval_e.hasFDerivAt.comp q (hcd_fd.differentiable (by decide) q).hasFDerivAt).fderiv
  rw [← fderiv_liftFun2_space (isSmoothSpaceTime_partialSpace c hf) c q, hfn, hcomp,
    ContinuousLinearMap.comp_apply]
  rfl

/-- Expectation of the 2nd `s`-derivative of `stepDiffFun v σ f q ζ` at `s = 0` equals
`2 * kolmogorovOp v.toGeneralVelocityField σ f (spaceTimeLift q.1 q.2)`. -/
theorem integral_stepDiffFun_deriv2_eq_two_kolmogorovOp (v : VelocityField 2) (σ : ℝ)
    {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f) (q : STVec) :
    ∫ ζ : Fin 2 → ℝ, iteratedDeriv 2 (stepDiffFun v σ f q ζ) 0 ∂stdGaussian2D =
      2 * kolmogorovOp v.toGeneralVelocityField σ f (spaceTimeLift q.1 q.2) := by
  have hg := contDiff_liftFun2 hf
  have hγ1_all := fun ζ ↦ iteratedDeriv_two_stepPath1 v σ q ζ
  have hγ1_cd : ∀ ζ, ContDiff ℝ ∞ (stepPath1 v σ q ζ) := fun ζ ↦ (hγ1_all ζ).1
  have hγ1_d1 : ∀ ζ, deriv (stepPath1 v σ q ζ) 0 = (0, σ • ζ) := fun ζ ↦ (hγ1_all ζ).2.1
  have hγ1_d2 : ∀ ζ, iteratedDeriv 2 (stepPath1 v σ q ζ) 0 =
      (1, fun c ↦ 2 * liftFun2 (v.val c) q) := fun ζ ↦ (hγ1_all ζ).2.2
  have hγ2_eq : stepPath2 q = fun s : ℝ ↦ (q.1 - s ^ 2 / 2, q.2) := funext fun s ↦
    stepPath2_apply q s
  have hγ2_cd : ContDiff ℝ ∞ (stepPath2 q) := by
    rw [hγ2_eq]
    exact (contDiff_const.sub ((contDiff_id.pow 2).div_const 2)).prodMk contDiff_const
  have hγ2_d1 : deriv (stepPath2 q) 0 = 0 := by
    rw [hγ2_eq]
    have h_fst : HasDerivAt (fun s : ℝ ↦ q.1 - s ^ 2 / 2) 0 0 := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) 0 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).congr_deriv (by norm_num)
      have heq : ((fun _ : ℝ ↦ q.1) - fun s : ℝ ↦ s ^ 2 / 2) = fun s ↦ q.1 - s ^ 2 / 2 := rfl
      rw [← heq]
      simpa only [sub_zero] using (hasDerivAt_const 0 q.1).sub hsq
    exact (h_fst.prodMk (hasDerivAt_const 0 q.2)).deriv
  have hγ2_d2 : iteratedDeriv 2 (stepPath2 q) 0 = ((-1 : ℝ), (0 : Fin 2 → ℝ)) := by
    rw [hγ2_eq]
    have h1 : deriv (fun s : ℝ ↦ (q.1 - s ^ 2 / 2, q.2)) =
        fun s ↦ (-s, (0 : Fin 2 → ℝ)) := funext fun s ↦ by
      have h_fst : HasDerivAt (fun t : ℝ ↦ q.1 - t ^ 2 / 2) (-s) s := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s :=
          ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)
        have heq : ((fun _ : ℝ ↦ q.1) - fun t : ℝ ↦ t ^ 2 / 2) = fun t ↦ q.1 - t ^ 2 / 2 := rfl
        rw [← heq]
        simpa only [zero_sub] using (hasDerivAt_const s q.1).sub hsq
      exact (h_fst.prodMk (hasDerivAt_const s q.2)).deriv
    have h2 : HasDerivAt (fun s : ℝ ↦ (-s, (0 : Fin 2 → ℝ))) (-1, 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).neg.prodMk (hasDerivAt_const 0 (0 : Fin 2 → ℝ))
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2.deriv]
  let p := spaceTimeLift q.1 q.2
  have hterm : ∀ ζ : Fin 2 → ℝ, iteratedDeriv 2 (stepDiffFun v σ f q ζ) 0 =
      (2 * (partialTau f p + ∑ c : Fin 2, v.val c p * partialSpace c f p)) +
        σ ^ 2 * ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, ζ c₁ * ζ c₂ *
          ((fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c₁ 1)) (0, Pi.single c₂ 1)) :=
    fun ζ ↦ by
      have h1_cd : ContDiff ℝ ∞ (liftFun2 f ∘ stepPath1 v σ q ζ) := hg.comp (hγ1_cd ζ)
      have h2_cd : ContDiff ℝ ∞ (liftFun2 f ∘ stepPath2 q) := hg.comp hγ2_cd
      have heq_sub : stepDiffFun v σ f q ζ =
          (liftFun2 f ∘ stepPath1 v σ q ζ) - (liftFun2 f ∘ stepPath2 q) := funext fun s ↦
        stepDiffFun_apply v σ f q ζ s
      have h_i2_sub : iteratedDeriv 2 (stepDiffFun v σ f q ζ) 0 =
          iteratedDeriv 2 (liftFun2 f ∘ stepPath1 v σ q ζ) 0 -
            iteratedDeriv 2 (liftFun2 f ∘ stepPath2 q) 0 := by
        have hcd2 : ∀ {a b : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
            iteratedDeriv 2 (a - b) 0 = iteratedDeriv 2 a 0 - iteratedDeriv 2 b 0 :=
          fun {a b} ha hb ↦ by
            have h1 : deriv (a - b) = deriv a - deriv b := funext fun s ↦
              ((ha.differentiable (by decide) s).hasDerivAt.sub
                (hb.differentiable (by decide) s).hasDerivAt).deriv
            have ha_d_cd : ContDiff ℝ ∞ (deriv a) :=
              (ha.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv'
            have hb_d_cd : ContDiff ℝ ∞ (deriv b) :=
              (hb.of_le (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).deriv'
            rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
              deriv_sub (ha_d_cd.differentiable (by decide) 0)
                (hb_d_cd.differentiable (by decide) 0),
              ← iteratedDeriv_one (f := a), ← iteratedDeriv_succ,
              ← iteratedDeriv_one (f := b), ← iteratedDeriv_succ]
        rw [heq_sub]
        exact hcd2 h1_cd h2_cd
      rw [h_i2_sub, iteratedDeriv_two_comp_path hg (hγ1_cd ζ),
        iteratedDeriv_two_comp_path hg hγ2_cd]
      have h01 : stepPath1 v σ q ζ 0 = q := by
        rw [stepPath1_apply]
        refine Prod.ext (by simp) ?_
        ext c; fin_cases c <;> simp [liftStepDet2D_def]
      have h02 : stepPath2 q 0 = q := by simp [stepPath2_apply]
      rw [h01, h02, hγ1_d1 ζ, hγ1_d2 ζ, hγ2_d1, hγ2_d2]
      have hlin_zero : (fderiv ℝ (fderiv ℝ (liftFun2 f)) q 0) 0 = 0 := by simp
      have hdecomp1 : ((1 : ℝ), fun c : Fin 2 ↦ 2 * liftFun2 (v.val c) q) =
          (1, 0) + ∑ c : Fin 2, (2 * v.val c p) • ((0 : ℝ), Pi.single c (1 : ℝ)) := by
        refine Prod.ext (by simp) ?_
        ext j
        fin_cases j <;> simp [Fin.sum_univ_two, liftFun2_apply, p]
      have hdecomp2 : ((-1 : ℝ), (0 : Fin 2 → ℝ)) = -((1 : ℝ), (0 : Fin 2 → ℝ)) := by
        ext <;> simp
      have hlin_pt : fderiv ℝ (liftFun2 f) q ((1 : ℝ), fun c ↦ 2 * liftFun2 (v.val c) q) -
          fderiv ℝ (liftFun2 f) q ((-1 : ℝ), (0 : Fin 2 → ℝ)) =
          2 * (partialTau f p + ∑ c : Fin 2, v.val c p * partialSpace c f p) := by
        rw [hdecomp1, hdecomp2, map_add, map_sum, map_neg, sub_neg_eq_add,
          fderiv_liftFun2_tau hf q]
        simp_rw [map_smul, smul_eq_mul, fderiv_liftFun2_space hf _ q, mul_assoc]
        rw [← Finset.mul_sum]
        dsimp only [p]
        ring
      have hquad : (fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, σ • ζ)) (0, σ • ζ) =
          σ ^ 2 * ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, ζ c₁ * ζ c₂ *
            ((fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c₁ 1)) (0, Pi.single c₂ 1)) := by
        have hvec : ((0 : ℝ), σ • ζ) =
            ∑ c : Fin 2, (σ * ζ c) • ((0 : ℝ), Pi.single c (1 : ℝ)) := by
          refine Prod.ext (by simp) ?_
          ext j
          fin_cases j <;> simp [Fin.sum_univ_two]
        have h1 : fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, σ • ζ) =
            ∑ c : Fin 2, (σ * ζ c) • (fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c 1)) := by
          rw [hvec, map_sum]
          refine Finset.sum_congr rfl fun c _ ↦ map_smul _ _ _
        rw [h1, sum_apply]
        simp_rw [smul_apply, hvec, map_sum, map_smul, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ ↦ by ring
      rw [hlin_zero, zero_add, hquad]
      linarith [hlin_pt]
  simp_rw [hterm]
  have hint_q : Integrable (fun ζ : Fin 2 → ℝ ↦ σ ^ 2 * ∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
      ζ c₁ * ζ c₂ * ((fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c₁ 1))
        (0, Pi.single c₂ 1))) stdGaussian2D :=
    (integrable_finsetSum Finset.univ fun c₁ _ ↦
      integrable_finsetSum Finset.univ fun c₂ _ ↦
        (integrable_eval_mul_stdGaussian2D c₁ c₂).mul_const _).const_mul _
  rw [integral_add (integrable_const _) hint_q, integral_const, probReal_univ, one_smul,
    integral_const_mul,
    integral_finsetSum Finset.univ fun c₁ _ ↦
      integrable_finsetSum Finset.univ fun c₂ _ ↦
        (integrable_eval_mul_stdGaussian2D c₁ c₂).mul_const _,
    Finset.sum_congr rfl fun c₁ _ ↦
      integral_finsetSum Finset.univ fun c₂ _ ↦
        (integrable_eval_mul_stdGaussian2D c₁ c₂).mul_const _]
  have hquad_val : (∑ c₁ : Fin 2, ∑ c₂ : Fin 2, ∫ ζ : Fin 2 → ℝ,
      ζ c₁ * ζ c₂ * ((fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c₁ 1))
        (0, Pi.single c₂ 1)) ∂stdGaussian2D) = laplacianSpace f p := by
    have hinner : ∀ c₁ c₂ : Fin 2, (∫ ζ : Fin 2 → ℝ, ζ c₁ * ζ c₂ *
        ((fderiv ℝ (fderiv ℝ (liftFun2 f)) q (0, Pi.single c₁ 1)) (0, Pi.single c₂ 1))
        ∂stdGaussian2D) =
        (if c₁ = c₂ then 1 else 0) * ((fderiv ℝ (fderiv ℝ (liftFun2 f)) q
          (0, Pi.single c₁ 1)) (0, Pi.single c₂ 1)) := fun c₁ c₂ ↦ by
      rw [integral_mul_const, integral_stdGaussian2D_eval_mul_eval c₁ c₂]
    simp only [hinner, Fin.sum_univ_two]
    simp only [Fin.isValue, ite_true, ite_false, one_mul, zero_mul, add_zero, zero_add,
      one_ne_zero, zero_ne_one]
    rw [fderiv2_liftFun2_space hf 0 q, fderiv2_liftFun2_space hf 1 q, laplacianSpace_apply,
      Fin.sum_univ_two]
  rw [hquad_val, kolmogorovOp_eq_sum_splitOps, splitOp1_apply, splitOp2_apply, splitOp3_apply,
    splitOp4_apply, Fin.sum_univ_two]
  dsimp only [p]
  ring

end TaylorSymmetryAndPDE

end Papers.arxiv_2106_00953
