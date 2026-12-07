module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.BergmanPrescription

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bergman Kernel Curvature Identity, Unitary Invariance, and Asymptotic Flatness

Continuation of Section 5 ("The Bergman kernel prescription") of Mera and Ozawa
(`arXiv:2107.09039v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Pullback Fubini–Study geometry & Bergman kernel identity**:
   `∂_z ∂_{\bar z} log ∑ |a_j|²`, nonnegativity of `pullbackFSSymp12`, real-analytic smoothness
   and pullback of `TauCeti.fubiniStudyKahlerForm` and `TauCeti.fubiniStudyMetric` along
   `holoProjMap`, the Bergman curvature identity `p ω - f^* ω_FS = -(i/2) ∂∂̄ log B`, and
   unitary basis invariance of `B` and `⟨·, ·⟩_{L²}`.
2. **Asymptotic flatness criterion**: explicit `C²` derivative bounds on `log(1 + r_p)` yielding
   uniform convergence `(1/p) f_p^* ω_FS → ω` and `(1/p) f_p^* g_FS → g`.
-/

public section
noncomputable section

open ComplexConjugate ContinuousLinearMap Finset Matrix Projectivization
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology UpperHalfPlane

namespace Papers.arxiv_2107_09039

private lemma contDiffAt_two_fderiv_diff {f : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f k) : DifferentiableAt ℝ (fderiv ℝ f) k :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma wirtinger_conj_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ star (g w)) z 1 = 0 ∧
      TauCeti.conjWirtingerDeriv (fun w ↦ star (g w)) z 1 = star (deriv g z) := by
  have hcomp : HasFDerivAt (fun w ↦ star (g w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℂ g z |>.restrictScalars ℝ)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  have hf1 : fderiv ℝ (fun w ↦ star (g w)) z 1 = star (deriv g z) := by rw [hcomp.fderiv]; rfl
  have hfI : fderiv ℝ (fun w ↦ star (g w)) z Complex.I = -Complex.I * star (deriv g z) := by
    rw [hcomp.fderiv]; simp only [ContinuousLinearMap.comp_apply, coe_restrictScalars']
    have hmul : fderiv ℂ g z Complex.I = Complex.I * deriv g z := by simp [smul_eq_mul]
    change star (fderiv ℂ g z Complex.I) = _
    rw [hmul, star_mul, Complex.star_def, Complex.conj_I]; ring
  refine ⟨?_, ?_⟩
  · rw [TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hf1, hfI]; ring_nf; simp only [Complex.I_sq]; ring
  · rw [TauCeti.conjWirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hf1, hfI]; ring_nf; simp only [Complex.I_sq]; ring

private lemma wirtinger_quotient {N D : ℂ → ℂ} {z : ℂ}
    (hN : DifferentiableAt ℝ N z) (hD : DifferentiableAt ℝ D z) (hDz : D z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ N w / D w) z 1 =
      (D z * TauCeti.wirtingerDeriv N z 1 - N z * TauCeti.wirtingerDeriv D z 1) / (D z) ^ 2 := by
  have hinv_raw := ((hasDerivAt_inv hDz).hasFDerivAt.restrictScalars ℝ).comp z hD.hasFDerivAt
  have hinv : HasFDerivAt (fun w ↦ (D w)⁻¹) ((-((D z) ^ 2)⁻¹) • fderiv ℝ D z) z :=
    hinv_raw.congr_fderiv (by ext v; simp [smul_eq_mul, mul_comm])
  have hdiv := hN.hasFDerivAt.mul hinv
  have hfn : (fun w ↦ N w / D w) = N * (fun w ↦ (D w)⁻¹) := funext fun _ ↦ div_eq_mul_inv _ _
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    hfn, hdiv.fderiv]
  simp only [add_apply, smul_apply, neg_smul, neg_apply, smul_eq_mul]
  field_simp [hDz]; ring

/-- Exact formula for `∂_z ∂_{\bar z} log (∑_j |a_j(z)|²)`. -/
theorem ddbar_log_sumSqNorm {n : ℕ} {a : Fin n → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j))
    (τ : ℍ) {k : Fin 2 → ℝ} (hz : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k =
      ((((∑ j : Fin n, Complex.normSq (deriv (a j) (toComplexCoord τ k))) *
            sumSqNorm a (toComplexCoord τ k) -
          Complex.normSq (∑ j : Fin n, deriv (a j) (toComplexCoord τ k) *
            star (a j (toComplexCoord τ k)))) /
          (sumSqNorm a (toComplexCoord τ k)) ^ 2 : ℝ) : ℂ) := by
  let z0 := toComplexCoord τ k
  have hS_eq : (fun w : ℂ ↦ (sumSqNorm a w : ℂ)) =
      fun w ↦ ∑ j : Fin n, a j w * star (a j w) := by
    ext w; simp [sumSqNorm_apply, Complex.mul_conj]
  have hS_diffR : Differentiable ℝ (fun w : ℂ ↦ sumSqNorm a w) := by
    rw [show (fun w : ℂ ↦ sumSqNorm a w) = fun w ↦ ∑ j : Fin n, Complex.normSq (a j w) from
      funext fun w ↦ sumSqNorm_apply a w]
    refine Differentiable.fun_sum fun j _ ↦ ?_
    have hjR := (ha j).restrictScalars ℝ
    have heq : (fun w ↦ Complex.normSq (a j w)) =
        fun w ↦ (a j w).re * (a j w).re + (a j w).im * (a j w).im := by
      ext w; simp [Complex.normSq_apply]
    rw [heq]; exact (Complex.reCLM.differentiable.comp hjR |>.fun_mul
      (Complex.reCLM.differentiable.comp hjR)).fun_add
      (Complex.imCLM.differentiable.comp hjR |>.fun_mul (Complex.imCLM.differentiable.comp hjR))
  have hS_conj (w : ℂ) : TauCeti.conjWirtingerDeriv (fun y ↦ (sumSqNorm a y : ℂ)) w 1 =
      ∑ j : Fin n, a j w * star (deriv (a j) w) := by
    rw [hS_eq]
    have hjR (j : Fin n) := (ha j w).restrictScalars ℝ
    have hcjR (j : Fin n) := Complex.conjCLE.differentiableAt.comp w (hjR j)
    have hsum := TauCeti.conjWirtingerDeriv_fun_sum (s := Finset.univ)
      (g := fun j y ↦ a j y * star (a j y)) (fun j _ ↦ (hjR j).mul (hcjR j))
    rw [DFunLike.congr_fun hsum 1]; simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := TauCeti.conjWirtingerDeriv_fun_mul (hjR j) (hcjR j)
    change TauCeti.conjWirtingerDeriv (fun y ↦ a j y * (⇑Complex.conjCLE ∘ a j) y) w 1 = _
    rw [DFunLike.congr_fun hm 1]; simp only [add_apply, smul_apply, smul_eq_mul]
    rw [(ha j w).conjWirtingerDeriv_eq_zero,
      show TauCeti.conjWirtingerDeriv (⇑Complex.conjCLE ∘ a j) w 1 = star (deriv (a j) w) from
        (wirtinger_conj_holo (ha j w)).2]
    simp
  have hS_wir (w : ℂ) : TauCeti.wirtingerDeriv (fun y ↦ (sumSqNorm a y : ℂ)) w 1 =
      ∑ j : Fin n, deriv (a j) w * star (a j w) := by
    rw [hS_eq]
    have hjR (j : Fin n) := (ha j w).restrictScalars ℝ
    have hcjR (j : Fin n) := Complex.conjCLE.differentiableAt.comp w (hjR j)
    have hd := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ ((hjR j).mul (hcjR j)).hasFDerivAt
    have hsum : TauCeti.wirtingerDeriv (fun y ↦ ∑ j : Fin n, a j y * star (a j y)) w 1 =
        ∑ j : Fin n, TauCeti.wirtingerDeriv (fun y ↦ a j y * star (a j y)) w 1 := by
      have hfun : (fun y ↦ ∑ j : Fin n, a j y * star (a j y)) =
          ∑ i ∈ Finset.univ, a i * ⇑Complex.conjCLE ∘ a i := by ext y; simp
      rw [TauCeti.wirtingerDeriv_apply, hfun, hd.fderiv]
      simp only [sum_apply, Finset.mul_sum, smul_eq_mul, ← Finset.sum_sub_distrib,
        TauCeti.wirtingerDeriv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := TauCeti.wirtingerDeriv_smul_apply (hjR j) (hcjR j) 1
    have hw1 : TauCeti.wirtingerDeriv (a j) w 1 = deriv (a j) w := by
      rw [(ha j w).wirtingerDeriv_eq_fderiv]; rfl
    rw [smul_eq_mul, smul_eq_mul,
      show TauCeti.wirtingerDeriv (⇑Complex.conjCLE ∘ a j) w 1 = 0 from
        (wirtinger_conj_holo (ha j w)).1, hw1] at hm
    exact hm.trans (by simp)
  have hlog_bar :
      (dDzBar τ (fun x ↦ (Real.log (sumSqNorm a (toComplexCoord τ x)) : ℂ)) ∘
          (complexCoordEquiv τ).symm) =ᶠ[𝓝 z0]
        fun w ↦ (∑ j : Fin n, a j w * star (deriv (a j) w)) / (sumSqNorm a w : ℂ) := by
    filter_upwards [hS_diffR.continuous.continuousAt.eventually (Ioi_mem_nhds (sumSqNorm_pos hz))]
      with w hw
    have hcomp : ((fun x ↦ (Real.log (sumSqNorm a (toComplexCoord τ x)) : ℂ)) ∘
        (complexCoordEquiv τ).symm) = fun y ↦ (Real.log (sumSqNorm a y) : ℂ) := by
      ext y; simp only [Function.comp_apply, complexCoordEquiv_symm_apply,
        toComplexCoord_fromComplexCoord]
    rw [Function.comp_apply, dDzBar_apply, complexCoordEquiv_symm_apply,
      toComplexCoord_fromComplexCoord, hcomp, TauCeti.conjWirtingerDeriv_apply]
    have hfd : HasFDerivAt (fun y : ℂ ↦ (Real.log (sumSqNorm a y) : ℂ))
        (Complex.ofRealCLM.comp
          ((toSpanSingleton ℝ (sumSqNorm a w)⁻¹).comp (fderiv ℝ (sumSqNorm a) w))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w
        ((Real.hasDerivAt_log hw.ne').hasFDerivAt.comp w (hS_diffR w).hasFDerivAt)
    have hofReal_f (v : ℂ) : ((fderiv ℝ (fun y ↦ sumSqNorm a y) w v : ℝ) : ℂ) =
        fderiv ℝ (fun y ↦ (sumSqNorm a y : ℂ)) w v :=
      (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp w
        (hS_diffR w).hasFDerivAt).fderiv v).symm
    rw [hfd.fderiv]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      toSpanSingleton_apply, smul_eq_mul, Complex.ofReal_mul, hofReal_f, ← hS_conj w,
      TauCeti.conjWirtingerDeriv_apply]
    rw [sumSqNorm_apply]; push_cast; ring
  rw [ddbarCoeff_apply, dDz_apply,
    DFunLike.congr_fun (Filter.EventuallyEq.wirtingerDeriv_eq hlog_bar) 1]
  let N : ℂ → ℂ := fun w ↦ ∑ j : Fin n, a j w * star (deriv (a j) w)
  let D : ℂ → ℂ := fun w ↦ (sumSqNorm a w : ℂ)
  have ha' (j : Fin n) : Differentiable ℂ (deriv (a j)) := (ha j).deriv
  have hN_diffR : DifferentiableAt ℝ N z0 := DifferentiableAt.fun_sum fun j _ ↦
    ((ha j z0).restrictScalars ℝ).mul
      (Complex.conjCLE.differentiableAt.comp z0 ((ha' j z0).restrictScalars ℝ))
  have hD_diffR : DifferentiableAt ℝ D z0 :=
    Complex.ofRealCLM.differentiableAt.comp z0 (hS_diffR z0)
  rw [wirtinger_quotient hN_diffR hD_diffR (Complex.ofReal_ne_zero.mpr (sumSqNorm_pos hz).ne')]
  have hN_wir : TauCeti.wirtingerDeriv N z0 1 =
      ((∑ j : Fin n, Complex.normSq (deriv (a j) z0) : ℝ) : ℂ) := by
    have hd := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      (((ha j z0).restrictScalars ℝ).mul
        (Complex.conjCLE.differentiableAt.comp z0 ((ha' j z0).restrictScalars ℝ))).hasFDerivAt
    have hsum : TauCeti.wirtingerDeriv N z0 1 =
        ∑ j : Fin n, TauCeti.wirtingerDeriv (fun w ↦ a j w * star (deriv (a j) w)) z0 1 := by
      have hfun : N = ∑ i ∈ Finset.univ, a i * ⇑Complex.conjCLE ∘ deriv (a i) := by ext y; simp [N]
      rw [TauCeti.wirtingerDeriv_apply, hfun, hd.fderiv]
      simp only [sum_apply, Finset.mul_sum, smul_eq_mul, ← Finset.sum_sub_distrib,
        TauCeti.wirtingerDeriv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hsum, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := TauCeti.wirtingerDeriv_smul_apply ((ha j z0).restrictScalars ℝ)
      (Complex.conjCLE.differentiableAt.comp z0 ((ha' j z0).restrictScalars ℝ)) 1
    have hw1 : TauCeti.wirtingerDeriv (a j) z0 1 = deriv (a j) z0 := by
      rw [(ha j z0).wirtingerDeriv_eq_fderiv]; rfl
    rw [smul_eq_mul, smul_eq_mul,
      show TauCeti.wirtingerDeriv (⇑Complex.conjCLE ∘ deriv (a j)) z0 1 = 0 from
        (wirtinger_conj_holo (ha' j z0)).1, hw1] at hm
    exact hm.trans (by rw [mul_zero, zero_add]; exact Complex.mul_conj _)
  have hconj_sum :
      (∑ j : Fin n, a j z0 * star (deriv (a j) z0)) *
          (∑ j : Fin n, deriv (a j) z0 * star (a j z0)) =
        (Complex.normSq (∑ j : Fin n, deriv (a j) z0 * star (a j z0)) : ℂ) := by
    have hst : star (∑ j : Fin n, deriv (a j) z0 * star (a j z0)) =
        ∑ j : Fin n, a j z0 * star (deriv (a j) z0) := by simp [star_sum, star_mul]
    rw [← hst, mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hN_wir]; dsimp only [N, D]; rw [hS_wir z0, hconj_sum]; push_cast; ring

/-- Nonnegativity of `pullbackFSSymp12` by Lagrange's identity. -/
theorem pullbackFSSymp12_nonneg {n : ℕ} {a : Fin n → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j))
    (τ : ℍ) {k : Fin 2 → ℝ} (hz : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    0 ≤ pullbackFSSymp12 a τ k := by
  rw [pullbackFSSymp12_apply, ddbar_log_sumSqNorm ha τ hz]; simp only [Complex.ofReal_re]
  refine mul_nonneg τ.im_pos.le (div_nonneg ?_ (sq_nonneg _))
  set u := fun j : Fin n ↦ deriv (a j) (toComplexCoord τ k)
  set v := fun j : Fin n ↦ a j (toComplexCoord τ k)
  have hsq (w : ℂ) : (Complex.normSq w : ℂ) = w * star w := by
    rw [Complex.star_def, Complex.mul_conj]
  have hsum4 (f g h k' : Fin n → ℂ) :
      (∑ x : Fin n, ∑ y : Fin n, f x * g y * (h x * k' y)) =
        (∑ x : Fin n, f x * h x) * (∑ y : Fin n, g y * k' y) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hc : (∑ i : Fin n, ∑ j : Fin n, (Complex.normSq (u i * v j - u j * v i) : ℂ)) =
      2 * (((∑ j : Fin n, (Complex.normSq (u j) : ℂ)) * (∑ j : Fin n, (Complex.normSq (v j) : ℂ))) -
        (Complex.normSq (∑ j : Fin n, u j * star (v j)) : ℂ)) := by
    simp_rw [hsq, star_sub, star_mul, star_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin n, ∑ y : Fin n, u x * v y * (star (v y) * star (u x))) =
        (∑ x : Fin n, u x * star (u x)) * (∑ y : Fin n, v y * star (v y)) := by
      simpa [mul_comm] using hsum4 u v (fun x ↦ star (u x)) (fun y ↦ star (v y))
    have h2 : (∑ x : Fin n, ∑ y : Fin n, u y * v x * (star (v x) * star (u y))) =
        (∑ x : Fin n, u x * star (u x)) * (∑ y : Fin n, v y * star (v y)) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : (∑ x : Fin n, ∑ y : Fin n, u x * v y * (star (v x) * star (u y))) =
        (∑ x : Fin n, u x * star (v x)) * (∑ y : Fin n, v y * star (u y)) :=
      hsum4 u v (fun x ↦ star (v x)) (fun y ↦ star (u y))
    have h4 : (∑ x : Fin n, ∑ y : Fin n, u y * v x * (star (v y) * star (u x))) =
        (∑ x : Fin n, u x * star (v x)) * (∑ y : Fin n, v y * star (u y)) := by
      rw [Finset.sum_comm]; exact h3
    rw [h1, h2, h3, h4]; simp only [star_mul, star_star]; ring
  have hlag : 2 * ((∑ j : Fin n, Complex.normSq (u j)) * (∑ j : Fin n, Complex.normSq (v j)) -
        Complex.normSq (∑ j : Fin n, u j * star (v j))) =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (u i * v j - u j * v i) := by
    simpa [sumSqNorm_apply] using (congr_arg Complex.re hc).symm
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (u i * v j - u j * v i) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [sumSqNorm_apply]; linarith

private lemma contMDiff_holoProjC {d : ℕ} {a : Fin (d + 1) → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
      (fun z ↦ Projectivization.mk ℂ (fun j ↦ a j z) (ha_nz z)) := by
  intro z₀
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ha_nz z₀)
  let U : Set ℂ := {z | a i z ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (ha i).continuous
  let q : ℂ → Fin d → ℂ := fun z j ↦ a (i.succAbove j) z / a i z
  have hq_diff : DifferentiableOn ℂ q U := fun z hz ↦ differentiableWithinAt_pi.mpr fun j ↦
    ((ha (i.succAbove j) z).differentiableWithinAt).div ((ha i z).differentiableWithinAt) hz
  have hcomp : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
      (fun z ↦ (affineChart (K := ℂ) i).symm (q z)) U :=
    (Projectivization.contMDiff_affineChart_symm i ∞).comp_contMDiffOn
      ((hq_diff.contDiffOn hU).contMDiffOn)
  refine (hcomp.congr fun z hz ↦ ?_).contMDiffAt (hU.mem_nhds hi)
  rw [affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
  refine ⟨a i z, ?_⟩
  ext m; by_cases hm : m = i
  · subst hm; simp [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    have hai : a i z ≠ 0 := hz
    simp [Fin.insertNth_apply_succAbove, q, mul_div_cancel₀ _ hai]

private lemma contMDiff_holoProjC_real {d : ℕ} {a : Fin (d + 1) → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun z ↦ Projectivization.mk ℂ (fun j ↦ a j z) (ha_nz z)) := by
  intro z₀
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ha_nz z₀)
  let U : Set ℂ := {z | a i z ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (ha i).continuous
  let q : ℂ → Fin d → ℂ := fun z j ↦ a (i.succAbove j) z / a i z
  have hq_diff : DifferentiableOn ℂ q U := fun z hz ↦ differentiableWithinAt_pi.mpr fun j ↦
    ((ha (i.succAbove j) z).differentiableWithinAt).div ((ha i z).differentiableWithinAt) hz
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun z ↦ (affineChart (K := ℂ) i).symm (q z)) U :=
    (TauCeti.contMDiff_affineChart_symm_real i ∞).comp_contMDiffOn
      (((hq_diff.contDiffOn hU).restrict_scalars ℝ).contMDiffOn)
  refine (hcomp.congr fun z hz ↦ ?_).contMDiffAt (hU.mem_nhds hi)
  rw [affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
  refine ⟨a i z, ?_⟩
  ext m; by_cases hm : m = i
  · subst hm; simp [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    have hai : a i z ≠ 0 := hz
    simp [Fin.insertNth_apply_succAbove, q, mul_div_cancel₀ _ hai]

theorem contMDiff_holoProjMap {d : ℕ} {a : Fin (d + 1) → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j))
    (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) (τ : ℍ) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (holoProjMap a ha_nz τ) := by
  have hcomp : holoProjMap a ha_nz τ =
      (fun z ↦ Projectivization.mk ℂ (fun j ↦ a j z) (ha_nz z)) ∘ complexCoordEquiv τ := by
    ext k; simp [holoProjMap_apply]
  rw [hcomp]
  exact (contMDiff_holoProjC_real ha ha_nz).comp (complexCoordEquiv τ).contDiff.contMDiff

private lemma fsHerm_quotient_eq {d : ℕ} (i : Fin (d + 1)) (u v : Fin (d + 1) → ℂ) (hv : v i ≠ 0) :
    let q : Fin d → ℂ := fun j ↦ v (i.succAbove j) / v i
    let dq : Fin d → ℂ := fun j ↦ (u (i.succAbove j) * v i - v (i.succAbove j) * u i) / v i ^ 2
    let S : ℝ := ∑ m : Fin (d + 1), Complex.normSq (v m)
    (TauCeti.fsHerm q dq dq : ℂ) =
      2 * (((∑ m : Fin (d + 1), Complex.normSq (u m)) * S -
          Complex.normSq (∑ m : Fin (d + 1), u m * star (v m))) / S ^ 2 : ℝ) := by
  intro q dq S
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hv⟩
  have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hna : (Complex.normSq (v i) : ℂ) = v i * star (v i) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hna0 : (Complex.normSq (v i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hv).ne'
  have hfsR2 : (TauCeti.fsR2 q : ℂ) = (S : ℂ) / (Complex.normSq (v i) : ℂ) := by
    rw [TauCeti.fsR2_def, show S = ∑ m, Complex.normSq (v m) from rfl,
      Fin.sum_univ_succAbove (fun m ↦ Complex.normSq (v m)) i]
    simp only [q, div_eq_mul_inv, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul,
      Complex.normSq_inv, ← Finset.sum_mul]
    push_cast; field_simp [hna0]
  let c := u i / v i
  let w : Fin (d + 1) → ℂ := fun m ↦ u m - c * v m
  have hwi : w i = 0 := by simp [w, c, div_mul_cancel₀ _ hv]
  have hdq_w (j : Fin d) : dq j = w (i.succAbove j) / v i := by
    simp only [dq, w, c]; field_simp [hv]
  have hinn1 : TauCeti.fsHinner dq dq =
      (∑ m : Fin (d + 1), (Complex.normSq (w m) : ℂ)) / (Complex.normSq (v i) : ℂ) := by
    rw [TauCeti.fsHinner_self_eq_sum_norm_sq, Complex.ofReal_sum,
      Fin.sum_univ_succAbove (fun m ↦ (Complex.normSq (w m) : ℂ)) i, hwi, Complex.normSq_zero,
      Complex.ofReal_zero, zero_add]
    simp_rw [hdq_w, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.ofReal_div,
      ← Finset.sum_div]
  have hinn2 : TauCeti.fsHinner dq q =
      (∑ m : Fin (d + 1), w m * star (v m)) / (Complex.normSq (v i) : ℂ) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_succAbove (fun m ↦ w m * star (v m)) i, hwi, zero_mul,
      zero_add]
    have ht (j : Fin d) : dq j * star (q j) =
        (w (i.succAbove j) * star (v (i.succAbove j))) / (Complex.normSq (v i) : ℂ) := by
      rw [hdq_w]; dsimp only [q]
      rw [star_div₀, div_mul_div_comm, hna, mul_comm (v i) (star (v i))]
    have hsum_eq : ∑ j : Fin d, dq j * (starRingEnd ℂ) (q j) =
        ∑ j : Fin d, (w (i.succAbove j) * star (v (i.succAbove j))) / (Complex.normSq (v i) : ℂ) :=
      Finset.sum_congr rfl fun j _ ↦ ht j
    rw [hsum_eq, ← Finset.sum_div]
  have hinn3 : TauCeti.fsHinner q dq = star (TauCeti.fsHinner dq q) := by
    simpa using (TauCeti.conj_fsHinner dq q).symm
  have hsq' (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hS_c : (S : ℂ) = ∑ m : Fin (d + 1), v m * star (v m) := by simp [S, Complex.mul_conj]
  have hw_s1 : (∑ m : Fin (d + 1), (Complex.normSq (w m) : ℂ)) =
      (∑ m : Fin (d + 1), u m * star (u m)) - c * (∑ m : Fin (d + 1), v m * star (u m)) -
        star c * (∑ m : Fin (d + 1), u m * star (v m)) + c * star c * (S : ℂ) := by
    simp only [w, ← hsq', star_sub, star_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have hs1 : ∑ x : Fin (d + 1), c * v x * star (u x) = c * ∑ x, v x * star (u x) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hs2 : ∑ x : Fin (d + 1), u x * (star (v x) * star c) =
        star c * ∑ x, u x * star (v x) := by
      have hterm (x : Fin (d + 1)) : u x * (star (v x) * star c) = star c * (u x * star (v x)) := by
        ring
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum]
    have hs3 : ∑ x : Fin (d + 1), c * v x * (star (v x) * star c) = c * star c * (S : ℂ) := by
      have hterm (x : Fin (d + 1)) :
          c * v x * (star (v x) * star c) = (c * star c) * (v x * star (v x)) := by ring
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum, hS_c]
    rw [hs1, hs2, hs3]; ring
  have hw_s2 : ∑ m : Fin (d + 1), w m * star (v m) =
      (∑ m : Fin (d + 1), u m * star (v m)) - c * (S : ℂ) := by
    simp only [w, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hS_c]
  have hvu : ∑ m : Fin (d + 1), v m * star (u m) = star (∑ m : Fin (d + 1), u m * star (v m)) := by
    simp [star_sum, star_mul]
  have hinv_alg :
      (∑ m : Fin (d + 1), (Complex.normSq (w m) : ℂ)) * (S : ℂ) -
          (∑ m : Fin (d + 1), w m * star (v m)) * star (∑ m : Fin (d + 1), w m * star (v m)) =
        (∑ m : Fin (d + 1), (Complex.normSq (u m) : ℂ)) * (S : ℂ) -
          (Complex.normSq (∑ m : Fin (d + 1), u m * star (v m)) : ℂ) := by
    rw [hw_s1, hw_s2, hvu, hsq', ← hsq' (∑ m, u m * star (v m))]
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, ← hsq']; ring
  rw [TauCeti.fsHerm_def, hfsR2, hinn1, hinn3, hinn2]
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  calc 2 * ((∑ m, (Complex.normSq (w m) : ℂ)) / (Complex.normSq (v i) : ℂ) /
          ((S : ℂ) / (Complex.normSq (v i) : ℂ)) -
        ((∑ m, w m * star (v m)) / (Complex.normSq (v i) : ℂ) *
          (star (∑ m, w m * star (v m)) / (Complex.normSq (v i) : ℂ))) /
          ((S : ℂ) / (Complex.normSq (v i) : ℂ)) ^ 2)
      = 2 * (((∑ m, (Complex.normSq (w m) : ℂ)) * (S : ℂ) -
          (∑ m, w m * star (v m)) * star (∑ m, w m * star (v m))) / (S : ℂ) ^ 2) := by
        field_simp [hS0, hna0]
    _ = _ := by rw [hinv_alg]; push_cast; rfl

/-- Pullback of `TauCeti.fubiniStudyKahlerForm d` along `holoProjMap` equals `2 * pullbackFSSymp12`,
and pullback of `TauCeti.fubiniStudyMetric d` equals `2 * pullbackFSMetric`. -/
theorem mpullback_fubiniStudy_holoProjMap {d : ℕ} {a : Fin (d + 1) → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    (TauCeti.SmoothForm.mpullback (holoProjMap a ha_nz τ) (contMDiff_holoProjMap ha ha_nz τ)
        (TauCeti.fubiniStudyKahlerForm d)).eval₂ k
        (Pi.single 0 1 : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k)
        (Pi.single 1 1 : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) = 2 * pullbackFSSymp12 a τ k ∧
      ∀ u v : Fin 2 → ℝ,
        (TauCeti.fubiniStudyMetric d).inner (holoProjMap a ha_nz τ k)
            (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k
              (u : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k))
            (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k
              (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k)) =
          2 * ∑ i : Fin 2, ∑ j : Fin 2, pullbackFSMetric a τ k i j * u i * v j := by
  let z0 := toComplexCoord τ k
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ha_nz z0)
  let qC : ℂ → Fin d → ℂ := fun z j ↦ a (i.succAbove j) z / a i z
  let q : (Fin 2 → ℝ) → Fin d → ℂ := fun x ↦ qC (complexCoordEquiv τ x)
  have hU : IsOpen {z : ℂ | a i z ≠ 0} := isOpen_ne.preimage (ha i).continuous
  have hqC_diff : DifferentiableOn ℂ qC {z | a i z ≠ 0} := fun z hz ↦
    differentiableWithinAt_pi.mpr fun j ↦
      ((ha (i.succAbove j) z).differentiableWithinAt).div ((ha i z).differentiableWithinAt) hz
  have hq_eq : q = qC ∘ complexCoordEquiv τ := rfl
  have hzk : complexCoordEquiv τ k = z0 := complexCoordEquiv_apply τ k
  have hq_sm : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ q k := by
    rw [hq_eq]
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ qC (complexCoordEquiv τ k) := by
      rw [hzk]
      exact (((hqC_diff.contDiffOn hU).restrict_scalars ℝ).contDiffAt (hU.mem_nhds hi)).contMDiffAt
    exact h1.comp k (complexCoordEquiv τ).contDiff.contDiffAt.contMDiffAt
  have hchart_at : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (affineChart (K := ℂ) i).symm (q k) :=
    (TauCeti.contMDiff_affineChart_symm_real i ∞).contMDiffAt
  have hloc : holoProjMap a ha_nz τ =ᶠ[𝓝 k] (affineChart (K := ℂ) i).symm ∘ q := by
    have hcont : ContinuousAt (fun x ↦ a i (complexCoordEquiv τ x)) k :=
      (ha i).continuous.continuousAt.comp (complexCoordEquiv τ).continuous.continuousAt
    have hik : a i (complexCoordEquiv τ k) ≠ 0 := by simpa [z0] using hi
    filter_upwards [hcont.eventually_ne hik] with x hx
    rw [Function.comp_apply, holoProjMap_apply, affineChart_symm_apply,
      Projectivization.mk_eq_mk_iff']
    refine ⟨a i (toComplexCoord τ x), ?_⟩
    ext m; by_cases hm : m = i
    · subst hm; simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      have haix : a i (toComplexCoord τ x) ≠ 0 := by simpa using hx
      rw [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
      simp only [q, qC, complexCoordEquiv_apply, mul_div_cancel₀ _ haix]
  have hcomp_mf :
      HasMFDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k
        ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (affineChart (K := ℂ) i).symm (q k)).comp
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) q k)) :=
    ((hchart_at.mdifferentiableAt (by simp)).hasMFDerivAt.comp k
      (hq_sm.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hloc
  let v0 : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k := Pi.single 0 1
  let v1 : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k := Pi.single 1 1
  have hω : (TauCeti.SmoothForm.mpullback (holoProjMap a ha_nz τ) (contMDiff_holoProjMap ha ha_nz τ)
      (TauCeti.fubiniStudyKahlerForm d)).eval₂ k v0 v1 = 2 * pullbackFSSymp12 a τ k := by
    have hfk : holoProjMap a ha_nz τ k = (affineChart (K := ℂ) i).symm (q k) := hloc.eq_of_nhds
    have hp := TauCeti.mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂ i (q k)
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) q k v0)
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) q k v1)
    rw [TauCeti.SmoothForm.eval₂_mpullback] at hp
    have heq_f : TauCeti.SmoothBundleForm.eval₂ (TauCeti.fubiniStudyKahlerForm d)
        (holoProjMap a ha_nz τ k)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k v0)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k v1) =
        -(TauCeti.fsHerm (q k)
          (fderiv ℝ q k (Pi.single 0 1)) (fderiv ℝ q k (Pi.single 1 1))).im := by
      have hm := hcomp_mf.mfderiv
      generalize hy : holoProjMap a ha_nz τ k = y at hfk hm ⊢
      generalize hdf : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k = df
        at hm ⊢
      subst hfk
      subst hm
      simp only [ContinuousLinearMap.comp_apply]
      have hv0 : (NormedSpace.fromTangentSpace (q k))
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) q k v0) = fderiv ℝ q k (Pi.single 0 1) := by
        rw [mfderiv_eq_fderiv]; rfl
      have hv1 : (NormedSpace.fromTangentSpace (q k))
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) q k v1) = fderiv ℝ q k (Pi.single 1 1) := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [hv0, hv1] at hp
      exact hp
    rw [TauCeti.SmoothForm.eval₂_mpullback, heq_f]
    have hqC_at : DifferentiableAt ℂ qC z0 := hqC_diff.differentiableAt (hU.mem_nhds hi)
    have hqC_at' : DifferentiableAt ℂ qC (complexCoordEquiv τ k) := hzk.symm ▸ hqC_at
    have hq_fd0 : fderiv ℝ q k (Pi.single 0 1) = deriv qC z0 := by
      have hcp := ((hqC_at'.hasFDerivAt.restrictScalars ℝ).comp k
        (complexCoordEquiv τ).toContinuousLinearMap.hasFDerivAt).fderiv
      change fderiv ℝ (qC ∘ complexCoordEquiv τ) k (Pi.single 0 1) = _
      rw [hcp]; simp [toComplexCoord_apply, z0]
    have hq_fd1 : fderiv ℝ q k (Pi.single 1 1) = (τ : ℂ) • deriv qC z0 := by
      have hcp := ((hqC_at'.hasFDerivAt.restrictScalars ℝ).comp k
        (complexCoordEquiv τ).toContinuousLinearMap.hasFDerivAt).fderiv
      change fderiv ℝ (qC ∘ complexCoordEquiv τ) k (Pi.single 1 1) = _
      rw [hcp]
      simp only [ContinuousLinearMap.comp_apply, coe_restrictScalars',
        ContinuousLinearEquiv.coe_coe, complexCoordEquiv_apply, toComplexCoord_apply,
        Pi.single_apply, Fin.isValue, ↓reduceIte, Complex.ofReal_one, mul_one]
      simp [toComplexCoord_apply, z0]
    rw [hq_fd0, hq_fd1, TauCeti.fsHerm_smul_right]
    have him_h :
        -((starRingEnd ℂ) (τ : ℂ) * TauCeti.fsHerm (q k) (deriv qC z0) (deriv qC z0)).im =
          τ.im * (TauCeti.fsHerm (q k) (deriv qC z0) (deriv qC z0)).re := by
      have hre_self : (TauCeti.fsHerm (q k) (deriv qC z0) (deriv qC z0)).im = 0 := by
        have hcim := congr_arg Complex.im
          (TauCeti.conj_fsHerm (q k) (deriv qC z0) (deriv qC z0))
        simp only [Complex.conj_im] at hcim
        linarith
      simp [Complex.mul_im, hre_self, UpperHalfPlane.coe_im]
    rw [him_h, pullbackFSSymp12_apply, ddbar_log_sumSqNorm ha τ ⟨i, hi⟩]
    simp only [Complex.ofReal_re]
    have hq_deriv : deriv qC z0 =
        fun j : Fin d ↦ (deriv (a (i.succAbove j)) z0 * a i z0 -
          a (i.succAbove j) z0 * deriv (a i) z0) / (a i z0) ^ 2 := by
      ext j
      have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt.comp
        z0 hqC_at.hasFDerivAt
      rw [show deriv qC z0 j = deriv (fun z ↦ qC z j) z0 from
        (DFunLike.congr_fun hp.fderiv 1).symm]
      exact ((ha (i.succAbove j) z0).hasDerivAt.div (ha i z0).hasDerivAt hi).deriv
    have hre := congr_arg Complex.re
      (hq_deriv ▸ fsHerm_quotient_eq i (fun m ↦ deriv (a m) z0) (fun m ↦ a m z0) hi)
    have hqk : q k = qC z0 := by dsimp only [q]; rw [hzk]
    have hre2 :
        ((2 : ℂ) * (((∑ m : Fin (d + 1), Complex.normSq (deriv (a m) z0)) *
              (∑ m : Fin (d + 1), Complex.normSq (a m z0)) -
            Complex.normSq (∑ m : Fin (d + 1), deriv (a m) z0 * star (a m z0))) /
            (∑ m : Fin (d + 1), Complex.normSq (a m z0)) ^ 2 : ℝ)).re =
          2 * (((∑ m : Fin (d + 1), Complex.normSq (deriv (a m) z0)) *
              (∑ m : Fin (d + 1), Complex.normSq (a m z0)) -
            Complex.normSq (∑ m : Fin (d + 1), deriv (a m) z0 * star (a m z0))) /
            (∑ m : Fin (d + 1), Complex.normSq (a m z0)) ^ 2) := by norm_cast
    have hre' : τ.im * (TauCeti.fsHerm (q k) (deriv qC z0) (deriv qC z0)).re =
        τ.im * (2 * (((∑ m : Fin (d + 1), Complex.normSq (deriv (a m) z0)) *
              sumSqNorm a z0 -
            Complex.normSq (∑ m : Fin (d + 1), deriv (a m) z0 * star (a m z0))) /
            (sumSqNorm a z0) ^ 2)) := by
      rw [hqk, sumSqNorm_apply]
      simpa only [qC, hre2] using congr_arg (τ.im * ·) hre
    rw [hre']; ring
  refine ⟨hω, fun u v ↦ ?_⟩
  let fC : ℂ → ℙ ℂ (Fin (d + 1) → ℂ) := fun z ↦ Projectivization.mk ℂ (fun j ↦ a j z) (ha_nz z)
  have hfC_sm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ fC := contMDiff_holoProjC ha ha_nz
  have hps := (TauCeti.isPseudoholomorphic_iff.mp
    (TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hfC_sm.mdifferentiable (by simp)))) z0
  have hf_comp : holoProjMap a ha_nz τ = fC ∘ complexCoordEquiv τ := by
    ext x; simp [holoProjMap_apply, fC]
  have htc : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ) ∞ (complexCoordEquiv τ) k :=
    (complexCoordEquiv τ).contDiff.contDiffAt.contMDiffAt
  have hfC_r : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ fC (complexCoordEquiv τ k) :=
    (contMDiff_holoProjC_real ha ha_nz).contMDiffAt
  have hchain (y : Fin 2 → ℝ) :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k
          (y : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) fC z0
          (toComplexCoord τ y : TangentSpace 𝓘(ℝ, ℂ) z0) := by
    let ty : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k := y
    have hm := mfderiv_comp k (hfC_r.mdifferentiableAt (by simp)) (htc.mdifferentiableAt (by simp))
    rw [← hf_comp] at hm
    have hmy :
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k ty =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) fC (complexCoordEquiv τ k)
            (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ) (complexCoordEquiv τ) k ty) :=
      DFunLike.congr_fun hm ty
    have hto : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ) (complexCoordEquiv τ) k ty =
        (toComplexCoord τ y : TangentSpace 𝓘(ℝ, ℂ) (complexCoordEquiv τ k)) := by
      have hfd := ((complexCoordEquiv τ).toContinuousLinearMap.hasFDerivAt (x := k)).fderiv
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (complexCoordEquiv τ).toContinuousLinearMap k y = toComplexCoord τ y
      rw [hfd]; exact complexCoordEquiv_apply τ y
    have hmy' :
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k ty =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) fC (complexCoordEquiv τ k)
            (toComplexCoord τ y : TangentSpace 𝓘(ℝ, ℂ) (complexCoordEquiv τ k)) :=
      hmy.trans (congr_arg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) fC (complexCoordEquiv τ k)) hto)
    refine hmy'.trans ?_
    have hzk' := hzk
    generalize hpt : complexCoordEquiv τ k = pt at hzk' ⊢
    subst hzk'; rfl
  let w := flatComplexStruct τ *ᵥ v
  let tu : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k := u
  let tw : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k := w
  have hJ_df :
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
          (ℙ ℂ (Fin (d + 1) → ℂ))).toEndomorphism (holoProjMap a ha_nz τ k)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k
          (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k)) =
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k tw := by
    have hfk_eq : holoProjMap a ha_nz τ k = fC z0 := by
      rw [hf_comp, Function.comp_apply, hzk]
    rw [hchain v, hchain w, show w = flatComplexStruct τ *ᵥ v from rfl,
      (flatComplexStruct_char τ (flatComplexStruct τ)).mpr rfl v, hfk_eq]
    have hcomm := hps.mfderiv_apply_commute (toComplexCoord τ v : TangentSpace 𝓘(ℝ, ℂ) z0)
    have hcm := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) z0
      (toComplexCoord τ v : TangentSpace 𝓘(ℝ, ℂ) z0)
    dsimp only at hcomm hcm
    rw [← hcomm, hcm]; rfl
  rw [TauCeti.fubiniStudyMetric_def,
    (TauCeti.isKahler_fubiniStudyKahlerForm d).toContMDiffRiemannianMetric_inner]
  dsimp only
  change (TauCeti.SmoothBundleForm.eval₂ (TauCeti.fubiniStudyKahlerForm d)
      (holoProjMap a ha_nz τ k)
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k tu)
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
          (ℙ ℂ (Fin (d + 1) → ℂ))).toEndomorphism (holoProjMap a ha_nz τ k)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin d → ℂ) (holoProjMap a ha_nz τ) k
          (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k)))) = _
  rw [hJ_df, ← TauCeti.SmoothForm.eval₂_mpullback (holoProjMap a ha_nz τ)
    (contMDiff_holoProjMap ha ha_nz τ) (TauCeti.fubiniStudyKahlerForm d) k tu tw]
  let ψ := TauCeti.SmoothForm.mpullback (holoProjMap a ha_nz τ)
    (contMDiff_holoProjMap ha ha_nz τ) (TauCeti.fubiniStudyKahlerForm d)
  have decomp (y : Fin 2 → ℝ) : (y : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) = y 0 • v0 + y 1 • v1 := by
    change y = y 0 • (Pi.single 0 1 : Fin 2 → ℝ) + y 1 • (Pi.single 1 1 : Fin 2 → ℝ)
    ext m; fin_cases m <;> simp
  have halt : ψ.eval₂ k tu tw = (u 0 * w 1 - u 1 * w 0) * ψ.eval₂ k v0 v1 := by
    change ψ.eval₂ k (u : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) (w : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) = _
    conv_lhs => rw [decomp u, decomp w]
    simp only [TauCeti.SmoothBundleForm.eval₂_apply]
    have hupd0 (a b x : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) :
        Function.update ![a, b] 0 x = ![x, b] := by
      ext m; fin_cases m <;> rfl
    have hupd1 (a b y : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) :
        Function.update ![a, b] 1 y = ![a, y] := by
      ext m; fin_cases m <;> rfl
    have hadd0 (a₁ a₂ b : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) :
        ψ.1 k ![a₁ + a₂, b] = ψ.1 k ![a₁, b] + ψ.1 k ![a₂, b] := by
      rw [← hupd0 a₁ b, (ψ.1 k).map_update_add, hupd0, hupd0]
    have hsmul0 (c : ℝ) (a b : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) :
        ψ.1 k ![c • a, b] = c * ψ.1 k ![a, b] := by
      rw [← hupd0 a b, (ψ.1 k).map_update_smul, hupd0, smul_eq_mul]
    have hadd1 (a b₁ b₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) :
        ψ.1 k ![a, b₁ + b₂] = ψ.1 k ![a, b₁] + ψ.1 k ![a, b₂] := by
      rw [← hupd1 a b₁, (ψ.1 k).map_update_add, hupd1, hupd1]
    have hsmul1 (c : ℝ) (a b : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) k) :
        ψ.1 k ![a, c • b] = c * ψ.1 k ![a, b] := by
      rw [← hupd1 a b, (ψ.1 k).map_update_smul, hupd1, smul_eq_mul]
    have h00 : ψ.1 k ![v0, v0] = 0 := (ψ.1 k).map_eq_zero_of_eq ![v0, v0]
      (by simp) (by decide : (0 : Fin 2) ≠ 1)
    have h11 : ψ.1 k ![v1, v1] = 0 := (ψ.1 k).map_eq_zero_of_eq ![v1, v1]
      (by simp) (by decide : (0 : Fin 2) ≠ 1)
    have h10 : ψ.1 k ![v1, v0] = -(ψ.1 k ![v0, v1]) := by
      have hdiag : ψ.1 k ![v0 + v1, v0 + v1] = 0 := (ψ.1 k).map_eq_zero_of_eq ![v0 + v1, v0 + v1]
        (by simp) (by decide : (0 : Fin 2) ≠ 1)
      rw [hadd0, hadd1, hadd1, h00, h11] at hdiag
      linarith
    rw [hadd0, hsmul0, hsmul0, hadd1, hsmul1, hsmul1, hadd1, hsmul1, hsmul1, h00, h11, h10]
    ring
  rw [halt, hω]
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  have hdet : u 0 * w 1 - u 1 * w 0 = (1 / τ.im) *
      (u 0 * v 0 + τ.re * u 0 * v 1 + τ.re * u 1 * v 0 + Complex.normSq τ * u 1 * v 1) := by
    simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, flatComplexStruct_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [him]; ring
  rw [hdet]; simp only [Fin.sum_univ_two, pullbackFSMetric_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, pullbackFSSymp12_apply]
  field_simp [him]; ring

/-- **Bergman Kernel Curvature Identity** (Eqs. `390–392`):
`p ω₁₂ - (f^* ω_FS)₁₂ = (-(i/2) ∂∂̄ log B)₁₂` for any `C²` positive fiber metric `h`. -/
theorem bergman_curvature_identity {n : ℕ} {h : (Fin 2 → ℝ) → ℝ} (p : ℕ)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j)) (τ : ℍ) {k : Fin 2 → ℝ}
    (hh_sm : ContDiffAt ℝ 2 h k) (hh_pos : 0 < h k)
    (hz : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    let ωh := -τ.im * (ddbarCoeff τ (fun x ↦ Real.log (h x)) k).re
    (p : ℝ) * ωh - pullbackFSSymp12 a τ k =
      -τ.im * (ddbarCoeff τ (fun x ↦ Real.log (bergmanDiag h p a τ x)) k).re := by
  dsimp only
  have hS_sm : ContDiffAt ℝ 2 (fun x ↦ sumSqNorm a (toComplexCoord τ x)) k := by
    have haR (j : Fin n) : ContDiff ℝ 2 (fun x ↦ a j (complexCoordEquiv τ x)) :=
      ((ha j).contDiff.restrict_scalars ℝ).comp (complexCoordEquiv τ).contDiff
    have hnorm (j : Fin n) : ContDiff ℝ 2 (fun x ↦ Complex.normSq (a j (toComplexCoord τ x))) := by
      have hre := Complex.reCLM.contDiff.comp (haR j)
      have him := Complex.imCLM.contDiff.comp (haR j)
      have heq : (fun x ↦ Complex.normSq (a j (toComplexCoord τ x))) =
          fun x ↦ (a j (toComplexCoord τ x)).re * (a j (toComplexCoord τ x)).re +
            (a j (toComplexCoord τ x)).im * (a j (toComplexCoord τ x)).im := by
        ext x; simp [Complex.normSq_apply]
      rw [heq]; simpa using (hre.mul hre).add (him.mul him)
    have hsum_eq : (fun x ↦ sumSqNorm a (toComplexCoord τ x)) =
        fun x ↦ ∑ j : Fin n, Complex.normSq (a j (toComplexCoord τ x)) :=
      funext fun x ↦ sumSqNorm_apply a (toComplexCoord τ x)
    rw [hsum_eq]
    exact (ContDiff.sum fun j _ ↦ hnorm j).contDiffAt
  have hlog : ddbarCoeff τ (fun x ↦ Real.log (bergmanDiag h p a τ x)) k =
      (p : ℂ) * ddbarCoeff τ (fun x ↦ Real.log (h x)) k +
        ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k := by
    rw [show (fun x ↦ Real.log (bergmanDiag h p a τ x)) =
        fun x ↦ Real.log ((h x) ^ p * sumSqNorm a (toComplexCoord τ x)) by
      ext x; simp [bergmanDiag_apply]]
    rw [ddbarCoeff_log_mul τ (hh_sm.pow p) hS_sm (pow_pos hh_pos p) (sumSqNorm_pos hz),
      ddbarCoeff_log_pow τ p hh_sm hh_pos]
  rw [hlog, pullbackFSSymp12_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero]
  ring

theorem bergman_curvature_identity_hStar (C : ℝ) (p : ℕ) {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (τ : ℍ) {k : Fin 2 → ℝ}
    (hz : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    (p : ℝ) * flatSymplectic12 C - pullbackFSSymp12 a τ k =
      -τ.im * (ddbarCoeff τ (fun x ↦ Real.log (bergmanDiag (hStar C τ) p a τ x)) k).re := by
  have hh_sm : ContDiffAt ℝ 2 (hStar C τ) k := by
    have hcont : ContDiff ℝ 2 (hStar C τ) := by
      have heq : hStar C τ = fun x ↦ Real.exp (-(C / (2 * Real.pi)) * τ.im * (x 1) ^ 2) := by
        ext x; simp [hStar_apply]
      rw [heq]; exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2)).exp
    exact hcont.contDiffAt
  have hid := bergman_curvature_identity p ha τ hh_sm (hStar_pos C τ k) hz
  rwa [(ddbarCoeff_log_hStar_and_curvature C τ k).2.1] at hid

/-- Unitary invariance of `sumSqNorm`, `bergmanDiag`, `pullbackFSSymp12`, and `pullbackFSMetric`. -/
theorem bergmanDiag_unitary_invariant {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (h : (Fin 2 → ℝ) → ℝ) (p : ℕ)
    (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) :
    sumSqNorm (fun j z ↦ ∑ l : Fin n, U j l * a l z) (toComplexCoord τ k) =
        sumSqNorm a (toComplexCoord τ k) ∧
      bergmanDiag h p (fun j z ↦ ∑ l : Fin n, U j l * a l z) τ k = bergmanDiag h p a τ k ∧
      pullbackFSSymp12 (fun j z ↦ ∑ l : Fin n, U j l * a l z) τ k = pullbackFSSymp12 a τ k ∧
      pullbackFSMetric (fun j z ↦ ∑ l : Fin n, U j l * a l z) τ k = pullbackFSMetric a τ k := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hsum (z : ℂ) : sumSqNorm (fun j w ↦ ∑ l : Fin n, U j l * a l w) z = sumSqNorm a z := by
    let v : Fin n → ℂ := fun l ↦ a l z
    have hc : (sumSqNorm (fun j w ↦ ∑ l : Fin n, U j l * a l w) z : ℂ) =
        (sumSqNorm a z : ℂ) := by
      have h1 : (sumSqNorm (fun j w ↦ ∑ l : Fin n, U j l * a l w) z : ℂ) =
          star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by
        simp only [sumSqNorm_apply, Complex.ofReal_sum, dotProduct, Matrix.mulVec, Pi.star_apply, v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.mul_conj, Complex.star_def, mul_comm]
      have h2 : (sumSqNorm a z : ℂ) = star v ⬝ᵥ v := by
        simp only [sumSqNorm_apply, Complex.ofReal_sum, dotProduct, Pi.star_apply, v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.mul_conj, Complex.star_def, mul_comm]
      rw [h1, h2]
      calc star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
          = (star v ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) :=
          (Matrix.dotProduct_mulVec (star v) Uᴴ (U *ᵥ v)).symm
        _ = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hUU, Matrix.one_mulVec]
    exact Complex.ofReal_injective hc
  have hlogfn :
      (fun x ↦ Real.log (sumSqNorm (fun j w ↦ ∑ l : Fin n, U j l * a l w) (toComplexCoord τ x))) =
        fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x)) :=
    funext fun x ↦ congrArg Real.log (hsum (toComplexCoord τ x))
  refine ⟨hsum _, by simp only [bergmanDiag_apply, hsum], ?_, ?_⟩
  · simp only [pullbackFSSymp12_apply, hlogfn]
  · ext i j; simp only [pullbackFSMetric_apply, hlogfn]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  have hsum_eq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [hsum_eq]; exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum s f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem l2SectionInner_unitary_invariant {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (h : (Fin 2 → ℝ) → ℝ) (C : ℝ) (p : ℕ) (τ : ℍ)
    {a : Fin n → ℂ → ℂ} (hcont_h : Continuous h) (hcont_a : ∀ l, Continuous (a l))
    (horth : ∀ l m : Fin n, l2SectionInner h C p τ (a l) (a m) = if l = m then 1 else 0)
    (i j : Fin n) :
    l2SectionInner h C p τ (fun z ↦ ∑ l : Fin n, U i l * a l z)
      (fun z ↦ ∑ m : Fin n, U j m * a m z) = if i = j then 1 else 0 := by
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hint_fn (l m : Fin n) : Continuous (fun q : ℝ × ℝ ↦
      ((h ![q.1, q.2]) ^ p : ℂ) * star (a l (toComplexCoord τ ![q.1, q.2])) *
        a m (toComplexCoord τ ![q.1, q.2])) := by
    have hpt : Continuous (fun q : ℝ × ℝ ↦ ![q.1, q.2]) :=
      continuous_pi fun s ↦ by fin_cases s <;> dsimp <;> fun_prop
    have hz : Continuous (fun q : ℝ × ℝ ↦ toComplexCoord τ ![q.1, q.2]) := by
      have h1 : Continuous (fun q : ℝ × ℝ ↦ complexCoordEquiv τ ![q.1, q.2]) :=
        (complexCoordEquiv τ).continuous.comp hpt
      simpa only [complexCoordEquiv_apply] using h1
    have hc : Continuous (fun q : ℝ × ℝ ↦
        Complex.ofRealCLM ((h ![q.1, q.2]) ^ p) *
          Complex.conjCLE (a l (toComplexCoord τ ![q.1, q.2])) *
          a m (toComplexCoord τ ![q.1, q.2])) :=
      ((Complex.ofRealCLM.continuous.comp ((hcont_h.comp hpt).pow p)).mul
        (Complex.conjCLE.continuous.comp ((hcont_a l).comp hz))).mul ((hcont_a m).comp hz)
    simpa [Complex.ofRealCLM_apply, Complex.conjCLE_apply] using hc
  have hint_k2 (l m : Fin n) (k₁ : ℝ) : IntervalIntegrable (fun k₂ ↦
      ((h ![k₁, k₂]) ^ p : ℂ) * star (a l (toComplexCoord τ ![k₁, k₂])) *
        a m (toComplexCoord τ ![k₁, k₂])) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hint_fn l m).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint_k1 (l m : Fin n) : IntervalIntegrable (fun k₁ ↦ ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      ((h ![k₁, k₂]) ^ p : ℂ) * star (a l (toComplexCoord τ ![k₁, k₂])) *
        a m (toComplexCoord τ ![k₁, k₂])) MeasureTheory.volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hint_fn l m) 0 (2 * Real.pi)).intervalIntegrable _ _
  have h1 : l2SectionInner h C p τ (fun z ↦ ∑ l, U i l * a l z)
        (fun z ↦ ∑ m, U j m * a m z) =
      ∑ l : Fin n, ∑ m : Fin n, star (U i l) * U j m * l2SectionInner h C p τ (a l) (a m) := by
    rw [l2SectionInner_apply]
    have hexp (k₁ k₂ : ℝ) :
        ((h ![k₁, k₂]) ^ p : ℂ) * star (∑ l : Fin n, U i l * a l (toComplexCoord τ ![k₁, k₂])) *
            (∑ m : Fin n, U j m * a m (toComplexCoord τ ![k₁, k₂])) =
          ∑ l : Fin n, ∑ m : Fin n, (star (U i l) * U j m) *
            (((h ![k₁, k₂]) ^ p : ℂ) * star (a l (toComplexCoord τ ![k₁, k₂])) *
              a m (toComplexCoord τ ![k₁, k₂])) := by
      simp only [star_sum, star_mul]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hexp]
    have hswap2 (k₁ : ℝ) :
        (∫ k₂ in (0 : ℝ)..(2 * Real.pi), ∑ l : Fin n, ∑ m : Fin n, (star (U i l) * U j m) *
            (((h ![k₁, k₂]) ^ p : ℂ) * star (a l (toComplexCoord τ ![k₁, k₂])) *
              a m (toComplexCoord τ ![k₁, k₂]))) =
          ∑ l : Fin n, ∑ m : Fin n, (star (U i l) * U j m) * ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
            ((h ![k₁, k₂]) ^ p : ℂ) * star (a l (toComplexCoord τ ![k₁, k₂])) *
              a m (toComplexCoord τ ![k₁, k₂]) := by
      rw [intervalIntegral_finset_sum Finset.univ _ 0 (2 * Real.pi) fun l _ ↦
        intervalIntegrable_finset_sum Finset.univ _ 0 (2 * Real.pi) fun m _ ↦
          (hint_k2 l m k₁).const_mul (star (U i l) * U j m)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral_finset_sum Finset.univ _ 0 (2 * Real.pi) fun m _ ↦
        (hint_k2 l m k₁).const_mul _]
      refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [hswap2]
    rw [intervalIntegral_finset_sum Finset.univ _ 0 (2 * Real.pi) (fun l _ ↦
        intervalIntegrable_finset_sum Finset.univ _ 0 (2 * Real.pi) fun m _ ↦
          (hint_k1 l m).const_mul (star (U i l) * U j m)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ _ 0 (2 * Real.pi) fun m _ ↦
      (hint_k1 l m).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, l2SectionInner_apply]; ring
  rw [h1]
  simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hid : ∑ l : Fin n, star (U i l) * U j l = (U * Uᴴ) j i := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ by
      simp [Matrix.conjTranspose_apply, mul_comm]
  rw [hid, hU_mul, Matrix.one_apply]; exact if_congr eq_comm rfl rfl

/-! ### 5. Asymptotic Flatness from Bergman Kernel Decay -/

private lemma fderiv_basis_le (r : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) (m : Fin 2) :
    |fderiv ℝ r k (Pi.single m 1)| ≤ ‖fderiv ℝ r k‖ := by
  rw [← Real.norm_eq_abs]
  simpa [Pi.norm_single] using (fderiv ℝ r k).le_opNorm (Pi.single m (1 : ℝ))

private lemma sndFDeriv_basis_le (r : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) (i j : Fin 2) :
    |fderiv ℝ (fderiv ℝ r) k (Pi.single i 1) (Pi.single j 1)| ≤ ‖fderiv ℝ (fderiv ℝ r) k‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ r) k (Pi.single i 1) (Pi.single j 1)‖
      ≤ ‖fderiv ℝ (fderiv ℝ r) k (Pi.single i 1)‖ * ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ :=
        (fderiv ℝ (fderiv ℝ r) k (Pi.single i 1)).le_opNorm _
    _ ≤ (‖fderiv ℝ (fderiv ℝ r) k‖ * ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖) *
          ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ r) k).le_opNorm _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ r) k‖ := by simp [Pi.norm_single]

/-- Explicit `C²` bound on `ddbarCoeff τ (fun x ↦ Real.log (1 + r x)) k` whenever `|r k| ≤ 1/2`. -/
theorem ddbarCoeff_log_one_add_norm_le (τ : ℍ) {r : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hr : ContDiffAt ℝ 2 r k) (hr_bound : |r k| ≤ (1 / 2 : ℝ)) :
    |(ddbarCoeff τ (fun x ↦ Real.log (1 + r x)) k).re| ≤
      ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) *
        (2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) := by
  have hu_ge : (1 / 2 : ℝ) ≤ 1 + r k := by linarith [(abs_le.mp hr_bound).1]
  have hu_pos : 0 < 1 + r k := by linarith
  have hu_sm : ContDiffAt ℝ 2 (fun x ↦ 1 + r x) k := contDiffAt_const.add hr
  have hr_diff : DifferentiableAt ℝ r k := hr.differentiableAt (by simp)
  have hr'_diff := contDiffAt_two_fderiv_diff hr
  have hev_diff : ∀ᶠ x in 𝓝 k, DifferentiableAt ℝ r x ∧ 0 < 1 + r x :=
    ((hr.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)).and
      (hu_sm.continuousAt.eventually (Ioi_mem_nhds hu_pos))
  have hfd_eq : fderiv ℝ (fun x ↦ Real.log (1 + r x)) =ᶠ[𝓝 k]
      fun x ↦ (1 + r x)⁻¹ • fderiv ℝ r x := by
    filter_upwards [hev_diff] with x ⟨hdx, hpx⟩
    have hl_raw := (Real.hasDerivAt_log hpx.ne').hasFDerivAt.comp x
      ((hasFDerivAt_const (1 : ℝ) x).add hdx.hasFDerivAt)
    have hl : HasFDerivAt (fun y ↦ Real.log (1 + r y)) ((1 + r x)⁻¹ • fderiv ℝ r x) x :=
      hl_raw.congr_fderiv (by ext v; simp [smul_eq_mul, mul_comm])
    exact hl.fderiv
  have hinv : HasFDerivAt (fun x ↦ (1 + r x)⁻¹) (-((1 + r k) ^ 2)⁻¹ • fderiv ℝ r k) k := by
    have hrw := (hasDerivAt_inv hu_pos.ne').hasFDerivAt.comp k
      ((hasFDerivAt_const 1 k).add hr_diff.hasFDerivAt)
    exact hrw.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have h2fderiv : fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (1 + r x))) k =
      (1 + r k)⁻¹ • fderiv ℝ (fderiv ℝ r) k +
        (-((1 + r k) ^ 2)⁻¹ • fderiv ℝ r k).smulRight (fderiv ℝ r k) := by
    rw [hfd_eq.fderiv_eq]; exact (hinv.smul hr'_diff.hasFDerivAt).fderiv
  set M := 2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2
  have hbd (i j : Fin 2) :
      |fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (1 + r x))) k (Pi.single i 1) (Pi.single j 1)| ≤ M := by
    have h1 : (1 + r k)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hu_pos]; linarith
    have h2 : ((1 + r k) ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hu_pos)]; nlinarith
    rw [h2fderiv]
    simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul]
    have htri := abs_add_le
      ((1 + r k)⁻¹ * fderiv ℝ (fderiv ℝ r) k (Pi.single i 1) (Pi.single j 1))
      ((-((1 + r k) ^ 2)⁻¹ * fderiv ℝ r k (Pi.single i 1)) * fderiv ℝ r k (Pi.single j 1))
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hu_pos),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos))] at htri
    have hterm1 : (1 + r k)⁻¹ * |fderiv ℝ (fderiv ℝ r) k (Pi.single i 1) (Pi.single j 1)| ≤
        2 * ‖fderiv ℝ (fderiv ℝ r) k‖ :=
      mul_le_mul h1 (sndFDeriv_basis_le r k i j) (abs_nonneg _) (by positivity)
    have hterm2 : ((1 + r k) ^ 2)⁻¹ * |fderiv ℝ r k (Pi.single i 1)| *
        |fderiv ℝ r k (Pi.single j 1)| ≤ 4 * ‖fderiv ℝ r k‖ ^ 2 := by
      have hsq : |fderiv ℝ r k (Pi.single i 1)| * |fderiv ℝ r k (Pi.single j 1)| ≤
          ‖fderiv ℝ r k‖ ^ 2 := by
        rw [sq]; exact mul_le_mul (fderiv_basis_le r k i) (fderiv_basis_le r k j)
          (abs_nonneg _) (norm_nonneg _)
      calc ((1 + r k) ^ 2)⁻¹ * |fderiv ℝ r k (Pi.single i 1)| * |fderiv ℝ r k (Pi.single j 1)|
          = ((1 + r k) ^ 2)⁻¹ * (|fderiv ℝ r k (Pi.single i 1)| * |fderiv ℝ r k (Pi.single j 1)|) :=
            by ring
        _ ≤ 4 * ‖fderiv ℝ r k‖ ^ 2 := mul_le_mul h2 hsq (by positivity) (by positivity)
    dsimp only [M]; linarith
  rw [ddbarCoeff_eq_secondDeriv τ (hu_sm.log hu_pos.ne')]
  set d00 := fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (1 + r x))) k (Pi.single 0 1) (Pi.single 0 1)
  set d01 := fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (1 + r x))) k (Pi.single 0 1) (Pi.single 1 1)
  set d11 := fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (1 + r x))) k (Pi.single 1 1) (Pi.single 1 1)
  have hreal : ((((1 / (4 * τ.im ^ 2) : ℝ) : ℂ) * ((Complex.normSq (τ : ℂ) : ℂ) * (d00 : ℂ) -
        2 * (τ.re : ℂ) * (d01 : ℂ) + (d11 : ℂ))).re) =
      (1 / (4 * τ.im ^ 2)) * (Complex.normSq (τ : ℂ) * d00 - 2 * τ.re * d01 + d11) := by
    norm_cast
  rw [hreal, abs_mul, abs_of_nonneg (by positivity)]
  have hns : 0 ≤ Complex.normSq (τ : ℂ) := Complex.normSq_nonneg _
  have hcomb : |Complex.normSq (τ : ℂ) * d00 - 2 * τ.re * d01 + d11| ≤
      (Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) * M := by
    have h1 := abs_add_le (Complex.normSq (τ : ℂ) * d00 - 2 * τ.re * d01) d11
    have h2 := abs_sub (Complex.normSq (τ : ℂ) * d00) (2 * τ.re * d01)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hns, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    nlinarith [hbd 0 0, hbd 0 1, hbd 1 1, abs_nonneg τ.re]
  calc (1 / (4 * τ.im ^ 2)) * |Complex.normSq (τ : ℂ) * d00 - 2 * τ.re * d01 + d11|
      ≤ (1 / (4 * τ.im ^ 2)) * ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) * M) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) * M := by ring

/-- Pointwise Bergman flatness error bound for `pullbackFSSymp12` and `pullbackFSMetric` when
`bergmanDiag (hStar C τ) p a τ =ᶠ[𝓝 k] c * (1 + r)`. -/
theorem bergman_flatness_error_bound (C : ℝ) (τ : ℍ) {n : ℕ} (p : ℕ) (hp : 0 < p)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j)) {k : Fin 2 → ℝ}
    (hz : ∃ j, a j (toComplexCoord τ k) ≠ 0) {c : ℝ} (hc : 0 < c)
    {r : (Fin 2 → ℝ) → ℝ} (hr : ContDiffAt ℝ 2 r k) (hr_bound : |r k| ≤ (1 / 2 : ℝ))
    (hB : (fun x ↦ bergmanDiag (hStar C τ) p a τ x) =ᶠ[𝓝 k] fun x ↦ c * (1 + r x)) :
    |(1 / (p : ℝ)) * pullbackFSSymp12 a τ k - flatSymplectic12 C| ≤
        ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im)) *
          ((2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) / (p : ℝ)) ∧
      ∀ i j : Fin 2,
        |(1 / (p : ℝ)) * pullbackFSMetric a τ k i j - flatKahlerMetric C τ i j| ≤
          (1 + |τ.re| + Complex.normSq (τ : ℂ)) *
            ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) *
              ((2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  have hns : 0 ≤ Complex.normSq (τ : ℂ) := Complex.normSq_nonneg _
  have hu_pos : 0 < 1 + r k := by linarith [(abs_le.mp hr_bound).1]
  have hlogB : (fun x ↦ Real.log (bergmanDiag (hStar C τ) p a τ x)) =ᶠ[𝓝 k]
      fun x ↦ Real.log (c * (1 + r x)) := hB.fun_comp Real.log
  have hdd : ddbarCoeff τ (fun x ↦ Real.log (bergmanDiag (hStar C τ) p a τ x)) k =
      ddbarCoeff τ (fun x ↦ Real.log (1 + r x)) k := by
    rw [ddbarCoeff_eq_of_eventuallyEq τ hlogB,
      ddbarCoeff_log_mul τ contDiffAt_const (contDiffAt_const.add hr) hc hu_pos,
      ddbarCoeff_const, zero_add]
  have hid := bergman_curvature_identity_hStar C p ha τ hz
  rw [hdd] at hid
  have hsymp_diff : (1 / (p : ℝ)) * pullbackFSSymp12 a τ k - flatSymplectic12 C =
      τ.im * (ddbarCoeff τ (fun x ↦ Real.log (1 + r x)) k).re / (p : ℝ) := by
    field_simp [hp_ne]; linarith
  have hbd := ddbarCoeff_log_one_add_norm_le τ hr hr_bound
  have hsymp_le : |(1 / (p : ℝ)) * pullbackFSSymp12 a τ k - flatSymplectic12 C| ≤
      ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im)) *
        ((2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) / (p : ℝ)) := by
    rw [hsymp_diff, abs_div, abs_mul, abs_of_pos τ.im_pos, abs_of_pos hp_pos]
    calc τ.im * |(ddbarCoeff τ (fun x ↦ Real.log (1 + r x)) k).re| / (p : ℝ)
        ≤ τ.im * (((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) *
            (2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2)) / (p : ℝ) := by
          gcongr
      _ = ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im)) *
            ((2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) / (p : ℝ)) := by
          field_simp [him, hp_ne]
  refine ⟨hsymp_le, fun i j ↦ ?_⟩
  have hmat_diff : (1 / (p : ℝ)) * pullbackFSMetric a τ k i j - flatKahlerMetric C τ i j =
      ((1 / (p : ℝ)) * pullbackFSSymp12 a τ k - flatSymplectic12 C) / τ.im *
        !![1, τ.re; τ.re, Complex.normSq (τ : ℂ)] i j := by
    simp only [pullbackFSMetric_apply, pullbackFSSymp12_apply, flatKahlerMetric_apply,
      flatSymplectic12_apply]
    field_simp [him, hp_ne]
  have hmat_le : |!![1, τ.re; τ.re, Complex.normSq (τ : ℂ)] i j| ≤
      1 + |τ.re| + Complex.normSq (τ : ℂ) := by
    fin_cases i <;> fin_cases j <;> simp [abs_of_nonneg hns] <;> linarith [abs_nonneg τ.re]
  rw [hmat_diff, abs_mul, abs_div, abs_of_pos τ.im_pos]
  calc |(1 / (p : ℝ)) * pullbackFSSymp12 a τ k - flatSymplectic12 C| / τ.im *
        |!![1, τ.re; τ.re, Complex.normSq (τ : ℂ)] i j|
      ≤ (((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im)) *
          ((2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) / (p : ℝ)) / τ.im) *
          (1 + |τ.re| + Complex.normSq (τ : ℂ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hsymp_le τ.im_pos.le) hmat_le (abs_nonneg _)
          (div_nonneg (mul_nonneg (by positivity) (by positivity)) τ.im_pos.le)
    _ = (1 + |τ.re| + Complex.normSq (τ : ℂ)) *
          ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) *
            ((2 * ‖fderiv ℝ (fderiv ℝ r) k‖ + 4 * ‖fderiv ℝ r k‖ ^ 2) / (p : ℝ)) := by
        field_simp [him, hp_ne]

/-- **Asymptotic flatness from Bergman kernel decay** (Sec. 5, `main.tex:405–409`):
if `B_p(k) = c_p (1 + r_p(k))` with `c_p > 0` constant in `k`, `|r_p(k)| ≤ 1/2`, and
`‖Dr_p‖² / p → 0`, `‖D² r_p‖ / p → 0` uniformly in `k`, then `(1/p) f_p^* ω_FS → ω` and
`(1/p) f_p^* g_FS → g` uniformly in `k`. -/
theorem flatness_of_bergman_asymptotics (C : ℝ) (τ : ℍ) {n : ℕ → ℕ}
    {a : ∀ p : ℕ, Fin (n p) → ℂ → ℂ} (ha : ∀ p j, Differentiable ℂ (a p j))
    (ha_nz : ∀ p k, ∃ j, a p j (toComplexCoord τ k) ≠ 0) {c : ℕ → ℝ}
    {r : ℕ → (Fin 2 → ℝ) → ℝ} (hc : ∀ᶠ p : ℕ in Filter.atTop, 0 < c p)
    (hr_sm : ∀ᶠ p : ℕ in Filter.atTop, ∀ k, ContDiffAt ℝ 2 (r p) k)
    (hB : ∀ᶠ p : ℕ in Filter.atTop, ∀ k, bergmanDiag (hStar C τ) p (a p) τ k = c p * (1 + r p k))
    (hr_unif : ∀ᶠ p : ℕ in Filter.atTop, ∀ k, |r p k| ≤ (1 / 2 : ℝ))
    (hr_d1 : ∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ,
      ‖fderiv ℝ (r p) k‖ ^ 2 / (p : ℝ) < ε)
    (hr_d2 : ∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ,
      ‖fderiv ℝ (fderiv ℝ (r p)) k‖ / (p : ℝ) < ε) :
    (∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ,
      |(1 / (p : ℝ)) * pullbackFSSymp12 (a p) τ k - flatSymplectic12 C| < ε) ∧
    (∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ, ∀ i j : Fin 2,
      |(1 / (p : ℝ)) * pullbackFSMetric (a p) τ k i j - flatKahlerMetric C τ i j| < ε) := by
  have hns : 0 ≤ Complex.normSq (τ : ℂ) := Complex.normSq_nonneg _
  let Kω : ℝ := (Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im) + 1
  let Kg : ℝ := (1 + |τ.re| + Complex.normSq (τ : ℂ)) *
    ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) + 1
  have hKω : 0 < Kω := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hKg : 0 < Kg := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hKω_ge : (Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im) ≤ Kω := by
    dsimp only [Kω]; linarith
  have hKg_ge : (1 + |τ.re| + Complex.normSq (τ : ℂ)) *
      ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) ≤ Kg := by
    dsimp only [Kg]; linarith
  have hlim (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ,
        (2 * ‖fderiv ℝ (fderiv ℝ (r p)) k‖ + 4 * ‖fderiv ℝ (r p) k‖ ^ 2) / (p : ℝ) < ε / K := by
    filter_upwards [hr_d1 (ε / (8 * K)) (div_pos hε (mul_pos (by norm_num) hK)),
      hr_d2 (ε / (4 * K)) (div_pos hε (mul_pos (by norm_num) hK))] with p hd1 hd2 k
    have h2 : 2 * (‖fderiv ℝ (fderiv ℝ (r p)) k‖ / (p : ℝ)) < ε / (2 * K) :=
      calc 2 * (‖fderiv ℝ (fderiv ℝ (r p)) k‖ / (p : ℝ))
          < 2 * (ε / (4 * K)) := by linarith [hd2 k]
        _ = ε / (2 * K) := by field_simp [hK.ne']; ring
    have h1 : 4 * (‖fderiv ℝ (r p) k‖ ^ 2 / (p : ℝ)) < ε / (2 * K) :=
      calc 4 * (‖fderiv ℝ (r p) k‖ ^ 2 / (p : ℝ))
          < 4 * (ε / (8 * K)) := by linarith [hd1 k]
        _ = ε / (2 * K) := by field_simp [hK.ne']; ring
    calc (2 * ‖fderiv ℝ (fderiv ℝ (r p)) k‖ + 4 * ‖fderiv ℝ (r p) k‖ ^ 2) / (p : ℝ)
        = 2 * (‖fderiv ℝ (fderiv ℝ (r p)) k‖ / (p : ℝ)) +
            4 * (‖fderiv ℝ (r p) k‖ ^ 2 / (p : ℝ)) := by ring
      _ < ε / (2 * K) + ε / (2 * K) := add_lt_add h2 h1
      _ = ε / K := by ring
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1, hc, hr_sm, hB, hr_unif,
      hlim Kω hKω ε hε] with p hp hcp hrp hBp hr_bd hsum_lt k
    have hbd := (bergman_flatness_error_bound C τ p hp (ha p) (ha_nz p k) hcp (hrp k) (hr_bd k)
      (Filter.Eventually.of_forall hBp)).1
    calc |(1 / (p : ℝ)) * pullbackFSSymp12 (a p) τ k - flatSymplectic12 C|
        ≤ ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im)) *
            ((2 * ‖fderiv ℝ (fderiv ℝ (r p)) k‖ + 4 * ‖fderiv ℝ (r p) k‖ ^ 2) / (p : ℝ)) := hbd
      _ ≤ Kω * ((2 * ‖fderiv ℝ (fderiv ℝ (r p)) k‖ + 4 * ‖fderiv ℝ (r p) k‖ ^ 2) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hKω_ge (by positivity)
      _ < Kω * (ε / Kω) := mul_lt_mul_of_pos_left (hsum_lt k) hKω
      _ = ε := mul_div_cancel₀ ε hKω.ne'
  · filter_upwards [Filter.eventually_ge_atTop 1, hc, hr_sm, hB, hr_unif,
      hlim Kg hKg ε hε] with p hp hcp hrp hBp hr_bd hsum_lt k i j
    have hbd := (bergman_flatness_error_bound C τ p hp (ha p) (ha_nz p k) hcp (hrp k) (hr_bd k)
      (Filter.Eventually.of_forall hBp)).2 i j
    calc |(1 / (p : ℝ)) * pullbackFSMetric (a p) τ k i j - flatKahlerMetric C τ i j|
        ≤ (1 + |τ.re| + Complex.normSq (τ : ℂ)) *
            ((Complex.normSq (τ : ℂ) + 2 * |τ.re| + 1) / (4 * τ.im ^ 2)) *
              ((2 * ‖fderiv ℝ (fderiv ℝ (r p)) k‖ + 4 * ‖fderiv ℝ (r p) k‖ ^ 2) / (p : ℝ)) := hbd
      _ ≤ Kg * ((2 * ‖fderiv ℝ (fderiv ℝ (r p)) k‖ + 4 * ‖fderiv ℝ (r p) k‖ ^ 2) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hKg_ge (by positivity)
      _ < Kg * (ε / Kg) := mul_lt_mul_of_pos_left (hsum_lt k) hKg
      _ = ε := mul_div_cancel₀ ε hKg.ne'

end Papers.arxiv_2107_09039
