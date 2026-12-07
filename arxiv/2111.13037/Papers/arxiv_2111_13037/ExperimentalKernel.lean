module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Edward De Brouwer,
   Boumediene Hamzi, Houman Owhadi, "Learning dynamical systems from data: A simple
   cross-validation perspective, part III: Irregularly-Sampled Time Series", arXiv:2111.13037
   (v2), https://arxiv.org/abs/2111.13037, DOI: https://doi.org/10.1016/j.physd.2023.133853.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_13037.KernelFamilies
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Section 3 24-Parameter Experimental Kernel: Refutation and Sharp Repair

Formalization, standard-Lean-axiom counterexample disproofs, and sharp positive-semidefinite
repair of the unnumbered 24-parameter experimental time-series kernel from Section 3
(`submitted2.tex`, `arXiv:2111.13037v2`) of *Learning dynamical systems from data: A simple
cross-validation perspective, part III: Irregularly-Sampled Time Series* (J. Lee, E. De Brouwer,
B. Hamzi, H. Owhadi). See `README.md#formalization-notes` for details.

## Main declarations

- `ExperimentalKernelParams`, `defaultExperimentalKernelParams`, `experimentalKernel`: verbatim
  formalization of the Section 3 24-parameter experimental kernel (`submitted2.tex`).
- `not_posSemidef_experimentalKernel_of_diag_neg`,
  `not_posSemidef_experimentalKernel_of_s_only`, `not_posSemidef_experimentalKernel_default`:
  standard-Lean-axiom counterexample disproofs of positive semidefiniteness.
- `repairedExperimentalKernel`, `posSemidef_repairedExperimentalKernel`,
  `posSemidef_repairedExperimentalKernel_default`: sharp coordinate-product repair and its
  positive-semidefiniteness proofs in arbitrary dimension.
-/

namespace Papers.arxiv_2111_13037

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix

public section

private theorem posSemidef_comp {α β : Type*} {K : β → β → ℝ}
    (hK : Matrix.PosSemidef K) (f : α → β) :
    Matrix.PosSemidef fun x y : α ↦ K (f x) (f y) :=
  hK.submatrix f

/-! ### Section 3: 24-Parameter Experimental Kernel Disproof and Sharp Repair -/

section ExperimentalKernel

private lemma posSemidef_exp_neg_sin_sq (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Matrix.PosSemidef fun x y : ℝ ↦ Real.exp (-Real.sin (a * |x - y|) ^ 2 / b) := by
  let fcos : ℝ → ℝ := fun x ↦ Real.cos (2 * a * x)
  let fsin : ℝ → ℝ := fun x ↦ Real.sin (2 * a * x)
  let Kcos : ℝ → ℝ → ℝ :=
    fun x y ↦ (1 / (2 * b)) * (star (fcos x) * fcos y + star (fsin x) * fsin y)
  have hKcos : Matrix.PosSemidef Kcos :=
    ((TauCeti.posSemidef_rankOne fcos).add (TauCeti.posSemidef_rankOne fsin)).smul
      (by positivity : 0 ≤ 1 / (2 * b))
  have hprod : Matrix.PosSemidef fun x y : ℝ ↦
      Real.exp (-1 / (2 * b)) * Real.exp (Kcos x y) :=
    hKcos.real_exp.smul (Real.exp_pos _).le
  have hEq : (fun x y : ℝ ↦ Real.exp (-Real.sin (a * |x - y|) ^ 2 / b)) =
      fun x y : ℝ ↦ Real.exp (-1 / (2 * b)) * Real.exp (Kcos x y) := by
    ext x y
    have hsinabs : Real.sin (a * |x - y|) ^ 2 = Real.sin (a * (x - y)) ^ 2 := by
      rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, mul_neg, Real.sin_neg, neg_sq]
    have htrig : -2 * Real.sin (a * (x - y)) ^ 2 = fcos x * fcos y + fsin x * fsin y - 1 := by
      have hc := Real.cos_two_mul' (a * (x - y))
      have hcs := Real.cos_sub (2 * a * x) (2 * a * y)
      have hsc := Real.sin_sq_add_cos_sq (a * (x - y))
      dsimp only [fcos, fsin]
      rw [show 2 * a * x - 2 * a * y = 2 * (a * (x - y)) by ring] at hcs
      linarith
    rw [hsinabs, ← Real.exp_add]
    congr 1
    dsimp only [Kcos]
    simp only [star_trivial]
    by_cases hb0 : b = 0
    · simp [hb0]
    · field_simp [hb0]
      linarith
  rwa [hEq]

private lemma integrableOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun t : ℝ ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum]
    exact hfa.add (ih hfs)

private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ t in S, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in S, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := integrableOn_finset_sum_real s hfs
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hsum_int, ih hfs]

private lemma posSemidef_rpow_neg_add {α : Type*} {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {d : α → α → ℝ} (hd_nonneg : ∀ x y : α, 0 ≤ d x y)
    (hd_psd : ∀ t : ℝ, 0 < t → Matrix.PosSemidef fun x y : α ↦ Real.exp (-t * d x y)) :
    Matrix.PosSemidef fun x y : α ↦ (a + d x y) ^ (-s) := by
  have hd_symm : ∀ x y : α, d x y = d y x := fun x y ↦ by
    have hHerm := (hd_psd 1 one_pos).isHermitian.apply x y
    simp only [star_trivial, neg_one_mul] at hHerm
    linarith [Real.exp_injective hHerm]
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun x y ↦ by simp only [star_trivial, hd_symm x y], fun {ι : Type} _ v c ↦ ?_⟩
  have hGamma : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let g : ι → ι → ℝ → ℝ := fun i j t ↦
    c i * c j * (t ^ (s - 1) * Real.exp (-a * t) * Real.exp (-t * d (v i) (v j)))
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (s - 1)) (Set.Ioi 0) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (s - 1))
        (Set.Ioi 0) := by
      have hG := Real.GammaIntegral_convergent hs
      rw [← mul_zero a] at hG
      exact (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 ha).mpr hG
    have heq : Set.EqOn (fun t : ℝ ↦ a ^ (-(s - 1)) * (Real.exp (-(a * t)) * (a * t) ^ (s - 1)))
        (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (s - 1)) (Set.Ioi 0) := fun t ht ↦ by
      dsimp only
      rw [Real.mul_rpow ha.le (le_of_lt ht), neg_mul]
      have ha0 : a ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos ha (s - 1)).ne'
      rw [Real.rpow_neg ha.le]
      field_simp [ha0]
    exact IntegrableOn.congr_fun (hcomp.const_mul (a ^ (-(s - 1)))) heq measurableSet_Ioi
  have hg_int : ∀ i j : ι, IntegrableOn (g i j) (Set.Ioi 0) := fun i j ↦ by
    have hmeas : AEStronglyMeasurable (g i j) (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have hc0 : ContinuousAt (fun u : ℝ ↦ u ^ (s - 1)) t :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht))
      have hc1 : ContinuousAt (fun u : ℝ ↦ Real.exp (-a * u)) t := by fun_prop
      have hc2 : ContinuousAt (fun u : ℝ ↦ Real.exp (-u * d (v i) (v j))) t := by fun_prop
      exact (continuousAt_const.mul ((hc0.mul hc1).mul hc2)).continuousWithinAt
    refine (hbase.const_mul |c i * c j|).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have h1 : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht0 _
    have h2 : 0 ≤ Real.exp (-a * t) := (Real.exp_pos _).le
    have h3 : 0 ≤ Real.exp (-t * d (v i) (v j)) := (Real.exp_pos _).le
    have h3_le : Real.exp (-t * d (v i) (v j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hd_nonneg (v i) (v j)])
    rw [Real.norm_eq_abs]
    calc
      |g i j t| = |c i * c j| * (t ^ (s - 1) * Real.exp (-a * t) *
          Real.exp (-t * d (v i) (v j))) := by
        simp only [g, abs_mul]
        rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
      _ ≤ |c i * c j| * (t ^ (s - 1) * Real.exp (-a * t) * 1) := by gcongr
      _ = |c i * c j| * (Real.exp (-a * t) * t ^ (s - 1)) := by ring
  have hterm : ∀ i j : ι,
      star (c i) * (a + d (v i) (v j)) ^ (-s) * c j =
        (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g i j t := fun i j ↦ by
    have hbpos : 0 < a + d (v i) (v j) := by linarith [hd_nonneg (v i) (v j)]
    have hint_id := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s - 1)
      (b := a + d (v i) (v j)) one_pos (by linarith) hbpos
    simp only [Real.rpow_one, sub_add_cancel, div_one] at hint_id
    have hrpow : (a + d (v i) (v j)) ^ (-s) =
        (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          t ^ (s - 1) * Real.exp (-a * t) * Real.exp (-t * d (v i) (v j)) := by
      have heq_fn : (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(a + d (v i) (v j)) * t)) =
          fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-a * t) * Real.exp (-t * d (v i) (v j)) := by
        ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [← heq_fn, hint_id]
      field_simp [hGamma.ne']
    have hconst : (fun t : ℝ ↦ g i j t) = fun t ↦ (c i * c j) *
        (t ^ (s - 1) * Real.exp (-a * t) * Real.exp (-t * d (v i) (v j))) := by
      ext t; dsimp only [g]
    rw [star_trivial, hrpow, hconst, MeasureTheory.integral_const_mul]
    ring
  have hsum_eq : (∑ i : ι, ∑ j : ι, star (c i) * (a + d (v i) (v j)) ^ (-s) * c j) =
      (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ∑ i : ι, ∑ j : ι, g i j t := by
    calc
      ∑ i : ι, ∑ j : ι, star (c i) * (a + d (v i) (v j)) ^ (-s) * c j
        = ∑ i : ι, ∑ j : ι, (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g i j t :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (Real.Gamma s)⁻¹ * ∑ i : ι, ∑ j : ι, ∫ t in Set.Ioi (0 : ℝ), g i j t := by
          simp_rw [← Finset.mul_sum]
      _ = (Real.Gamma s)⁻¹ * ∑ i : ι, ∫ t in Set.Ioi (0 : ℝ), ∑ j : ι, g i j t := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (setIntegral_finset_sum_real Finset.univ fun j _ ↦ hg_int i j).symm
      _ = (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ∑ i : ι, ∑ j : ι, g i j t := by
          congr 1
          exact (setIntegral_finset_sum_real Finset.univ fun i _ ↦
            integrableOn_finset_sum_real Finset.univ fun j _ ↦ hg_int i j).symm
  rw [hsum_eq]
  refine mul_nonneg (inv_nonneg.mpr hGamma.le) ?_
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  have htpos : 0 < t := ht
  have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp (hd_psd t htpos)).2 v c
  have hfac : (∑ i : ι, ∑ j : ι, g i j t) = t ^ (s - 1) * Real.exp (-a * t) *
      ∑ i : ι, ∑ j : ι, star (c i) * Real.exp (-t * d (v i) (v j)) * c j := by
    simp only [g, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) (Real.exp_pos _).le) hpsd

/-- 24-parameter vector
$\theta = (a_1, a_2, \beta_1, \beta_2, c_1, c_2, c_3, \gamma_1, \gamma_2, \gamma_3, d_1, d_2,
p_1, p_2, p_3, p_4, p_5, q_1, q_2, q_3, q_4, s_1, s_2, s_3)$
for the unnumbered experimental kernel in Section 3 (`submitted2.tex`, `arXiv:2111.13037v2`). -/
@[ext]
structure ExperimentalKernelParams where
  /-- Gaussian amplitude $a_1$. -/
  a₁ : ℝ
  /-- Gaussian length-scale $a_2$. -/
  a₂ : ℝ
  /-- Quadratic kernel amplitude $\beta_1$. -/
  β₁ : ℝ
  /-- Quadratic kernel offset $\beta_2$. -/
  β₂ : ℝ
  /-- Inverse square-root distance amplitude $c_1$. -/
  c₁ : ℝ
  /-- Inverse square-root distance offset $c_2$. -/
  c₂ : ℝ
  /-- Inverse square-root distance scale $c_3$. -/
  c₃ : ℝ
  /-- Inverse multiquadric amplitude $\gamma_1$. -/
  γ₁ : ℝ
  /-- Inverse multiquadric offset $\gamma_2$. -/
  γ₂ : ℝ
  /-- Inverse multiquadric exponent $\gamma_3$. -/
  γ₃ : ℝ
  /-- Rational Laplace amplitude $d_1$. -/
  d₁ : ℝ
  /-- Rational Laplace length-scale $d_2$. -/
  d₂ : ℝ
  /-- Triangular term amplitude $p_1$. -/
  p₁ : ℝ
  /-- Triangular term weight $p_2$. -/
  p₂ : ℝ
  /-- Triangular term parameter $p_3$. -/
  p₃ : ℝ
  /-- Second Gaussian weight $p_4$. -/
  p₄ : ℝ
  /-- Second Gaussian length-scale $p_5$. -/
  p₅ : ℝ
  /-- Locally periodic amplitude $q_1$. -/
  q₁ : ℝ
  /-- Locally periodic period $q_2$. -/
  q₂ : ℝ
  /-- Locally periodic roughness $q_3$. -/
  q₃ : ℝ
  /-- Locally periodic decay length-scale $q_4$. -/
  q₄ : ℝ
  /-- Periodic amplitude $s_1$. -/
  s₁ : ℝ
  /-- Periodic period $s_2$. -/
  s₂ : ℝ
  /-- Periodic roughness $s_3$. -/
  s₃ : ℝ

/-- Unit 24-parameter vector with every entry equal to $1$. -/
def defaultExperimentalKernelParams : ExperimentalKernelParams :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-- Unapplied formula for `defaultExperimentalKernelParams`. -/
theorem defaultExperimentalKernelParams_def :
    defaultExperimentalKernelParams =
      ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by rfl

/-- **Section 3 (`submitted2.tex`, unnumbered 24-parameter experimental kernel).**
Verbatim formalization of the nine-term formula printed in Section 3 (`submitted2.tex:318-325`):
$$K_\theta(x, y) = a_1^2 e^{-\frac{\|x-y\|^2}{2a_2^2}} + \beta_1^2 (x^\top y + \beta_2)^2
  + c_1^2 (c_2^2 + c_3^2 \|x-y\|)^{-1/2} + \gamma_1^2 (\gamma_2^2 + \|x-y\|^2)^{-\gamma_3}
  + d_1^2 (1 + d_2^{-2}\|x-y\|)^{-1} + p_1^2 p_2 \max(0, 1 - p_3)
  + p_4 e^{-\frac{\|x-y\|^2}{2p_5^2}}
  + q_1^2 e^{-\frac{\sin^2(\pi q_2^{-1}\|x-y\|^2)}{q_3^2}} e^{-\frac{\|x-y\|^2}{q_4^2}}
  + s_1^2 e^{-\frac{\sin(\pi s_2^{-1}\|x-y\|^2)}{s_3^2}}.$$ -/
noncomputable def experimentalKernel {d : ℕ} (P : ExperimentalKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.a₁ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * P.a₂ ^ 2)) +
    P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 +
    P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) +
    P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) +
    P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ +
    P.p₁ ^ 2 * P.p₂ * max 0 (1 - P.p₃) +
    P.p₄ * Real.exp (-‖x - y‖ ^ 2 / (2 * P.p₅ ^ 2)) +
    P.q₁ ^ 2 * Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * ‖x - y‖ ^ 2) ^ 2 / P.q₃ ^ 2) *
      Real.exp (-‖x - y‖ ^ 2 / P.q₄ ^ 2) +
    P.s₁ ^ 2 * Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * ‖x - y‖ ^ 2) / P.s₃ ^ 2)

/-- Unapplied formula for `experimentalKernel`. -/
theorem experimentalKernel_def {d : ℕ} (P : ExperimentalKernelParams) :
    experimentalKernel (d := d) P = fun x y ↦
      P.a₁ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * P.a₂ ^ 2)) +
        P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 +
        P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) +
        P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) +
        P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ +
        P.p₁ ^ 2 * P.p₂ * max 0 (1 - P.p₃) +
        P.p₄ * Real.exp (-‖x - y‖ ^ 2 / (2 * P.p₅ ^ 2)) +
        P.q₁ ^ 2 * Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * ‖x - y‖ ^ 2) ^ 2 / P.q₃ ^ 2) *
          Real.exp (-‖x - y‖ ^ 2 / P.q₄ ^ 2) +
        P.s₁ ^ 2 * Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * ‖x - y‖ ^ 2) / P.s₃ ^ 2) := by rfl

/-- Evaluation of `experimentalKernel`. -/
@[simp, grind =]
theorem experimentalKernel_apply {d : ℕ} (P : ExperimentalKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    experimentalKernel P x y =
      P.a₁ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * P.a₂ ^ 2)) +
        P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 +
        P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) +
        P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) +
        P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ +
        P.p₁ ^ 2 * P.p₂ * max 0 (1 - P.p₃) +
        P.p₄ * Real.exp (-‖x - y‖ ^ 2 / (2 * P.p₅ ^ 2)) +
        P.q₁ ^ 2 * Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * ‖x - y‖ ^ 2) ^ 2 / P.q₃ ^ 2) *
          Real.exp (-‖x - y‖ ^ 2 / P.q₄ ^ 2) +
        P.s₁ ^ 2 * Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * ‖x - y‖ ^ 2) / P.s₃ ^ 2) := by rfl

/-- Symmetry of `experimentalKernel`. -/
theorem experimentalKernel_symm {d : ℕ} (P : ExperimentalKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    experimentalKernel P x y = experimentalKernel P y x := by
  simp only [experimentalKernel_apply, norm_sub_rev, real_inner_comm]

/-- Diagonal value of `experimentalKernel` at the origin $0 \in \mathbb{R}^d$. -/
@[grind =]
theorem experimentalKernel_self_zero {d : ℕ} (P : ExperimentalKernelParams) :
    experimentalKernel (d := d) P 0 0 =
      P.a₁ ^ 2 + P.β₁ ^ 2 * P.β₂ ^ 2 + P.c₁ ^ 2 * (P.c₂ ^ 2) ^ (-(1 / 2 : ℝ)) +
        P.γ₁ ^ 2 * (P.γ₂ ^ 2) ^ (-P.γ₃) + P.d₁ ^ 2 +
        P.p₁ ^ 2 * P.p₂ * max 0 (1 - P.p₃) + P.p₄ + P.q₁ ^ 2 + P.s₁ ^ 2 := by
  simp [experimentalKernel_apply]

/-- **Source erratum disproof (negative diagonal from unsquared $p_4$ or $p_2$).** Whenever
`experimentalKernel P 0 0 < 0` (for example, $p_4 < 0$ with the other amplitude weights $0$),
`experimentalKernel P` fails positive semidefiniteness in every dimension $d \in \mathbb{N}$. -/
theorem not_posSemidef_experimentalKernel_of_diag_neg {d : ℕ} (P : ExperimentalKernelParams)
    (hneg : experimentalKernel (d := d) P 0 0 < 0) :
    ¬ Matrix.PosSemidef (experimentalKernel (d := d) P) := by
  intro hK
  rw [TauCeti.posSemidef_iff_finite_sum] at hK
  have hquad := hK.2 (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ ↦ 1)
  simp only [Fin.sum_univ_one, star_trivial, one_mul, mul_one] at hquad
  linarith

/-- **Source erratum disproof (unsquared $\sin$ in the ninth term).** Whenever $d \ge 1$ and the
ninth term is isolated ($a_1 = \beta_1 = c_1 = \gamma_1 = d_1 = p_1 = p_4 = q_1 = 0$) with
$s_1, s_2, s_3 \ne 0$, `experimentalKernel P` fails positive semidefiniteness because
$K(0, y) = s_1^2 e^{1/s_3^2} > s_1^2 = K(0, 0) = K(y, y)$ at
$\|y\|^2 = \frac{3}{2}|s_2|$. -/
theorem not_posSemidef_experimentalKernel_of_s_only {d : ℕ} (hd : 0 < d)
    (P : ExperimentalKernelParams) (ha : P.a₁ = 0) (hβ : P.β₁ = 0) (hc : P.c₁ = 0)
    (hγ : P.γ₁ = 0) (hd₁ : P.d₁ = 0) (hp₁ : P.p₁ = 0) (hp₄ : P.p₄ = 0) (hq₁ : P.q₁ = 0)
    (hs₁ : P.s₁ ≠ 0) (hs₂ : P.s₂ ≠ 0) (hs₃ : P.s₃ ≠ 0) :
    ¬ Matrix.PosSemidef (experimentalKernel (d := d) P) := by
  intro hK
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin d), experimentalKernel P x x = P.s₁ ^ 2 := fun x ↦ by
    simp [experimentalKernel_apply, ha, hβ, hc, hγ, hd₁, hp₁, hp₄, hq₁]
  have hpos_exp : 0 < 1 / P.s₃ ^ 2 := div_pos one_pos (sq_pos_of_ne_zero hs₃)
  have hs1_pos : 0 < P.s₁ ^ 2 := sq_pos_of_ne_zero hs₁
  let R' : ℝ := Real.sqrt (if 0 < P.s₂ then 3 / 2 * P.s₂ else -(1 / 2) * P.s₂)
  have hR'nonneg : 0 ≤ if 0 < P.s₂ then 3 / 2 * P.s₂ else -(1 / 2) * P.s₂ := by
    split_ifs with hs2p <;> nlinarith [lt_or_gt_of_ne hs₂]
  have hR'2 : R' ^ 2 = if 0 < P.s₂ then 3 / 2 * P.s₂ else -(1 / 2) * P.s₂ :=
    Real.sq_sqrt hR'nonneg
  let y' : EuclideanSpace ℝ (Fin d) := R' • e₀
  have hnorm_y' : ‖(0 : EuclideanSpace ℝ (Fin d)) - y'‖ ^ 2 =
      if 0 < P.s₂ then 3 / 2 * P.s₂ else -(1 / 2) * P.s₂ := by
    rw [zero_sub, norm_neg]
    simp only [y', norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs, hR'2]
  have hle' : experimentalKernel P 0 y' ≤ P.s₁ ^ 2 :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      hK.norm_le_of_re_diag_le (fun x ↦ by rw [RCLike.re_to_real, hdiag]) 0 y')
  have hsin' : Real.sin (Real.pi * P.s₂⁻¹ * ‖(0 : EuclideanSpace ℝ (Fin d)) - y'‖ ^ 2) = -1 := by
    rw [hnorm_y']
    split_ifs with hs2p
    · have harg : Real.pi * P.s₂⁻¹ * (3 / 2 * P.s₂) = Real.pi + Real.pi / 2 := by
        field_simp [hs₂]; ring
      rw [harg, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    · have harg : Real.pi * P.s₂⁻¹ * (-(1 / 2) * P.s₂) = -(Real.pi / 2) := by
        field_simp [hs₂]
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have hval : experimentalKernel P 0 y' = P.s₁ ^ 2 * Real.exp (1 / P.s₃ ^ 2) := by
    rw [experimentalKernel_apply, ha, hβ, hc, hγ, hd₁, hp₁, hp₄, hq₁, hsin']
    simp [div_eq_mul_inv]
  rw [hval] at hle'
  have hexp_gt : 1 < Real.exp (1 / P.s₃ ^ 2) := Real.one_lt_exp_iff.mpr hpos_exp
  nlinarith

private noncomputable def expProfile (r : ℝ) : ℝ :=
  2 * Real.exp (-r ^ 2 / 2) + (1 + r) ^ (-(1 / 2 : ℝ)) + (1 + r ^ 2)⁻¹ + (1 + r)⁻¹ +
    Real.exp (-Real.sin (Real.pi * r ^ 2) ^ 2) * Real.exp (-r ^ 2) +
    Real.exp (-Real.sin (Real.pi * r ^ 2))

private lemma exp_neg_half_lt_two_thirds : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
  norm_num at hsum ⊢
  linarith

private lemma exp_neg_twentyfive_div_thirtytwo_gt :
    (42 : ℝ) / 100 < Real.exp (-(25 / 32 : ℝ)) := by
  have h := Real.exp_bound (x := -(25 / 32 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at h
  have h1 := (abs_sub_le_iff.mp h).2
  norm_num at h1 ⊢
  linarith

private lemma expProfile_quarter_ge : 61 / 10 ≤ expProfile (1 / 4) := by
  dsimp only [expProfile]
  have hsin_le : Real.sin (Real.pi / 16) ≤ 1 / 4 := by
    have h1 := Real.sin_le (x := Real.pi / 16) (by positivity)
    linarith [Real.pi_lt_four]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / 16) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have h1 : 192 / 100 ≤ 2 * Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) := by
    have h := Real.add_one_le_exp (-(1 / 32 : ℝ))
    rw [show -(1 / 4 : ℝ) ^ 2 / 2 = -(1 / 32 : ℝ) by norm_num]; linarith
  have h2 : 89 / 100 ≤ (1 + (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 + (1 / 4 : ℝ)) = 5 / 4 by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    have hs : Real.sqrt (5 / 4) < 224 / 200 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h3 : 16 / 17 + 4 / 5 = (1 + (1 / 4 : ℝ) ^ 2)⁻¹ + (1 + (1 / 4 : ℝ))⁻¹ := by norm_num
  have h4 : 86 / 100 ≤ Real.exp (-Real.sin (Real.pi * (1 / 4 : ℝ) ^ 2) ^ 2) *
      Real.exp (-(1 / 4 : ℝ) ^ 2) := by
    have ha : 15 / 16 ≤ Real.exp (-Real.sin (Real.pi * (1 / 4 : ℝ) ^ 2) ^ 2) := by
      have hsq : Real.sin (Real.pi / 16) ^ 2 ≤ 1 / 16 := by nlinarith
      rw [show Real.pi * (1 / 4 : ℝ) ^ 2 = Real.pi / 16 by ring]
      linarith [Real.add_one_le_exp (-Real.sin (Real.pi / 16) ^ 2)]
    have hb : 93 / 100 ≤ Real.exp (-(1 / 4 : ℝ) ^ 2) := by
      rw [show -(1 / 4 : ℝ) ^ 2 = -(1 / 16 : ℝ) by norm_num]
      linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
    nlinarith
  have h5 : 75 / 100 ≤ Real.exp (-Real.sin (Real.pi * (1 / 4 : ℝ) ^ 2)) := by
    rw [show Real.pi * (1 / 4 : ℝ) ^ 2 = Real.pi / 16 by ring]
    linarith [Real.add_one_le_exp (-Real.sin (Real.pi / 16))]
  linarith

private lemma expProfile_one_le : expProfile 1 ≤ 442 / 100 := by
  dsimp only [expProfile]
  simp only [one_pow, mul_one, Real.sin_pi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, Real.exp_zero, one_mul]
  norm_num
  have h1 : 2 * Real.exp (-(1 / 2 : ℝ)) ≤ 4 / 3 := by
    have := exp_neg_half_lt_two_thirds; linarith
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 71 / 100 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    have hs : (141 : ℝ) / 100 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h4 : Real.exp (-1 : ℝ) ≤ 37 / 100 :=
    (lt_trans Real.exp_neg_one_lt_d9 (by norm_num)).le
  linarith

private lemma expProfile_five_quarter_ge : 465 / 100 ≤ expProfile (5 / 4) := by
  dsimp only [expProfile]
  have h1 : 84 / 100 ≤ 2 * Real.exp (-(5 / 4 : ℝ) ^ 2 / 2) := by
    have := exp_neg_twentyfive_div_thirtytwo_gt; norm_num at this ⊢; linarith
  have h2 : (1 + (5 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 / 3 := by
    rw [show (1 + (5 / 4 : ℝ)) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    norm_num
  have h3 : 16 / 41 + 4 / 9 = (1 + (5 / 4 : ℝ) ^ 2)⁻¹ + (1 + (5 / 4 : ℝ))⁻¹ := by norm_num
  have h4 : 0 ≤ Real.exp (-Real.sin (Real.pi * (5 / 4 : ℝ) ^ 2) ^ 2) *
      Real.exp (-(5 / 4 : ℝ) ^ 2) := by positivity
  have h5 : 231 / 100 ≤ Real.exp (-Real.sin (Real.pi * (5 / 4 : ℝ) ^ 2)) := by
    have harg : Real.pi * (5 / 4 : ℝ) ^ 2 = Real.pi + 9 * Real.pi / 16 := by ring
    have hsin_ge : Real.sin (2 * Real.pi / 3) ≤ Real.sin (9 * Real.pi / 16) := by
      rw [show Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) by
            rw [← Real.sin_pi_sub]; ring_nf,
          show Real.sin (9 * Real.pi / 16) = Real.sin (7 * Real.pi / 16) by
            rw [← Real.sin_pi_sub]; ring_nf]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hneg_sin : -Real.sin (Real.pi * (5 / 4 : ℝ) ^ 2) = Real.sin (9 * Real.pi / 16) := by
      rw [harg, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
    have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [← Real.sin_pi_sub, show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring,
        Real.sin_pi_div_three]
    have hsq3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    have hsin_lb : 85 / 100 ≤ -Real.sin (Real.pi * (5 / 4 : ℝ) ^ 2) := by linarith
    have hsum := Real.sum_le_exp_of_nonneg (x := (85 / 100 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
    have hexp := Real.exp_le_exp.mpr hsin_lb
    norm_num at hsum ⊢
    linarith
  linarith

private lemma expProfile_three_half_le : expProfile (3 / 2) ≤ 268 / 100 := by
  dsimp only [expProfile]
  have h1 : 2 * Real.exp (-(3 / 2 : ℝ) ^ 2 / 2) ≤ 68 / 100 := by
    have h1a : Real.exp (-(1 : ℝ)) < 37 / 100 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    have h1b : Real.exp (-(1 / 8 : ℝ)) ≤ 9 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    rw [show -(3 / 2 : ℝ) ^ 2 / 2 = -1 + -(1 / 8) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (-(1 : ℝ)), Real.exp_pos (-(1 / 8 : ℝ))]
  have h2 : (1 + (3 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 64 / 100 := by
    rw [show (1 + (3 / 2 : ℝ)) = 5 / 2 by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    have hs : (158 : ℝ) / 100 < Real.sqrt (5 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h3 : (1 + (3 / 2 : ℝ) ^ 2)⁻¹ + (1 + (3 / 2 : ℝ))⁻¹ = 4 / 13 + 2 / 5 := by norm_num
  have hsin94 : Real.sin (Real.pi * (3 / 2 : ℝ) ^ 2) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (3 / 2 : ℝ) ^ 2 = Real.pi + (Real.pi + Real.pi / 4) by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_add, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_four]
    ring
  have h4 : Real.exp (-Real.sin (Real.pi * (3 / 2 : ℝ) ^ 2) ^ 2) *
      Real.exp (-(3 / 2 : ℝ) ^ 2) ≤ 10 / 100 := by
    have ha : Real.exp (-Real.sin (Real.pi * (3 / 2 : ℝ) ^ 2) ^ 2) ≤ 2 / 3 := by
      rw [hsin94, div_pow, Real.sq_sqrt zero_le_two]
      norm_num
      exact exp_neg_half_lt_two_thirds.le
    have hb : Real.exp (-(3 / 2 : ℝ) ^ 2) ≤ 15 / 100 := by
      have he1 : Real.exp (-1 : ℝ) < 37 / 100 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
      have he2 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have hsq : Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) < 14 / 100 := by
        nlinarith [Real.exp_pos (-1 : ℝ)]
      rw [show -(3 / 2 : ℝ) ^ 2 = -1 + -1 + -(1 / 4 : ℝ) by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]
    nlinarith [Real.exp_pos (-Real.sin (Real.pi * (3 / 2 : ℝ) ^ 2) ^ 2),
      Real.exp_pos (-(3 / 2 : ℝ) ^ 2)]
  have h5 : Real.exp (-Real.sin (Real.pi * (3 / 2 : ℝ) ^ 2)) ≤ 55 / 100 := by
    rw [hsin94]
    have hs2 : (141 : ℝ) / 100 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hle_exp : Real.exp (-(Real.sqrt 2 / 2)) ≤ Real.exp (-(7 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hb := Real.exp_bound (x := -(7 / 10 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
    have hb1 := (abs_sub_le_iff.mp hb).1
    norm_num at hb1
    linarith
  linarith

/-- **Source erratum disproof for Section 3 at all-unit parameters.** Even when every one of the
24 parameters in `ExperimentalKernelParams` is set to $1$ (`defaultExperimentalKernelParams`),
`experimentalKernel` fails positive semidefiniteness in every dimension $d \ge 1$, witnessed by the
four rational points $(0, \frac{1}{4}, \frac{5}{4}, \frac{3}{2}) e_0$ with weights
$(1, -1, -1, 1)$. -/
theorem not_posSemidef_experimentalKernel_default {d : ℕ} (hd : 0 < d) :
    ¬ Matrix.PosSemidef (experimentalKernel (d := d) defaultExperimentalKernelParams) := by
  intro hK
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_diff : ∀ a b : ℝ, ‖a • e₀ - b • e₀‖ = |a - b| := fun a b ↦ by
    rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
  have hinner_smul : ∀ a b : ℝ, ⟪a • e₀, b • e₀⟫_ℝ = a * b := fun a b ↦ by
    simp [inner_smul_left, inner_smul_right, he₀]; ring
  rw [TauCeti.posSemidef_iff_finite_sum] at hK
  let xs : Fin 4 → ℝ := fun | 0 => 0 | 1 => 1 / 4 | 2 => 5 / 4 | 3 => 3 / 2
  let cs : Fin 4 → ℝ := fun | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
  have hquad := hK.2 (fun i ↦ xs i • e₀) cs
  let K₁ : ℝ → ℝ → ℝ := fun a b ↦ (a * b + 1) ^ 2 + expProfile |a - b|
  have hKeq : ∀ a b : ℝ,
      experimentalKernel (d := d) defaultExperimentalKernelParams (a • e₀) (b • e₀) = K₁ a b :=
    fun a b ↦ by
      dsimp only [K₁, expProfile]
      simp only [experimentalKernel_apply, defaultExperimentalKernelParams, hnorm_diff,
        hinner_smul, sq_abs, Real.rpow_neg_one]
      norm_num
      ring
  simp only [hKeq] at hquad
  have hsymm : ∀ a b : ℝ, K₁ a b = K₁ b a := fun a b ↦ by
    dsimp only [K₁]; rw [abs_sub_comm, mul_comm a b]
  have hexpand : (∑ i : Fin 4, ∑ j : Fin 4, star (cs i) * K₁ (xs i) (xs j) * cs j) =
      K₁ 0 0 + K₁ (1 / 4) (1 / 4) + K₁ (5 / 4) (5 / 4) + K₁ (3 / 2) (3 / 2) -
        2 * K₁ 0 (1 / 4) - 2 * K₁ 0 (5 / 4) + 2 * K₁ 0 (3 / 2) + 2 * K₁ (1 / 4) (5 / 4) -
        2 * K₁ (1 / 4) (3 / 2) - 2 * K₁ (5 / 4) (3 / 2) := by
    simp only [Fin.sum_univ_four, star_trivial, xs, cs, hsymm (1 / 4) 0, hsymm (5 / 4) 0,
      hsymm (3 / 2) 0, hsymm (5 / 4) (1 / 4), hsymm (3 / 2) (1 / 4), hsymm (3 / 2) (5 / 4)]
    ring
  rw [hexpand] at hquad
  have hsum_split :
      K₁ 0 0 + K₁ (1 / 4) (1 / 4) + K₁ (5 / 4) (5 / 4) + K₁ (3 / 2) (3 / 2) -
        2 * K₁ 0 (1 / 4) - 2 * K₁ 0 (5 / 4) + 2 * K₁ 0 (3 / 2) + 2 * K₁ (1 / 4) (5 / 4) -
        2 * K₁ (1 / 4) (3 / 2) - 2 * K₁ (5 / 4) (3 / 2) =
      (25 / 64 : ℝ) +
        (4 * expProfile 0 - 4 * expProfile (1 / 4) + 2 * expProfile 1 -
          4 * expProfile (5 / 4) + 2 * expProfile (3 / 2)) := by
    dsimp only [K₁]
    norm_num
    ring
  rw [hsum_split] at hquad
  have hφ0 : expProfile 0 = 7 := by dsimp only [expProfile]; norm_num
  linarith [expProfile_quarter_ge, expProfile_one_le, expProfile_five_quarter_ge,
    expProfile_three_half_le]

/-- **Sharp positive-semidefinite repair of the Section 3 24-parameter experimental kernel.**
Preserves the Gaussian, quadratic, inverse square-root distance, inverse multiquadric, and
rational Laplace terms while restoring the missing coordinate-product tent distance dependence in
the sixth term (`p₁² p₂ ∏ᵢ tentKernel (p₃²) (xᵢ, yᵢ)`), replacing `‖x - y‖²` with coordinatewise
`|xᵢ - yᵢ|` products in the locally periodic eighth term, and squaring `sin` with coordinatewise
`|xᵢ - yᵢ|` products in the ninth periodic term. -/
noncomputable def repairedExperimentalKernel {d : ℕ} (P : ExperimentalKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.a₁ ^ 2 * gaussianKernel (Real.sqrt 2 * P.a₂) x y +
    P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 +
    P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) +
    P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) +
    P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ +
    P.p₁ ^ 2 * P.p₂ * (∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x i) (y i)) +
    P.p₄ * gaussianKernel (Real.sqrt 2 * P.p₅) x y +
    P.q₁ ^ 2 * (∏ i : Fin d,
      Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x i - y i|) ^ 2 / P.q₃ ^ 2) *
        Real.exp (-(x i - y i) ^ 2 / P.q₄ ^ 2)) +
    P.s₁ ^ 2 * (∏ i : Fin d,
      Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x i - y i|) ^ 2 / P.s₃ ^ 2))

/-- Unapplied formula for `repairedExperimentalKernel`. -/
theorem repairedExperimentalKernel_def {d : ℕ} (P : ExperimentalKernelParams) :
    repairedExperimentalKernel (d := d) P = fun x y ↦
      P.a₁ ^ 2 * gaussianKernel (Real.sqrt 2 * P.a₂) x y +
        P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 +
        P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) +
        P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) +
        P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ +
        P.p₁ ^ 2 * P.p₂ * (∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x i) (y i)) +
        P.p₄ * gaussianKernel (Real.sqrt 2 * P.p₅) x y +
        P.q₁ ^ 2 * (∏ i : Fin d,
          Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x i - y i|) ^ 2 / P.q₃ ^ 2) *
            Real.exp (-(x i - y i) ^ 2 / P.q₄ ^ 2)) +
        P.s₁ ^ 2 * (∏ i : Fin d,
          Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x i - y i|) ^ 2 / P.s₃ ^ 2)) := by rfl

/-- Evaluation of `repairedExperimentalKernel`. -/
@[simp, grind =]
theorem repairedExperimentalKernel_apply {d : ℕ} (P : ExperimentalKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    repairedExperimentalKernel P x y =
      P.a₁ ^ 2 * gaussianKernel (Real.sqrt 2 * P.a₂) x y +
        P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 +
        P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) +
        P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) +
        P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ +
        P.p₁ ^ 2 * P.p₂ * (∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x i) (y i)) +
        P.p₄ * gaussianKernel (Real.sqrt 2 * P.p₅) x y +
        P.q₁ ^ 2 * (∏ i : Fin d,
          Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x i - y i|) ^ 2 / P.q₃ ^ 2) *
            Real.exp (-(x i - y i) ^ 2 / P.q₄ ^ 2)) +
        P.s₁ ^ 2 * (∏ i : Fin d,
          Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x i - y i|) ^ 2 / P.s₃ ^ 2)) := by rfl

/-- Symmetry of `repairedExperimentalKernel`. -/
theorem repairedExperimentalKernel_symm {d : ℕ} (P : ExperimentalKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    repairedExperimentalKernel P x y = repairedExperimentalKernel P y x := by
  have htent : (∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x i) (y i)) =
      ∏ i : Fin d, tentKernel (P.p₃ ^ 2) (y i) (x i) :=
    Finset.prod_congr rfl fun i _ ↦ tentKernel_symm (P.p₃ ^ 2) (x i) (y i)
  have hq : (∏ i : Fin d,
      Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x i - y i|) ^ 2 / P.q₃ ^ 2) *
        Real.exp (-(x i - y i) ^ 2 / P.q₄ ^ 2)) =
      ∏ i : Fin d,
        Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |y i - x i|) ^ 2 / P.q₃ ^ 2) *
          Real.exp (-(y i - x i) ^ 2 / P.q₄ ^ 2) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [abs_sub_comm, sub_sq_comm]
  have hs : (∏ i : Fin d,
      Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x i - y i|) ^ 2 / P.s₃ ^ 2)) =
      ∏ i : Fin d,
        Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |y i - x i|) ^ 2 / P.s₃ ^ 2) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [abs_sub_comm]
  simp only [repairedExperimentalKernel_apply, gaussianKernel_symm, real_inner_comm, norm_sub_rev,
    htent, hq, hs]

/-- Nonnegativity of `repairedExperimentalKernel` whenever $p_2 \ge 0$ and $p_4 \ge 0$. -/
theorem repairedExperimentalKernel_nonneg {d : ℕ} (P : ExperimentalKernelParams)
    (hp₂ : 0 ≤ P.p₂) (hp₄ : 0 ≤ P.p₄) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ repairedExperimentalKernel P x y := by
  rw [repairedExperimentalKernel_apply]
  have ht0 : 0 ≤ P.a₁ ^ 2 * gaussianKernel (Real.sqrt 2 * P.a₂) x y :=
    mul_nonneg (sq_nonneg _) (gaussianKernel_pos _ _ _).le
  have ht1 : 0 ≤ P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2 := by positivity
  have ht2 : 0 ≤ P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ)) := by positivity
  have ht3 : 0 ≤ P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃) := by positivity
  have ht4 : 0 ≤ P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹ := by positivity
  have ht5 : 0 ≤ P.p₁ ^ 2 * P.p₂ * (∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x i) (y i)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hp₂)
      (Finset.prod_nonneg fun i _ ↦ tentKernel_nonneg _ _ _)
  have ht6 : 0 ≤ P.p₄ * gaussianKernel (Real.sqrt 2 * P.p₅) x y :=
    mul_nonneg hp₄ (gaussianKernel_pos _ _ _).le
  have ht7 : 0 ≤ P.q₁ ^ 2 * (∏ i : Fin d,
      Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x i - y i|) ^ 2 / P.q₃ ^ 2) *
        Real.exp (-(x i - y i) ^ 2 / P.q₄ ^ 2)) :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ by positivity)
  have ht8 : 0 ≤ P.s₁ ^ 2 * (∏ i : Fin d,
      Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x i - y i|) ^ 2 / P.s₃ ^ 2)) :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ by positivity)
  linarith

/-- **Positive semidefiniteness of `repairedExperimentalKernel`.** For any dimension
$d \in \mathbb{N}$ and any parameters satisfying the natural domain conditions $\beta_2 \ge 0$,
$c_2 \ne 0$, $\gamma_2 \ne 0$, $\gamma_3 \ge 0$, $p_2 \ge 0$, $p_3 \ne 0$, and $p_4 \ge 0$,
`repairedExperimentalKernel P` is positive semidefinite on `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_repairedExperimentalKernel {d : ℕ} (P : ExperimentalKernelParams)
    (hβ₂ : 0 ≤ P.β₂) (hc₂ : P.c₂ ≠ 0) (hγ₂ : P.γ₂ ≠ 0) (hγ₃ : 0 ≤ P.γ₃)
    (hp₂ : 0 ≤ P.p₂) (hp₃ : P.p₃ ≠ 0) (hp₄ : 0 ≤ P.p₄) :
    Matrix.PosSemidef (repairedExperimentalKernel (d := d) P) := by
  have ht1 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.a₁ ^ 2 * gaussianKernel (Real.sqrt 2 * P.a₂) x y) :=
    (posSemidef_gaussianKernel (E := EuclideanSpace ℝ (Fin d)) (Real.sqrt 2 * P.a₂)).smul
      (sq_nonneg P.a₁)
  have ht2 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2) := by
    have hEq : (fun x y : EuclideanSpace ℝ (Fin d) ↦ P.β₁ ^ 2 * (⟪x, y⟫_ℝ + P.β₂) ^ 2) =
        P.β₁ ^ 2 • ((linearKernel (E := EuclideanSpace ℝ (Fin d)) +
          constKernel P.β₂) ^ 2) := by
      ext x y
      simp [linearKernel_apply, constKernel_apply]
    rw [hEq]
    exact (((posSemidef_linearKernel (E := EuclideanSpace ℝ (Fin d))).add
      (posSemidef_constKernel hβ₂)).hadamard_pow 2).smul (sq_nonneg P.β₁)
  have ht3 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.c₁ ^ 2 * (P.c₂ ^ 2 + P.c₃ ^ 2 * ‖x - y‖) ^ (-(1 / 2 : ℝ))) := by
    refine (posSemidef_rpow_neg_add (sq_pos_of_ne_zero hc₂) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x y ↦ by positivity) fun t ht ↦ ?_).smul (sq_nonneg P.c₁)
    have hEq : (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * (P.c₃ ^ 2 * ‖x - y‖))) =
        RadialBasis.maternC0Kernel (E := EuclideanSpace ℝ (Fin d)) (t * P.c₃ ^ 2) := by
      ext x y
      rw [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
      congr 1; ring
    rw [hEq]
    exact RadialBasis.posSemidef_maternC0Kernel (by positivity)
  have ht4 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.γ₁ ^ 2 * (P.γ₂ ^ 2 + ‖x - y‖ ^ 2) ^ (-P.γ₃)) := by
    rcases eq_or_lt_of_le hγ₃ with hγ3_0 | hγ3_pos
    · simp only [← hγ3_0, neg_zero, Real.rpow_zero, mul_one]
      rw [← constKernel_def (X := EuclideanSpace ℝ (Fin d)) (P.γ₁ ^ 2)]
      exact posSemidef_constKernel (sq_nonneg P.γ₁)
    · refine (posSemidef_rpow_neg_add (sq_pos_of_ne_zero hγ₂) hγ3_pos
        (fun x y ↦ sq_nonneg _) fun t ht ↦ ?_).smul (sq_nonneg P.γ₁)
      have hEq : (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * ‖x - y‖ ^ 2)) =
          gaussianKernel (E := EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt t) := by
        ext x y
        rw [gaussianKernel_apply, div_pow, one_pow, Real.sq_sqrt ht.le, div_div_eq_mul_div,
          div_one]
        ring_nf
      rw [hEq]
      exact posSemidef_gaussianKernel (1 / Real.sqrt t)
  have ht5 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.d₁ ^ 2 * (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹) := by
    have hEq : (fun x y : EuclideanSpace ℝ (Fin d) ↦ (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖)⁻¹) =
        fun x y ↦ (1 + P.d₂⁻¹ ^ 2 * ‖x - y‖) ^ (-(1 : ℝ)) := by
      ext x y; rw [Real.rpow_neg_one]
    refine (hEq ▸ posSemidef_rpow_neg_add one_pos one_pos (fun x y ↦ by positivity)
      fun t ht ↦ ?_).smul (sq_nonneg P.d₁)
    have hEq2 : (fun x y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-t * (P.d₂⁻¹ ^ 2 * ‖x - y‖))) =
        RadialBasis.maternC0Kernel (E := EuclideanSpace ℝ (Fin d)) (t * P.d₂⁻¹ ^ 2) := by
      ext x y
      rw [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
      congr 1; ring
    rw [hEq2]
    exact RadialBasis.posSemidef_maternC0Kernel (by positivity)
  have ht6 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.p₁ ^ 2 * P.p₂ * (∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x.ofLp i) (y.ofLp i))) := by
    have hprod : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, tentKernel (P.p₃ ^ 2) (x.ofLp i) (y.ofLp i)) :=
      TauCeti.posSemidef_schur_finset_prod fun i _ ↦
        posSemidef_comp (posSemidef_tentKernel_real (sq_pos_of_ne_zero hp₃))
          (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)
    exact hprod.smul (mul_nonneg (sq_nonneg P.p₁) hp₂)
  have ht7 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.p₄ * gaussianKernel (Real.sqrt 2 * P.p₅) x y) :=
    (posSemidef_gaussianKernel (E := EuclideanSpace ℝ (Fin d)) (Real.sqrt 2 * P.p₅)).smul hp₄
  have ht8 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.q₁ ^ 2 * (∏ i : Fin d,
        Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x.ofLp i - y.ofLp i|) ^ 2 / P.q₃ ^ 2) *
          Real.exp (-(x.ofLp i - y.ofLp i) ^ 2 / P.q₄ ^ 2))) := by
    have h1d : Matrix.PosSemidef (fun u v : ℝ ↦
        Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |u - v|) ^ 2 / P.q₃ ^ 2) *
          Real.exp (-(u - v) ^ 2 / P.q₄ ^ 2)) := by
      have hEq : (fun u v : ℝ ↦
          Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |u - v|) ^ 2 / P.q₃ ^ 2) *
            Real.exp (-(u - v) ^ 2 / P.q₄ ^ 2)) =
          fun u v ↦
            Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |u - v|) ^ 2 / P.q₃ ^ 2) *
              gaussianKernel (E := ℝ) P.q₄ u v := by
        ext u v; rw [gaussianKernel_apply, Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (posSemidef_exp_neg_sin_sq (Real.pi * P.q₂⁻¹) (sq_nonneg P.q₃)).hadamard
        (posSemidef_gaussianKernel (E := ℝ) P.q₄)
    have hprod : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d,
        Real.exp (-Real.sin (Real.pi * P.q₂⁻¹ * |x.ofLp i - y.ofLp i|) ^ 2 / P.q₃ ^ 2) *
          Real.exp (-(x.ofLp i - y.ofLp i) ^ 2 / P.q₄ ^ 2)) :=
      TauCeti.posSemidef_schur_finset_prod fun i _ ↦
        posSemidef_comp h1d (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)
    exact hprod.smul (sq_nonneg P.q₁)
  have ht9 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.s₁ ^ 2 * (∏ i : Fin d,
        Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x.ofLp i - y.ofLp i|) ^ 2 / P.s₃ ^ 2))) := by
    have hprod : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d,
        Real.exp (-Real.sin (Real.pi * P.s₂⁻¹ * |x.ofLp i - y.ofLp i|) ^ 2 / P.s₃ ^ 2)) :=
      TauCeti.posSemidef_schur_finset_prod fun i _ ↦
        posSemidef_comp (posSemidef_exp_neg_sin_sq (Real.pi * P.s₂⁻¹) (sq_nonneg P.s₃))
          (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)
    exact hprod.smul (sq_nonneg P.s₁)
  exact (((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add ht9

/-- Positive semidefiniteness of `repairedExperimentalKernel` at all-unit parameters
`defaultExperimentalKernelParams`. -/
theorem posSemidef_repairedExperimentalKernel_default {d : ℕ} :
    Matrix.PosSemidef (repairedExperimentalKernel (d := d) defaultExperimentalKernelParams) :=
  posSemidef_repairedExperimentalKernel defaultExperimentalKernelParams
    zero_le_one one_ne_zero one_ne_zero zero_le_one zero_le_one one_ne_zero zero_le_one

end ExperimentalKernel

end

end Papers.arxiv_2111_13037
