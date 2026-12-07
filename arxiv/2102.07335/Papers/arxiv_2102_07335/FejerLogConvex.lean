module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Shiva Sheybani, Hamid
   Reza Moradi, "Matrix Fej\'{e}r and Levin-Ste\v{c}kin Inequalities", arXiv:2102.07335v2,
   https://arxiv.org/abs/2102.07335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogConvex
public import Papers.arxiv_2102_07335.FejerConvex

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Fejér Inequalities via Logarithmically Convex Functions

This module formalizes Section 3 of Sababheh–Sheybani–Moradi (`arXiv:2102.07335v2`), establishing
matrix Fejér weak submajorization and eigenvalue partial-product inequalities for logarithmically
convex functions:

1. **Vector log-convex Fejér inequalities**: normalized Rayleigh quotient Fejér inequality
   (`fejer_normalized_midpoint_rayleigh_le`), log-convex Rayleigh quotient bound
   (`logConvex_fejer_rayleigh_le_integral_log`), scalar probability-measure log-Jensen inequality
   (`integral_p_mul_log_le_log_integral`), and combined vector log-convex Fejér bounds
   (`logConvex_integral_log_le_log_integral`, `logConvex_fejer_rayleigh_le_log_integral`).
2. **Positive definiteness and integral operator Jensen inequality for `cfc Real.log`**:
   preservation of `Matrix.PosDef` under strictly positive continuous functional calculus and
   normalized matrix integration (`posDef_cfc_of_spectrum_subset`, `posDef_fejer_rhs`), integral
   representation $\log x = \int_0^1 \frac{x - 1}{(1 - u) + u x} \, du$
   (`integral_sub_one_div_convex_combo_eq_log`), Fréchet subgradient inequality for `cfc Real.log`
   (`re_inner_cfc_log_le_add_subgradient`), and the Loewner-order integral operator Jensen
   inequality (`matrixIntervalIntegral_p_smul_cfc_log_le`).
3. **Theorem 3.1 and Corollary 3.1**: weak submajorization
   $\lambda\left(\log f\left(\frac{A + B}{2}\right)\right) \prec_w
   \lambda\left(\log \int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$
   (`matrix_fejer_logConvex_weakMajorization`), spectral identity
   $\lambda_j(\log P) = \log \lambda_j(P)$ (`eigenvalues₀_cfc_log`), and the partial-product
   eigenvalue inequality (`prod_eigenvalues₀_fejer_logConvex_le`).

## Main declarations

* `Papers.arxiv_2102_07335.fejer_normalized_midpoint_rayleigh_le`
* `Papers.arxiv_2102_07335.logConvex_fejer_rayleigh_le_integral_log`,
  `Papers.arxiv_2102_07335.integral_p_mul_log_le_log_integral`,
  `Papers.arxiv_2102_07335.logConvex_integral_log_le_log_integral`,
  `Papers.arxiv_2102_07335.logConvex_fejer_rayleigh_le_log_integral`
* `Papers.arxiv_2102_07335.posDef_cfc_of_spectrum_subset`,
  `Papers.arxiv_2102_07335.posDef_fejer_rhs`
* `Papers.arxiv_2102_07335.integral_sub_one_div_convex_combo_eq_log`,
  `Papers.arxiv_2102_07335.re_inner_cfc_log_le_add_subgradient`,
  `Papers.arxiv_2102_07335.matrixIntervalIntegral_p_smul_cfc_log_le`
* `Papers.arxiv_2102_07335.matrix_fejer_logConvex_weakMajorization`
* `Papers.arxiv_2102_07335.eigenvalues₀_cfc_log`,
  `Papers.arxiv_2102_07335.prod_eigenvalues₀_fejer_logConvex_le`

## Source correspondence

Read against `main.tex` (`arXiv:2102.07335v2`):

* Section 3, Theorem 3.1, lines 139–161:
  `fejer_normalized_midpoint_rayleigh_le`, `logConvex_fejer_rayleigh_le_integral_log`,
  `integral_p_mul_log_le_log_integral`, `logConvex_integral_log_le_log_integral`,
  `logConvex_fejer_rayleigh_le_log_integral`, `posDef_cfc_of_spectrum_subset`,
  `posDef_fejer_rhs`, `integral_sub_one_div_convex_combo_eq_log`,
  `re_inner_cfc_log_le_add_subgradient`, `matrixIntervalIntegral_p_smul_cfc_log_le`,
  `matrix_fejer_logConvex_weakMajorization`.
* Section 3, Corollary 3.1, lines 164–178: `eigenvalues₀_cfc_log`,
  `prod_eigenvalues₀_fejer_logConvex_le`.

## Formalization Notes

None in the statements of Theorem 3.1 or Corollary 3.1 (both hold
unconditionally as stated; in the proof display on line 158, the transition from the scalar
log-integral to the eigenvalues of $\log \int_0^1 p(t) f((1 - t)A + tB) \, dt$ is supplied via
Theorem 2.1 applied to the convex composition $\log \circ f$ combined with the integral operator
Jensen inequality `matrixIntervalIntegral_p_smul_cfc_log_le` for the operator-concave function
$\log$).
-/

public section

namespace Papers.arxiv_2102_07335

open MeasureTheory Set Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

private lemma continuousOn_finset_sum' {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma toEuclideanLin_real_smul {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    toEuclideanLin (c • M) x = (c : 𝕜) • toEuclideanLin M x := by
  ext i
  simp [toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]

/-! ### Section 3: Fejér Inequalities via Log-Convex Functions -/

/-- Normalized Rayleigh quotient Fejér inequality (Section 3, line 145): when $f$ is convex on $J$
and $\int_0^1 p(t) \, dt = 1$, for any unit vector $x$,
$f\left(\mathrm{re}\left\langle \frac{A + B}{2} x, x \right\rangle\right) \le
\int_0^1 p(t) f\left(\mathrm{re}\langle ((1 - t)A + tB) x, x \rangle\right) \, dt$. -/
theorem fejer_normalized_midpoint_rayleigh_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜) ≤
      ∫ t in (0 : ℝ)..1,
        p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜) := by
  have h := fejer_rayleigh_quotient_le hf hfc hA hB hsA hsB hp_symm hp_nonneg hpc hx
  rw [hp_int, one_mul, ← re_inner_toEuclideanLin_midpoint] at h
  simp_rw [← re_inner_toEuclideanLin_convex_combo] at h
  exact h

/-- Log-convex Rayleigh quotient Fejér inequality (Section 3, line 146): if $f$ is strictly positive
and logarithmically convex on $J$ and $\int_0^1 p(t) \, dt = 1$, then for any unit vector $x$,
$\log f\left(\mathrm{re}\left\langle \frac{A + B}{2} x, x \right\rangle\right) \le
\int_0^1 p(t) \log f\left(\mathrm{re}\langle ((1 - t)A + tB) x, x \rangle\right) \, dt$. -/
theorem logConvex_fejer_rayleigh_le_integral_log {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : Convex.LogConvexOn J f)
    (hf_pos : ∀ y ∈ J, 0 < f y) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    Real.log (f (RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜)) ≤
      ∫ t in (0 : ℝ)..1,
        p t * Real.log (f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)) :=
  fejer_normalized_midpoint_rayleigh_le (hf.convexOn_log hf_pos)
    (hfc.log fun y hy ↦ (hf_pos y hy).ne') hA hB hsA hsB hp_symm hp_nonneg hpc hp_int hx

/-- Scalar probability-measure Jensen inequality for `Real.log` on $[0, 1]$: for a continuous
strictly positive function $g : [0, 1] \to (0, \infty)$ and a continuous nonnegative weight $p$
with $\int_0^1 p(t) \, dt = 1$,
$\int_0^1 p(t) \log g(t) \, dt \le \log\left(\int_0^1 p(t) g(t) \, dt\right)$. -/
theorem integral_p_mul_log_le_log_integral {g p : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc 0 1)) (hg_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t)
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) (hpc : ContinuousOn p (Icc 0 1))
    (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1) :
    (∫ t in (0 : ℝ)..1, p t * Real.log (g t)) ≤
      Real.log (∫ t in (0 : ℝ)..1, p t * g t) := by
  let μ : ℝ := ∫ t in (0 : ℝ)..1, p t * g t
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hgc
  have hgt₀ : 0 < g t₀ := hg_pos t₀ ht₀_mem
  have hint_p : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
  have hint_pg : IntervalIntegrable (fun t ↦ p t * g t) volume 0 1 :=
    (hpc.mul hgc).intervalIntegrable_of_Icc zero_le_one
  have hint_plogg : IntervalIntegrable (fun t ↦ p t * Real.log (g t)) volume 0 1 :=
    (hpc.mul (hgc.log fun t ht ↦ (hg_pos t ht).ne')).intervalIntegrable_of_Icc zero_le_one
  have hμ_ge : g t₀ ≤ μ := by
    have hmono : ∫ t in (0 : ℝ)..1, p t * g t₀ ≤ ∫ t in (0 : ℝ)..1, p t * g t :=
      intervalIntegral.integral_mono_on zero_le_one (hint_p.mul_const (g t₀)) hint_pg
        fun t ht ↦ mul_le_mul_of_nonneg_left (ht₀_min ht) (hp_nonneg t ht)
    rwa [intervalIntegral.integral_mul_const, hp_int, one_mul] at hmono
  have hμ_pos : 0 < μ := hgt₀.trans_le hμ_ge
  have hbound : ∫ t in (0 : ℝ)..1, p t * Real.log (g t) ≤
      ∫ t in (0 : ℝ)..1, (p t * (Real.log μ - 1) + (p t * g t) / μ) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_plogg
      ((hint_p.mul_const (Real.log μ - 1)).add (hint_pg.div_const μ)) fun t ht ↦ ?_
    have hgt : 0 < g t := hg_pos t ht
    have hlog_div : Real.log (g t) - Real.log μ ≤ g t / μ - 1 := by
      rw [← Real.log_div hgt.ne' hμ_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hgt hμ_pos)
    have hlog_le : Real.log (g t) ≤ (Real.log μ - 1) + g t / μ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le (hp_nonneg t ht)
    calc
      p t * Real.log (g t) ≤ p t * ((Real.log μ - 1) + g t / μ) := hmul
      _ = p t * (Real.log μ - 1) + (p t * g t) / μ := by ring
  rw [intervalIntegral.integral_add (hint_p.mul_const (Real.log μ - 1)) (hint_pg.div_const μ),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div, hp_int, one_mul] at hbound
  change (∫ t in (0 : ℝ)..1, p t * Real.log (g t)) ≤ Real.log μ - 1 + μ / μ at hbound
  rw [div_self hμ_pos.ne'] at hbound
  linarith

/-- Vector log-Jensen inequality (Section 3, lines 148–152): for a continuous strictly positive
function $f$ on a convex set $J \subseteq \mathbb{R}$, continuous nonnegative $p$ with
$\int_0^1 p(t) \, dt = 1$, Hermitian $A, B$ with spectra in $J$, and any unit vector $x$,
$\int_0^1 p(t) \log f\left(\mathrm{re}\langle ((1 - t)A + tB) x, x \rangle\right) \, dt \le
\log \int_0^1 p(t) f\left(\mathrm{re}\langle ((1 - t)A + tB) x, x \rangle\right) \, dt$. -/
theorem logConvex_integral_log_le_log_integral {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf_pos : ∀ y ∈ J, 0 < f y) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1,
        p t * Real.log (f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜))) ≤
      Real.log (∫ t in (0 : ℝ)..1,
        p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)
      (Icc 0 1) J := fun t ht ↦ by
    have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
    exact re_inner_mem_of_spectrum_subset hC.1 hJ hC.2 hx
  have hcont_ray : Continuous (fun t : ℝ ↦
      RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜) := by
    simp_rw [re_inner_toEuclideanLin_convex_combo]; fun_prop
  exact integral_p_mul_log_le_log_integral (hfc.comp hcont_ray.continuousOn hmaps)
    (fun t ht ↦ hf_pos _ (hmaps ht)) hp_nonneg hpc hp_int

/-- Combined vector log-convex Fejér inequality (Section 3, lines 148–152):
$\log f\left(\mathrm{re}\left\langle \frac{A + B}{2} x, x \right\rangle\right) \le
\log \int_0^1 p(t) f\left(\mathrm{re}\langle ((1 - t)A + tB) x, x \rangle\right) \, dt$. -/
theorem logConvex_fejer_rayleigh_le_log_integral {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : Convex.LogConvexOn J f)
    (hf_pos : ∀ y ∈ J, 0 < f y) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    Real.log (f (RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜)) ≤
      Real.log (∫ t in (0 : ℝ)..1,
        p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)) :=
  (logConvex_fejer_rayleigh_le_integral_log hf hf_pos hfc hA hB hsA hsB
    hp_symm hp_nonneg hpc hp_int hx).trans
    (logConvex_integral_log_le_log_integral hf.convex hf_pos hfc hA hB hsA hsB
      hp_nonneg hpc hp_int hx)

/-- If $A$ is Hermitian with spectrum in $J$ and $f$ is continuous and strictly positive on $J$,
then $f(A)$ is positive definite. -/
theorem posDef_cfc_of_spectrum_subset {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {J : Set ℝ} (hsA : spectrum ℝ A ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) (hf_pos : ∀ x ∈ J, 0 < f x) :
    (cfc f A).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    ((cfc_isStrictlyPositive_iff f A (hfc.mono hsA) hA).mpr fun x hx ↦ hf_pos x (hsA hx))

private theorem posDef_matrixIntervalIntegral_smul {n 𝕜 : Type*} [RCLike 𝕜] [Finite n]
    {M : ℝ → Matrix n n 𝕜} (hMc : ContinuousOn M (Icc 0 1))
    (hM_pos : ∀ t ∈ Icc (0 : ℝ) 1, (M t).PosDef)
    {p : ℝ → ℝ} (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) (hpc : ContinuousOn p (Icc 0 1))
    (hp_pos : 0 < ∫ t in (0 : ℝ)..1, p t) :
    (matrixIntervalIntegral (fun t ↦ p t • M t) 0 1).PosDef := by
  cases nonempty_fintype n
  have hcont_pM : ContinuousOn (fun t ↦ p t • M t) (Icc 0 1) := hpc.smul hMc
  have hint_pM : ∀ i j, IntervalIntegrable (fun t ↦ (p t • M t) i j) volume 0 1 := fun i j ↦ by
    have hcont_entry : Continuous (fun A : Matrix n n 𝕜 ↦ A i j) := by fun_prop
    exact (hcont_entry.comp_continuousOn hcont_pM).intervalIntegrable_of_Icc zero_le_one
  have hH : (matrixIntervalIntegral (fun t ↦ p t • M t) 0 1).IsHermitian :=
    isHermitian_matrixIntervalIntegral zero_le_one
      (fun t ht ↦ isHermitian_real_smul (hM_pos t ht).1 (p t)) hint_pM
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx ↦ ?_⟩
  rw [RCLike.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [re_dotProduct_matrixIntervalIntegral hint_pM x]
    let φ : ℝ → ℝ := fun t ↦ RCLike.re (star x ⬝ᵥ (M t *ᵥ x))
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      have hquad : Continuous (fun A : Matrix n n 𝕜 ↦ RCLike.re (star x ⬝ᵥ (A *ᵥ x))) := by
        fun_prop
      exact hquad.comp_continuousOn hMc
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hφ_cont
    have hφt₀_pos : 0 < φ t₀ := (hM_pos t₀ ht₀_mem).re_dotProduct_pos hx
    have hint_p : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
    have hint_pφ : IntervalIntegrable (fun t ↦ p t * φ t) volume 0 1 :=
      (hpc.mul hφ_cont).intervalIntegrable_of_Icc zero_le_one
    have hmono : ∫ t in (0 : ℝ)..1, p t * φ t₀ ≤ ∫ t in (0 : ℝ)..1, p t * φ t :=
      intervalIntegral.integral_mono_on zero_le_one (hint_p.mul_const (φ t₀)) hint_pφ
        fun t ht ↦ mul_le_mul_of_nonneg_left (ht₀_min ht) (hp_nonneg t ht)
    rw [intervalIntegral.integral_mul_const] at hmono
    have hrew : (∫ t in (0 : ℝ)..1, RCLike.re (star x ⬝ᵥ ((p t • M t) *ᵥ x))) =
        ∫ t in (0 : ℝ)..1, p t * φ t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [φ]
      rw [smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.mul_re,
        RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
    rw [hrew]
    exact (mul_pos hp_pos hφt₀_pos).trans_le hmono
  · have hself : star (star x ⬝ᵥ (matrixIntervalIntegral (fun t ↦ p t • M t) 0 1 *ᵥ x)) =
        star x ⬝ᵥ (matrixIntervalIntegral (fun t ↦ p t • M t) 0 1 *ᵥ x) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    exact RCLike.conj_eq_iff_im.mp hself

/-- When $f$ is continuous and strictly positive on $J$ and $p$ is continuous and nonnegative on
$[0, 1]$ with $\int_0^1 p(t) \, dt = 1$, the matrix integral
$\int_0^1 p(t) f((1 - t)A + tB) \, dt$ is positive definite. -/
theorem posDef_fejer_rhs {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) (hf_pos : ∀ x ∈ J, 0 < f x)
    {p : ℝ → ℝ} (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) (hpc : ContinuousOn p (Icc 0 1))
    (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1) :
    (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1).PosDef := by
  refine posDef_matrixIntervalIntegral_smul
    (continuousOn_cfc_convex_combo hA hB hJ hsA hsB hfc) (fun t ht ↦ ?_)
    hp_nonneg hpc (by rw [hp_int]; exact zero_lt_one)
  have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
  exact posDef_cfc_of_spectrum_subset hC.1 hC.2 hfc hf_pos

/-! #### Integral Operator Jensen Inequality for `cfc Real.log` -/

/-- Integral representation $\log x = \int_0^1 \frac{x - 1}{(1 - u) + u x} \, du$ for $x > 0$. -/
theorem integral_sub_one_div_convex_combo_eq_log {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..1, (x - 1) / ((1 - u) + u * x)) = Real.log x := by
  have hden_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * x := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp
    · linarith [sub_nonneg.mpr hu.2, mul_pos hu0 hx]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.log ((1 - u) + u * x))
        ((x - 1) / ((1 - u) + u * x)) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hd_inner : HasDerivAt (fun u : ℝ ↦ (1 - u) + u * x) (x - 1) u := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      have h2 : HasDerivAt (fun u : ℝ ↦ u * x) (1 * x) u := (hasDerivAt_id u).mul_const x
      convert h1.add h2 using 1; ring
    exact hd_inner.log (hden_pos u hu).ne'
  have hcont : ContinuousOn (fun u : ℝ ↦ (x - 1) / ((1 - u) + u * x)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ (hden_pos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one),
    sub_self, zero_add, one_mul, sub_zero, zero_mul, add_zero, Real.log_one, sub_zero]

private lemma resolvent_norm_sq_identity {𝕜 : Type*} [RCLike 𝕜] (u l : ℝ) (b g : 𝕜) :
    ((1 - u) + u * l) * ((l - 1) * ‖b‖ ^ 2 + u * ‖g‖ ^ 2) -
      (l - 1) * ‖b + (u : 𝕜) * g‖ ^ 2 =
    u * ‖((l - 1 : ℝ) : 𝕜) * b - g‖ ^ 2 := by
  have hid :
      (((1 - u) + u * l : ℝ) : 𝕜) *
        (((l - 1 : ℝ) : 𝕜) * (b * star b) + (u : 𝕜) * (g * star g)) -
      ((l - 1 : ℝ) : 𝕜) * ((b + (u : 𝕜) * g) * star (b + (u : 𝕜) * g)) =
      (u : 𝕜) * ((((l - 1 : ℝ) : 𝕜) * b - g) * star (((l - 1 : ℝ) : 𝕜) * b - g)) := by
    simp only [map_add, map_sub, map_mul, RCLike.star_def, RCLike.conj_ofReal]
    push_cast; ring
  simp only [RCLike.star_def, RCLike.mul_conj] at hid
  exact_mod_cast hid

private lemma repr_add_real_smul_apply {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (w y : EuclideanSpace 𝕜 n)
    (u : ℝ) (k : n) :
    (b.repr (w + u • y)) k = (b.repr w) k + (u : 𝕜) * (b.repr y) k := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) u y, map_add, map_smul]; rfl

private lemma resolvent_spectral_sum_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {X : Matrix n n 𝕜} (hX : X.PosDef) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (w y : EuclideanSpace 𝕜 n) :
    ∑ k : n, ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k)) *
        ‖(hX.1.eigenvectorBasis.repr (w + u • y)) k‖ ^ 2 ≤
      RCLike.re ⟪toEuclideanLin X w, w⟫_𝕜 -
        (∑ k : n, ‖(hX.1.eigenvectorBasis.repr w) k‖ ^ 2) +
        u * (∑ k : n, ‖(hX.1.eigenvectorBasis.repr y) k‖ ^ 2) := by
  let f := hX.1.eigenvectorBasis
  have hterm : ∀ k : n,
      ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k)) *
        ‖(f.repr (w + u • y)) k‖ ^ 2 ≤
      (hX.1.eigenvalues k - 1) * ‖(f.repr w) k‖ ^ 2 + u * ‖(f.repr y) k‖ ^ 2 := fun k ↦ by
    let l := hX.1.eigenvalues k
    have hl : 0 < l := hX.eigenvalues_pos k
    have hden : 0 < (1 - u) + u * l := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · linarith [sub_nonneg.mpr hu.2, mul_pos hu0 hl]
    rw [repr_add_real_smul_apply f w y u k, div_mul_eq_mul_div, div_le_iff₀ hden]
    have hid := resolvent_norm_sq_identity u l ((f.repr w) k) ((f.repr y) k)
    have hnonneg : 0 ≤ u * ‖((l - 1 : ℝ) : 𝕜) * (f.repr w) k - (f.repr y) k‖ ^ 2 :=
      mul_nonneg hu.1 (sq_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hX_re := re_inner_toEuclideanLin_eq_sum_eigenvalues hX.1 w
  have hsub : (∑ k : n, (hX.1.eigenvalues k - 1) * ‖(f.repr w) k‖ ^ 2) =
      RCLike.re ⟪toEuclideanLin X w, w⟫_𝕜 - ∑ k : n, ‖(f.repr w) k‖ ^ 2 := by
    rw [hX_re, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma sum_norm_sq_repr_eq_norm_sq {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (z : EuclideanSpace 𝕜 n) :
    (∑ k : n, ‖(b.repr z) k‖ ^ 2) = ‖z‖ ^ 2 := by
  have hnorm := b.repr.norm_map z
  rw [EuclideanSpace.norm_eq] at hnorm
  have hsq : (Real.sqrt (∑ k : n, ‖(b.repr z) k‖ ^ 2)) ^ 2 = ‖z‖ ^ 2 := by rw [hnorm]
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hsq

private lemma resolvent_comparison_at_u {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {X P : Matrix n n 𝕜} (hX : X.PosDef) (hP : P.PosDef) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (v : EuclideanSpace 𝕜 n) :
    let e := hP.1.eigenvectorBasis
    let w : EuclideanSpace 𝕜 n :=
      e.repr.symm (WithLp.toLp 2 fun i ↦ ((((1 - u) + u * hP.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) *
        (e.repr v) i)
    ∑ k : n, ‖(hX.1.eigenvectorBasis.repr v) k‖ ^ 2 *
        ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k)) ≤
      (∑ i : n, ‖(e.repr v) i‖ ^ 2 *
        ((hP.1.eigenvalues i - 1) / ((1 - u) + u * hP.1.eigenvalues i))) +
      (RCLike.re ⟪toEuclideanLin X w, w⟫_𝕜 - RCLike.re ⟪toEuclideanLin P w, w⟫_𝕜) := by
  intro e w
  let y : EuclideanSpace 𝕜 n :=
    e.repr.symm (WithLp.toLp 2 fun i ↦ ((hP.1.eigenvalues i - 1 : ℝ) : 𝕜) * (e.repr w) i)
  have hden_pos : ∀ i : n, 0 < (1 - u) + u * hP.1.eigenvalues i := fun i ↦ by
    have hμ : 0 < hP.1.eigenvalues i := hP.eigenvalues_pos i
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp
    · linarith [sub_nonneg.mpr hu.2, mul_pos hu0 hμ]
  have hw_repr : ∀ i : n,
      (e.repr w) i = ((((1 - u) + u * hP.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) * (e.repr v) i := fun i ↦ by
    change (e.repr (e.repr.symm _)) i = _; rw [e.repr.apply_symm_apply]
  have hy_repr : ∀ i : n,
      (e.repr y) i = ((hP.1.eigenvalues i - 1 : ℝ) : 𝕜) * (e.repr w) i := fun i ↦ by
    change (e.repr (e.repr.symm _)) i = _; rw [e.repr.apply_symm_apply]
  have hwy_eq_v : w + u • y = v := by
    apply e.repr.injective; ext i
    rw [repr_add_real_smul_apply e w y u i, hy_repr i, hw_repr i]
    have hne : (((1 - u) + u * hP.1.eigenvalues i : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (hden_pos i).ne'
    have hcomb : ((1 : 𝕜) + (u : 𝕜) * ((hP.1.eigenvalues i - 1 : ℝ) : 𝕜)) =
        (((1 - u) + u * hP.1.eigenvalues i : ℝ) : 𝕜) := by push_cast; ring
    calc
      ((((1 - u) + u * hP.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) * (e.repr v) i +
          (u : 𝕜) * (((hP.1.eigenvalues i - 1 : ℝ) : 𝕜) *
            (((((1 - u) + u * hP.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) * (e.repr v) i))
        = ((1 : 𝕜) + (u : 𝕜) * ((hP.1.eigenvalues i - 1 : ℝ) : 𝕜)) *
            ((((1 - u) + u * hP.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) * (e.repr v) i := by ring
      _ = (((1 - u) + u * hP.1.eigenvalues i : ℝ) : 𝕜) *
            (((1 - u) + u * hP.1.eigenvalues i : ℝ) : 𝕜)⁻¹ * (e.repr v) i := by
          rw [hcomb, RCLike.ofReal_inv]
      _ = (e.repr v) i := by rw [mul_inv_cancel₀ hne, one_mul]
  have hX_ineq := resolvent_spectral_sum_le hX hu w y
  rw [hwy_eq_v, sum_norm_sq_repr_eq_norm_sq hX.1.eigenvectorBasis w,
    sum_norm_sq_repr_eq_norm_sq hX.1.eigenvectorBasis y] at hX_ineq
  have hP_eq :
      (∑ i : n, ‖(e.repr v) i‖ ^ 2 *
        ((hP.1.eigenvalues i - 1) / ((1 - u) + u * hP.1.eigenvalues i))) =
      RCLike.re ⟪toEuclideanLin P w, w⟫_𝕜 - ‖w‖ ^ 2 + u * ‖y‖ ^ 2 := by
    rw [← sum_norm_sq_repr_eq_norm_sq e w, ← sum_norm_sq_repr_eq_norm_sq e y,
      re_inner_toEuclideanLin_eq_sum_eigenvalues hP.1 w,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid := resolvent_norm_sq_identity u (hP.1.eigenvalues i) ((e.repr w) i) ((e.repr y) i)
    have hzero : ((hP.1.eigenvalues i - 1 : ℝ) : 𝕜) * (e.repr w) i - (e.repr y) i = 0 :=
      sub_eq_zero.mpr (hy_repr i).symm
    rw [hzero, norm_zero] at hid
    have hvi : (e.repr v) i = (e.repr w) i + (u : 𝕜) * (e.repr y) i := by
      rw [← hwy_eq_v]; exact repr_add_real_smul_apply e w y u i
    rw [← hvi] at hid
    rw [mul_div_assoc', div_eq_iff (hden_pos i).ne']
    linarith
  have hX_comm :
      (∑ k : n, ‖(hX.1.eigenvectorBasis.repr v) k‖ ^ 2 *
        ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k))) =
      ∑ k : n, ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k)) *
        ‖(hX.1.eigenvectorBasis.repr v) k‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Fréchet subgradient inequality for `cfc Real.log` at a positive definite matrix $P$:
for any vector $v$, there exist coefficients $K_{i, j} \in \mathbb{K}$ (depending only on $P$
and $v$) such that for every positive definite matrix $X$,
$\mathrm{re}\langle (\log X) v, v \rangle \le \mathrm{re}\langle (\log P) v, v \rangle +
\sum_{i, j} \mathrm{re}(K_{i, j} (X_{i, j} - P_{i, j}))$. -/
theorem re_inner_cfc_log_le_add_subgradient {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P : Matrix n n 𝕜} (hP : P.PosDef) (v : EuclideanSpace 𝕜 n) :
    ∃ K : n → n → 𝕜, ∀ {X : Matrix n n 𝕜}, X.PosDef →
      RCLike.re ⟪toEuclideanLin (cfc Real.log X) v, v⟫_𝕜 ≤
        RCLike.re ⟪toEuclideanLin (cfc Real.log P) v, v⟫_𝕜 +
          ∑ i : n, ∑ j : n, RCLike.re (K i j * (X i j - P i j)) := by
  let e := hP.1.eigenvectorBasis
  let w : ℝ → EuclideanSpace 𝕜 n := fun u ↦
    e.repr.symm (WithLp.toLp 2 fun i ↦ ((((1 - u) + u * hP.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) *
      (e.repr v) i)
  have hden_pos : ∀ i : n, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * hP.1.eigenvalues i :=
    fun i u hu ↦ by
      have hμ : 0 < hP.1.eigenvalues i := hP.eigenvalues_pos i
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · linarith [sub_nonneg.mpr hu.2, mul_pos hu0 hμ]
  have hw_cont : ∀ i : n, ContinuousOn (fun u : ℝ ↦ (w u).ofLp i) (Icc 0 1) := fun i ↦ by
    have hw_vec_eq : ∀ u : ℝ, w u =
        ∑ j : n, (((((1 - u) + u * hP.1.eigenvalues j)⁻¹ : ℝ) : 𝕜) * (e.repr v) j) • e j :=
      fun u ↦ by
        refine (e.sum_repr (w u)).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        have hrepr_j : (e.repr (w u)) j =
            ((((1 - u) + u * hP.1.eigenvalues j)⁻¹ : ℝ) : 𝕜) * (e.repr v) j := by
          change (e.repr (e.repr.symm _)) j = _; rw [e.repr.apply_symm_apply]
        rw [hrepr_j]
    have hw_vec_cont : ContinuousOn w (Icc 0 1) := by
      rw [funext hw_vec_eq]
      refine continuousOn_finset_sum' Finset.univ fun j _ ↦ ?_
      have hinv : ContinuousOn (fun u : ℝ ↦ ((1 - u) + u * hP.1.eigenvalues j)⁻¹) (Icc 0 1) :=
        (by fun_prop : Continuous (fun u : ℝ ↦ (1 - u) + u * hP.1.eigenvalues j)).continuousOn.inv₀
          fun u hu ↦ (hden_pos j u hu).ne'
      exact (((RCLike.continuous_ofReal (K := 𝕜)).comp_continuousOn hinv).mul
        continuousOn_const).smul continuousOn_const
    exact (by fun_prop : Continuous fun z : EuclideanSpace 𝕜 n ↦ z.ofLp i).comp_continuousOn
      hw_vec_cont
  let W : ℝ → n → n → 𝕜 := fun u i j ↦ star ((w u).ofLp i) * (w u).ofLp j
  have hW_cont : ∀ i j : n, ContinuousOn (fun u ↦ W u i j) (Icc 0 1) := fun i j ↦
    (continuous_star.comp_continuousOn (hw_cont i)).mul (hw_cont j)
  have hW_int : ∀ i j : n, IntervalIntegrable (fun u ↦ W u i j) volume 0 1 := fun i j ↦
    (hW_cont i j).intervalIntegrable_of_Icc zero_le_one
  refine ⟨fun i j ↦ ∫ u in (0 : ℝ)..1, W u i j, fun {X} hX ↦ ?_⟩
  have hlog_eq : ∀ {M : Matrix n n 𝕜} (hM : M.PosDef),
      RCLike.re ⟪toEuclideanLin (cfc Real.log M) v, v⟫_𝕜 =
        ∫ u in (0 : ℝ)..1,
          ∑ k : n, ‖(hM.1.eigenvectorBasis.repr v) k‖ ^ 2 *
            ((hM.1.eigenvalues k - 1) / ((1 - u) + u * hM.1.eigenvalues k)) := fun {M} hM ↦ by
    rw [re_inner_toEuclideanLin_cfc_eq_sum hM.1 Real.log v]
    have hM_den : ∀ k : n, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * hM.1.eigenvalues k :=
      fun k u hu ↦ by
        have hl : 0 < hM.1.eigenvalues k := hM.eigenvalues_pos k
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · simp
        · linarith [sub_nonneg.mpr hu.2, mul_pos hu0 hl]
    have hM_int : ∀ k ∈ (Finset.univ : Finset n),
        IntervalIntegrable
          (fun u : ℝ ↦ ‖(hM.1.eigenvectorBasis.repr v) k‖ ^ 2 *
            ((hM.1.eigenvalues k - 1) / ((1 - u) + u * hM.1.eigenvalues k))) volume 0 1 :=
      fun k _ ↦ by
        have hc : ContinuousOn
            (fun u : ℝ ↦ (hM.1.eigenvalues k - 1) / ((1 - u) + u * hM.1.eigenvalues k))
            (Icc 0 1) :=
          continuousOn_const.div (by fun_prop) fun u hu ↦ (hM_den k u hu).ne'
        exact (hc.intervalIntegrable_of_Icc zero_le_one).const_mul _
    rw [intervalIntegral_finset_sum' Finset.univ hM_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_sub_one_div_convex_combo_eq_log (hM.eigenvalues_pos k)]
  have hX_int : IntervalIntegrable
      (fun u : ℝ ↦ ∑ k : n, ‖(hX.1.eigenvectorBasis.repr v) k‖ ^ 2 *
        ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k))) volume 0 1 := by
    refine intervalIntegrable_finset_sum' Finset.univ fun k _ ↦ ?_
    have hX_den : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * hX.1.eigenvalues k := fun u hu ↦ by
      have hl : 0 < hX.1.eigenvalues k := hX.eigenvalues_pos k
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · linarith [sub_nonneg.mpr hu.2, mul_pos hu0 hl]
    have hc : ContinuousOn
        (fun u : ℝ ↦ (hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k))
        (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun u hu ↦ (hX_den u hu).ne'
    exact (hc.intervalIntegrable_of_Icc zero_le_one).const_mul _
  have hP_int : IntervalIntegrable
      (fun u : ℝ ↦ ∑ i : n, ‖(e.repr v) i‖ ^ 2 *
        ((hP.1.eigenvalues i - 1) / ((1 - u) + u * hP.1.eigenvalues i))) volume 0 1 := by
    refine intervalIntegrable_finset_sum' Finset.univ fun i _ ↦ ?_
    have hc : ContinuousOn
        (fun u : ℝ ↦ (hP.1.eigenvalues i - 1) / ((1 - u) + u * hP.1.eigenvalues i))
        (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun u hu ↦ (hden_pos i u hu).ne'
    exact (hc.intervalIntegrable_of_Icc zero_le_one).const_mul _
  have hdiff_eq : ∀ u : ℝ,
      RCLike.re ⟪toEuclideanLin X (w u), w u⟫_𝕜 - RCLike.re ⟪toEuclideanLin P (w u), w u⟫_𝕜 =
        ∑ i : n, ∑ j : n, RCLike.re (W u i j * (X i j - P i j)) := fun u ↦ by
    rw [re_inner_toEuclideanLin_eq_re_dotProduct, re_inner_toEuclideanLin_eq_re_dotProduct,
      ← map_sub, ← dotProduct_sub, ← sub_mulVec]
    change RCLike.re (∑ i : n, star ((w u).ofLp i) * ∑ j : n, (X i j - P i j) * (w u).ofLp j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [W]; ring_nf
  have hterm_int : ∀ i j : n,
      IntervalIntegrable (fun u : ℝ ↦ RCLike.re (W u i j * (X i j - P i j))) volume 0 1 :=
    fun i j ↦ (RCLike.continuous_re.comp_continuousOn
      ((hW_cont i j).mul continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
  have hdiff_int : IntervalIntegrable
      (fun u : ℝ ↦ RCLike.re ⟪toEuclideanLin X (w u), w u⟫_𝕜 -
        RCLike.re ⟪toEuclideanLin P (w u), w u⟫_𝕜) volume 0 1 := by
    simp_rw [hdiff_eq]
    exact intervalIntegrable_finset_sum' Finset.univ fun i _ ↦
      intervalIntegrable_finset_sum' Finset.univ fun j _ ↦ hterm_int i j
  have hint_le :
      (∫ u in (0 : ℝ)..1,
        ∑ k : n, ‖(hX.1.eigenvectorBasis.repr v) k‖ ^ 2 *
          ((hX.1.eigenvalues k - 1) / ((1 - u) + u * hX.1.eigenvalues k))) ≤
      ∫ u in (0 : ℝ)..1,
        ((∑ i : n, ‖(e.repr v) i‖ ^ 2 *
          ((hP.1.eigenvalues i - 1) / ((1 - u) + u * hP.1.eigenvalues i))) +
        (RCLike.re ⟪toEuclideanLin X (w u), w u⟫_𝕜 -
          RCLike.re ⟪toEuclideanLin P (w u), w u⟫_𝕜)) :=
    intervalIntegral.integral_mono_on zero_le_one hX_int (hP_int.add hdiff_int)
      fun u hu ↦ resolvent_comparison_at_u hX hP hu v
  rw [intervalIntegral.integral_add hP_int hdiff_int, ← hlog_eq hX, ← hlog_eq hP] at hint_le
  have hdiff_integral :
      (∫ u in (0 : ℝ)..1,
        (RCLike.re ⟪toEuclideanLin X (w u), w u⟫_𝕜 -
          RCLike.re ⟪toEuclideanLin P (w u), w u⟫_𝕜)) =
      ∑ i : n, ∑ j : n, RCLike.re ((∫ u in (0 : ℝ)..1, W u i j) * (X i j - P i j)) := by
    simp_rw [hdiff_eq]
    rw [intervalIntegral_finset_sum' Finset.univ
      (fun i _ ↦ intervalIntegrable_finset_sum' Finset.univ fun j _ ↦ hterm_int i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum' Finset.univ (fun j _ ↦ hterm_int i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hre_comm := (RCLike.reCLM (K := 𝕜)).intervalIntegral_comp_comm
      ((hW_int i j).mul_const (X i j - P i j))
    change (∫ u in (0 : ℝ)..1, RCLike.reCLM (W u i j * (X i j - P i j))) =
      RCLike.reCLM ((∫ u in (0 : ℝ)..1, W u i j) * (X i j - P i j))
    rw [hre_comm, intervalIntegral.integral_mul_const]
  rwa [hdiff_integral] at hint_le

/-- **Integral operator Jensen inequality for `cfc Real.log`** along the matrix segment
$(1 - t)A + tB$: if $f$ is continuous and strictly positive on a convex set $J \subseteq \mathbb{R}$
and $p : [0, 1] \to [0, \infty)$ is continuous with $\int_0^1 p(t) \, dt = 1$, then
$\int_0^1 p(t) \log f((1 - t)A + tB) \, dt \le
\log\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$ in the Loewner partial order. -/
theorem matrixIntervalIntegral_p_smul_cfc_log_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf_pos : ∀ y ∈ J, 0 < f y) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1) :
    matrixIntervalIntegral (fun t ↦ p t • cfc Real.log (cfc f ((1 - t) • A + t • B))) 0 1 ≤
      cfc Real.log (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) := by
  let X : ℝ → Matrix n n 𝕜 := fun t ↦ cfc f ((1 - t) • A + t • B)
  let P : Matrix n n 𝕜 := matrixIntervalIntegral (fun t ↦ p t • X t) 0 1
  have hP_pos : P.PosDef := posDef_fejer_rhs hA hB hJ hsA hsB hfc hf_pos hp_nonneg hpc hp_int
  have hX_pos : ∀ t ∈ Icc (0 : ℝ) 1, (X t).PosDef := fun t ht ↦ by
    have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
    exact posDef_cfc_of_spectrum_subset hC.1 hC.2 hfc hf_pos
  have hlogf_cont : ContinuousOn (Real.log ∘ f) J := hfc.log fun y hy ↦ (hf_pos y hy).ne'
  have hcomp_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      cfc Real.log (X t) = cfc (Real.log ∘ f) ((1 - t) • A + t • B) := fun t ht ↦
    (isHermitian_cfc_comp
      (isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht).1 Real.log f).symm
  have hlogX_cont : ContinuousOn (fun t ↦ p t • cfc Real.log (X t)) (Icc 0 1) :=
    (continuousOn_p_smul_cfc hA hB hJ hsA hsB hlogf_cont hpc).congr
      fun t ht ↦ congrArg (p t • ·) (hcomp_eq t ht)
  have hint_logX : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • cfc Real.log (X t)) i j) volume 0 1 := fun i j ↦ by
    have hcont_entry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
    exact (hcont_entry.comp_continuousOn hlogX_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_pX := intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc
  have hint_p : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
  have hLHS_H : (matrixIntervalIntegral (fun t ↦ p t • cfc Real.log (X t)) 0 1).IsHermitian :=
    isHermitian_matrixIntervalIntegral zero_le_one
      (fun t _ ↦ isHermitian_real_smul (isHermitian_cfc Real.log (X t)) (p t)) hint_logX
  have hRHS_H : (cfc Real.log P).IsHermitian := isHermitian_cfc Real.log P
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hRHS_H.sub hLHS_H, fun x ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
    rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
      ← re_inner_toEuclideanLin_eq_re_dotProduct _ v,
      ← re_inner_toEuclideanLin_eq_re_dotProduct _ v,
      re_inner_toEuclideanLin_matrixIntervalIntegral hint_logX v]
    obtain ⟨K, hK⟩ := re_inner_cfc_log_le_add_subgradient hP_pos v
    have hquad_cont : ContinuousOn
        (fun t ↦ RCLike.re ⟪toEuclideanLin (p t • cfc Real.log (X t)) v, v⟫_𝕜) (Icc 0 1) := by
      simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct]
      have hq : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) := by
        fun_prop
      exact hq.comp_continuousOn hlogX_cont
    have hint_lhs : IntervalIntegrable
        (fun t ↦ RCLike.re ⟪toEuclideanLin (p t • cfc Real.log (X t)) v, v⟫_𝕜) volume 0 1 :=
      hquad_cont.intervalIntegrable_of_Icc zero_le_one
    have hXij_cont : ∀ i j : n, ContinuousOn (fun t ↦ X t i j) (Icc 0 1) := fun i j ↦ by
      have hentry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
      exact hentry.comp_continuousOn (continuousOn_cfc_convex_combo hA hB hJ hsA hsB hfc)
    have hsubgrad_int : ∀ i j : n,
        IntervalIntegrable (fun t ↦ p t * RCLike.re (K i j * (X t i j - P i j))) volume 0 1 :=
      fun i j ↦ (hpc.mul (RCLike.continuous_re.comp_continuousOn
        (continuousOn_const.mul
          ((hXij_cont i j).sub continuousOn_const)))).intervalIntegrable_of_Icc zero_le_one
    have hint_rhs : IntervalIntegrable
        (fun t ↦ p t * RCLike.re ⟪toEuclideanLin (cfc Real.log P) v, v⟫_𝕜 +
          ∑ i : n, ∑ j : n, p t * RCLike.re (K i j * (X t i j - P i j))) volume 0 1 :=
      (hint_p.mul_const _).add
        (intervalIntegrable_finset_sum' Finset.univ fun i _ ↦
          intervalIntegrable_finset_sum' Finset.univ fun j _ ↦ hsubgrad_int i j)
    have hmono :
        (∫ t in (0 : ℝ)..1, RCLike.re ⟪toEuclideanLin (p t • cfc Real.log (X t)) v, v⟫_𝕜) ≤
        ∫ t in (0 : ℝ)..1,
          (p t * RCLike.re ⟪toEuclideanLin (cfc Real.log P) v, v⟫_𝕜 +
            ∑ i : n, ∑ j : n, p t * RCLike.re (K i j * (X t i j - P i j))) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ ?_
      have hsmul : RCLike.re ⟪toEuclideanLin (p t • cfc Real.log (X t)) v, v⟫_𝕜 =
          p t * RCLike.re ⟪toEuclideanLin (cfc Real.log (X t)) v, v⟫_𝕜 := by
        rw [toEuclideanLin_real_smul, inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re,
          RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      rw [hsmul]
      have hmul := mul_le_mul_of_nonneg_left (hK (hX_pos t ht)) (hp_nonneg t ht)
      rw [mul_add, Finset.mul_sum] at hmul
      refine hmul.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [intervalIntegral.integral_add (hint_p.mul_const _)
      (intervalIntegrable_finset_sum' Finset.univ fun i _ ↦
        intervalIntegrable_finset_sum' Finset.univ fun j _ ↦ hsubgrad_int i j),
      intervalIntegral.integral_mul_const, hp_int, one_mul] at hmono
    have hsum_zero :
        (∫ t in (0 : ℝ)..1,
          ∑ i : n, ∑ j : n, p t * RCLike.re (K i j * (X t i j - P i j))) = 0 := by
      rw [intervalIntegral_finset_sum' Finset.univ
        (fun i _ ↦ intervalIntegrable_finset_sum' Finset.univ fun j _ ↦ hsubgrad_int i j)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [intervalIntegral_finset_sum' Finset.univ (fun j _ ↦ hsubgrad_int i j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hpX_re_int : IntervalIntegrable
          (fun t : ℝ ↦ RCLike.re (K i j * ((p t • X t) i j))) volume 0 1 := by
        have hpX_cont : ContinuousOn (fun t ↦ (p t • X t) i j) (Icc 0 1) := by
          have hentry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
          exact hentry.comp_continuousOn (continuousOn_p_smul_cfc hA hB hJ hsA hsB hfc hpc)
        exact (RCLike.continuous_re.comp_continuousOn
          (continuousOn_const.mul hpX_cont)).intervalIntegrable_of_Icc zero_le_one
      have hrew : (fun t : ℝ ↦ p t * RCLike.re (K i j * (X t i j - P i j))) =
          fun t : ℝ ↦ RCLike.re (K i j * ((p t • X t) i j)) -
            p t * RCLike.re (K i j * P i j) := by
        ext t
        rw [mul_sub, map_sub, mul_sub, Matrix.smul_apply, mul_smul_comm, RCLike.smul_re]
      rw [hrew, intervalIntegral.integral_sub hpX_re_int (hint_p.mul_const _),
        intervalIntegral.integral_mul_const, hp_int, one_mul]
      have hre_comm := (RCLike.reCLM (K := 𝕜)).intervalIntegral_comp_comm
        ((hint_pX i j).const_mul (K i j))
      change (∫ t in (0 : ℝ)..1, RCLike.reCLM (K i j * (p t • X t) i j)) -
        RCLike.re (K i j * P i j) = 0
      rw [hre_comm, intervalIntegral.integral_const_mul,
        ← matrixIntervalIntegral_apply (fun t ↦ p t • X t) 0 1 i j]
      exact sub_self (RCLike.re (K i j * P i j))
    rwa [hsum_zero, add_zero] at hmono
  · have hself : star (star x ⬝ᵥ ((cfc Real.log P -
        matrixIntervalIntegral (fun t ↦ p t • cfc Real.log (X t)) 0 1) *ᵥ x)) =
      star x ⬝ᵥ ((cfc Real.log P -
        matrixIntervalIntegral (fun t ↦ p t • cfc Real.log (X t)) 0 1) *ᵥ x) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, (hRHS_H.sub hLHS_H).eq,
        Matrix.dotProduct_mulVec]
    exact RCLike.conj_eq_iff_im.mp hself

/-- **Theorem 3.1** (Section 3, lines 139–161):
Let $f : J \to (0, \infty)$ be continuous and logarithmically convex on a convex set
$J \subseteq \mathbb{R}$, and let $p : [0, 1] \to [0, \infty)$ be continuous, symmetric about
$t = \frac{1}{2}$, and normalized so that $\int_0^1 p(t) \, dt = 1$. If
$A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in $J$, then
$\lambda\left(\log f\left(\frac{A + B}{2}\right)\right) \prec_w
\lambda\left(\log \int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$. -/
theorem matrix_fejer_logConvex_weakMajorization {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : Convex.LogConvexOn J f)
    (hf_pos : ∀ y ∈ J, 0 < f y) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1) :
    MatrixWeaklySubmajorizedBy
      (isHermitian_cfc Real.log (cfc f ((2⁻¹ : ℝ) • (A + B))))
      (isHermitian_cfc Real.log
        (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1)) := by
  have hlogf_conv : ConvexOn ℝ J (Real.log ∘ f) := hf.convexOn_log hf_pos
  have hlogf_cont : ContinuousOn (Real.log ∘ f) J := hfc.log fun y hy ↦ (hf_pos y hy).ne'
  have hthm1 := matrix_fejer_weakMajorization hlogf_conv hlogf_cont hA hB hsA hsB
    hp_symm hp_nonneg hpc
  have hMid : ((2⁻¹ : ℝ) • (A + B)).IsHermitian := isHermitian_midpoint hA hB
  have hLHS_mat : (∫ t in (0 : ℝ)..1, p t) • cfc (Real.log ∘ f) ((2⁻¹ : ℝ) • (A + B)) =
      cfc Real.log (cfc f ((2⁻¹ : ℝ) • (A + B))) := by
    rw [hp_int, one_smul, isHermitian_cfc_comp hMid Real.log f]
  have hMid_int_mat :
      matrixIntervalIntegral (fun t ↦ p t • cfc (Real.log ∘ f) ((1 - t) • A + t • B)) 0 1 =
      matrixIntervalIntegral
        (fun t ↦ p t • cfc Real.log (cfc f ((1 - t) • A + t • B))) 0 1 := by
    ext i j
    simp only [matrixIntervalIntegral_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [isHermitian_cfc_comp
      (isHermitian_and_spectrum_convex_combo_subset hA hB hf.convex hsA hsB ht).1 Real.log f]
  have hjensen := matrixIntervalIntegral_p_smul_cfc_log_le hf.convex hf_pos hfc hA hB hsA hsB
    hp_nonneg hpc hp_int
  have hMid_int_H :
      (matrixIntervalIntegral
        (fun t ↦ p t • cfc Real.log (cfc f ((1 - t) • A + t • B))) 0 1).IsHermitian := by
    rw [← hMid_int_mat]
    exact isHermitian_fejer_rhs hA hB hf.convex hsA hsB hlogf_cont hpc
  have heig_le := eigenvalueLE_of_le hMid_int_H
    (isHermitian_cfc Real.log
      (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1)) hjensen
  rw [matrixWeaklySubmajorizedBy_iff] at hthm1 ⊢
  intro k
  have hk := hthm1 k
  have hL_eq : (isHermitian_real_smul (isHermitian_cfc (Real.log ∘ f) ((2⁻¹ : ℝ) • (A + B)))
      (∫ t in (0 : ℝ)..1, p t)).eigenvalues₀ =
      (isHermitian_cfc Real.log (cfc f ((2⁻¹ : ℝ) • (A + B)))).eigenvalues₀ := by congr 1
  have hM_eq : (isHermitian_fejer_rhs hA hB hf.convex hsA hsB hlogf_cont hpc).eigenvalues₀ =
      hMid_int_H.eigenvalues₀ := by congr 1
  rw [hL_eq, hM_eq] at hk
  exact hk.trans (Finset.sum_le_sum fun j _ ↦ eigenvalueLE_iff.mp heig_le j)

/-- For any positive definite matrix $P \in \mathcal{M}_n(\mathbb{K})$, the decreasing eigenvalues
of $\log P$ are the logarithms of the decreasing eigenvalues of $P$:
$\lambda_j(\log P) = \log \lambda_j(P)$. -/
theorem eigenvalues₀_cfc_log {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P : Matrix n n 𝕜} (hP : P.PosDef) (j : Fin (Fintype.card n)) :
    (isHermitian_cfc Real.log P).eigenvalues₀ j = Real.log (hP.1.eigenvalues₀ j) := by
  let m : ℕ := Fintype.card n
  let e : Fin m ≃ n := Fintype.equivOfCardEq (Fintype.card_fin m)
  have he_eig : ∀ i : Fin m, hP.1.eigenvalues (e i) = hP.1.eigenvalues₀ i :=
    hP.1.eigenvalues_apply_equivOfCardEq
  have he_pos : ∀ i : Fin m, 0 < hP.1.eigenvalues₀ i := fun i ↦ by
    rw [← he_eig i]; exact hP.eigenvalues_pos (e i)
  let μ : Fin m → ℝ := fun i ↦ Real.log (hP.1.eigenvalues₀ i)
  have hμ_anti : Antitone μ := fun i₁ i₂ hi ↦
    Real.log_le_log (he_pos i₂) (hP.1.eigenvalues₀_antitone hi)
  let v : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 n) :=
    hP.1.eigenvectorBasis.reindex e.symm
  have hv_apply : ∀ i : Fin m, v i = hP.1.eigenvectorBasis (e i) := fun i ↦ by simp [v]
  have hlogP_eig : ∀ i : Fin m,
      toEuclideanLin (cfc Real.log P) (v i) = (μ i : 𝕜) • v i := fun i ↦ by
    rw [hv_apply]
    have h1 := toEuclideanLin_eigenvectorBasis hP.1 (e i)
    have h2 := hP.1.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log h1
    simpa only [μ, he_eig i] using h2
  have heq :=
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc Real.log P)).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace v hμ_anti hlogP_eig
  exact congr_fun heq j

/-- **Corollary 3.1** (Section 3, lines 164–178):
Let $f : J \to (0, \infty)$ be continuous and logarithmically convex on a convex set
$J \subseteq \mathbb{R}$, and let $p : [0, 1] \to [0, \infty)$ be continuous, symmetric about
$t = \frac{1}{2}$, and normalized so that $\int_0^1 p(t) \, dt = 1$. If
$A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in $J$, then for every
$k \in \{1, \dots, n\}$,
$\prod_{j \le k} \lambda_j\left(f\left(\frac{A + B}{2}\right)\right) \le
\prod_{j \le k} \lambda_j\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$. -/
theorem prod_eigenvalues₀_fejer_logConvex_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : Convex.LogConvexOn J f)
    (hf_pos : ∀ y ∈ J, 0 < f y) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) (hp_int : (∫ t in (0 : ℝ)..1, p t) = 1)
    (k : Fin (Fintype.card n)) :
    ∏ j ∈ Finset.Iic k,
        (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))).eigenvalues₀ j ≤
      ∏ j ∈ Finset.Iic k,
        (isHermitian_fejer_rhs hA hB hf.convex hsA hsB hfc hpc).eigenvalues₀ j := by
  have hL_pos : (cfc f ((2⁻¹ : ℝ) • (A + B))).PosDef :=
    posDef_cfc_of_spectrum_subset (isHermitian_midpoint hA hB)
      (spectrum_midpoint_subset hA hB hf.convex hsA hsB) hfc hf_pos
  have hR_pos :
      (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1).PosDef :=
    posDef_fejer_rhs hA hB hf.convex hsA hsB hfc hf_pos hp_nonneg hpc hp_int
  have hthm_log := matrixWeaklySubmajorizedBy_iff.mp
    (matrix_fejer_logConvex_weakMajorization hf hf_pos hfc hA hB hsA hsB
      hp_symm hp_nonneg hpc hp_int) k
  simp_rw [eigenvalues₀_cfc_log hL_pos, eigenvalues₀_cfc_log hR_pos] at hthm_log
  have hexp := Real.exp_le_exp.mpr hthm_log
  let e : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hL_eig_pos : ∀ j : Fin (Fintype.card n), 0 < hL_pos.1.eigenvalues₀ j := fun j ↦ by
    rw [← hL_pos.1.eigenvalues_apply_equivOfCardEq j]; exact hL_pos.eigenvalues_pos (e j)
  have hR_eig_pos : ∀ j : Fin (Fintype.card n), 0 < hR_pos.1.eigenvalues₀ j := fun j ↦ by
    rw [← hR_pos.1.eigenvalues_apply_equivOfCardEq j]; exact hR_pos.eigenvalues_pos (e j)
  rw [Real.exp_sum, Real.exp_sum] at hexp
  have hL_prod :
      (∏ j ∈ Finset.Iic k, Real.exp (Real.log (hL_pos.1.eigenvalues₀ j))) =
      ∏ j ∈ Finset.Iic k, (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))).eigenvalues₀ j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [Real.exp_log (hL_eig_pos j)]
  have hR_prod :
      (∏ j ∈ Finset.Iic k, Real.exp (Real.log (hR_pos.1.eigenvalues₀ j))) =
      ∏ j ∈ Finset.Iic k,
        (isHermitian_fejer_rhs hA hB hf.convex hsA hsB hfc hpc).eigenvalues₀ j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [Real.exp_log (hR_eig_pos j)]
  rwa [hL_prod, hR_prod] at hexp

end Papers.arxiv_2102_07335
