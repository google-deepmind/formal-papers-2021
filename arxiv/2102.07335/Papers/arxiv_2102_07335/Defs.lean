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

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.BlockMajorization
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Definitions, Matrix Interval Integrals, and Foundational Inequalities

This module formalizes the foundational definitions and Section 1 preliminary results of
Sababheh–Sheybani–Moradi (`arXiv:2102.07335v2`):

1. **Symmetric weight functions on $[0, 1]$**: `IsSymmetricOnUnit`, symmetry of weighted integrals
   under $t \mapsto 1 - t$, and the classical scalar Fejér double inequality on $[a, b]$ with its
   reduction to the Hermite–Hadamard inequality when $p(t) = 1$.
2. **Entrywise matrix interval integration**: `matrixIntervalIntegral`, linearity, scalar
   multiplication, conjugate transposition, preservation of `Matrix.IsHermitian` and the Loewner
   partial order `≤`, and commutation with Euclidean inner products.
3. **Matrix eigenvalue orderings and weak majorization**: pointwise decreasing eigenvalue dominance
   `EigenvalueLE` ($\lambda(A) \le \lambda(B)$), matrix weak submajorization
   `MatrixWeaklySubmajorizedBy` ($A \prec_w B$), and the implication chain
   $A \le B \implies \lambda(A) \le \lambda(B) \implies A \prec_w B$.
4. **Rayleigh quotients and Mond–Pečarić operator Jensen inequality**: spectral containment of
   Rayleigh quotients $\mathrm{re}\langle A x, x \rangle \in J$ for unit vectors $x$ and the
   operator Jensen inequality $f(\mathrm{re}\langle A x, x \rangle) \le
   \mathrm{re}\langle f(A) x, x \rangle$ for convex functions $f$ on $J$.

## Main declarations

* `Papers.arxiv_2102_07335.IsSymmetricOnUnit`
* `Papers.arxiv_2102_07335.scalar_fejer_lower_le`,
  `Papers.arxiv_2102_07335.scalar_fejer_upper_le`,
  `Papers.arxiv_2102_07335.scalar_fejer_bounds`
* `Papers.arxiv_2102_07335.matrixIntervalIntegral`
* `Papers.arxiv_2102_07335.EigenvalueLE`,
  `Papers.arxiv_2102_07335.MatrixWeaklySubmajorizedBy`
* `Papers.arxiv_2102_07335.eigenvalueLE_of_le`,
  `Papers.arxiv_2102_07335.matrixWeaklySubmajorizedBy_of_eigenvalueLE`,
  `Papers.arxiv_2102_07335.matrixWeaklySubmajorizedBy_of_le`
* `Papers.arxiv_2102_07335.isHermitian_real_smul`,
  `Papers.arxiv_2102_07335.re_inner_mem_of_spectrum_subset`,
  `Papers.arxiv_2102_07335.apply_re_inner_le_re_inner_cfc`

## Source correspondence

Read against `main.tex` (`arXiv:2102.07335v2`):

* Section 1, lines 55–62: `IsSymmetricOnUnit`, `scalar_fejer_lower_le`, `scalar_fejer_upper_le`,
  `scalar_fejer_bounds`, `scalar_fejer_const_one_bounds`.
* Section 1, lines 65–72: `EigenvalueLE`, `MatrixWeaklySubmajorizedBy`, `eigenvalueLE_of_le`,
  `matrixWeaklySubmajorizedBy_of_eigenvalueLE`, `matrixWeaklySubmajorizedBy_of_le`.
* Section 2, lines 110–111 (Mond–Pečarić, Theorem 1.2): `re_inner_mem_of_spectrum_subset`,
  `apply_re_inner_le_re_inner_cfc`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2102_07335

open MeasureTheory Set Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E]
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

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-! ### Symmetric Weight Functions and the Scalar Fejér Inequality -/

/-- A function $p : \mathbb{R} \to \mathbb{R}$ is symmetric about $t = \frac{1}{2}$ on $[0, 1]$
if $p(1 - t) = p(t)$ for all $t \in [0, 1]$. -/
def IsSymmetricOnUnit (p : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, p (1 - t) = p t

theorem isSymmetricOnUnit_def (p : ℝ → ℝ) :
    IsSymmetricOnUnit p = ∀ t ∈ Icc (0 : ℝ) 1, p (1 - t) = p t := by rfl

@[simp, grind =]
theorem isSymmetricOnUnit_iff {p : ℝ → ℝ} :
    IsSymmetricOnUnit p ↔ ∀ t ∈ Icc (0 : ℝ) 1, p (1 - t) = p t := by rfl

/-- Constant functions on $\mathbb{R}$ are symmetric about $t = \frac{1}{2}$ on $[0, 1]$. -/
theorem isSymmetricOnUnit_const (c : ℝ) : IsSymmetricOnUnit (fun _ ↦ c) :=
  fun _ _ ↦ rfl

/-- If $p$ is symmetric on $[0, 1]$, then $\int_0^1 p(t) g(1 - t) \, dt = \int_0^1 p(t) g(t) \, dt$
for any function $g : \mathbb{R} \to \mathbb{R}$. -/
theorem IsSymmetricOnUnit.integral_mul_comp_one_sub {p : ℝ → ℝ} (hp : IsSymmetricOnUnit p)
    (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, p t * g (1 - t)) = ∫ t in (0 : ℝ)..1, p t * g t := by
  have hcongr : EqOn (fun t ↦ p t * g (1 - t)) (fun t ↦ p (1 - t) * g (1 - t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [hp t ht]
  rw [intervalIntegral.integral_congr hcongr]
  simpa [sub_zero] using
    (intervalIntegral.integral_comp_sub_left (fun u ↦ p u * g u) (1 : ℝ) (a := (0 : ℝ))
      (b := 1))

/-- If $p$ is symmetric on $[0, 1]$, then $\int_{1/2}^1 p(t) \, dt = \int_0^{1/2} p(t) \, dt$. -/
theorem IsSymmetricOnUnit.integral_half_to_one {p : ℝ → ℝ} (hp : IsSymmetricOnUnit p) :
    (∫ t in (1 / 2 : ℝ)..1, p t) = ∫ t in (0 : ℝ)..(1 / 2), p t := by
  have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcongr : EqOn p (fun t ↦ p (1 - t)) (uIcc (1 / 2) 1) := by
    rw [uIcc_of_le hle]
    intro t ht
    exact (hp t ⟨by linarith [ht.1], ht.2⟩).symm
  rw [intervalIntegral.integral_congr hcongr]
  have hcomp := intervalIntegral.integral_comp_sub_left p (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
  have h1 : (1 : ℝ) - 1 = 0 := by ring
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h1, h2] at hcomp
  exact hcomp

/-- If $p$ is symmetric and interval-integrable on $[0, 1]$, then
$\int_0^1 p(t) \, dt = 2 \int_0^{1/2} p(t) \, dt$. -/
theorem IsSymmetricOnUnit.integral_unit_eq_two_mul_half {p : ℝ → ℝ} (hp : IsSymmetricOnUnit p)
    (hpi : IntervalIntegrable p volume 0 1) :
    (∫ t in (0 : ℝ)..1, p t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), p t := by
  have h1 : IntervalIntegrable p volume 0 (1 / 2) :=
    hpi.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
  have h2 : IntervalIntegrable p volume (1 / 2) 1 :=
    hpi.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hp.integral_half_to_one]
  ring

/-- Pointwise midpoint convexity bound (Eq. (2.1), Section 2, lines 97–99): for a convex
function $f$ on a convex set $J \subseteq \mathbb{R}$, $a, b \in J$, and $t \in [0, 1]$,
$f(\frac{a+b}{2}) \le \frac{f((1-t)a + tb) + f((1-t)b + ta)}{2}$. -/
theorem convexOn_midpoint_le_avg_symm {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((a + b) / 2) ≤ (f ((1 - t) * a + t * b) + f ((1 - t) * b + t * a)) / 2 := by
  have h1 : (1 - t) * a + t * b ∈ J := by
    simpa [smul_eq_mul] using hf.1 ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h2 : (1 - t) * b + t * a ∈ J := by
    simpa [smul_eq_mul] using hf.1 hb ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hmid : (2⁻¹ : ℝ) • ((1 - t) * a + t * b) + (2⁻¹ : ℝ) • ((1 - t) * b + t * a) =
      (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  have hconv := @hf.2 _ h1 _ h2 2⁻¹ 2⁻¹ (by positivity) (by positivity) (by ring)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
  linarith

/-- Pointwise chord convexity bound: for a convex function $f$ on a convex set
$J \subseteq \mathbb{R}$, $a, b \in J$, and $t \in [0, 1]$,
$\frac{f((1-t)a + tb) + f((1-t)b + ta)}{2} \le \frac{f(a) + f(b)}{2}$. -/
theorem convexOn_avg_symm_le_avg_endpoints {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (f ((1 - t) * a + t * b) + f ((1 - t) * b + t * a)) / 2 ≤ (f a + f b) / 2 := by
  have h1 := @hf.2 _ ha _ hb (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h2 := @hf.2 _ hb _ ha (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Lower scalar Fejér inequality (Eq. (2.2), Section 1 line 61 and Section 2 line 104):
if $f$ is convex and continuous on a convex set $J \subseteq \mathbb{R}$, $a, b \in J$, and
$p : \mathbb{R} \to \mathbb{R}$ is continuous, nonnegative, and symmetric about $\frac{1}{2}$ on
$[0, 1]$, then
$\left(\int_0^1 p(t) \, dt\right) f\left(\frac{a+b}{2}\right) \le
\int_0^1 p(t) f((1-t)a + tb) \, dt$. -/
theorem scalar_fejer_lower_le {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    (hfc : ContinuousOn f J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * f ((a + b) / 2) ≤
      ∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b) := by
  have hmaps₁ : MapsTo (fun t : ℝ ↦ (1 - t) * a + t * b) (Icc 0 1) J := fun t ht ↦ by
    simpa [smul_eq_mul] using hf.1 ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hmaps₂ : MapsTo (fun t : ℝ ↦ (1 - t) * b + t * a) (Icc 0 1) J := fun t ht ↦ by
    simpa [smul_eq_mul] using hf.1 hb ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcont₁ : ContinuousOn (fun t : ℝ ↦ p t * f ((1 - t) * a + t * b)) (Icc 0 1) :=
    hpc.mul (hfc.comp (by fun_prop) hmaps₁)
  have hcont₂ : ContinuousOn (fun t : ℝ ↦ p t * f ((1 - t) * b + t * a)) (Icc 0 1) :=
    hpc.mul (hfc.comp (by fun_prop) hmaps₂)
  have hint_p : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ p t * f ((1 - t) * a + t * b)) volume 0 1 :=
    hcont₁.intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ p t * f ((1 - t) * b + t * a)) volume 0 1 :=
    hcont₂.intervalIntegrable_of_Icc zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1, p t * f ((a + b) / 2) ≤
      ∫ t in (0 : ℝ)..1,
        (p t * f ((1 - t) * a + t * b) + p t * f ((1 - t) * b + t * a)) / 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one (hint_p.mul_const _)
      ((hint₁.add hint₂).div_const 2) fun t ht ↦ ?_
    have hpt := hp_nonneg t ht
    have hmid := convexOn_midpoint_le_avg_symm hf ha hb ht
    have hmul := mul_le_mul_of_nonneg_left hmid hpt
    linarith
  rw [intervalIntegral.integral_mul_const] at hmono
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint₁ hint₂] at hmono
  have hsymm_eq : (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * b + t * a)) =
      ∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b) := by
    have hrew : (fun t : ℝ ↦ p t * f ((1 - t) * b + t * a)) =
        fun t : ℝ ↦ p t * f ((1 - (1 - t)) * a + (1 - t) * b) := by
      ext t
      ring_nf
    rw [hrew]
    exact hp_symm.integral_mul_comp_one_sub (fun u ↦ f ((1 - u) * a + u * b))
  linarith

/-- Upper scalar Fejér inequality (Section 1, line 61):
if $f$ is convex and continuous on a convex set $J \subseteq \mathbb{R}$, $a, b \in J$, and
$p : \mathbb{R} \to \mathbb{R}$ is continuous, nonnegative, and symmetric about $\frac{1}{2}$ on
$[0, 1]$, then
$\int_0^1 p(t) f((1-t)a + tb) \, dt \le
\left(\int_0^1 p(t) \, dt\right) \frac{f(a) + f(b)}{2}$. -/
theorem scalar_fejer_upper_le {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    (hfc : ContinuousOn f J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b)) ≤
      (∫ t in (0 : ℝ)..1, p t) * ((f a + f b) / 2) := by
  have hmaps₁ : MapsTo (fun t : ℝ ↦ (1 - t) * a + t * b) (Icc 0 1) J := fun t ht ↦ by
    simpa [smul_eq_mul] using hf.1 ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hmaps₂ : MapsTo (fun t : ℝ ↦ (1 - t) * b + t * a) (Icc 0 1) J := fun t ht ↦ by
    simpa [smul_eq_mul] using hf.1 hb ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcont₁ : ContinuousOn (fun t : ℝ ↦ p t * f ((1 - t) * a + t * b)) (Icc 0 1) :=
    hpc.mul (hfc.comp (by fun_prop) hmaps₁)
  have hcont₂ : ContinuousOn (fun t : ℝ ↦ p t * f ((1 - t) * b + t * a)) (Icc 0 1) :=
    hpc.mul (hfc.comp (by fun_prop) hmaps₂)
  have hint_p : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ p t * f ((1 - t) * a + t * b)) volume 0 1 :=
    hcont₁.intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ p t * f ((1 - t) * b + t * a)) volume 0 1 :=
    hcont₂.intervalIntegrable_of_Icc zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1,
      (p t * f ((1 - t) * a + t * b) + p t * f ((1 - t) * b + t * a)) / 2 ≤
        ∫ t in (0 : ℝ)..1, p t * ((f a + f b) / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ((hint₁.add hint₂).div_const 2)
      (hint_p.mul_const _) fun t ht ↦ ?_
    have hpt := hp_nonneg t ht
    have hup := convexOn_avg_symm_le_avg_endpoints hf ha hb ht
    have hmul := mul_le_mul_of_nonneg_left hup hpt
    linarith
  rw [intervalIntegral.integral_mul_const] at hmono
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint₁ hint₂] at hmono
  have hsymm_eq : (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * b + t * a)) =
      ∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b) := by
    have hrew : (fun t : ℝ ↦ p t * f ((1 - t) * b + t * a)) =
        fun t : ℝ ↦ p t * f ((1 - (1 - t)) * a + (1 - t) * b) := by
      ext t
      ring_nf
    rw [hrew]
    exact hp_symm.integral_mul_comp_one_sub (fun u ↦ f ((1 - u) * a + u * b))
  linarith

/-- Classical scalar Fejér double inequality (Section 1, lines 60–61):
$\left(\int_0^1 p(t) \, dt\right) f\left(\frac{a+b}{2}\right) \le
\int_0^1 p(t) f((1-t)a + tb) \, dt \le \left(\int_0^1 p(t) \, dt\right) \frac{f(a) + f(b)}{2}$. -/
theorem scalar_fejer_bounds {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    (hfc : ContinuousOn f J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * f ((a + b) / 2) ≤
        (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b)) ∧
      (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b)) ≤
        (∫ t in (0 : ℝ)..1, p t) * ((f a + f b) / 2) :=
  ⟨scalar_fejer_lower_le hf hfc ha hb hp_symm hp_nonneg hpc,
    scalar_fejer_upper_le hf hfc ha hb hp_symm hp_nonneg hpc⟩

/-- When $p(t) = 1$, the scalar Fejér inequality reduces to the Hermite–Hadamard double inequality
(Section 1, line 62). -/
theorem scalar_fejer_const_one_bounds {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    (hfc : ContinuousOn f J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    f ((a + b) / 2) ≤ (∫ t in (0 : ℝ)..1, f ((1 - t) * a + t * b)) ∧
      (∫ t in (0 : ℝ)..1, f ((1 - t) * a + t * b)) ≤ (f a + f b) / 2 := by
  have h := scalar_fejer_bounds hf hfc ha hb (isSymmetricOnUnit_const 1)
    (fun _ _ ↦ zero_le_one) continuousOn_const
  simpa using h

/-! ### Entrywise Matrix Interval Integrals -/

/-- Entrywise interval integral $\int_a^b M(t) \, dt$ of a matrix-valued curve
$M : \mathbb{R} \to \mathrm{Matrix}\, m\, n\, \mathbb{K}$. -/
noncomputable def matrixIntervalIntegral {m n 𝕜 : Type*} [RCLike 𝕜]
    (M : ℝ → Matrix m n 𝕜) (a b : ℝ) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ ∫ t in a..b, M t i j

theorem matrixIntervalIntegral_def {m n 𝕜 : Type*} [RCLike 𝕜]
    (M : ℝ → Matrix m n 𝕜) (a b : ℝ) :
    matrixIntervalIntegral M a b = Matrix.of fun i j ↦ ∫ t in a..b, M t i j := by rfl

@[simp, grind =]
theorem matrixIntervalIntegral_apply {m n 𝕜 : Type*} [RCLike 𝕜]
    (M : ℝ → Matrix m n 𝕜) (a b : ℝ) (i : m) (j : n) :
    matrixIntervalIntegral M a b i j = ∫ t in a..b, M t i j := by rfl

@[simp]
theorem matrixIntervalIntegral_zero {m n 𝕜 : Type*} [RCLike 𝕜] (a b : ℝ) :
    matrixIntervalIntegral (fun _ : ℝ ↦ (0 : Matrix m n 𝕜)) a b = 0 := by
  ext i j
  simp

theorem matrixIntervalIntegral_const {m n 𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix m n 𝕜) (a b : ℝ) :
    matrixIntervalIntegral (fun _ : ℝ ↦ A) a b = (b - a) • A := by
  ext i j
  simp

theorem matrixIntervalIntegral_smul {m n 𝕜 : Type*} [RCLike 𝕜]
    (c : ℝ) (M : ℝ → Matrix m n 𝕜) (a b : ℝ) :
    matrixIntervalIntegral (fun t ↦ c • M t) a b = c • matrixIntervalIntegral M a b := by
  ext i j
  simp [intervalIntegral.integral_smul]

theorem matrixIntervalIntegral_const_mul_smul {m n 𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ → ℝ) (A : Matrix m n 𝕜) (a b : ℝ) :
    matrixIntervalIntegral (fun t ↦ p t • A) a b = (∫ t in a..b, p t) • A := by
  ext i j
  simp [intervalIntegral.integral_smul_const]

theorem matrixIntervalIntegral_add {m n 𝕜 : Type*} [RCLike 𝕜]
    {M₁ M₂ : ℝ → Matrix m n 𝕜} {a b : ℝ}
    (h₁ : ∀ i j, IntervalIntegrable (fun t ↦ M₁ t i j) volume a b)
    (h₂ : ∀ i j, IntervalIntegrable (fun t ↦ M₂ t i j) volume a b) :
    matrixIntervalIntegral (fun t ↦ M₁ t + M₂ t) a b =
      matrixIntervalIntegral M₁ a b + matrixIntervalIntegral M₂ a b := by
  ext i j
  simp [intervalIntegral.integral_add (h₁ i j) (h₂ i j)]

theorem matrixIntervalIntegral_sub {m n 𝕜 : Type*} [RCLike 𝕜]
    {M₁ M₂ : ℝ → Matrix m n 𝕜} {a b : ℝ}
    (h₁ : ∀ i j, IntervalIntegrable (fun t ↦ M₁ t i j) volume a b)
    (h₂ : ∀ i j, IntervalIntegrable (fun t ↦ M₂ t i j) volume a b) :
    matrixIntervalIntegral (fun t ↦ M₁ t - M₂ t) a b =
      matrixIntervalIntegral M₁ a b - matrixIntervalIntegral M₂ a b := by
  ext i j
  simp [intervalIntegral.integral_sub (h₁ i j) (h₂ i j)]

/-- Commutation of `RCLike.re` with `matrixIntervalIntegral` entries. -/
theorem re_matrixIntervalIntegral_apply {m n 𝕜 : Type*} [RCLike 𝕜]
    {M : ℝ → Matrix m n 𝕜} {a b : ℝ}
    (hM : ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b) (i : m) (j : n) :
    RCLike.re (matrixIntervalIntegral M a b i j) = ∫ t in a..b, RCLike.re (M t i j) := by
  simp only [matrixIntervalIntegral_apply]
  exact ((RCLike.reCLM (K := 𝕜)).intervalIntegral_comp_comm (hM i j)).symm

/-- If $M(t)$ is Hermitian for all $t \in [a, b]$ ($a \le b$) and entrywise interval-integrable,
then $\int_a^b M(t) \, dt$ is Hermitian. -/
theorem isHermitian_matrixIntervalIntegral {n 𝕜 : Type*} [RCLike 𝕜]
    {M : ℝ → Matrix n n 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, (M t).IsHermitian)
    (hM_int : ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b) :
    (matrixIntervalIntegral M a b).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, matrixIntervalIntegral_apply]
  let starCLM : 𝕜 →L[ℝ] 𝕜 :=
    { toLinearMap :=
        { toFun := star
          map_add' := star_add
          map_smul' := fun r x ↦ by
            simp [RCLike.real_smul_eq_coe_mul, mul_comm] }
      cont := continuous_star }
  change starCLM (∫ t in a..b, M t j i) = ∫ t in a..b, M t i j
  rw [← starCLM.intervalIntegral_comp_comm (hM_int j i)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hab]
  intro t ht
  exact congr_fun (congr_fun (hM t ht) i) j

/-- Commutation of `matrixIntervalIntegral` with the quadratic form `star x ⬝ᵥ (M *ᵥ x)`. -/
theorem dotProduct_matrixIntervalIntegral {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    {M : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hM : ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b) (x : n → 𝕜) :
    star x ⬝ᵥ (matrixIntervalIntegral M a b *ᵥ x) =
      ∫ t in a..b, star x ⬝ᵥ (M t *ᵥ x) := by
  change (∑ i : n, star (x i) * ∑ j : n, (∫ t in a..b, M t i j) * x j) =
    ∫ t in a..b, ∑ i : n, star (x i) * ∑ j : n, M t i j * x j
  rw [intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
    · refine congrArg (star (x i) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [intervalIntegral.integral_mul_const]
    · intro j _
      exact (hM i j).mul_const (x j)
  · intro i _
    exact (intervalIntegrable_finset_sum Finset.univ fun j _ ↦
      (hM i j).mul_const (x j)).const_mul (star (x i))

/-- Commutation of `matrixIntervalIntegral` with `RCLike.re (star x ⬝ᵥ (M *ᵥ x))`. -/
theorem re_dotProduct_matrixIntervalIntegral {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    {M : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hM : ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b) (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (matrixIntervalIntegral M a b *ᵥ x)) =
      ∫ t in a..b, RCLike.re (star x ⬝ᵥ (M t *ᵥ x)) := by
  rw [dotProduct_matrixIntervalIntegral hM x]
  have hint : IntervalIntegrable (fun t ↦ star x ⬝ᵥ (M t *ᵥ x)) volume a b := by
    change IntervalIntegrable (fun t ↦ ∑ i : n, star (x i) * ∑ j : n, M t i j * x j) volume a b
    refine intervalIntegrable_finset_sum Finset.univ fun i _ ↦ ?_
    exact (intervalIntegrable_finset_sum Finset.univ fun j _ ↦
      (hM i j).mul_const (x j)).const_mul (star (x i))
  exact (intervalIntegral.intervalIntegral_re hint).symm

/-- For any matrix $A$ and vector $x \in \mathrm{EuclideanSpace}\, \mathbb{K}\, n$,
$\mathrm{re}\langle A x, x \rangle = \mathrm{re}(\bar{x} \cdot (A x))$. -/
theorem re_inner_toEuclideanLin_eq_re_dotProduct {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 = RCLike.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) := by
  have heq : ⟪x, toEuclideanLin A x⟫_𝕜 = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hconj : ⟪toEuclideanLin A x, x⟫_𝕜 = starRingEnd 𝕜 ⟪x, toEuclideanLin A x⟫_𝕜 :=
    (inner_conj_symm _ _).symm
  rw [hconj, RCLike.conj_re, heq]

/-- Commutation of `matrixIntervalIntegral` with the Euclidean inner product
$\mathrm{re}\langle M x, x \rangle$. -/
theorem re_inner_toEuclideanLin_matrixIntervalIntegral {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {M : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hM : ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin (matrixIntervalIntegral M a b) x, x⟫_𝕜 =
      ∫ t in a..b, RCLike.re ⟪toEuclideanLin (M t) x, x⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_eq_re_dotProduct, re_dotProduct_matrixIntervalIntegral hM x.ofLp]
  refine intervalIntegral.integral_congr fun t _ ↦
    (re_inner_toEuclideanLin_eq_re_dotProduct (M t) x).symm

/-- If $M(t)$ is positive semidefinite for all $t \in [a, b]$ ($a \le b$) and entrywise interval
integrable, then $\int_a^b M(t) \, dt$ is positive semidefinite. -/
theorem posSemidef_matrixIntervalIntegral {n 𝕜 : Type*} [RCLike 𝕜] [Finite n]
    {M : ℝ → Matrix n n 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hM_psd : ∀ t ∈ Icc a b, (M t).PosSemidef)
    (hM_int : ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b) :
    (matrixIntervalIntegral M a b).PosSemidef := by
  cases nonempty_fintype n
  have hH : (matrixIntervalIntegral M a b).IsHermitian :=
    isHermitian_matrixIntervalIntegral hab (fun t ht ↦ (hM_psd t ht).1) hM_int
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [re_dotProduct_matrixIntervalIntegral hM_int x]
    exact intervalIntegral.integral_nonneg hab fun t ht ↦ (hM_psd t ht).re_dotProduct_nonneg x
  · have hself : star (star x ⬝ᵥ (matrixIntervalIntegral M a b *ᵥ x)) =
        star x ⬝ᵥ (matrixIntervalIntegral M a b *ᵥ x) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    exact RCLike.conj_eq_iff_im.mp hself

/-- Loewner order monotonicity of `matrixIntervalIntegral`: if $M_1(t) \le M_2(t)$ for all
$t \in [a, b]$ ($a \le b$), then $\int_a^b M_1(t) \, dt \le \int_a^b M_2(t) \, dt$. -/
theorem matrixIntervalIntegral_mono {n 𝕜 : Type*} [RCLike 𝕜] [Finite n]
    {M₁ M₂ : ℝ → Matrix n n 𝕜} {a b : ℝ} (hab : a ≤ b)
    (h_le : ∀ t ∈ Icc a b, M₁ t ≤ M₂ t)
    (h₁ : ∀ i j, IntervalIntegrable (fun t ↦ M₁ t i j) volume a b)
    (h₂ : ∀ i j, IntervalIntegrable (fun t ↦ M₂ t i j) volume a b) :
    matrixIntervalIntegral M₁ a b ≤ matrixIntervalIntegral M₂ a b := by
  rw [Matrix.le_iff, ← matrixIntervalIntegral_sub h₂ h₁]
  exact posSemidef_matrixIntervalIntegral hab (fun t ht ↦ Matrix.le_iff.mp (h_le t ht))
    (fun i j ↦ (h₂ i j).sub (h₁ i j))

/-! ### Eigenvalue Orderings and Weak Majorization -/

/-- Pointwise decreasing-eigenvalue ordering $\lambda(A) \le \lambda(B)$ for Hermitian matrices
$A, B \in \mathcal{M}_n$ (Section 1, lines 67–68): $\lambda_i(A) \le \lambda_i(B)$ for all
$i = 1, \dots, n$. -/
def EigenvalueLE {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) : Prop :=
  ∀ i : Fin (Fintype.card n), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i

theorem eigenvalueLE_def {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    EigenvalueLE hA hB = ∀ i : Fin (Fintype.card n), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  rfl

@[simp, grind =]
theorem eigenvalueLE_iff {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} {hA : A.IsHermitian} {hB : B.IsHermitian} :
    EigenvalueLE hA hB ↔ ∀ i : Fin (Fintype.card n), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  rfl

/-- Matrix weak submajorization $A \prec_w B$ (or $\lambda(A) \prec_w \lambda(B)$) for Hermitian
matrices $A, B \in \mathcal{M}_n$ (Section 1, lines 69–70):
$\sum_{i=1}^k \lambda_i(A) \le \sum_{i=1}^k \lambda_i(B)$ for every $k = 1, \dots, n$. -/
def MatrixWeaklySubmajorizedBy {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) : Prop :=
  TauCeti.WeaklySubmajorizedBy hA.eigenvalues₀ hB.eigenvalues₀

theorem matrixWeaklySubmajorizedBy_def {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    MatrixWeaklySubmajorizedBy hA hB =
      TauCeti.WeaklySubmajorizedBy hA.eigenvalues₀ hB.eigenvalues₀ := by rfl

/-- Since `hA.eigenvalues₀` and `hB.eigenvalues₀` are arranged in decreasing (`Antitone`) order,
matrix weak submajorization $A \prec_w B$ is equivalent to the prefix-sum inequality
$\sum_{i \le k} \lambda_i(A) \le \sum_{i \le k} \lambda_i(B)$ for all
$k \in \{1, \dots, n\}$. -/
@[simp, grind =]
theorem matrixWeaklySubmajorizedBy_iff {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} {hA : A.IsHermitian} {hB : B.IsHermitian} :
    MatrixWeaklySubmajorizedBy hA hB ↔
      ∀ k : Fin (Fintype.card n),
        ∑ i ∈ Finset.Iic k, hA.eigenvalues₀ i ≤ ∑ i ∈ Finset.Iic k, hB.eigenvalues₀ i := by
  rw [MatrixWeaklySubmajorizedBy, TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hA.eigenvalues₀_antitone,
    TauCeti.decSort_eq_self_of_antitone hB.eigenvalues₀_antitone]

/-- Loewner order implies pointwise eigenvalue order (Section 1, line 72):
$A \le B \implies \lambda(A) \le \lambda(B)$. -/
theorem eigenvalueLE_of_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    EigenvalueLE hA hB :=
  fun i ↦ hA.eigenvalues₀_le_of_le hB hAB i

/-- Pointwise eigenvalue order implies weak submajorization (Section 1, line 72):
$\lambda(A) \le \lambda(B) \implies A \prec_w B$. -/
theorem matrixWeaklySubmajorizedBy_of_eigenvalueLE {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} {hA : A.IsHermitian} {hB : B.IsHermitian}
    (h : EigenvalueLE hA hB) :
    MatrixWeaklySubmajorizedBy hA hB :=
  TauCeti.WeaklySubmajorizedBy.of_le h

/-- Loewner order implies weak submajorization (Section 1, line 72):
$A \le B \implies A \prec_w B$. -/
theorem matrixWeaklySubmajorizedBy_of_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    MatrixWeaklySubmajorizedBy hA hB :=
  matrixWeaklySubmajorizedBy_of_eigenvalueLE (eigenvalueLE_of_le hA hB hAB)

/-! ### Rayleigh Quotients and Mond–Pečarić Operator Jensen Inequality -/

/-- Real scalar multiplication preserves `Matrix.IsHermitian`. -/
theorem isHermitian_real_smul {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Eigenvector action of `toEuclideanLin A` on `hA.eigenvectorBasis i`. -/
theorem toEuclideanLin_eigenvectorBasis {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    toEuclideanLin A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
  ext j
  simpa [toLpLin_apply, RCLike.real_smul_eq_coe_mul] using
    congr_fun (hA.mulVec_eigenvectorBasis i) j

/-- Spectral expansion of the quadratic form $\mathrm{re}\langle A x, x \rangle$ of a Hermitian
matrix $A$ in its orthonormal eigenvector basis. -/
theorem re_inner_toEuclideanLin_eq_sum_eigenvalues {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 =
      ∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * hA.eigenvalues i := by
  have key : ⟪toEuclideanLin A x, x⟫_𝕜 =
      ((∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * hA.eigenvalues i : ℝ) : 𝕜) := by
    rw [← hA.eigenvectorBasis.repr.inner_map_map (toEuclideanLin A x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : hA.eigenvectorBasis.repr (toEuclideanLin A x) i =
        (hA.eigenvalues i : 𝕜) * hA.eigenvectorBasis.repr x i := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        ← (isSymmetric_toEuclideanLin_iff.mpr hA) (hA.eigenvectorBasis i) x,
        toEuclideanLin_eigenvectorBasis hA i, inner_smul_left, RCLike.conj_ofReal]
    rw [RCLike.inner_apply, hrepr, map_mul, RCLike.conj_ofReal, mul_comm (hA.eigenvalues i : 𝕜),
      ← mul_assoc, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]

/-- The squared coordinate weights $\Vert \langle v_i, x \rangle \Vert^2$ of a unit vector
$x \in \mathbb{C}^n$ in the eigenvector basis of a Hermitian matrix $A$ sum to $1$. -/
theorem sum_norm_sq_eigenvectorBasis_repr_eq_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n}
    (hx : ‖x‖ = 1) :
    ∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 = 1 := by
  have hnorm := hA.eigenvectorBasis.repr.norm_map x
  rw [hx, EuclideanSpace.norm_eq] at hnorm
  have hsq : (Real.sqrt (∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2)) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [hnorm]
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), one_pow] at hsq

/-- For a Hermitian matrix $A$ with real spectrum contained in a convex set $J \subseteq \mathbb{R}$
and any unit vector $x$, the Rayleigh quotient $\mathrm{re}\langle A x, x \rangle$ lies in $J$. -/
theorem re_inner_mem_of_spectrum_subset {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {J : Set ℝ} (hJ : Convex ℝ J)
    (hspec : spectrum ℝ A ⊆ J) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 ∈ J := by
  rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hA x]
  exact hJ.sum_mem (fun i _ ↦ sq_nonneg _) (sum_norm_sq_eigenvectorBasis_repr_eq_one hA hx)
    (fun i _ ↦ hspec (hA.eigenvalues_mem_spectrum_real i))

/-- Linearity of the Rayleigh quotient $\mathrm{re}\langle ((1-t)A + tB) x, x \rangle$. -/
theorem re_inner_toEuclideanLin_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜 =
      (1 - t) * RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 +
        t * RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜 := by
  have hadd : toEuclideanLin ((1 - t) • A + t • B) x =
      ((1 - t : ℝ) : 𝕜) • toEuclideanLin A x + (t : 𝕜) • toEuclideanLin B x := by
    ext i
    simp [toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]
  rw [hadd, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
    RCLike.conj_ofReal, map_add, RCLike.mul_re, RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, RCLike.ofReal_re, RCLike.ofReal_im]
  ring

/-- If $A$ and $B$ are Hermitian matrices with spectra in a convex set $J \subseteq \mathbb{R}$,
then for every $t \in [0, 1]$, the convex combination $(1 - t)A + tB$ is Hermitian and its real
spectrum is contained in $J$. -/
theorem isHermitian_and_spectrum_convex_combo_subset {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B).IsHermitian ∧ spectrum ℝ ((1 - t) • A + t • B) ⊆ J := by
  have hC : ((1 - t) • A + t • B).IsHermitian :=
    (isHermitian_real_smul hA (1 - t)).add (isHermitian_real_smul hB t)
  refine ⟨hC, ?_⟩
  rw [hC.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let v : EuclideanSpace 𝕜 n := hC.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hC.eigenvectorBasis.orthonormal.1 i
  have heig : hC.eigenvalues i = RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) v, v⟫_𝕜 := by
    have hact := toEuclideanLin_eigenvectorBasis hC i
    change toEuclideanLin ((1 - t) • A + t • B) v = (hC.eigenvalues i : 𝕜) • v at hact
    rw [hact, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [heig, re_inner_toEuclideanLin_convex_combo]
  exact hJ (re_inner_mem_of_spectrum_subset hA hJ hsA hv)
    (re_inner_mem_of_spectrum_subset hB hJ hsB hv)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- **Mond–Pečarić / operator Jensen inequality for Hermitian matrices**
(Mond–Pečarić, Theorem 1.2; Section 2, line 111): for a Hermitian matrix $A$ with
spectrum in a convex set $J \subseteq \mathbb{R}$, a convex function $f : J \to \mathbb{R}$, and
any unit vector $x \in \mathbb{C}^n$,
$f(\mathrm{re}\langle A x, x \rangle) \le \mathrm{re}\langle f(A) x, x \rangle$. -/
theorem apply_re_inner_le_re_inner_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {J : Set ℝ} (hspec : spectrum ℝ A ⊆ J)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜) ≤
      RCLike.re ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 := by
  have hcfc_re : RCLike.re ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 =
      ∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * f (hA.eigenvalues i) := by
    have key : ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 =
        ((∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : 𝕜) := by
      rw [← hA.eigenvectorBasis.repr.inner_map_map (toEuclideanLin (cfc f A) x) x, PiLp.inner_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcfc_H : (cfc f A).IsHermitian := cfc_predicate f A
      have hrepr : hA.eigenvectorBasis.repr (toEuclideanLin (cfc f A) x) i =
          (f (hA.eigenvalues i) : 𝕜) * hA.eigenvectorBasis.repr x i := by
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          ← (isSymmetric_toEuclideanLin_iff.mpr hcfc_H) (hA.eigenvectorBasis i) x,
          hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (toEuclideanLin_eigenvectorBasis hA i),
          inner_smul_left, RCLike.conj_ofReal]
      rw [RCLike.inner_apply, hrepr, map_mul, RCLike.conj_ofReal,
        mul_comm (f (hA.eigenvalues i) : 𝕜), ← mul_assoc, RCLike.mul_conj]
    rw [key, RCLike.ofReal_re]
  rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hA x, hcfc_re]
  simpa only [smul_eq_mul] using hf.map_sum_le (fun i _ ↦ sq_nonneg _)
    (sum_norm_sq_eigenvectorBasis_repr_eq_one hA hx)
    (fun i _ ↦ hspec (hA.eigenvalues_mem_spectrum_real i))

end Papers.arxiv_2102_07335
