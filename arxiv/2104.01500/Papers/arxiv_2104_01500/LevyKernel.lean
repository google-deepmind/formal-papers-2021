module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On Fundamental Solutions
   of Higher-Order Space-Fractional Dirac equations", arXiv:2104.01500,
   https://arxiv.org/abs/2104.01500, DOI: https://doi.org/10.1002/mma.7714. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_01500.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fractional Heat / Lévy Kernel, Skewness Admissibility, and $L^p$ Theory

This module formalizes the fractional heat (Lévy) kernel $K_{\alpha,n}(x, \tau)$, the skewness
parameter admissibility conditions, and the $L^p$ / distributional regularity analysis from
Section 1.1, Section 1.2 (Remark 1), and Section 2.2 (Remark 4) of Nelson Faustino, *On
Fundamental Solutions of Higher-Order Space-Fractional Dirac equations* (`arXiv:2104.01500v2`):

* `IsAdmissibleOrderSkewness`: the order-skewness parameter domain $2m \le \alpha < 2m + 2$ and
  $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$, together with the bounds $|\theta| \le 1$,
  $-\frac{\pi}{2} \le \frac{\pi\theta}{2} \le \frac{\pi}{2}$, nonnegativity of
  $\mathrm{Re}(t e^{\pm i\pi\theta/2}) = t \cos(\frac{\pi\theta}{2})$ for $t \ge 0$, and strict
  positivity away from the $|\theta| = 1$ boundary ($\alpha \neq 2m + 1$).
* `levySymbol`, `levyKernel`, `levyKernelDist`: the frequency symbol $e^{-\tau \|\xi\|^\alpha}$,
  polar-coordinate moment integrability for $\mathrm{Re}(\tau) > 0$, the inverse Fourier kernel
  $K_{\alpha,n}(x, \tau)$, its distributional extension to all $\mathrm{Re}(\tau) \ge 0$, parity
  and conjugation symmetries, spatial smoothness $C^\infty(\mathbb{R}^n)$, holomorphic dependence
  on $\{\tau \in \mathbb{C} \mid \mathrm{Re}(\tau) > 0\}$, the fractional heat equation, and
  distributional convergence $\lim_{t \to 0^+} K_{\alpha,n}(\cdot, t) = \delta$ on $\mathcal{S}$.
* Counterexample on the imaginary-time boundary $\mathrm{Re}(\tau) = 0$ ($m = 1, \alpha = 3,
  \theta = 1, t = 1, n = 1$, $\tau = i$) refuting $L^1$ and $L^2$ membership, paired with the
  sharp $L^p$ repair proving $K_{\alpha,n}(\cdot, \tau) \in L^p(\mathbb{R}^n)$ for all
  $2 \le p \le \infty$ when $\alpha > 0, \mathrm{Re}(\tau) > 0$ and for all $1 \le p \le \infty$
  when $\alpha > 1, \mathrm{Re}(\tau) > 0$ (including scalar Clifford lifts).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Filter Set Metric LineDeriv
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap TemperedDistribution
  FourierTransform ContDiff Topology LineDeriv

/-! ### 1. Skewness Parameter Admissibility -/

/-- Admissibility condition on the fractional order $\alpha$ and skewness parameter $\theta$ at
integer level $m$: $2m \le \alpha < 2m + 2$ and
$|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$. -/
def IsAdmissibleOrderSkewness (m : ℕ) (α θ : ℝ) : Prop :=
  2 * (m : ℝ) ≤ α ∧ α < 2 * (m : ℝ) + 2 ∧
    |θ| ≤ min (α - 2 * (m : ℝ)) (2 * (m : ℝ) + 2 - α)

theorem isAdmissibleOrderSkewness_def (m : ℕ) (α θ : ℝ) :
    IsAdmissibleOrderSkewness m α θ =
      (2 * (m : ℝ) ≤ α ∧ α < 2 * (m : ℝ) + 2 ∧
        |θ| ≤ min (α - 2 * (m : ℝ)) (2 * (m : ℝ) + 2 - α)) := by rfl

@[simp] theorem isAdmissibleOrderSkewness_iff {m : ℕ} {α θ : ℝ} :
    IsAdmissibleOrderSkewness m α θ ↔
      2 * (m : ℝ) ≤ α ∧ α < 2 * (m : ℝ) + 2 ∧
        |θ| ≤ min (α - 2 * (m : ℝ)) (2 * (m : ℝ) + 2 - α) := by rfl

/-- The skewness bound $\min\{\alpha - 2m, 2m + 2 - \alpha\}$ never exceeds $1$. -/
theorem min_sub_two_mul_le_one {m : ℕ} {α : ℝ} :
    min (α - 2 * (m : ℝ)) (2 * (m : ℝ) + 2 - α) ≤ 1 := by
  by_cases h : α ≤ 2 * (m : ℝ) + 1
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Every admissible skewness parameter satisfies $|\theta| \le 1$. -/
theorem abs_theta_le_one_of_isAdmissible {m : ℕ} {α θ : ℝ}
    (h : IsAdmissibleOrderSkewness m α θ) : |θ| ≤ 1 := by
  exact h.2.2.trans min_sub_two_mul_le_one

/-- Away from the odd-integer order $\alpha = 2m + 1$, every admissible skewness parameter
satisfies the strict bound $|\theta| < 1$. -/
theorem abs_theta_lt_one_of_isAdmissible_of_ne_odd {m : ℕ} {α θ : ℝ}
    (h : IsAdmissibleOrderSkewness m α θ) (hne : α ≠ 2 * (m : ℝ) + 1) : |θ| < 1 := by
  rcases lt_trichotomy α (2 * (m : ℝ) + 1) with hlt | heq | hgt
  · exact h.2.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  · exact absurd heq hne
  · exact h.2.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))

/-- For positive integer level $m \ge 1$, every admissible order satisfies $\alpha > 1$. -/
theorem one_lt_alpha_of_isAdmissible {m : ℕ} {α θ : ℝ} (hm : 1 ≤ m)
    (h : IsAdmissibleOrderSkewness m α θ) : 1 < α := by
  linarith [h.1, show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm]

/-- Admissibility restricts the phase angle $\frac{\pi\theta}{2}$ to
$[-\frac{\pi}{2}, \frac{\pi}{2}]$. -/
theorem half_pi_mul_theta_mem_Icc_of_isAdmissible {m : ℕ} {α θ : ℝ}
    (h : IsAdmissibleOrderSkewness m α θ) :
    -(Real.pi / 2) ≤ Real.pi * θ / 2 ∧ Real.pi * θ / 2 ≤ Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_theta_le_one_of_isAdmissible h)
  constructor <;> nlinarith [Real.pi_pos]

/-- Real part of the positively rotated complex time $t e^{i\pi\theta/2}$. -/
theorem re_skewTime_eq (t θ : ℝ) :
    ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)).re =
      t * Real.cos (Real.pi * θ / 2) := by
  rw [show Complex.I * (Real.pi : ℂ) * (θ : ℂ) / 2 = ((Real.pi * θ / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Real part of the negatively rotated complex time $t e^{-i\pi\theta/2}$. -/
theorem re_skewTime_neg_eq (t θ : ℝ) :
    ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)).re =
      t * Real.cos (Real.pi * θ / 2) := by
  rw [show -Complex.I * (Real.pi : ℂ) * (θ : ℂ) / 2 = ((-(Real.pi * θ / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Nonnegativity of $\mathrm{Re}(t e^{i\pi\theta/2})$ for admissible parameters and $t \ge 0$. -/
theorem re_skewTime_nonneg_of_isAdmissible {m : ℕ} {α θ t : ℝ}
    (h : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) :
    0 ≤ ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)).re := by
  rw [re_skewTime_eq]
  exact mul_nonneg ht (Real.cos_nonneg_of_mem_Icc (half_pi_mul_theta_mem_Icc_of_isAdmissible h))

/-- Nonnegativity of $\mathrm{Re}(t e^{-i\pi\theta/2})$ for admissible parameters and $t \ge 0$. -/
theorem re_skewTime_neg_nonneg_of_isAdmissible {m : ℕ} {α θ t : ℝ}
    (h : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) :
    0 ≤ ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)).re := by
  rw [re_skewTime_neg_eq]
  exact mul_nonneg ht (Real.cos_nonneg_of_mem_Icc (half_pi_mul_theta_mem_Icc_of_isAdmissible h))

/-- Strict positivity of $\mathrm{Re}(t e^{i\pi\theta/2})$ for $t > 0$ and $|\theta| < 1$. -/
theorem re_skewTime_pos {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) :
    0 < ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)).re := by
  rw [re_skewTime_eq]; obtain ⟨h1, h2⟩ := abs_lt.mp hθ
  exact mul_pos ht (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)

/-- Strict positivity of $\mathrm{Re}(t e^{-i\pi\theta/2})$ for $t > 0$ and $|\theta| < 1$. -/
theorem re_skewTime_neg_pos {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) :
    0 < ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)).re := by
  rw [re_skewTime_neg_eq]; obtain ⟨h1, h2⟩ := abs_lt.mp hθ
  exact mul_pos ht (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)

/-! ### 2. Fractional Heat / Lévy Symbol and Kernel -/

/-- Frequency symbol $\xi \mapsto e^{-\tau \|\xi\|^\alpha}$ of the fractional heat semigroup on
$\mathbb{R}^n$. -/
noncomputable def levySymbol (α : ℝ) (n : ℕ) (τ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-τ * ((‖ξ‖ ^ α : ℝ) : ℂ))

theorem levySymbol_def (α : ℝ) (n : ℕ) (τ : ℂ) :
    levySymbol α n τ = fun ξ ↦ Complex.exp (-τ * ((‖ξ‖ ^ α : ℝ) : ℂ)) := by rfl

@[simp] theorem levySymbol_apply (α : ℝ) (n : ℕ) (τ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    levySymbol α n τ ξ = Complex.exp (-τ * ((‖ξ‖ ^ α : ℝ) : ℂ)) := by rfl

theorem levySymbol_zero_xi {α : ℝ} (hα : 0 < α) (n : ℕ) (τ : ℂ) :
    levySymbol α n τ 0 = 1 := by
  rw [levySymbol_apply, norm_zero, Real.zero_rpow hα.ne']; simp

theorem levySymbol_neg_xi (α : ℝ) (n : ℕ) (τ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    levySymbol α n τ (-ξ) = levySymbol α n τ ξ := by
  rw [levySymbol_apply, levySymbol_apply, norm_neg]

theorem star_levySymbol (α : ℝ) (n : ℕ) (τ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    star (levySymbol α n τ ξ) = levySymbol α n (star τ) ξ := by
  rw [levySymbol_apply, levySymbol_apply, RCLike.star_def, ← Complex.exp_conj]; congr 1; simp

theorem norm_levySymbol (α : ℝ) (n : ℕ) (τ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖levySymbol α n τ ξ‖ = Real.exp (-τ.re * ‖ξ‖ ^ α) := by
  rw [levySymbol_apply, Complex.norm_exp]; congr 1; simp

theorem norm_levySymbol_le_one (α : ℝ) (n : ℕ) {τ : ℂ} (hτ : 0 ≤ τ.re)
    (ξ : EuclideanSpace ℝ (Fin n)) : ‖levySymbol α n τ ξ‖ ≤ 1 := by
  rw [norm_levySymbol, Real.exp_le_one_iff]
  nlinarith [Real.rpow_nonneg (norm_nonneg ξ) α]

theorem continuous_levySymbol {α : ℝ} (hα : 0 < α) (n : ℕ) (τ : ℂ) :
    Continuous (levySymbol α n τ) := by
  rw [levySymbol_def]
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)))

private theorem measurable_levySymbol (α : ℝ) (n : ℕ) (τ : ℂ) :
    Measurable (levySymbol α n τ) := by
  rw [levySymbol_def]
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const α)))

/-- For $\mathrm{Re}(\tau) \ge 0$, the frequency symbol $e^{-\tau \|\xi\|^\alpha}$ belongs to
$L^\infty(\mathbb{R}^n)$. -/
theorem memLp_levySymbol_top (α : ℝ) (n : ℕ) {τ : ℂ} (hτ : 0 ≤ τ.re) :
    MemLp (levySymbol α n τ) ∞ volume :=
  memLp_top_of_bound (measurable_levySymbol α n τ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_levySymbol_le_one α n hτ))

private theorem integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow {p q b : ℝ}
    (hp : 0 < p) (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-b * r ^ p)) (Ioi 0) volume := by
  by_contra hnot
  have hz : ∫ r in Ioi (0 : ℝ), r ^ q * Real.exp (-b * r ^ p) = 0 := integral_undef hnot
  rw [integral_rpow_mul_exp_neg_mul_rpow hp hq hb] at hz
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hb _) (one_div_pos.mpr hp))
    (Real.Gamma_pos_of_pos (div_pos (by linarith) hp))).ne' hz

/-- Polar-coordinate integrability of $\|\xi\|^\beta e^{-c \|\xi\|^\alpha}$ on $\mathbb{R}^n$
($n \ge 1$) for $\alpha > 0$, $c > 0$, and $\beta > -n$. -/
theorem integrable_rpow_mul_exp_neg_rpow_of_gt_neg_dim {α β c : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hα : 0 < α) (hc : 0 < c) (hβ : -(n : ℝ) < β) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ β * Real.exp (-c * ‖ξ‖ ^ α))
      volume := by
  have _ : NeZero n := ⟨by omega⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ ‖ξ‖ ^ β * Real.exp (-c * ‖ξ‖ ^ α)
  have hg_meas : Measurable g := (measurable_norm.pow_const β).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_norm.pow_const α)))
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ ξ, ‖g ξ‖ₑ < ⊤
  have heq : (fun ξ ↦ ‖g ξ‖ₑ) = fun ξ ↦ ENNReal.ofReal (g ξ) := funext fun ξ ↦
    Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) β) (Real.exp_nonneg _))
  rw [heq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun ξ ↦ ENNReal.ofReal (g ξ)) (ENNReal.measurable_ofReal.comp hg_meas)]
  let q : ℝ := ((n - 1 : ℕ) : ℝ) + β
  have hq : -1 < q := by dsimp [q]; rw [Nat.cast_sub hn]; push_cast; linarith
  have hrad := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow hα hq hc
  have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
          ENNReal.ofReal (g (r • (u : EuclideanSpace ℝ (Fin n))))) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ q * Real.exp (-c * r ^ α)) := fun u ↦ by
    rw [finrank_euclideanSpace_fin]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]; congr 1; dsimp [g, q]
    rw [hnorm, ← mul_assoc, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr]
  simp_rw [hray]; rw [lintegral_const]
  have hI : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ q * Real.exp (-c * r ^ α))) < ⊤ := by
    have hrad' : (∫⁻ r in Ioi (0 : ℝ), ‖r ^ q * Real.exp (-c * r ^ α)‖ₑ) < ⊤ := hrad.2
    refine (Eq.le (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_)).trans_lt hrad'
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le q)
      (Real.exp_nonneg _))]
  exact ENNReal.mul_lt_top hI (measure_lt_top _ _)

/-- Integrability of $\|\xi\|^\beta e^{-c \|\xi\|^\alpha}$ on $\mathbb{R}^n$ for all $n \ge 0$
whenever $\alpha > 0$, $c > 0$, and $\beta \ge 0$. -/
theorem integrable_rpow_mul_exp_neg_rpow {α β c : ℝ} {n : ℕ}
    (hα : 0 < α) (hc : 0 < c) (hβ : 0 ≤ β) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ β * Real.exp (-c * ‖ξ‖ ^ α))
      volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : (fun ξ : EuclideanSpace ℝ (Fin 0) ↦ ‖ξ‖ ^ β * Real.exp (-c * ‖ξ‖ ^ α)) =
        fun _ ↦ ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ β *
          Real.exp (-c * ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ α) :=
      funext fun ξ ↦ by rw [Subsingleton.elim ξ 0]
    rw [hconst]; exact integrable_const _
  · exact integrable_rpow_mul_exp_neg_rpow_of_gt_neg_dim hn hα hc
      (by linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn])

/-- Integrability of $\|\xi\|^\beta \|e^{-\tau \|\xi\|^\alpha}\|$ on $\mathbb{R}^n$ ($n \ge 1$)
for $\alpha > 0$, $\beta > -n$, and $\mathrm{Re}(\tau) > 0$. -/
theorem integrable_rpow_mul_norm_levySymbol_of_gt_neg_dim {α β : ℝ} {n : ℕ} {τ : ℂ}
    (hn : 1 ≤ n) (hα : 0 < α) (hβ : -(n : ℝ) < β) (hτ : 0 < τ.re) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ β * ‖levySymbol α n τ ξ‖) volume := by
  simp_rw [norm_levySymbol]; exact integrable_rpow_mul_exp_neg_rpow_of_gt_neg_dim hn hα hτ hβ

/-- Integrability of $\|\xi\|^\beta \|e^{-\tau \|\xi\|^\alpha}\|$ on $\mathbb{R}^n$ for
$\alpha > 0$, $\beta \ge 0$, and $\mathrm{Re}(\tau) > 0$. -/
theorem integrable_rpow_mul_norm_levySymbol {α β : ℝ} {n : ℕ} {τ : ℂ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hτ : 0 < τ.re) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ β * ‖levySymbol α n τ ξ‖) volume := by
  simp_rw [norm_levySymbol]; exact integrable_rpow_mul_exp_neg_rpow hα hτ hβ

/-- Integrability of all polynomial moments $\|\xi\|^k \|e^{-\tau \|\xi\|^\alpha}\|$ for
$\alpha > 0$ and $\mathrm{Re}(\tau) > 0$. -/
theorem integrable_pow_mul_norm_levySymbol {α : ℝ} (hα : 0 < α) (n k : ℕ) {τ : ℂ}
    (hτ : 0 < τ.re) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ k * ‖levySymbol α n τ ξ‖) volume := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_norm_levySymbol (n := n) hα (Nat.cast_nonneg k) hτ

/-- Integrability of the frequency symbol $e^{-\tau \|\xi\|^\alpha}$ on $\mathbb{R}^n$ for
$\alpha > 0$ and $\mathrm{Re}(\tau) > 0$. -/
theorem integrable_levySymbol {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    Integrable (levySymbol α n τ) volume :=
  (integrable_norm_iff (measurable_levySymbol α n τ).aestronglyMeasurable).mp
    (by simpa using integrable_pow_mul_norm_levySymbol hα n 0 hτ)

/-- Square-integrability of $e^{-\tau \|\xi\|^\alpha}$ on $\mathbb{R}^n$ for $\alpha > 0$ and
$\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levySymbol_two {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    MemLp (levySymbol α n τ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_levySymbol α n τ).aestronglyMeasurable).mpr ?_
  refine (integrable_levySymbol hα n (by simp [hτ] : 0 < (2 * τ).re)).norm.congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [norm_levySymbol, norm_levySymbol, ← Real.exp_nat_mul]; congr 1; simp; ring

/-- The fractional heat (Lévy) kernel
$K_{\alpha,n}(x, \tau) = (\mathcal{F}^{-1} e^{-\tau \|\cdot\|^\alpha})(x)$ on $\mathbb{R}^n$. -/
noncomputable def levyKernel (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) : ℂ :=
  paperFourierInv (levySymbol α n τ) x

theorem levyKernel_def (α : ℝ) (n : ℕ) :
    levyKernel α n = fun x τ ↦ paperFourierInv (levySymbol α n τ) x := by rfl

theorem levyKernel_eq_paperFourierInv (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    levyKernel α n x τ = paperFourierInv (levySymbol α n τ) x := by rfl

@[simp] theorem levyKernel_apply (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    levyKernel α n x τ =
      ((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) *
        ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
          Complex.exp (-τ * ((‖ξ‖ ^ α : ℝ) : ℂ)) := by
  rw [levyKernel_eq_paperFourierInv, paperFourierInv_apply, Complex.real_smul]; rfl

/-- Bridge expressing `levyKernel` via Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem levyKernel_eq_fourierInv (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    levyKernel α n x τ = 𝓕⁻ (fun η ↦ levySymbol α n τ ((2 * Real.pi) • η)) x := by
  rw [levyKernel_eq_paperFourierInv, paperFourierInv_eq_fourierInv]

/-- Uniform $L^\infty$ bound $\|K_{\alpha,n}(x, \tau)\| \le (2\pi)^{-n} \int_{\mathbb{R}^n}
e^{-\mathrm{Re}(\tau)\|\xi\|^\alpha}\,d\xi$. -/
theorem norm_levyKernel_le (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    ‖levyKernel α n x τ‖ ≤ (2 * Real.pi) ^ (-(n : ℤ)) * ∫ ξ, ‖levySymbol α n τ ξ‖ := by
  rw [levyKernel_eq_paperFourierInv, paperFourierInv_apply, norm_smul,
    Real.norm_of_nonneg (zpow_nonneg Real.two_pi_pos.le _)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Filter.Eventually.of_forall fun ξ ↦ ?_)))
  dsimp only; rw [norm_smul, Complex.norm_exp]
  have hre : (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul]

/-- Spatial reflection symmetry $K_{\alpha,n}(-x, \tau) = K_{\alpha,n}(x, \tau)$. -/
theorem levyKernel_neg_x (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    levyKernel α n (-x) τ = levyKernel α n x τ := by
  rw [levyKernel_apply, levyKernel_apply]; congr 1
  let eneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))
  rw [← eneg.measurePreserving.integral_comp eneg.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change Complex.exp (Complex.I * (⟪-x, -ξ⟫_ℝ : ℂ)) *
      Complex.exp (-τ * ((‖-ξ‖ ^ α : ℝ) : ℂ)) = _
  rw [inner_neg_neg, norm_neg]

/-- Complex conjugation symmetry $\overline{K_{\alpha,n}(x, \tau)} =
K_{\alpha,n}(x, \overline{\tau})$. -/
theorem star_levyKernel (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    star (levyKernel α n x τ) = levyKernel α n x (star τ) := by
  rw [levyKernel_apply, levyKernel_apply, RCLike.star_def, map_mul, Complex.conj_ofReal,
    ← integral_conj]; congr 1
  let eneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))
  rw [← eneg.measurePreserving.integral_comp eneg.toHomeomorph.measurableEmbedding
    (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
      Complex.exp (-(starRingEnd ℂ) τ * ((‖ξ‖ ^ α : ℝ) : ℂ)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have heneg : eneg ξ = -ξ := rfl
  rw [heneg, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, inner_neg_right, norm_neg]
  congr 2 <;> simp

/-- Conjugation pairing between positively and negatively rotated complex times
$K_{\alpha,n}(x, t e^{-i\pi\theta/2}) = \overline{K_{\alpha,n}(x, t e^{i\pi\theta/2})}$. -/
theorem levyKernel_skewTime_neg (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t θ : ℝ) :
    levyKernel α n x ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) =
      star (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))) := by
  rw [star_levyKernel]; congr 1
  rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 1
  have h1 : -Complex.I * (Real.pi : ℂ) * (θ : ℂ) / 2 =
      -(((Real.pi * θ / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : Complex.I * (Real.pi : ℂ) * (θ : ℂ) / 2 =
      ((Real.pi * θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]; simp [map_ofNat]

/-- Real-part combination $\frac{1}{2}(K_{\alpha,n}(x, t e^{i\pi\theta/2}) +
K_{\alpha,n}(x, t e^{-i\pi\theta/2})) = \mathrm{Re}\,K_{\alpha,n}(x, t e^{i\pi\theta/2})$. -/
theorem add_levyKernel_skewTime_div_two (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t θ : ℝ) :
    (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) +
        levyKernel α n x ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))) / 2 =
      ((levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))).re : ℂ) := by
  rw [levyKernel_skewTime_neg, RCLike.star_def, Complex.add_conj]; push_cast; ring

/-- Imaginary-part combination $\frac{1}{2i}(K_{\alpha,n}(x, t e^{i\pi\theta/2}) -
K_{\alpha,n}(x, t e^{-i\pi\theta/2})) = \mathrm{Im}\,K_{\alpha,n}(x, t e^{i\pi\theta/2})$. -/
theorem sub_levyKernel_skewTime_div_two_I (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t θ : ℝ) :
    (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) -
        levyKernel α n x ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))) /
      (2 * Complex.I) =
      ((levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))).im : ℂ) := by
  rw [levyKernel_skewTime_neg, RCLike.star_def, Complex.sub_conj]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_right_cancel₀ hI
  rw [div_mul_cancel₀ _ hI]; push_cast; ring

/-- For real time $t \in \mathbb{R}$, the kernel $K_{\alpha,n}(x, t)$ has zero imaginary part. -/
theorem im_levyKernel_ofReal (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (levyKernel α n x (t : ℂ)).im = 0 := by
  have h := star_levyKernel α n x (t : ℂ)
  rw [RCLike.star_def, Complex.conj_ofReal] at h; exact Complex.conj_eq_iff_im.mp h

/-- For real time $t \in \mathbb{R}$, the kernel $K_{\alpha,n}(x, t)$ equals its real part. -/
theorem ofReal_re_levyKernel_ofReal (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ((levyKernel α n x (t : ℂ)).re : ℂ) = levyKernel α n x (t : ℂ) := by
  have h := star_levyKernel α n x (t : ℂ)
  rw [RCLike.star_def, Complex.conj_ofReal] at h; exact Complex.conj_eq_iff_re.mp h

private theorem integrable_comp_two_pi_smul {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : Integrable g volume) :
    Integrable (fun η ↦ g ((2 * Real.pi) • η)) volume := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 (2 * Real.pi) hc)
  have hh : (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ((2 * Real.pi) • ·) := rfl
  rw [show (fun η ↦ g ((2 * Real.pi) • η)) = g ∘ h from rfl,
    ← h.measurableEmbedding.integrable_map_iff, hh, Measure.map_addHaar_smul volume hc]
  exact hg.smul_measure ENNReal.ofReal_ne_top

/-- Smoothness $x \mapsto K_{\alpha,n}(x, \tau) \in C^\infty(\mathbb{R}^n)$ for $\alpha > 0$ and
$\mathrm{Re}(\tau) > 0$. -/
theorem contDiff_levyKernel {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    ContDiff ℝ ∞ (fun x ↦ levyKernel α n x τ) := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦ levySymbol α n τ ((2 * Real.pi) • η)
  have heq : (fun x ↦ levyKernel α n x τ) = fun x ↦ 𝓕 g (-x) := funext fun x ↦ by
    rw [levyKernel_eq_fourierInv, Real.fourierInv_eq_fourier_neg]
  rw [heq]
  refine (Real.contDiff_fourier (N := ⊤) fun k _ ↦ ?_).comp contDiff_neg
  have hbase := integrable_comp_two_pi_smul (integrable_pow_mul_norm_levySymbol hα n k hτ)
  have hscale : (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ k * ‖g v‖) =
      fun v ↦ ((2 * Real.pi) ^ k)⁻¹ * (‖(2 * Real.pi) • v‖ ^ k *
        ‖levySymbol α n τ ((2 * Real.pi) • v)‖) := funext fun v ↦ by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow (2 * Real.pi) ‖v‖ k,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k Real.two_pi_pos.ne'), one_mul]
  rw [hscale]; exact hbase.const_mul _

/-- Continuity of $x \mapsto K_{\alpha,n}(x, \tau)$ on $\mathbb{R}^n$ for $\alpha > 0$ and
$\mathrm{Re}(\tau) > 0$. -/
theorem continuous_levyKernel {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    Continuous (fun x ↦ levyKernel α n x τ) :=
  (contDiff_levyKernel hα n hτ).continuous

/-- Membership $K_{\alpha,n}(\cdot, \tau) \in L^\infty(\mathbb{R}^n)$ for $\alpha > 0$ and
$\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levyKernel_top {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    MemLp (fun x ↦ levyKernel α n x τ) ∞ volume :=
  memLp_top_of_bound (continuous_levyKernel hα n hτ).aestronglyMeasurable
    ((2 * Real.pi) ^ (-(n : ℤ)) * ∫ ξ, ‖levySymbol α n τ ξ‖)
    (Filter.Eventually.of_forall fun x ↦ norm_levyKernel_le α n x τ)

/-- Distributional fractional heat kernel $K_{\alpha,n}(\cdot, \tau) \in
\mathcal{S}'(\mathbb{R}^n; \mathbb{C})$ defined for all $\mathrm{Re}(\tau) \ge 0$ via the
distributional inverse Fourier transform of $e^{-\tau \|\xi\|^\alpha} \in L^\infty$. -/
noncomputable def levyKernelDist (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  paperFourierInvDist ℂ n (MeasureTheory.Lp.toTemperedDistribution
    ((memLp_levySymbol_top α n hτ).toLp (levySymbol α n τ)))

theorem levyKernelDist_def (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    levyKernelDist α n τ hτ =
      paperFourierInvDist ℂ n (MeasureTheory.Lp.toTemperedDistribution
        ((memLp_levySymbol_top α n hτ).toLp (levySymbol α n τ))) := by rfl

@[simp] theorem levyKernelDist_apply (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    levyKernelDist α n τ hτ φ = ∫ ξ, paperFourierInv φ ξ * levySymbol α n τ ξ := by
  rw [levyKernelDist_def, paperFourierInvDist_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_levySymbol_top α n hτ).coeFn_toLp] with ξ hξ
  rw [smul_eq_mul, hξ, coe_paperFourierInvSchwartz]

/-- Fubini pairing identity $\int_{\mathbb{R}^n} K_{\alpha,n}(x, \tau)\,\varphi(x)\,dx =
\int_{\mathbb{R}^n} (\mathcal{F}^{-1}\varphi)(\xi)\,e^{-\tau \|\xi\|^\alpha}\,d\xi$ for
$\alpha > 0$, $\mathrm{Re}(\tau) > 0$, and $\varphi \in \mathcal{S}(\mathbb{R}^n; \mathbb{C})$. -/
theorem integral_levyKernel_mul_schwartz {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, levyKernel α n x τ * φ x) = ∫ ξ, paperFourierInv φ ξ * levySymbol α n τ ξ := by
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ :=
    fun p ↦ Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * levySymbol α n τ p.2 * φ p.1
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (Continuous.inner continuous_fst continuous_snd).measurable))).mul
      ((measurable_levySymbol α n τ).comp measurable_snd)).mul
      (φ.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod volume) :=
    ((φ.integrable (μ := volume)).norm.mul_prod (integrable_levySymbol hα n hτ).norm).mono'
      hF_meas (Filter.Eventually.of_forall fun p ↦ by
        dsimp [F]; rw [norm_mul, norm_mul, Complex.norm_exp,
          show (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul, mul_comm])
  have hlhs : (∫ x, levyKernel α n x τ * φ x) =
      (((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) * ∫ x, ∫ ξ, F (x, ξ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [F]; rw [levyKernel_apply, mul_assoc, ← integral_mul_const]; simp only [levySymbol_apply]
  rw [hlhs, integral_integral_swap hF_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp [F]; rw [paperFourierInv_apply, Complex.real_smul, mul_assoc, ← integral_mul_const]; congr 1
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [smul_eq_mul]; rw [real_inner_comm]; ring)).symm

/-- For $\alpha > 0$ and $\mathrm{Re}(\tau) > 0$, the distributional Lévy kernel agrees with the
tempered distribution induced by the bounded function $x \mapsto K_{\alpha,n}(x, \tau)$. -/
theorem levyKernelDist_eq_toTemperedDistribution {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ}
    (hτ : 0 < τ.re) :
    levyKernelDist α n τ hτ.le = MeasureTheory.Lp.toTemperedDistribution
      ((memLp_levyKernel_top hα n hτ).toLp (fun x ↦ levyKernel α n x τ)) := by
  ext φ; rw [levyKernelDist_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
    ← integral_levyKernel_mul_schwartz hα n hτ φ]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_levyKernel_top hα n hτ).coeFn_toLp] with x hx
  rw [smul_eq_mul, hx, mul_comm]

/-- Complex derivative of $\tau \mapsto K_{\alpha,n}(x, \tau)$ on the open right half-plane
$\{\tau \in \mathbb{C} \mid \mathrm{Re}(\tau) > 0\}$. -/
theorem hasDerivAt_levyKernel_tau {α : ℝ} (hα : 0 < α) (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {τ : ℂ} (hτ : 0 < τ.re) :
    HasDerivAt (fun w : ℂ ↦ levyKernel α n x w) (-(((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) *
      ∫ ξ, ((‖ξ‖ ^ α : ℝ) : ℂ) * Complex.exp (-τ * ((‖ξ‖ ^ α : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) τ := by
  let r : ℝ := τ.re / 2
  have hr : 0 < r := half_pos hτ
  let F : ℂ → EuclideanSpace ℝ (Fin n) → ℂ := fun w ξ ↦
    Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * Complex.exp (-w * ((‖ξ‖ ^ α : ℝ) : ℂ))
  let F' : ℂ → EuclideanSpace ℝ (Fin n) → ℂ := fun w ξ ↦
    -((‖ξ‖ ^ α : ℝ) : ℂ) * Complex.exp (-w * ((‖ξ‖ ^ α : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))
  have hexp_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (continuous_const.inner continuous_id).measurable))
  have hF_meas : ∀ᶠ w in 𝓝 τ, AEStronglyMeasurable (F w) volume :=
    Filter.Eventually.of_forall fun w ↦
      (hexp_meas.mul (measurable_levySymbol α n w)).aestronglyMeasurable
  have hF_int : Integrable (F τ) volume :=
    (integrable_levySymbol hα n hτ).norm.mono'
      (hexp_meas.mul (measurable_levySymbol α n τ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp [F]; rw [norm_mul, Complex.norm_exp,
          show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]; rfl)
  have hF'_meas : AEStronglyMeasurable (F' τ) volume :=
    (((Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const α)).neg.mul
      (measurable_levySymbol α n τ)).mul hexp_meas).aestronglyMeasurable
  have h_lip : ∀ᵐ ξ ∂volume, ∀ w ∈ Metric.ball τ r,
      ‖F' w ξ‖ ≤ ‖ξ‖ ^ α * Real.exp (-r * ‖ξ‖ ^ α) :=
    Filter.Eventually.of_forall fun ξ w hw ↦ by
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hlt : |w.re - τ.re| < r := (Complex.abs_re_le_norm (w - τ)).trans_lt hw
      have hw_re : r ≤ w.re := by dsimp [r] at hlt ⊢; linarith [(abs_lt.mp hlt).1]
      dsimp [F']; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) α), Complex.norm_exp,
        Complex.norm_exp, show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp,
        show (-w * ((‖ξ‖ ^ α : ℝ) : ℂ)).re = -w.re * ‖ξ‖ ^ α by simp, Real.exp_zero, mul_one]
      gcongr
  have h_diff : ∀ᵐ ξ ∂volume, ∀ w ∈ Metric.ball τ r, HasDerivAt (fun z ↦ F z ξ) (F' w ξ) w :=
    Filter.Eventually.of_forall fun ξ w _ ↦ by
      dsimp [F, F']
      have h1 : HasDerivAt (fun z : ℂ ↦ -z * ((‖ξ‖ ^ α : ℝ) : ℂ)) (-((‖ξ‖ ^ α : ℝ) : ℂ)) w := by
        simpa using (hasDerivAt_id w).neg.mul_const ((‖ξ‖ ^ α : ℝ) : ℂ)
      convert (h1.cexp).const_mul (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) using 1; ring
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ hr) hF_meas hF_int hF'_meas h_lip
    (integrable_rpow_mul_exp_neg_rpow hα hr hα.le) h_diff
  rw [show (fun w : ℂ ↦ levyKernel α n x w) =
      fun w ↦ (((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) * ∫ ξ, F w ξ from
      funext fun w ↦ levyKernel_apply α n x w]
  convert hint_deriv.2.const_mul (((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) using 1
  rw [show (∫ ξ, F' τ ξ) = -∫ ξ, ((‖ξ‖ ^ α : ℝ) : ℂ) * Complex.exp (-τ * ((‖ξ‖ ^ α : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) by
    rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp [F']; ring)]
  ring

/-- Holomorphic dependence of $\tau \mapsto K_{\alpha,n}(x, \tau)$ on the open right half-plane
$\{\tau \in \mathbb{C} \mid \mathrm{Re}(\tau) > 0\}$. -/
theorem analyticOnNhd_levyKernel_tau {α : ℝ} (hα : 0 < α) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℂ (fun τ ↦ levyKernel α n x τ) {τ : ℂ | 0 < τ.re} := by
  exact DifferentiableOn.analyticOnNhd
    (fun _ hτ ↦ (hasDerivAt_levyKernel_tau hα n x hτ).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

/-- Real-time derivative of the fractional heat kernel for $t > 0$, showing that
$\partial_t K_{\alpha,n}(x, t) = -\mathcal{F}^{-1}(\|\cdot\|^\alpha e^{-t\|\cdot\|^\alpha})(x)$. -/
theorem hasDerivAt_levyKernel_time {α : ℝ} (hα : 0 < α) (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ levyKernel α n x (s : ℂ)) (-(((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) *
      ∫ ξ, ((‖ξ‖ ^ α : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * ((‖ξ‖ ^ α : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) t := by
  have h1 := hasDerivAt_levyKernel_tau hα n x (by simpa using ht : 0 < (t : ℂ).re)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  have hcomp := HasDerivAt.scomp (𝕜 := ℝ) t h1 h2; rwa [one_smul] at hcomp

/-- Distributional initial condition $\lim_{t \to 0^+} \int_{\mathbb{R}^n}
K_{\alpha,n}(x, t)\,\varphi(x)\,dx = \varphi(0)$ for all $\varphi \in \mathcal{S}(\mathbb{R}^n)$. -/
theorem tendsto_levyKernel_schwartz_zero {α : ℝ} (hα : 0 < α) (n : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun t : ℝ ↦ ∫ x, levyKernel α n x (t : ℂ) * φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have hcongr : (fun t : ℝ ↦ ∫ x, levyKernel α n x (t : ℂ) * φ x) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ *
        levySymbol α n (t : ℂ) ξ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact integral_levyKernel_mul_schwartz hα n (by simpa using mem_Ioi.mp ht) φ
  refine Tendsto.congr' hcongr.symm ?_
  have hψ_int : Integrable (paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
    rw [← coe_paperFourierInvSchwartz]; exact (paperFourierInvSchwartz ℂ n φ).integrable
  have htarget : φ 0 = ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
    have hinv := congr_fun (paperFourier_paperFourierInv_schwartz φ) 0
    rw [paperFourier_apply] at hinv; simpa using hinv.symm
  rw [htarget]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ ‖paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖) ?_ ?_ hψ_int.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact hψ_int.aestronglyMeasurable.mul (measurable_levySymbol α n (t : ℂ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with ξ; rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_levySymbol_le_one α n (by simpa using (mem_Ioi.mp ht).le) ξ)
  · filter_upwards with ξ
    have hcont : Continuous (fun t : ℝ ↦ levySymbol α n (t : ℂ) ξ) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
    have h0 : levySymbol α n ((0 : ℝ) : ℂ) ξ = 1 := by simp [levySymbol_apply]
    have hlim : Tendsto (fun t : ℝ ↦ levySymbol α n (t : ℂ) ξ) (𝓝[>] 0) (𝓝 1) :=
      h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul hlim

/-! ### 3. Boundary Counterexample ($\mathrm{Re}(\tau) = 0$) and Sharp $L^p$ Regularity -/

/-- The parameter triple $(m, \alpha, \theta) = (1, 3, 1)$ satisfies the admissibility condition
$2m \le \alpha < 2m + 2$ and $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$. -/
theorem isAdmissibleOrderSkewness_one_three_one : IsAdmissibleOrderSkewness 1 3 1 := by
  rw [isAdmissibleOrderSkewness_iff]; norm_num

/-- At $(t, \theta) = (1, 1)$, the rotated complex time $t e^{i\pi\theta/2}$ equals $i$ and lies
on the imaginary boundary $\mathrm{Re}(\tau) = 0$. -/
theorem skewTime_one_one_eq_I :
    (1 : ℂ) * Complex.exp (Complex.I * Real.pi * 1 / 2) = Complex.I := by
  rw [one_mul, show Complex.I * (Real.pi : ℂ) * 1 / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private theorem not_isFiniteMeasure_volume_fin_one :
    ¬ IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  intro hfin
  let c : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' (measure_lt_top volume _).ne
  let R : ℝ := ((volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))).toReal + 1) / c + 1
  have hR_pos : 0 < R := by positivity
  have hscale : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) =
      ENNReal.ofReal R * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [volume.addHaar_ball_of_pos 0 hR_pos, finrank_euclideanSpace_fin, pow_one]
  have hle_real := ENNReal.toReal_mono (measure_ne_top volume Set.univ)
    (hscale ▸ measure_mono (Set.subset_univ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_pos.le] at hle_real
  change R * c ≤ (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))).toReal at hle_real
  have hgt : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))).toReal < R * c := by
    dsimp [R]; rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul]; linarith
  linarith

/-- On the imaginary-time boundary $\tau = i$ ($m = 1, \alpha = 3, \theta = 1, t = 1, n = 1$), no
function $f \in L^2(\mathbb{R}^1)$ has Fourier transform equal almost everywhere to the unimodular
symbol $\eta \mapsto e^{-i \|2\pi \eta\|^3}$. -/
theorem not_exists_memLp_two_fourier_eq_levySymbol_I :
    ¬ ∃ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (hf : MemLp f 2 volume),
      (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) =ᵐ[volume]
        fun η ↦ levySymbol 3 1 Complex.I ((2 * Real.pi) • η) := by
  rintro ⟨f, hf, hae⟩
  have hmem := (Lp.memLp (𝓕 (hf.toLp f))).ae_eq hae
  have hint_sq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [show (fun η : EuclideanSpace ℝ (Fin 1) ↦
      ‖levySymbol 3 1 Complex.I ((2 * Real.pi) • η)‖ ^ 2) = fun _ ↦ (1 : ℝ) from funext fun η ↦ by
    rw [norm_levySymbol, Complex.I_re, neg_zero, zero_mul, Real.exp_zero, one_pow],
    integrable_const_iff] at hint_sq
  rcases hint_sq with h10 | hfin
  · norm_num at h10
  · exact not_isFiniteMeasure_volume_fin_one hfin

/-- On the imaginary-time boundary $\tau = i$ ($m = 1, \alpha = 3, \theta = 1, t = 1, n = 1$), no
integrable function $f \in L^1(\mathbb{R}^1)$ satisfies $\mathcal{F}f = e^{-i\|\cdot\|^3}$. -/
theorem not_exists_integrable_paperFourier_eq_levySymbol_I :
    ¬ ∃ f : EuclideanSpace ℝ (Fin 1) → ℂ,
      Integrable f volume ∧ ∀ ξ, paperFourier f ξ = levySymbol 3 1 Complex.I ξ := by
  rintro ⟨f, _, hfour⟩
  have hrl : Tendsto (𝓕 f) (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    rw [show 𝓕 f = fun w : EuclideanSpace ℝ (Fin 1) ↦ ∫ v, Real.fourierChar (-⟪v, w⟫_ℝ) • f v
      from funext fun w ↦ Real.fourier_eq f w]
    exact tendsto_integral_exp_inner_smul_cocompact f
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (k : ℝ) • stdBasisVec 1 0
  have hseq_cocompact : Tendsto seq atTop (cocompact (EuclideanSpace ℝ (Fin 1))) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    rw [show (fun k : ℕ ↦ dist (seq k) 0) = fun k : ℕ ↦ (k : ℝ) from funext fun k ↦ by
      dsimp [seq]; rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k),
        norm_stdBasisVec, mul_one]]
    exact tendsto_natCast_atTop_atTop
  have hlim0 : Tendsto (fun k : ℕ ↦ ‖𝓕 f (seq k)‖) atTop (𝓝 0) := by
    have hcomp := (continuous_norm.tendsto (0 : ℂ)).comp (hrl.comp hseq_cocompact)
    rwa [norm_zero] at hcomp
  rw [show (fun k : ℕ ↦ ‖𝓕 f (seq k)‖) = fun _ ↦ (1 : ℝ) from funext fun k ↦ by
    rw [fourier_eq_paperFourier, hfour, norm_levySymbol, Complex.I_re, neg_zero, zero_mul,
      Real.exp_zero]] at hlim0
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim0]

/-- Joint boundary counterexample: at $m = 1, \alpha = 3, \theta = 1, t = 1, n = 1$, all
standing admissibility and nonnegativity hypotheses $\mathrm{Re}(t e^{i\pi\theta/2}) \ge 0$ hold,
yet the symbol $e^{-\tau \|\xi\|^\alpha}$ has neither an $L^1$ nor an $L^2$ inverse Fourier
preimage. -/
theorem exists_admissible_skewTime_not_memLp_one_two :
    ∃ (m : ℕ) (α θ t : ℝ),
      1 ≤ m ∧ IsAdmissibleOrderSkewness m α θ ∧ 0 < t ∧
      0 ≤ ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)).re ∧
      (¬ ∃ f : EuclideanSpace ℝ (Fin 1) → ℂ, Integrable f volume ∧
        ∀ ξ, paperFourier f ξ =
          levySymbol α 1 ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ) ∧
      (¬ ∃ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (hf : MemLp f 2 volume),
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) =ᵐ[volume]
          fun η ↦ levySymbol α 1 ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))
            ((2 * Real.pi) • η)) := by
  refine ⟨1, 3, 1, 1, le_rfl, isAdmissibleOrderSkewness_one_three_one, zero_lt_one,
    re_skewTime_nonneg_of_isAdmissible isAdmissibleOrderSkewness_one_three_one zero_le_one, ?_, ?_⟩
  · rw [Complex.ofReal_one, skewTime_one_one_eq_I]
    exact not_exists_integrable_paperFourier_eq_levySymbol_I
  · rw [Complex.ofReal_one, skewTime_one_one_eq_I]
    exact not_exists_memLp_two_fourier_eq_levySymbol_I

private theorem memLp_comp_two_pi_smul {E : Type*} [NormedAddCommGroup E] {n : ℕ} {p : ℝ≥0∞}
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : MemLp g p volume) :
    MemLp (fun η ↦ g ((2 * Real.pi) • η)) p volume := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 (2 * Real.pi) hc)
  have hh : (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ((2 * Real.pi) • ·) := rfl
  rw [show (fun η ↦ g ((2 * Real.pi) • η)) = g ∘ h from rfl,
    ← h.measurableEmbedding.memLp_map_measure_iff, hh, Measure.map_addHaar_smul volume hc]
  exact hg.smul_measure ENNReal.ofReal_ne_top

/-- Plancherel $L^2$ membership $K_{\alpha,n}(\cdot, \tau) \in L^2(\mathbb{R}^n)$ for all
$\alpha > 0$ and $\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levyKernel_two {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    MemLp (fun x ↦ levyKernel α n x τ) 2 volume := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦ levySymbol α n τ ((2 * Real.pi) • η)
  have hg1 : Integrable g volume := integrable_comp_two_pi_smul (integrable_levySymbol hα n hτ)
  have hg2 : MemLp g 2 volume := memLp_comp_two_pi_smul (memLp_levySymbol_two hα n hτ)
  let eneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))
  refine ((hg1.memLp_fourier_two hg2).comp_measurePreserving eneg.measurePreserving).congr_norm
    (continuous_levyKernel hα n hτ).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [levyKernel_eq_fourierInv, Real.fourierInv_eq_fourier_neg]; rfl

private theorem memLp_of_memLp_le_of_bound {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → E} {p₀ p : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hf₀ : MemLp f p₀ volume) {M : ℝ} (hM_nn : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M)
    (hpp : p₀ ≤ p) : MemLp f p volume := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact memLp_top_of_bound hf₀.aestronglyMeasurable M (Filter.Eventually.of_forall hbound)
  · have hp_ne_zero : p ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp₀) hpp).ne'
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp_top
      hf₀.aestronglyMeasurable]
    have hbase_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp₀_top hf₀.eLpNorm_lt_top
    have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀ hp₀_top
    let δ : ℝ := p.toReal - p₀.toReal
    have hδ : 0 ≤ δ := sub_nonneg.mpr (ENNReal.toReal_mono hp_top hpp)
    have hpoint : ∀ x, ‖f x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (M ^ δ) * ‖f x‖ₑ ^ p₀.toReal := fun x ↦ by
      rw [show p.toReal = δ + p₀.toReal from (sub_add_cancel _ _).symm,
        ENNReal.rpow_add_of_nonneg δ p₀.toReal hδ hp₀_pos.le]
      gcongr; rw [← ENNReal.ofReal_rpow_of_nonneg hM_nn hδ]
      exact (Eq.le (congrArg (· ^ δ) (ofReal_norm (f x)).symm)).trans
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound x)) hδ)
    refine (lintegral_mono hpoint).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbase_lt

/-- Membership $K_{\alpha,n}(\cdot, \tau) \in L^p(\mathbb{R}^n)$ for all $2 \le p \le \infty$
whenever $\alpha > 0$ and $\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levyKernel_of_two_le {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re)
    {p : ℝ≥0∞} (hp : 2 ≤ p) : MemLp (fun x ↦ levyKernel α n x τ) p volume := by
  exact memLp_of_memLp_le_of_bound (by norm_num) ENNReal.ofNat_ne_top (memLp_levyKernel_two hα n hτ)
    (mul_nonneg (zpow_nonneg Real.two_pi_pos.le _) (integral_nonneg fun _ ↦ norm_nonneg _))
    (fun x ↦ norm_levyKernel_le α n x τ) hp

/-! #### Smooth Frequency Approximation for $L^1(\mathbb{R}^n)$ Decay when $\alpha > 1$ -/

private noncomputable def smoothTerm (τ : ℂ) (α A : ℝ) (a : ℕ) (b s : ℝ) : ℂ :=
  (s : ℂ) ^ a * (((A + s ^ 2) ^ b : ℝ) : ℂ) * Complex.exp (-τ * (((A + s ^ 2) ^ (α / 2) : ℝ) : ℂ))

private noncomputable def stepTerm (τ : ℂ) (α : ℝ) (p : ℂ × ℕ × ℝ) : List (ℂ × ℕ × ℝ) :=
  (if p.2.1 = 0 then [] else [(p.1 * (p.2.1 : ℂ), p.2.1 - 1, p.2.2)]) ++
    (if p.2.2 = 0 then [] else [(p.1 * ((2 * p.2.2 : ℝ) : ℂ), p.2.1 + 1, p.2.2 - 1)]) ++
    [(p.1 * (-τ * (α : ℂ)), p.2.1 + 1, p.2.2 + α / 2 - 1)]

private noncomputable def derivTerms (τ : ℂ) (α : ℝ) : ℕ → List (ℂ × ℕ × ℝ)
  | 0 => [(1, 0, 0)]
  | k + 1 => (derivTerms τ α k).flatMap (stepTerm τ α)

private theorem hasDerivAt_smoothTerm (τ : ℂ) (α : ℝ) {A : ℝ} (hA : 0 < A)
    (c : ℂ) (a : ℕ) (b s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * smoothTerm τ α A a b u)
      (((stepTerm τ α (c, a, b)).map fun q ↦ q.1 * smoothTerm τ α A q.2.1 q.2.2 s).sum) s := by
  have hAs : 0 < A + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ a)
      (if a = 0 then 0 else (a : ℂ) * (s : ℂ) ^ (a - 1)) s := by
    have hpow_real := (hasDerivAt_pow a s).ofReal_comp
    rw [show (fun u : ℝ ↦ ((u ^ a : ℝ) : ℂ)) = fun u : ℝ ↦ (u : ℂ) ^ a from funext fun _ ↦ by simp]
      at hpow_real
    convert hpow_real using 1; rcases a with _ | m <;> simp
  have hquad : HasDerivAt (fun u : ℝ ↦ A + u ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add A
  have hrpow : ∀ β : ℝ, HasDerivAt (fun u : ℝ ↦ (((A + u ^ 2) ^ β : ℝ) : ℂ))
      (((2 * β : ℝ) : ℂ) * (s : ℂ) * (((A + s ^ 2) ^ (β - 1) : ℝ) : ℂ)) s := fun β ↦ by
    convert (hquad.rpow_const (p := β) (Or.inl hAs.ne')).ofReal_comp using 1; push_cast; ring
  have h3 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-τ * (((A + u ^ 2) ^ (α / 2) : ℝ) : ℂ)))
      ((-τ * (α : ℂ)) * (s : ℂ) * (((A + s ^ 2) ^ (α / 2 - 1) : ℝ) : ℂ) *
        Complex.exp (-τ * (((A + s ^ 2) ^ (α / 2) : ℝ) : ℂ))) s := by
    convert ((hrpow (α / 2)).const_mul (-τ)).cexp using 1; push_cast; ring
  have hrpow_add : (((A + s ^ 2) ^ (b + α / 2 - 1) : ℝ) : ℂ) =
      (((A + s ^ 2) ^ b : ℝ) : ℂ) * (((A + s ^ 2) ^ (α / 2 - 1) : ℝ) : ℂ) := by
    rw [show b + α / 2 - 1 = b + (α / 2 - 1) by ring, Real.rpow_add hAs, Complex.ofReal_mul]
  have hderiv_eq : c * ((((if a = 0 then 0 else (a : ℂ) * (s : ℂ) ^ (a - 1)) *
      (((A + s ^ 2) ^ b : ℝ) : ℂ) + (s : ℂ) ^ a * (((2 * b : ℝ) : ℂ) * (s : ℂ) *
        (((A + s ^ 2) ^ (b - 1) : ℝ) : ℂ))) *
        Complex.exp (-τ * (((A + s ^ 2) ^ (α / 2) : ℝ) : ℂ))) +
      ((s : ℂ) ^ a * (((A + s ^ 2) ^ b : ℝ) : ℂ)) * ((-τ * (α : ℂ)) * (s : ℂ) *
        (((A + s ^ 2) ^ (α / 2 - 1) : ℝ) : ℂ) *
        Complex.exp (-τ * (((A + s ^ 2) ^ (α / 2) : ℝ) : ℂ)))) =
      ((stepTerm τ α (c, a, b)).map fun q ↦ q.1 * smoothTerm τ α A q.2.1 q.2.2 s).sum := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; dsimp only [stepTerm, smoothTerm]
      simp only [↓reduceIte, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, zero_mul, pow_zero, Real.rpow_zero]; push_cast; ring
    · subst ha; dsimp only [stepTerm, smoothTerm]
      simp only [hb, ↓reduceIte, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, zero_mul, pow_zero, hrpow_add]; push_cast; ring
    · subst hb; dsimp only [stepTerm, smoothTerm]
      simp only [ha, ↓reduceIte, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, pow_add, pow_one, Real.rpow_zero]; push_cast; ring
    · dsimp only [stepTerm, smoothTerm]
      simp only [ha, hb, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_add, pow_one, hrpow_add]
      push_cast; ring
  exact hderiv_eq ▸ (((h1.mul (hrpow b)).mul h3).const_mul c)

private theorem iteratedDeriv_smoothExp_eq (τ : ℂ) (α : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ k : ℕ, ∀ s : ℝ,
      iteratedDeriv k (fun u : ℝ ↦ Complex.exp (-τ * (((A + u ^ 2) ^ (α / 2) : ℝ) : ℂ))) s =
        ((derivTerms τ α k).map fun p ↦ p.1 * smoothTerm τ α A p.2.1 p.2.2 s).sum
  | 0, s => by simp [derivTerms, smoothTerm]
  | k + 1, s => by
      rw [iteratedDeriv_succ, funext (iteratedDeriv_smoothExp_eq τ α hA k)]
      have hsum_deriv : ∀ L : List (ℂ × ℕ × ℝ),
          HasDerivAt (fun u : ℝ ↦ (L.map fun p ↦ p.1 * smoothTerm τ α A p.2.1 p.2.2 u).sum)
            (((L.flatMap (stepTerm τ α)).map
              fun q ↦ q.1 * smoothTerm τ α A q.2.1 q.2.2 s).sum) s := fun L ↦ by
        induction L with
        | nil => simpa using hasDerivAt_const s (0 : ℂ)
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append]
            exact (hasDerivAt_smoothTerm τ α hA p.1 p.2.1 p.2.2 s).add ih
      exact (hsum_deriv (derivTerms τ α k)).deriv

private theorem derivTerms_deg_bounds (τ : ℂ) {α : ℝ} (hα : 0 < α) :
    ∀ k : ℕ, 1 ≤ k → ∀ p ∈ derivTerms τ α k,
      α - (k : ℝ) ≤ (p.2.1 : ℝ) + 2 * p.2.2 ∧
        (p.2.1 : ℝ) + 2 * p.2.2 ≤ (k : ℝ) * max (α - 1) 0 := by
  intro k hk; induction k with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · intro p hp
        have hp' : p.2 = (1, α / 2 - 1) := by
          simpa [derivTerms, stepTerm] using
            (List.mem_map.mpr ⟨p, hp, rfl⟩ : p.2 ∈ (derivTerms τ α 1).map Prod.snd)
        rw [hp']
        exact ⟨by dsimp only; push_cast; linarith,
          by dsimp only; push_cast; linarith [le_max_left (α - 1) 0]⟩
      · intro q hq; simp only [derivTerms, List.mem_flatMap] at hq
        rcases hq with ⟨p, hp, hq_step⟩; obtain ⟨hlo, hhi⟩ := ih hm p hp
        have hM : 0 ≤ max (α - 1) 0 := le_max_right _ _
        have hM1 : α - 1 ≤ max (α - 1) 0 := le_max_left _ _
        dsimp only [stepTerm] at hq_step; rw [List.mem_append, List.mem_append] at hq_step
        rcases hq_step with (hq1 | hq2) | hq3
        · split_ifs at hq1 with ha
          · simp at hq1
          · rw [List.mem_singleton] at hq1; subst hq1
            have ha1 : 1 ≤ p.2.1 := Nat.one_le_iff_ne_zero.mpr ha
            dsimp only; rw [Nat.cast_sub ha1, Nat.cast_succ]; push_cast; constructor <;> nlinarith
        · split_ifs at hq2 with hb
          · simp at hq2
          · rw [List.mem_singleton] at hq2; subst hq2; dsimp only; push_cast
            constructor <;> nlinarith
        · rw [List.mem_singleton] at hq3; subst hq3; dsimp only; push_cast
          constructor <;> nlinarith

private theorem norm_iteratedDeriv_smoothExp_le (τ : ℂ) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} (_ : 0 < A) (s : ℝ),
      ‖iteratedDeriv k (fun u : ℝ ↦
        Complex.exp (-τ * (((A + u ^ 2) ^ (α / 2) : ℝ) : ℂ))) s‖ ≤
        C * ((Real.sqrt (A + s ^ 2)) ^ min (α - (k : ℝ)) 0 +
          (Real.sqrt (A + s ^ 2)) ^ ((k : ℝ) * max (α - 1) 0)) *
          Real.exp (-τ.re * (Real.sqrt (A + s ^ 2)) ^ α) := by
  let C : ℝ := ((derivTerms τ α k).map fun p ↦ ‖p.1‖).sum
  have hC : 0 ≤ C := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact norm_nonneg _
  refine ⟨C, hC, fun {A} hA s ↦ ?_⟩
  let r : ℝ := Real.sqrt (A + s ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = A + s ^ 2 := Real.sq_sqrt (by positivity)
  have hr_alpha : r ^ α = (A + s ^ 2) ^ (α / 2) := by
    rw [← hr_sq, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
  rw [iteratedDeriv_smoothExp_eq τ α hA k s]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show C = 1 by simp [C, derivTerms]]
    simp only [derivTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul, smoothTerm, pow_zero, Real.rpow_zero, Complex.ofReal_one, Complex.norm_exp,
      Nat.cast_zero, sub_zero, zero_mul]
    rw [min_eq_right hα.le, Real.rpow_zero,
      show (-τ * (((A + s ^ 2) ^ (α / 2) : ℝ) : ℂ)).re = -τ.re * r ^ α by rw [← hr_alpha]; simp]
    change Real.exp (-τ.re * r ^ α) ≤ (1 + 1) * Real.exp (-τ.re * r ^ α)
    linarith [Real.exp_pos (-τ.re * r ^ α)]
  · let B : ℝ := (r ^ min (α - (k : ℝ)) 0 + r ^ ((k : ℝ) * max (α - 1) 0)) *
        Real.exp (-τ.re * r ^ α)
    have hterm : ∀ p ∈ derivTerms τ α k,
        ‖p.1 * smoothTerm τ α A p.2.1 p.2.2 s‖ ≤ ‖p.1‖ * B := fun p hp ↦ by
      obtain ⟨hlo, hhi⟩ := derivTerms_deg_bounds τ hα k hk p hp
      rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      dsimp only [smoothTerm, B]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp,
        show (-τ * (((A + s ^ 2) ^ (α / 2) : ℝ) : ℂ)).re = -τ.re * r ^ α by rw [← hr_alpha]; simp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      have hs_le : |s| ≤ r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have hpow_le : |s| ^ p.2.1 * (A + s ^ 2) ^ p.2.2 ≤ r ^ ((p.2.1 : ℝ) + 2 * p.2.2) := by
        have h2 : (A + s ^ 2) ^ p.2.2 = r ^ (2 * p.2.2) := by
          rw [← hr_sq, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; push_cast; rfl
        rw [h2, Real.rpow_add hr_pos, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs_le _)
          (Real.rpow_nonneg hr_pos.le _)
      refine hpow_le.trans ?_
      have hd_lo : min (α - (k : ℝ)) 0 ≤ (p.2.1 : ℝ) + 2 * p.2.2 := (min_le_left _ _).trans hlo
      by_cases hr1 : r ≤ 1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hd_lo,
          Real.rpow_pos_of_pos hr_pos ((k : ℝ) * max (α - 1) 0)]
      · push Not at hr1
        linarith [Real.rpow_le_rpow_of_exponent_le hr1.le hhi,
          Real.rpow_pos_of_pos hr_pos (min (α - (k : ℝ)) 0)]
    have hlist : ∀ L : List (ℂ × ℕ × ℝ),
        (∀ p ∈ L, ‖p.1 * smoothTerm τ α A p.2.1 p.2.2 s‖ ≤ ‖p.1‖ * B) →
        ‖(L.map fun p ↦ p.1 * smoothTerm τ α A p.2.1 p.2.2 s).sum‖ ≤
          (L.map fun p ↦ ‖p.1‖).sum * B := fun L hL ↦ by
      induction L with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (hL p List.mem_cons_self)
            (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)))
    simpa only [C, B, mul_assoc] using hlist (derivTerms τ α k) hterm

private theorem lineDerivOp_iterate_eq_iteratedDeriv {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∀ (k : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)),
      ((lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) v)^[k] ψ) ξ =
        iteratedDeriv k (fun s : ℝ ↦ ψ (ξ + s • v)) 0
  | 0, ψ, ξ => by simp
  | k + 1, ψ, ξ => by
      rw [Function.iterate_succ_apply,
        lineDerivOp_iterate_eq_iteratedDeriv v k _ ξ, iteratedDeriv_succ']
      rw [show deriv (fun s : ℝ ↦ ψ (ξ + s • v)) =
          fun s : ℝ ↦ (lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) v ψ) (ξ + s • v) from
        funext fun s ↦ by
          have hpath : HasDerivAt (fun u : ℝ ↦ ξ + u • v) v s := by
            simpa using ((hasDerivAt_id s).smul_const v).const_add ξ
          have hf := (ψ.smooth 1).differentiable one_ne_zero (ξ + s • v)
          have hcd : deriv (fun u : ℝ ↦ ψ (ξ + u • v)) s = fderiv ℝ ψ (ξ + s • v) v :=
            (hf.hasFDerivAt.comp_hasDerivAt s hpath).deriv
          rw [hcd, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]]

private theorem paperFourier_lineDerivOp_iterate_schwartz {n : ℕ} (j : Fin n) :
    ∀ (k : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)),
      paperFourier ((lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (stdBasisVec n j))^[k] ψ) (-x) =
        (-Complex.I * (x j : ℂ)) ^ k * paperFourier ψ (-x)
  | 0, ψ, x => by simp
  | k + 1, ψ, x => by
      rw [Function.iterate_succ_apply', LineDeriv.lineDerivOpCLM_apply,
        paperFourier_lineDerivOp_schwartz, paperFourier_lineDerivOp_iterate_schwartz j k ψ x]
      have hinner : ⟪-x, stdBasisVec n j⟫_ℝ = -x j := by
        rw [inner_neg_left, stdBasisVec_def, EuclideanSpace.inner_single_right]; simp
      rw [hinner, smul_eq_mul]; push_cast; ring

private theorem pow_abs_coord_mul_norm_paperFourierInv_schwartz_le {n : ℕ} (j : Fin n) (k : ℕ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    |x j| ^ k * ‖paperFourierInv (ψ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤
      (2 * Real.pi) ^ (-(n : ℤ)) *
        ∫ ξ, ‖iteratedDeriv k (fun s : ℝ ↦ ψ (ξ + s • stdBasisVec n j)) 0‖ := by
  have hpfi : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) x =
        (((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) * paperFourier φ (-x) := fun φ ↦ by
    rw [paperFourierInv_apply, paperFourier_apply, Complex.real_smul]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [smul_eq_mul]; rw [inner_neg_right, real_inner_comm]; push_cast; congr 2; ring)
  have hid : (-Complex.I * (x j : ℂ)) ^ k *
      paperFourierInv (ψ : EuclideanSpace ℝ (Fin n) → ℂ) x =
      paperFourierInv (((lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (stdBasisVec n j))^[k] ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) x := by
    rw [hpfi, hpfi, paperFourier_lineDerivOp_iterate_schwartz j k ψ x]; ring
  have hnorm_lhs : ‖(-Complex.I * (x j : ℂ)) ^ k *
      paperFourierInv (ψ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ =
      |x j| ^ k * ‖paperFourierInv (ψ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by
    rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lhs, hid, paperFourierInv_apply, norm_smul,
    Real.norm_of_nonneg (zpow_nonneg Real.two_pi_pos.le _)]; gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Filter.Eventually.of_forall fun ξ ↦ ?_)))
  dsimp only; rw [norm_smul, Complex.norm_exp]
  have hre : (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul, lineDerivOp_iterate_eq_iteratedDeriv]

private noncomputable def unitBump1D : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def boxCutoff (n : ℕ) (R : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∏ l : Fin n, (unitBump1D (R⁻¹ * ξ l) : ℂ)

private theorem contDiff_boxCutoff (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (boxCutoff n R) := by
  have hfin : ∀ s : Finset (Fin n),
      ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ∏ l ∈ s, (unitBump1D (R⁻¹ * ξ l) : ℂ)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using contDiff_const
    | cons l s hls ih =>
        simp_rw [Finset.prod_cons]
        exact (Complex.ofRealCLM.contDiff.comp (unitBump1D.contDiff.comp
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff))).mul ih
  exact hfin Finset.univ

private theorem hasCompactSupport_boxCutoff (n : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (boxCutoff n R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n * (2 * R))) fun ξ hξ ↦ ?_
  rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ l : Fin n, |ξ l| ≤ 2 * R := fun l ↦ by
    by_contra hgt; push Not at hgt
    have hout : R⁻¹ * ξ l ∉ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hR, not_lt]
      exact (le_inv_mul_iff₀ hR).mpr (by linarith)
    have hzero : unitBump1D (R⁻¹ * ξ l) = 0 :=
      Function.notMem_support.mp (fun hm ↦ hout (unitBump1D.support_eq ▸ hm))
    exact hξ (by dsimp [boxCutoff]; exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hzero]))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    (∑ l : Fin n, ‖ξ l‖ ^ 2) ≤ ∑ _ : Fin n, (2 * R) ^ 2 :=
      Finset.sum_le_sum fun l _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord l) 2
    _ = (n : ℝ) * (2 * R) ^ 2 := by simp

private theorem norm_finsetProd_bump_le_one {n : ℕ} (s : Finset (Fin n)) (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖∏ l ∈ s, (unitBump1D (R⁻¹ * ξ l) : ℂ)‖ ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s hls ih =>
      rw [Finset.prod_cons, norm_mul, Complex.norm_real, Real.norm_of_nonneg unitBump1D.nonneg]
      have hle1 : unitBump1D (R⁻¹ * ξ l) ≤ 1 := unitBump1D.le_one
      have hnn0 : 0 ≤ unitBump1D (R⁻¹ * ξ l) := unitBump1D.nonneg
      nlinarith [norm_nonneg (∏ m ∈ s, (unitBump1D (R⁻¹ * ξ m) : ℂ))]

private theorem norm_boxCutoff_le_one (n : ℕ) (R : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖boxCutoff n R ξ‖ ≤ 1 := norm_finsetProd_bump_le_one Finset.univ R ξ

private theorem boxCutoff_eq_one_of_norm_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ R) : boxCutoff n R ξ = 1 := by
  refine Finset.prod_eq_one fun l _ ↦ ?_
  have hl : |ξ l| ≤ R := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le ξ l).trans hξ
  have hmem : R⁻¹ * ξ l ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hR]
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)
  simp [unitBump1D.one_of_mem_closedBall hmem]

private theorem norm_iteratedDeriv_boxCutoff_le (n : ℕ) (j : Fin n) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {R : ℝ} (_ : 1 ≤ R) (ξ : EuclideanSpace ℝ (Fin n)),
      ‖iteratedDeriv i (fun s : ℝ ↦ boxCutoff n R (ξ + s • stdBasisVec n j)) 0‖ ≤ M := by
  let ρS : 𝓢(ℝ, ℂ) :=
    (unitBump1D.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp unitBump1D.contDiff)
  refine ⟨SchwartzMap.seminorm ℝ 0 i ρS, apply_nonneg _ _, fun {R} hR ξ ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let c_other : ℂ := ∏ l ∈ Finset.univ.erase j, (unitBump1D (R⁻¹ * ξ l) : ℂ)
  have hc_le : ‖c_other‖ ≤ 1 := norm_finsetProd_bump_le_one (Finset.univ.erase j) R ξ
  have hline : (fun s : ℝ ↦ boxCutoff n R (ξ + s • stdBasisVec n j)) =
      fun s ↦ ((fun u : ℝ ↦ (ρS : ℝ → ℂ) (R⁻¹ * (u + ξ j))) s) * c_other := funext fun s ↦ by
    have hcoord : (ξ + s • stdBasisVec n j) j = s + ξ j := by simp [stdBasisVec_apply, add_comm]
    rw [boxCutoff, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hcoord]; congr 1
    exact Finset.prod_congr rfl fun l hl ↦ by simp [stdBasisVec_apply, Finset.ne_of_mem_erase hl]
  rw [hline, iteratedDeriv_mul_const_field, norm_mul]
  have hcomp_mul : iteratedDeriv i (fun u : ℝ ↦ (ρS : ℝ → ℂ) (R⁻¹ * (u + ξ j))) 0 =
      (R⁻¹) ^ i • iteratedDeriv i (ρS : ℝ → ℂ) (R⁻¹ * ξ j) := by
    let hshift : ℝ → ℂ := fun z ↦ (ρS : ℝ → ℂ) (z + R⁻¹ * ξ j)
    rw [show (fun u : ℝ ↦ (ρS : ℝ → ℂ) (R⁻¹ * (u + ξ j))) = fun u ↦ hshift (R⁻¹ * u) from
      funext fun u ↦ by dsimp [hshift]; congr 1; ring,
      TauCeti.iteratedDeriv_comp_mul_left i R⁻¹ hshift]
    dsimp only [hshift]; rw [mul_zero, iteratedDeriv_comp_add_const]; dsimp only; rw [zero_add]
  rw [hcomp_mul, norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
  have hinv_le : (R⁻¹) ^ i ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR)
  have hρ_le : ‖iteratedDeriv i (ρS : ℝ → ℂ) (R⁻¹ * ξ j)‖ ≤ SchwartzMap.seminorm ℝ 0 i ρS := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (by simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ρS i (R⁻¹ * ξ j))
  calc
    (R⁻¹) ^ i * ‖iteratedDeriv i (ρS : ℝ → ℂ) (R⁻¹ * ξ j)‖ * ‖c_other‖ ≤
        1 * SchwartzMap.seminorm ℝ 0 i ρS * 1 := by gcongr
    _ = SchwartzMap.seminorm ℝ 0 i ρS := by ring

private noncomputable def smoothLevySymbol (α : ℝ) (n : ℕ) (τ : ℂ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-τ * (((‖ξ‖ ^ 2 + ε ^ 2) ^ (α / 2) : ℝ) : ℂ))

private theorem contDiff_smoothLevySymbol (α : ℝ) (n : ℕ) (τ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (smoothLevySymbol α n τ ε) := by
  have hnsq : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) := by
    rw [show (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) = fun ξ ↦ ∑ l : Fin n, (ξ l) ^ 2 from
      funext fun ξ ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
    exact ContDiff.sum fun l _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff).pow 2
  have hrpow : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (‖ξ‖ ^ 2 + ε ^ 2) ^ (α / 2)) :=
    contDiff_iff_contDiffAt.mpr fun ξ ↦
      ((hnsq.add contDiff_const).contDiffAt).rpow_const_of_ne (by positivity)
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hrpow))

private theorem norm_smoothLevySymbol_le (α : ℝ) (n : ℕ) {τ : ℂ} (hτ : 0 ≤ τ.re)
    (hα : 0 < α) (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖smoothLevySymbol α n τ ε ξ‖ ≤ ‖levySymbol α n τ ξ‖ := by
  dsimp [smoothLevySymbol]; rw [Complex.norm_exp, norm_levySymbol]
  rw [show (-τ * (((‖ξ‖ ^ 2 + ε ^ 2) ^ (α / 2) : ℝ) : ℂ)).re =
      -τ.re * (‖ξ‖ ^ 2 + ε ^ 2) ^ (α / 2) by simp, Real.exp_le_exp]
  have hrpow_le : ‖ξ‖ ^ α ≤ (‖ξ‖ ^ 2 + ε ^ 2) ^ (α / 2) := by
    rw [show ‖ξ‖ ^ α = (‖ξ‖ ^ 2) ^ (α / 2) by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]; congr 1; ring]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (half_pos hα).le
  nlinarith

private theorem norm_smoothAdd_sq_eq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (s ε : ℝ) :
    ‖ξ + s • stdBasisVec n j‖ ^ 2 + ε ^ 2 =
      (‖ξ - (ξ j) • stdBasisVec n j‖ ^ 2 + ε ^ 2) + (s + ξ j) ^ 2 := by
  let ξ' := ξ - (ξ j) • stdBasisVec n j
  have hdecomp : ξ + s • stdBasisVec n j = ξ' + (s + ξ j) • stdBasisVec n j := by
    dsimp [ξ']; rw [add_smul]; abel
  have horth : ⟪ξ', stdBasisVec n j⟫_ℝ = 0 := by
    dsimp [ξ']; rw [inner_sub_left, inner_smul_left, inner_stdBasisVec]
    have hj : ⟪ξ, stdBasisVec n j⟫_ℝ = ξ j := by
      rw [stdBasisVec_def, EuclideanSpace.inner_single_right]; simp
    simp [hj]
  rw [hdecomp, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
    norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs, sq_abs]; ring

private theorem pow_abs_coord_mul_norm_levyKernel_le {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {τ : ℂ} (hτ : 0 < τ.re) (j : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      |x j| ^ (n + 1) * ‖levyKernel α n x τ‖ ≤ K := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have _ : NeZero n := ⟨by omega⟩
  choose C_g hCg_nn hCg using fun m : ℕ ↦ norm_iteratedDeriv_smoothExp_le τ hα0 m
  choose M_χ hMχ_nn hMχ using fun i : ℕ ↦ norm_iteratedDeriv_boxCutoff_le n j i
  let d_min : ℝ := min (α - ((n + 1 : ℕ) : ℝ)) 0
  let d_max : ℝ := ((n + 1 : ℕ) : ℝ) * max (α - 1) 0
  have hd_min_le : d_min ≤ 0 := min_le_right _ _
  have hd_min_gt : -(n : ℝ) < d_min :=
    lt_min (by push_cast; linarith) (neg_lt_zero.mpr (Nat.cast_pos.mpr hn))
  have hd_max_nn : 0 ≤ d_max := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  let S_coeff : ℝ := ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) * M_χ i * C_g (n + 1 - i)
  have hS_nn : 0 ≤ S_coeff := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMχ_nn i)) (hCg_nn _)
  let maj : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    S_coeff * (‖ξ‖ ^ d_min + 1 + (2 : ℝ) ^ d_max * (1 + ‖ξ‖ ^ d_max)) * Real.exp (-τ.re * ‖ξ‖ ^ α)
  have hmaj_int : Integrable maj volume := by
    have h1 := integrable_rpow_mul_exp_neg_rpow_of_gt_neg_dim (n := n) hn hα0 hτ hd_min_gt
    have h0 := integrable_rpow_mul_exp_neg_rpow (n := n) hα0 hτ (le_rfl : (0 : ℝ) ≤ 0)
    have h3 := integrable_rpow_mul_exp_neg_rpow (n := n) hα0 hτ hd_max_nn
    rw [show maj = fun ξ ↦ S_coeff * (‖ξ‖ ^ d_min * Real.exp (-τ.re * ‖ξ‖ ^ α)) +
        (S_coeff * (1 + (2 : ℝ) ^ d_max)) * (‖ξ‖ ^ (0 : ℝ) * Real.exp (-τ.re * ‖ξ‖ ^ α)) +
        (S_coeff * (2 : ℝ) ^ d_max) * (‖ξ‖ ^ d_max * Real.exp (-τ.re * ‖ξ‖ ^ α)) from
      funext fun ξ ↦ by dsimp [maj]; rw [Real.rpow_zero]; ring]
    exact ((h1.const_mul _).add (h0.const_mul _)).add (h3.const_mul _)
  let K : ℝ := (2 * Real.pi) ^ (-(n : ℤ)) * ∫ ξ, maj ξ
  have hK_nn : 0 ≤ K := mul_nonneg (zpow_nonneg Real.two_pi_pos.le _)
    (integral_nonneg fun ξ ↦ mul_nonneg (mul_nonneg hS_nn (by positivity)) (Real.exp_nonneg _))
  refine ⟨K, hK_nn, fun x ↦ ?_⟩
  have hchar_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hstep_eps : ∀ {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1),
      |x j| ^ (n + 1) * ‖paperFourierInv (smoothLevySymbol α n τ ε) x‖ ≤ K := by
    intro ε hε0 hε1
    have hstep_R : ∀ {R : ℝ} (_ : 1 ≤ R), |x j| ^ (n + 1) *
        ‖paperFourierInv (fun ξ ↦ boxCutoff n R ξ * smoothLevySymbol α n τ ε ξ) x‖ ≤ K := by
      intro R hR
      let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
        ((hasCompactSupport_boxCutoff n (zero_lt_one.trans_le hR)).mul_right).toSchwartzMap
          ((contDiff_boxCutoff n R).mul (contDiff_smoothLevySymbol α n τ hε0))
      refine (pow_abs_coord_mul_norm_paperFourierInv_schwartz_le j (n + 1) ψ x).trans ?_
      dsimp only [K]; refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg Real.two_pi_pos.le _)
      have hae_ne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
        rw [ae_iff, show {ξ : EuclideanSpace ℝ (Fin n) | ¬ ξ ≠ 0} = {0} by ext; simp]
        exact measure_singleton 0
      refine integral_mono_ae (((lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (stdBasisVec n j))^[n + 1] ψ).integrable.norm.congr (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only; rw [lineDerivOp_iterate_eq_iteratedDeriv])) hmaj_int ?_
      filter_upwards [hae_ne] with ξ hξ0
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      let f1 : ℝ → ℂ := fun s ↦ boxCutoff n R (ξ + s • stdBasisVec n j)
      let f2 : ℝ → ℂ := fun s ↦ smoothLevySymbol α n τ ε (ξ + s • stdBasisVec n j)
      have hf1 : ContDiffAt ℝ (n + 1) f1 0 := ((contDiff_boxCutoff n R).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt.of_le (by simp)
      have hf2 : ContDiffAt ℝ (n + 1) f2 0 := ((contDiff_smoothLevySymbol α n τ hε0).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt.of_le (by simp)
      change ‖iteratedDeriv (n + 1) (f1 * f2) 0‖ ≤ maj ξ
      rw [iteratedDeriv_mul hf1 hf2]; refine (norm_sum_le _ _).trans ?_
      let A : ℝ := ‖ξ - (ξ j) • stdBasisVec n j‖ ^ 2 + ε ^ 2
      have hA : 0 < A := by positivity
      let r : ℝ := Real.sqrt (‖ξ‖ ^ 2 + ε ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_ge : ‖ξ‖ ≤ r :=
        (Real.sqrt_sq (norm_nonneg ξ)).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
      have hr_le : r ≤ ‖ξ‖ + 1 :=
        (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])).trans_eq (Real.sqrt_sq (by positivity))
      have hr_eq : Real.sqrt (A + (ξ j) ^ 2) = r := by
        rw [show A + (ξ j) ^ 2 = ‖ξ‖ ^ 2 + ε ^ 2 by simpa using (norm_smoothAdd_sq_eq ξ j 0 ε).symm]
      let W : ℝ := (‖ξ‖ ^ d_min + 1 + (2 : ℝ) ^ d_max * (1 + ‖ξ‖ ^ d_max)) *
        Real.exp (-τ.re * ‖ξ‖ ^ α)
      have hf2_le : ∀ m : ℕ, m ≤ n + 1 → ‖iteratedDeriv m f2 0‖ ≤ C_g m * W := fun m hm ↦ by
        let gA : ℝ → ℂ := fun u ↦ Complex.exp (-τ * (((A + u ^ 2) ^ (α / 2) : ℝ) : ℂ))
        have hf2_eq : f2 = fun s ↦ gA (s + ξ j) := funext fun s ↦ by
          dsimp [f2, gA, smoothLevySymbol]; rw [norm_smoothAdd_sq_eq]
        rw [hf2_eq, iteratedDeriv_comp_add_const]; dsimp only [gA]; rw [zero_add]
        refine (hCg m hA (ξ j)).trans ?_
        rw [hr_eq]; dsimp only [W]; rw [← mul_assoc]
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (hCg_nn m))
          (Real.exp_le_exp.mpr (by nlinarith [Real.rpow_le_rpow (norm_nonneg ξ) hr_ge hα0.le]))
          (Real.exp_nonneg _) (mul_nonneg (hCg_nn m) (by positivity))
        have hlo_m : d_min ≤ min (α - (m : ℝ)) 0 :=
          min_le_min (by linarith [show (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_le.mpr hm]) le_rfl
        have hhi_m : (m : ℝ) * max (α - 1) 0 ≤ d_max :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (le_max_right _ _)
        by_cases hr1 : r ≤ 1
        · have h1 := (Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hlo_m).trans
            (Real.rpow_le_rpow_of_nonpos hξ_pos hr_ge hd_min_le)
          have h2 := Real.rpow_le_one hr_pos.le hr1
            (mul_nonneg (Nat.cast_nonneg m) (le_max_right (α - 1) 0))
          linarith [(by positivity : 0 ≤ (2 : ℝ) ^ d_max * (1 + ‖ξ‖ ^ d_max))]
        · push Not at hr1
          have h1 := Real.rpow_le_one_of_one_le_of_nonpos hr1.le (min_le_right (α - (m : ℝ)) 0)
          have h2 := Real.rpow_le_rpow_of_exponent_le hr1.le hhi_m
          have hrd : r ^ d_max ≤ (2 : ℝ) ^ d_max * (1 + ‖ξ‖ ^ d_max) := by
            by_cases hξ1 : ‖ξ‖ ≤ 1
            · nlinarith [Real.rpow_le_rpow hr_pos.le (by linarith : r ≤ 2) hd_max_nn,
                Real.rpow_nonneg (norm_nonneg ξ) d_max, Real.rpow_pos_of_pos zero_lt_two d_max]
            · push Not at hξ1
              have hr2x := Real.rpow_le_rpow hr_pos.le (by linarith : r ≤ 2 * ‖ξ‖) hd_max_nn
              rw [Real.mul_rpow zero_le_two (norm_nonneg ξ)] at hr2x
              nlinarith [Real.rpow_pos_of_pos zero_lt_two d_max]
          linarith [Real.rpow_nonneg (norm_nonneg ξ) d_min]
      rw [show maj ξ = ∑ i ∈ Finset.range (n + 2),
            ((n + 1).choose i : ℝ) * M_χ i * (C_g (n + 1 - i) * W) by
          dsimp only [maj, S_coeff, W]; rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMχ i hR ξ) (Nat.cast_nonneg _))
        (hf2_le (n + 1 - i) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hMχ_nn i))
    have hlim_R : Tendsto (fun m : ℕ ↦ |x j| ^ (n + 1) * ‖paperFourierInv
        (fun ξ ↦ boxCutoff n ((m : ℝ) + 1) ξ * smoothLevySymbol α n τ ε ξ) x‖)
        atTop (𝓝 (|x j| ^ (n + 1) * ‖paperFourierInv (smoothLevySymbol α n τ ε) x‖)) := by
      refine tendsto_const_nhds.mul (continuous_norm.tendsto _ |>.comp ?_)
      simp only [paperFourierInv_apply]; refine Tendsto.const_smul ?_ ((2 * Real.pi) ^ (-(n : ℤ)))
      refine tendsto_integral_of_dominated_convergence
        (fun ξ ↦ ‖levySymbol α n τ ξ‖) (fun m ↦ (hchar_cont.smul
          ((contDiff_boxCutoff n ((m : ℝ) + 1)).continuous.mul
            (contDiff_smoothLevySymbol α n τ hε0).continuous)).aestronglyMeasurable)
        (integrable_levySymbol hα0 n hτ).norm ?_ ?_
      · intro m; filter_upwards with ξ; rw [norm_smul, Complex.norm_exp, norm_mul,
          show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (norm_boxCutoff_le_one n ((m : ℝ) + 1) ξ)).trans
          (norm_smoothLevySymbol_le α n hτ.le hα0 ε ξ)
      · filter_upwards with ξ; refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖ξ‖] with m hm
        rw [boxCutoff_eq_one_of_norm_le (by positivity : 0 < (m : ℝ) + 1) (by linarith), one_mul]
    exact le_of_tendsto hlim_R (Filter.Eventually.of_forall fun m ↦
      hstep_R (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hlim_eps : Tendsto (fun m : ℕ ↦
      |x j| ^ (n + 1) * ‖paperFourierInv (smoothLevySymbol α n τ (((m : ℝ) + 1)⁻¹)) x‖)
      atTop (𝓝 (|x j| ^ (n + 1) * ‖levyKernel α n x τ‖)) := by
    refine tendsto_const_nhds.mul (continuous_norm.tendsto _ |>.comp ?_)
    rw [levyKernel_eq_paperFourierInv]; simp only [paperFourierInv_apply]
    refine Tendsto.const_smul ?_ ((2 * Real.pi) ^ (-(n : ℤ)))
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖levySymbol α n τ ξ‖) (fun m ↦ (hchar_cont.smul
        (contDiff_smoothLevySymbol α n τ
          (inv_pos.mpr (by positivity))).continuous).aestronglyMeasurable)
      (integrable_levySymbol hα0 n hτ).norm ?_ ?_
    · intro m; filter_upwards with ξ; rw [norm_smul, Complex.norm_exp,
        show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
      exact norm_smoothLevySymbol_le α n hτ.le hα0 _ ξ
    · filter_upwards with ξ
      have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hsq_lim : Tendsto (fun m : ℕ ↦ ‖ξ‖ ^ 2 + (((m : ℝ) + 1)⁻¹) ^ 2) atTop
          (𝓝 (‖ξ‖ ^ 2)) := by simpa using tendsto_const_nhds.add (hinv0.pow 2)
      have hrpow_cont : Continuous (fun u : ℝ ↦ u ^ (α / 2)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (half_pos hα0).le
      have hrpow_lim : Tendsto (fun m : ℕ ↦ (‖ξ‖ ^ 2 + (((m : ℝ) + 1)⁻¹) ^ 2) ^ (α / 2))
          atTop (𝓝 (‖ξ‖ ^ α)) := by
        rw [show ‖ξ‖ ^ α = (‖ξ‖ ^ 2) ^ (α / 2) by
          rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]; congr 1; ring]
        exact (hrpow_cont.tendsto _).comp hsq_lim
      exact tendsto_const_nhds.smul ((Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hrpow_lim)))
  refine le_of_tendsto hlim_eps (Filter.Eventually.of_forall fun m ↦ ?_)
  have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact hstep_eps (inv_pos.mpr (zero_lt_one.trans_le hm1)) (inv_le_one_of_one_le₀ hm1)

/-- Spatial integrability $K_{\alpha,n}(\cdot, \tau) \in L^1(\mathbb{R}^n)$ whenever $\alpha > 1$
and $\mathrm{Re}(\tau) > 0$. -/
theorem integrable_levyKernel {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    Integrable (fun x ↦ levyKernel α n x τ) volume := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun x : EuclideanSpace ℝ (Fin 0) ↦ levyKernel α 0 x τ) =
      fun _ ↦ levyKernel α 0 0 τ from funext fun x ↦ by rw [Subsingleton.elim x 0]]
    exact integrable_const _
  · choose K hK_nn hK using fun j : Fin n ↦ pow_abs_coord_mul_norm_levyKernel_le hα hn hτ j
    let K₀ : ℝ := (2 * Real.pi) ^ (-(n : ℤ)) * ∫ ξ, ‖levySymbol α n τ ξ‖
    have hK₀_nn : 0 ≤ K₀ := mul_nonneg (zpow_nonneg Real.two_pi_pos.le _)
      (integral_nonneg fun _ ↦ norm_nonneg _)
    let C_tot : ℝ := (2 : ℝ) ^ (n + 1) * K₀ + (2 * Real.sqrt n) ^ (n + 1) * ∑ j : Fin n, K j
    refine (TauCeti.integrable_one_add_norm_rpow_neg_add_one (n := n) |>.const_mul C_tot).mono'
      (continuous_levyKernel hα0 n hτ).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1x_pos : 0 < 1 + ‖x‖ := by positivity
    suffices hmul_le : (1 + ‖x‖) ^ (n + 1) * ‖levyKernel α n x τ‖ ≤ C_tot by
      rwa [Real.rpow_neg h1x_pos.le, ← Nat.cast_succ, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos h1x_pos (n + 1)), mul_comm]
    have hterm2_nn : 0 ≤ (2 * Real.sqrt n) ^ (n + 1) * ∑ j : Fin n, K j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hK_nn j)
    by_cases hx1 : ‖x‖ ≤ 1
    · have hbd := mul_le_mul (pow_le_pow_left₀ h1x_pos.le (by linarith : 1 + ‖x‖ ≤ 2) (n + 1))
        (norm_levyKernel_le α n x τ) (norm_nonneg _) (by positivity)
      dsimp only [C_tot, K₀] at hbd ⊢; linarith
    · push Not at hx1
      have hex_j : ∃ j : Fin n, ‖x‖ ≤ Real.sqrt n * |x j| := by
        by_contra hnot; push Not at hnot
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt_sq : ∀ j : Fin n, ‖x j‖ ^ 2 < ‖x‖ ^ 2 / (n : ℝ) := fun j ↦ by
          have hsq := pow_lt_pow_left₀ (hnot j) (by positivity) two_ne_zero
          rw [mul_pow, Real.sq_sqrt hn_pos.le, ← Real.norm_eq_abs] at hsq
          exact (lt_div_iff₀' hn_pos).mpr hsq
        have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          fun j _ ↦ hlt_sq j
        rw [← EuclideanSpace.norm_sq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at hsum_lt
        exact lt_irrefl _ hsum_lt
      rcases hex_j with ⟨j₀, hj₀⟩
      have hpow_le : (1 + ‖x‖) ^ (n + 1) ≤ (2 * Real.sqrt n) ^ (n + 1) * |x j₀| ^ (n + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ h1x_pos.le (by linarith) (n + 1)
      have hj_le_sum : K j₀ ≤ ∑ j : Fin n, K j :=
        Finset.single_le_sum (fun j _ ↦ hK_nn j) (Finset.mem_univ j₀)
      have hprod_le : (1 + ‖x‖) ^ (n + 1) * ‖levyKernel α n x τ‖ ≤
          (2 * Real.sqrt n) ^ (n + 1) * ∑ j : Fin n, K j := by
        refine le_trans (b := (2 * Real.sqrt n) ^ (n + 1) *
          (|x j₀| ^ (n + 1) * ‖levyKernel α n x τ‖)) ?_
          (mul_le_mul_of_nonneg_left ((hK j₀ x).trans hj_le_sum) (by positivity))
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      have hterm1_nn : 0 ≤ (2 : ℝ) ^ (n + 1) * K₀ := mul_nonneg (by positivity) hK₀_nn
      dsimp only [C_tot]; linarith

/-- Pointwise Fourier inversion $\mathcal{F}(K_{\alpha,n}(\cdot, \tau))(\xi) =
e^{-\tau \|\xi\|^\alpha}$ for $\alpha > 1$ and $\mathrm{Re}(\tau) > 0$. -/
theorem paperFourier_levyKernel_eq {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (fun x ↦ levyKernel α n x τ) ξ = levySymbol α n τ ξ := by
  exact congr_fun (paperFourier_paperFourierInv_eq
    (continuous_levySymbol (zero_lt_one.trans hα) n τ)
    (integrable_levySymbol (zero_lt_one.trans hα) n hτ) (integrable_levyKernel hα n hτ)) ξ

/-- Integrability of the Fourier transform
$\widehat{K_{\alpha,n}(\cdot, \tau)} \in L^1(\mathbb{R}^n)$ for $\alpha > 1$ and
$\mathrm{Re}(\tau) > 0$. -/
theorem integrable_fourier_levyKernel {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    Integrable (𝓕 (fun x ↦ levyKernel α n x τ)) volume := by
  rw [show 𝓕 (fun x ↦ levyKernel α n x τ) = fun η ↦ levySymbol α n τ ((2 * Real.pi) • η) from
    funext fun η ↦ by rw [fourier_eq_paperFourier, paperFourier_levyKernel_eq hα n hτ]]
  exact integrable_comp_two_pi_smul (integrable_levySymbol (zero_lt_one.trans hα) n hτ)

/-- Sharp $L^p$ membership $K_{\alpha,n}(\cdot, \tau) \in L^p(\mathbb{R}^n)$ for all
$1 \le p \le \infty$ whenever $\alpha > 1$ and $\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levyKernel {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (fun x ↦ levyKernel α n x τ) p volume := by
  exact memLp_of_memLp_le_of_bound one_ne_zero ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr (integrable_levyKernel hα n hτ))
    (mul_nonneg (zpow_nonneg Real.two_pi_pos.le _) (integral_nonneg fun _ ↦ norm_nonneg _))
    (fun x ↦ norm_levyKernel_le α n x τ) hp

/-- For admissible parameters with $m \ge 1$, $t > 0$, and $|\theta| < 1$, both rotated Lévy
kernels $K_{\alpha,n}(\cdot, t e^{\pm i\pi\theta/2})$ belong to $L^p(\mathbb{R}^n)$ for all
$1 \le p \le \infty$. -/
theorem memLp_levyKernel_skewTime_of_isAdmissible {m n : ℕ} {α θ t : ℝ} (hm : 1 ≤ m)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 < t) (hθ : |θ| < 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (fun x ↦ levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)))
        p volume ∧
      MemLp (fun x ↦ levyKernel α n x ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)))
        p volume := by
  exact ⟨memLp_levyKernel (one_lt_alpha_of_isAdmissible hm hadm) n (re_skewTime_pos ht hθ) hp,
    memLp_levyKernel (one_lt_alpha_of_isAdmissible hm hadm) n (re_skewTime_neg_pos ht hθ) hp⟩

/-- Scalar embedding of the Lévy kernel $K_{\alpha,n}(x, \tau)$ into the complexified Clifford
algebra $\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def levyKernelClifford (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    ComplexClifford n :=
  algebraMap ℂ (ComplexClifford n) (levyKernel α n x τ)

theorem levyKernelClifford_def (α : ℝ) (n : ℕ) :
    levyKernelClifford α n = fun x τ ↦ algebraMap ℂ (ComplexClifford n) (levyKernel α n x τ) := by
  rfl

@[simp] theorem levyKernelClifford_apply (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    levyKernelClifford α n x τ = algebraMap ℂ (ComplexClifford n) (levyKernel α n x τ) := by rfl

theorem norm_levyKernelClifford (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    ‖levyKernelClifford α n x τ‖ = ‖levyKernel α n x τ‖ := by
  rw [levyKernelClifford_apply, norm_algebraMap_complexClifford]

/-- Bochner integrability of the Clifford-valued Lévy kernel in
$L^1(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ for $\alpha > 1$ and
$\mathrm{Re}(\tau) > 0$. -/
theorem integrable_levyKernelClifford {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    Integrable (fun x ↦ levyKernelClifford α n x τ) volume := by
  exact ((Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap).integrable_comp
    (integrable_levyKernel hα n hτ)

/-- Membership of the Clifford-valued Lévy kernel in
$L^p(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ for all $2 \le p \le \infty$ when
$\alpha > 0$ and $\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levyKernelClifford_of_two_le {α : ℝ} (hα : 0 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re)
    {p : ℝ≥0∞} (hp : 2 ≤ p) : MemLp (fun x ↦ levyKernelClifford α n x τ) p volume := by
  let algCLM : ℂ →L[ℂ] ComplexClifford n :=
    (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  exact (memLp_levyKernel_of_two_le hα n hτ hp).congr_norm
    (algCLM.continuous.comp (continuous_levyKernel hα n hτ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_levyKernelClifford α n x τ).symm)

/-- Sharp Bochner $L^p$ membership of the Clifford-valued Lévy kernel in
$L^p(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ for all $1 \le p \le \infty$ when
$\alpha > 1$ and $\mathrm{Re}(\tau) > 0$. -/
theorem memLp_levyKernelClifford {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (fun x ↦ levyKernelClifford α n x τ) p volume := by
  let algCLM : ℂ →L[ℂ] ComplexClifford n :=
    (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  exact (memLp_levyKernel hα n hτ hp).congr_norm
    (algCLM.continuous.comp
      (continuous_levyKernel (zero_lt_one.trans hα) n hτ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_levyKernelClifford α n x τ).symm)

end Papers.arxiv_2104_01500
