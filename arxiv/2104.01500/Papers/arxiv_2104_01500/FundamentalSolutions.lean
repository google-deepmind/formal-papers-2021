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

public import Papers.arxiv_2104_01500.MellinWright
public import Papers.arxiv_2104_01500.SingularIntegral

/-!
# Closed-Form Fox–Wright Fundamental Solutions (Theorem 2, Remarks, and Non-Vacuity)

This module formalizes Section 1.2 (Theorem 2, Remarks 2 and 3), Section 4.2 (proof of Theorem 2),
and Section 4.1 (Remark 8 on $\mathbf{D}^{2m}$ and $\pm i \mathbf{D}^{2m+1}$) of Nelson Faustino,
*On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations* (`arXiv:2104.01500v2`):

* `spaceFracDiracKernel_eq_pv_foxWright11`, `spaceFracDiracKernel_eq_pv_tsum`: **Theorem 2,
  Statement 1** (Section 1.2) giving the principal-value singular integral representation of
  $\Phi_\alpha(x, t; \theta)$ in terms of $\mathrm{Re}$ and $\mathrm{Im}$ of the scaled
  ${}_1\Psi_1$ series (with $t^{-2/\alpha}$).
* `spaceFracDiracKernel_theta_zero_eq_foxWright11`, `spaceFracDiracKernel_theta_zero_eq_tsum`,
  `spaceFracDiracKernel_two_theta_zero_eq_heatKernel`: **Theorem 2, Statement 2** (Section 1.2)
  at $\theta = 0$ and the $\alpha = 2$ Gaussian heat kernel check.
* `spaceFracDiracDist_two_mul_nat_theta_zero`,
  `spaceFracDiracDist_two_mul_nat_add_one_pm_pair_dirac`,
  `spaceFracDiracKernel_two_mul_nat_theta_zero_eq_foxWright11`,
  `spaceFracDiracDist_two_mul_nat_add_one_pm_scalarPart`: higher-order polyharmonic heat
  ($\alpha = 2m$, $\theta = 0$) and signed odd-order Dirac / generalized Airy
  ($\alpha = 2m + 1$, $\theta = \pm 1$) specializations.
* `exists_joint_domain_witness_main_theorems`: joint non-vacuity witness on
  $(m, \alpha, \theta, t, n, x, p) = (1, 3, 1/2, 1, 2, \mathbf{e}_1, 2)$ satisfying the full
  hypotheses and conclusions of Theorems 1 and 2 simultaneously.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Complex Filter Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal SchwartzMap TemperedDistribution
  FourierTransform Topology

/-! ### 1. Theorem 2: Closed-Form Fox–Wright Singular Integral Representations -/

private theorem levyKernel_skewTime_re_eq_foxWright11 {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))).re =
      ((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
        (Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
          Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
            (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * Real.pi * θ / α))))).re := by
  rw [levyKernel_skewTime_eq_foxWright11 hα hn ht hθ x, Complex.re_ofReal_mul]

private theorem levyKernel_skewTime_im_eq_foxWright11 {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))).im =
      ((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
        (Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
          Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
            (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * Real.pi * θ / α))))).im := by
  rw [levyKernel_skewTime_eq_foxWright11 hα hn ht hθ x, Complex.im_ofReal_mul]

private theorem levyKernel_skewTime_re_eq_tsum {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))).re =
      ((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
        (∑' k : ℕ, (Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
          ((-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) ^ k *
            Complex.exp (-(Complex.I * (Real.pi * θ / α) * ((n : ℂ) / 2 + (k : ℂ)))) /
              (k.factorial : ℂ))).re := by
  rw [levyKernel_skewTime_eq_tsum hα hn ht hθ x, Complex.re_ofReal_mul]

private theorem levyKernel_skewTime_im_eq_tsum {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))).im =
      ((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
        (∑' k : ℕ, (Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
          ((-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) ^ k *
            Complex.exp (-(Complex.I * (Real.pi * θ / α) * ((n : ℂ) / 2 + (k : ℂ)))) /
              (k.factorial : ℂ))).im := by
  rw [levyKernel_skewTime_eq_tsum hα hn ht hθ x, Complex.im_ofReal_mul]

private theorem rieszHilbertTruncatedRight_smul_real (n : ℕ) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertTruncatedRight n
        (fun y ↦ algebraMap ℂ (ComplexClifford n) ((c * g y : ℝ) : ℂ)) ε x =
      (c : ℂ) • rieszHilbertTruncatedRight n
        (fun y ↦ algebraMap ℂ (ComplexClifford n) ((g y : ℝ) : ℂ)) ε x := by
  rw [rieszHilbertTruncatedRight_apply, rieszHilbertTruncatedRight_apply]
  have hint_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((‖y‖ ^ (n + 1))⁻¹ : ℝ) •
        (algebraMap ℂ (ComplexClifford n) ((c * g (x - y) : ℝ) : ℂ) * cliffordVec n y)) =
      fun y ↦ (c : ℂ) • (((‖y‖ ^ (n + 1))⁻¹ : ℝ) •
        (algebraMap ℂ (ComplexClifford n) ((g (x - y) : ℝ) : ℂ) * cliffordVec n y)) := by
    ext y
    rw [Complex.ofReal_mul, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, smul_comm ((‖y‖ ^ (n + 1))⁻¹ : ℝ) (c : ℂ)]
  rw [hint_eq, integral_smul, smul_comm]

/-- **Theorem 2, Statement 1 (Section 1.2, ${}_1\Psi_1$ Fox–Wright form)**: for $m \ge 1$,
$n \ge 1$, $2m \le \alpha < 2m + 2$,
$|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ with $|\theta| < 1$, $t > 0$,
$x \in \mathbb{R}^n$,
$$\Phi_\alpha(x, t; \theta) = \frac{2^{1-n}}{\alpha \pi^{n/2} t^{n/\alpha}} \Bigl[
\mathrm{Re}\,\Bigl(e^{-\frac{i\pi\theta}{\alpha}\frac{n}{2}}\,
{}_1\Psi_1\!\Bigl[\begin{smallmatrix} (n/\alpha, 2/\alpha) \\ (n/2, 1) \end{smallmatrix}
\Bigm| -\frac{|x|^2 t^{-2/\alpha}}{4} e^{-i\pi\theta/\alpha}\Bigr]\Bigr) +
i\frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}} P.V.\!\int_{\mathbb{R}^n}
\mathrm{Im}\,\Bigl(e^{-\frac{i\pi\theta}{\alpha}\frac{n}{2}}\,
{}_1\Psi_1\!\Bigl[\begin{smallmatrix} (n/\alpha, 2/\alpha) \\ (n/2, 1) \end{smallmatrix}
\Bigm| -\frac{|x - y|^2 t^{-2/\alpha}}{4} e^{-i\pi\theta/\alpha}\Bigr]\Bigr)
\frac{y}{|y|^{n+1}}\,dy\Bigr].$$
Note the corrected $t^{-2/\alpha}$ (in place of the paper's typographical $\tau^{-2/\alpha}$). -/
theorem spaceFracDiracKernel_eq_pv_foxWright11 {m n : ℕ} {α θ t : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 < t) (hθ : |θ| < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    let pre : ℝ := (2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))
    let w : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
      Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
        Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
          (-(((‖y‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * Real.pi * θ / α))))
    Tendsto
      (fun ε : ℝ ↦
        (pre : ℂ) • (algebraMap ℂ (ComplexClifford n) (((w x).re : ℝ) : ℂ) +
          Complex.I • rieszHilbertTruncatedRight n
            (fun y ↦ algebraMap ℂ (ComplexClifford n) (((w y).im : ℝ) : ℂ)) ε x))
      (𝓝[>] 0)
      (𝓝 (spaceFracDiracKernel α n x t θ)) := by
  intro pre w
  have hα : 1 < α := one_lt_alpha_of_isAdmissible hm hadm
  let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
  have hpv := spaceFracDiracKernel_eq_pv_singular_integral hα n ht hθ x
  have hcongr : ∀ ε : ℝ,
      algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) +
        Complex.I • rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) ε x =
      (pre : ℂ) • (algebraMap ℂ (ComplexClifford n) (((w x).re : ℝ) : ℂ) +
        Complex.I • rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((w y).im : ℝ) : ℂ)) ε x) := fun ε ↦ by
    have hre : algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) =
        (pre : ℂ) • algebraMap ℂ (ComplexClifford n) (((w x).re : ℝ) : ℂ) := by
      rw [levyKernel_skewTime_re_eq_foxWright11 hα hn ht hθ x, Complex.ofReal_mul, map_mul,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have him : rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) ε x =
        (pre : ℂ) • rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((w y).im : ℝ) : ℂ)) ε x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
          algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) =
        fun y ↦ algebraMap ℂ (ComplexClifford n) ((pre * (w y).im : ℝ) : ℂ) from
        funext fun y ↦ by rw [levyKernel_skewTime_im_eq_foxWright11 hα hn ht hθ y]]
      exact rieszHilbertTruncatedRight_smul_real n pre (fun y ↦ (w y).im) ε x
    rw [hre, him, smul_add, smul_comm Complex.I (pre : ℂ)]
  simp_rw [← hcongr]
  exact hpv

/-- **Theorem 2, Statement 1 (Expanded `tsum` form)** with corrected $t^{-2/\alpha}$. -/
theorem spaceFracDiracKernel_eq_pv_tsum {m n : ℕ} {α θ t : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 < t) (hθ : |θ| < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    let pre : ℝ := (2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))
    let S : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
      ∑' k : ℕ, (Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
        Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
        ((-(((‖y‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) ^ k *
          Complex.exp (-(Complex.I * (Real.pi * θ / α) * ((n : ℂ) / 2 + (k : ℂ)))) /
            (k.factorial : ℂ))
    Tendsto
      (fun ε : ℝ ↦
        (pre : ℂ) • (algebraMap ℂ (ComplexClifford n) (((S x).re : ℝ) : ℂ) +
          Complex.I • rieszHilbertTruncatedRight n
            (fun y ↦ algebraMap ℂ (ComplexClifford n) (((S y).im : ℝ) : ℂ)) ε x))
      (𝓝[>] 0)
      (𝓝 (spaceFracDiracKernel α n x t θ)) := by
  intro pre S
  have hα : 1 < α := one_lt_alpha_of_isAdmissible hm hadm
  let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
  have hpv := spaceFracDiracKernel_eq_pv_singular_integral hα n ht hθ x
  have hcongr : ∀ ε : ℝ,
      algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) +
        Complex.I • rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) ε x =
      (pre : ℂ) • (algebraMap ℂ (ComplexClifford n) (((S x).re : ℝ) : ℂ) +
        Complex.I • rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((S y).im : ℝ) : ℂ)) ε x) := fun ε ↦ by
    have hre : algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) =
        (pre : ℂ) • algebraMap ℂ (ComplexClifford n) (((S x).re : ℝ) : ℂ) := by
      rw [levyKernel_skewTime_re_eq_tsum hα hn ht hθ x, Complex.ofReal_mul, map_mul,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have him : rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) ε x =
        (pre : ℂ) • rieszHilbertTruncatedRight n
          (fun y ↦ algebraMap ℂ (ComplexClifford n) (((S y).im : ℝ) : ℂ)) ε x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
          algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) =
        fun y ↦ algebraMap ℂ (ComplexClifford n) ((pre * (S y).im : ℝ) : ℂ) from
        funext fun y ↦ by rw [levyKernel_skewTime_im_eq_tsum hα hn ht hθ y]]
      exact rieszHilbertTruncatedRight_smul_real n pre (fun y ↦ (S y).im) ε x
    rw [hre, him, smul_add, smul_comm Complex.I (pre : ℂ)]
  simp_rw [← hcongr]
  exact hpv

/-- **Theorem 2, Statement 2 (Section 1.2, ${}_1\Psi_1$ Fox–Wright form at $\theta = 0$)**:
for $m \ge 1$, $n \ge 1$, $2m \le \alpha < 2m + 2$, $t > 0$, and
$x \in \mathbb{R}^n$,
$$\Phi_\alpha(x, t; 0) = \frac{2^{1-n}}{\alpha \pi^{n/2} t^{n/\alpha}} \,
{}_1\Psi_1\!\Bigl[\begin{smallmatrix} (n/\alpha, 2/\alpha) \\ (n/2, 1) \end{smallmatrix}
\Bigm| -\frac{|x|^2 t^{-2/\alpha}}{4}\Bigr],$$
valued as a scalar in $\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
theorem spaceFracDiracKernel_theta_zero_eq_foxWright11 {m n : ℕ} {α t : ℝ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hadm : IsAdmissibleOrderSkewness m α 0) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracKernel α n x t 0 =
      algebraMap ℂ (ComplexClifford n)
        ((((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) :
            ℂ) *
          Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
            (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ)))) := by
  have hα : 1 < α := one_lt_alpha_of_isAdmissible hm hadm
  rw [spaceFracDiracKernel_theta_zero, levyKernelClifford_apply]
  have hskew := levyKernel_skewTime_eq_foxWright11 hα hn ht (by norm_num : |(0 : ℝ)| < 1) x
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, zero_mul, neg_zero]
    at hskew
  rw [hskew, one_mul]

/-- **Theorem 2, Statement 2 (Expanded `tsum` form at $\theta = 0$)** with real coefficients. -/
theorem spaceFracDiracKernel_theta_zero_eq_tsum {m n : ℕ} {α t : ℝ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hadm : IsAdmissibleOrderSkewness m α 0) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracKernel α n x t 0 =
      algebraMap ℝ (ComplexClifford n)
        (((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
          ∑' k : ℕ, (Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / α) /
            Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) *
            ((-((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4))) ^ k / (k.factorial : ℝ))) := by
  rw [spaceFracDiracKernel_theta_zero_eq_foxWright11 hm hn hadm ht x,
    algebraMap_real_complexClifford_eq, Complex.foxWright11_apply]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [show ((n : ℂ) / (α : ℂ)) = (((n : ℝ) / α : ℝ) : ℂ) by push_cast; rfl,
    show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.foxWright11Coeff_ofReal]
  rw [show Real.Gamma ((n : ℝ) / α + 2 / α * (k : ℝ)) = Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / α) by
      congr 1; ring,
    show Real.Gamma ((n : ℝ) / 2 + 1 * (k : ℝ)) = Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) by
      congr 1; ring]
  push_cast; ring

/-- Classical Gaussian heat kernel specialization (`α = 2`, `θ = 0`, `m = 1`, `n ≥ 1`, `t > 0`):
$\Phi_2(x, t; 0) = (4\pi t)^{-n/2} e^{-|x|^2 / (4t)}$. -/
theorem spaceFracDiracKernel_two_theta_zero_eq_heatKernel {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    spaceFracDiracKernel 2 n x t 0 =
      algebraMap ℝ (ComplexClifford n)
        ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * t)))) := by
  rw [spaceFracDiracKernel_theta_zero, levyKernelClifford_apply,
    levyKernel_two_eq_heatKernel hn x ht, algebraMap_real_complexClifford_eq]

/-! ### 2. Higher-Order Polyharmonic Heat and Odd-Order Dirac / Airy Specializations -/

/-- Even polyharmonic heat specialization (Remark 2 and Section 4.1):
at $\alpha = 2m$ ($m \ge 1$) and $\theta = 0$, the tempered distribution
$\Phi_{2m}(\cdot, t; 0)$ reduces to the polyharmonic heat kernel $K_{2m, n}(\cdot, t)$ embedded in
$\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
theorem spaceFracDiracDist_two_mul_nat_theta_zero {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    let hadm : IsAdmissibleOrderSkewness m (2 * (m : ℝ)) 0 :=
      (spaceFracDiracKernel_two_mul_nat_theta_zero hm n 0 t).1
    spaceFracDiracDist (2 * (m : ℝ)) n t 0 hadm ht.le =
      PointwiseConvergenceCLM.postcomp 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        ((Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap)
        (levyKernelDist (2 * (m : ℝ)) n (t : ℂ) (by simpa using ht.le)) := by
  intro hadm
  ext φ
  rw [spaceFracDiracDist_apply]
  change _ = algebraMap ℂ (ComplexClifford n)
    (levyKernelDist (2 * (m : ℝ)) n (t : ℂ) (by simpa using ht.le) φ)
  rw [levyKernelDist_apply]
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hψ_int : Integrable (paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
    rw [← coe_paperFourierInvSchwartz]; exact (paperFourierInvSchwartz ℂ n φ).integrable
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ *
        levySymbol (2 * (m : ℝ)) n (t : ℂ) ξ) volume :=
    Integrable.mono' hψ_int.norm (hψ_int.aestronglyMeasurable.mul
      (continuous_levySymbol (by positivity) n (t : ℂ)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_levySymbol_le_one _ n (by simpa using ht.le) ξ))
  have hcomm := algCLM.integral_comp_comm hint
  change _ = algCLM (∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ *
    levySymbol (2 * (m : ℝ)) n (t : ℂ) ξ)
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp [algCLM]
  rw [spaceFracDiracSymbol_theta_zero]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]

/-- Closed ${}_1\Psi_1$ series representation of $\Phi_{2m}(x, t; 0)$ (Remark 3 on higher-order
polyharmonic heat and symmetric Lévy stable signed functions $g_{2m}$). -/
theorem spaceFracDiracKernel_two_mul_nat_theta_zero_eq_foxWright11 {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracKernel (2 * (m : ℝ)) n x t 0 =
      algebraMap ℂ (ComplexClifford n)
        ((((2 : ℝ) ^ (1 - (n : ℤ)) /
            ((2 * (m : ℝ)) * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / (2 * (m : ℝ)))) : ℝ) : ℂ) *
          Complex.foxWright11 ((n : ℂ) / ((2 * (m : ℝ) : ℝ) : ℂ)) (2 / (2 * (m : ℝ)))
            ((n : ℂ) / 2) 1 (-(((‖x‖ ^ 2 * t ^ (-(2 / (2 * (m : ℝ)))) / 4 : ℝ) : ℂ)))) :=
  spaceFracDiracKernel_theta_zero_eq_foxWright11 hm hn
    (spaceFracDiracKernel_two_mul_nat_theta_zero hm n x t).1 ht x

/-- Admissibility of the odd-order endpoints `(m, 2m + 1, 1)` and `(m, 2m + 1, -1)`. -/
theorem isAdmissibleOrderSkewness_two_mul_nat_add_one_pm (m : ℕ) :
    IsAdmissibleOrderSkewness m (2 * (m : ℝ) + 1) 1 ∧
      IsAdmissibleOrderSkewness m (2 * (m : ℝ) + 1) (-1) := by
  rw [isAdmissibleOrderSkewness_iff, isAdmissibleOrderSkewness_iff]
  refine ⟨⟨by linarith, by linarith, ?_⟩, ⟨by linarith, by linarith, ?_⟩⟩
  · rw [abs_one]; exact le_min (by linarith) (by linarith)
  · rw [abs_neg, abs_one]; exact le_min (by linarith) (by linarith)

/-- Distributional odd-order Dirac specialization (Remark 8, lines 658–665) under the sharp Fourier
sign $\mathbf{D} = -(-\Delta)^{1/2} \mathcal{H}$: on the imaginary-time endpoints $\alpha = 2m + 1$,
$\theta = \pm 1$, the fundamental solution $\Phi_{2m+1}(\cdot, t; \pm 1)$ has Fourier symbol
$\chi_-(\xi) e^{\mp i t |\xi|^{2m+1}} + \chi_+(\xi) e^{\pm i t |\xi|^{2m+1}}$ pairing
distributional $\partial_t$ with $\mp i \mathbf{D}^{2m+1}$. Note that the sign of $\theta = \pm 1$
relative to $\pm i \mathbf{D}^{2m+1}$ is reversed from the paper's remark because
$\mathcal{F}(\mathbf{D}\Psi)(\xi) = +i\xi \mathcal{F}\Psi(\xi)$. -/
theorem spaceFracDiracDist_two_mul_nat_add_one_pm_pair_dirac {m n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    let hadmPos := (isAdmissibleOrderSkewness_two_mul_nat_add_one_pm m).1
    let hadmNeg := (isAdmissibleOrderSkewness_two_mul_nat_add_one_pm m).2
    (spaceFracDiracDist (2 * (m : ℝ) + 1) n t 1 hadmPos ht φ =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        (Complex.exp (-(Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ))) •
            rieszProjNeg n ξ +
          Complex.exp (Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ)) •
            rieszProjPos n ξ)) ∧
    (spaceFracDiracDist (2 * (m : ℝ) + 1) n t (-1) hadmNeg ht φ =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        (Complex.exp (Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ)) • rieszProjNeg n ξ +
          Complex.exp (-(Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ))) •
            rieszProjPos n ξ)) ∧
    (∀ Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n),
      ∀ x : EuclideanSpace ℝ (Fin n),
        Complex.I • (((diracSchwartz n)^[2 * m + 1] Ψ) x) =
          -fracLaplacianFromL2 (2 * (m : ℝ) + 1)
            (fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume)) x ∧
        -(Complex.I • (((diracSchwartz n)^[2 * m + 1] Ψ) x)) =
          -fracLaplacianFromL2 (2 * (m : ℝ) + 1)
            (fracRieszHilbertL2 n (-1) (Ψ.toLp 2 volume)) x) := by
  intro hadmPos hadmNeg
  have hexpI : Complex.exp (Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2) = Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexpNegI : Complex.exp (-Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2) = -Complex.I := by
    rw [show -Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2 = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hpow : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ (2 * (m : ℝ) + 1) = ‖ξ‖ ^ (2 * m + 1) := fun ξ ↦ by
    rw [show (2 * (m : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ⟨?_, ?_, fun Ψ x ↦ ⟨smul_I_diracSchwartz_iterate_odd_eq hn m Ψ x, ?_⟩⟩
  · rw [spaceFracDiracDist_apply]
    congr 1; ext ξ
    rw [spaceFracDiracSymbol_apply, levySymbol_apply, levySymbol_apply]
    simp only [hpow]
    have hexpI' : Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) / 2) = Complex.I := hexpI
    have hexpNegI' :
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) / 2) = -Complex.I := hexpNegI
    rw [show -((t : ℂ) * Complex.exp (Complex.I * Real.pi * ((1 : ℝ) : ℂ) / 2)) *
        ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) =
        -(Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ)) by
      rw [hexpI']; push_cast; ring]
    rw [show -((t : ℂ) * Complex.exp (-Complex.I * Real.pi * ((1 : ℝ) : ℂ) / 2)) *
        ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) =
        Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) by
      rw [hexpNegI']; push_cast; ring]
  · rw [spaceFracDiracDist_apply]
    congr 1; ext ξ
    rw [spaceFracDiracSymbol_apply, levySymbol_apply, levySymbol_apply]
    simp only [hpow]
    have h1 : Complex.exp (Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2) = -Complex.I := by
      convert hexpNegI using 2; push_cast; ring
    have h2 : Complex.exp (-Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2) = Complex.I := by
      convert hexpI using 2; push_cast; ring
    rw [show -((t : ℂ) * Complex.exp (Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2)) *
        ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) =
        Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) by
      rw [h1]; push_cast; ring]
    rw [show -((t : ℂ) * Complex.exp (-Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2)) *
        ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) =
        -(Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ)) by
      rw [h2]; push_cast; ring]
  · have hpolarNeg : fracRieszHilbertL2 n (-1) = (-Complex.I) • rieszHilbertL2 n := by
      ext1 f
      rw [fracRieszHilbertL2_eq_polar hn (-1), show Real.pi * (-1 : ℝ) / 2 = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hpolarPos : fracRieszHilbertL2 n 1 = Complex.I • rieszHilbertL2 n := by
      ext1 f
      rw [fracRieszHilbertL2_eq_polar hn 1, show Real.pi * 1 / 2 = Real.pi / 2 by ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hneg_op : fracRieszHilbertL2 n (-1) (Ψ.toLp 2 volume) =
        -(fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume)) := by
      rw [hpolarNeg, hpolarPos, smul_apply, smul_apply, neg_smul]
    rw [hneg_op, smul_I_diracSchwartz_iterate_odd_eq hn m Ψ x, neg_neg, fracLaplacianFromL2_apply,
      paperFourierInv_apply, fracLaplacianFromL2_apply, paperFourierInv_apply]
    have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • ξ)
        volume volume := by
      refine ⟨(measurable_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)).aemeasurable,
        Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_⟩
      change (Measure.map (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • y) volume) s = 0
      rw [Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne'), smul_apply, h0,
        smul_zero]
    have hneg_fourier : paperFourierL2 n (-(fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume))) =ᵐ[volume]
        -paperFourierL2 n (fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume)) := by
      filter_upwards [hqmp.ae (Lp.coeFn_neg (𝓕 (fracRieszHilbertL2 n 1
          (Ψ.toLp 2 volume)) : Lp (ComplexClifford n) 2 volume))] with ξ hξ
      rw [paperFourierL2_apply, Pi.neg_apply, paperFourierL2_apply,
        show (𝓕 (-(fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume))) : Lp (ComplexClifford n) 2 volume) =
          -(𝓕 (fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume)) : Lp (ComplexClifford n) 2 volume) from
          (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) (ComplexClifford n)).map_neg _,
        hξ, Pi.neg_apply]
    have hint_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) • ((‖ξ‖ ^ (2 * (m : ℝ) + 1) : ℝ) •
          paperFourierL2 n (-(fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume))) ξ)) =ᵐ[volume]
        fun ξ ↦ -(Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) • ((‖ξ‖ ^ (2 * (m : ℝ) + 1) : ℝ) •
          paperFourierL2 n (fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume)) ξ)) := by
      filter_upwards [hneg_fourier] with ξ hξ
      rw [hξ, Pi.neg_apply, smul_neg, smul_neg]
    rw [integral_congr_ae hint_eq, integral_neg, smul_neg, neg_neg]

/-- Odd-order signed Airy remark (Remark 3, lines 258–262): for $\alpha = 2m + 1$, $\theta = \pm 1$,
the hypercomplex extension $\mathrm{Re}\,\Phi_{2m+1}(x, t; \pm 1)$ arises in the ${}_1\Psi_1$
series as the real part of the analytic $\theta \to \pm 1$ continuation of the scalar Lévy
kernel; distributively its pairing with $\varphi \in \mathcal{S}$ equals
$\int \mathcal{F}^{-1}\varphi(\xi)\cos(t\|\xi\|^{2m+1})\,d\xi$. -/
theorem spaceFracDiracDist_two_mul_nat_add_one_pm_scalarPart {m n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    let hadmPos := (isAdmissibleOrderSkewness_two_mul_nat_add_one_pm m).1
    let hadmNeg := (isAdmissibleOrderSkewness_two_mul_nat_add_one_pm m).2
    scalarPart n (spaceFracDiracDist (2 * (m : ℝ) + 1) n t 1 hadmPos ht φ) =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ *
        ((Real.cos (t * ‖ξ‖ ^ (2 * m + 1)) : ℝ) : ℂ) ∧
    scalarPart n (spaceFracDiracDist (2 * (m : ℝ) + 1) n t (-1) hadmNeg ht φ) =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ *
        ((Real.cos (t * ‖ξ‖ ^ (2 * m + 1)) : ℝ) : ℂ) := by
  intro hadmPos hadmNeg
  have hscalar_proj : ∀ ξ : EuclideanSpace ℝ (Fin n),
      scalarPart n (rieszProjPos n ξ) = 1 / 2 ∧ scalarPart n (rieszProjNeg n ξ) = 1 / 2 :=
    fun ξ ↦ by
      rw [rieszProjPos_apply, rieszProjNeg_apply, map_smul, map_smul, map_add, map_sub,
        scalarPart_one, LinearMap.map_smul, scalarPart_cliffordVec, smul_zero, add_zero, sub_zero,
        smul_eq_mul, mul_one]
      exact ⟨by norm_num, by norm_num⟩
  have hcos_eq : ∀ u : ℝ,
      (2⁻¹ : ℂ) * Complex.exp (-(Complex.I * (u : ℂ))) +
        (2⁻¹ : ℂ) * Complex.exp (Complex.I * (u : ℂ)) = (Real.cos u : ℂ) := fun u ↦ by
    have h1 : Complex.exp (-(Complex.I * (u : ℂ))) =
        (Real.cos u : ℂ) - (Real.sin u : ℂ) * Complex.I := by
      rw [show -(Complex.I * (u : ℂ)) = (((-u : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have h2 : Complex.exp (Complex.I * (u : ℂ)) =
        (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (u : ℂ), Complex.exp_ofReal_mul_I]
    rw [h1, h2]; ring
  have hsym_eval : ∀ θ : ℝ, θ = 1 ∨ θ = -1 →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        scalarPart n (spaceFracDiracSymbol (2 * (m : ℝ) + 1) n t θ ξ) =
          (Real.cos (t * ‖ξ‖ ^ (2 * m + 1)) : ℂ) := by
    intro θ hθ ξ
    have hexpI : Complex.exp (Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2) = Complex.I := by
      rw [show Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexpNegI : Complex.exp (-Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2) = -Complex.I := by
      rw [show -Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2 =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hpow : ‖ξ‖ ^ (2 * (m : ℝ) + 1) = ‖ξ‖ ^ (2 * m + 1) := by
      rw [show (2 * (m : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [spaceFracDiracSymbol_apply, map_add, LinearMap.map_smul, LinearMap.map_smul,
      (hscalar_proj ξ).1, (hscalar_proj ξ).2, levySymbol_apply, levySymbol_apply, hpow]
    rcases hθ with rfl | rfl
    · rw [show -((t : ℂ) * Complex.exp (Complex.I * Real.pi * ((1 : ℝ) : ℂ) / 2)) *
          ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) = -(Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ)) by
            rw [hexpI]; push_cast; ring,
        show -((t : ℂ) * Complex.exp (-Complex.I * Real.pi * ((1 : ℝ) : ℂ) / 2)) *
          ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) = Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) by
            rw [hexpNegI]; push_cast; ring,
        smul_eq_mul, smul_eq_mul, one_div, mul_comm (Complex.exp _) (2⁻¹ : ℂ),
        mul_comm (Complex.exp _) (2⁻¹ : ℂ)]
      exact hcos_eq _
    · have h1 : Complex.exp (Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2) = -Complex.I := by
        convert hexpNegI using 2; push_cast; ring
      have h2 : Complex.exp (-Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2) = Complex.I := by
        convert hexpI using 2; push_cast; ring
      rw [show -((t : ℂ) * Complex.exp (Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2)) *
          ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) = Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) by
            rw [h1]; push_cast; ring,
        show -((t : ℂ) * Complex.exp (-Complex.I * Real.pi * ((-1 : ℝ) : ℂ) / 2)) *
          ((‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ) = -(Complex.I * ((t * ‖ξ‖ ^ (2 * m + 1) : ℝ) : ℂ)) by
            rw [h2]; push_cast; ring,
        smul_eq_mul, smul_eq_mul, one_div, mul_comm (Complex.exp _) (2⁻¹ : ℂ),
        mul_comm (Complex.exp _) (2⁻¹ : ℂ), add_comm]
      exact hcos_eq _
  have hψ_int : Integrable (paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
    rw [← coe_paperFourierInvSchwartz]; exact (paperFourierInvSchwartz ℂ n φ).integrable
  have hint_sym : ∀ θ : ℝ, ∀ hadm : IsAdmissibleOrderSkewness m (2 * (m : ℝ) + 1) θ,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
          spaceFracDiracSymbol (2 * (m : ℝ) + 1) n t θ ξ) volume := fun θ hadm ↦ by
    refine (hψ_int.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact hψ_int.aestronglyMeasurable.smul
        (measurable_spaceFracDiracSymbol (2 * (m : ℝ) + 1) n t θ).aestronglyMeasurable
    · rw [norm_smul, mul_comm 2 (‖paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖)]
      exact mul_le_mul_of_nonneg_left
        (norm_spaceFracDiracSymbol_le (m := m) n hadm ht ξ) (norm_nonneg _)
  let scCLM := scalarPartCLM n
  refine ⟨?_, ?_⟩
  · rw [spaceFracDiracDist_apply, ← scalarPartCLM_apply,
      ← scCLM.integral_comp_comm (hint_sym 1 hadmPos)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [scCLM]; rw [map_smul, scalarPartCLM_apply, hsym_eval 1 (Or.inl rfl) ξ, smul_eq_mul]
  · rw [spaceFracDiracDist_apply, ← scalarPartCLM_apply,
      ← scCLM.integral_comp_comm (hint_sym (-1) hadmNeg)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [scCLM]; rw [map_smul, scalarPartCLM_apply, hsym_eval (-1) (Or.inr rfl) ξ, smul_eq_mul]

/-! ### 3. Joint Non-Vacuity Witness Across Main Theorems -/

/-- Joint non-vacuity domain witness (`m = 1`, `α = 3`, `θ = 1/2`, `t = 1`, `n = 2`,
`x = stdBasisVec 2 0`, `p = 2`) verifying that all admissibility, open-half-plane, and $L^p$
hypotheses of **Theorem 1** (`spaceFracDiracKernel_eq_rieszHilbert_levyKernel`,
`hasDerivAt_spaceFracDiracKernel_time`, `spaceFracDiracKernel_ae_eq_rieszProjOp_lp`,
`spaceFracDiracDist_eq_lpToTemperedDistribution_rieszProjOp`), the singular-integral limit
(`spaceFracDiracKernel_eq_pv_singular_integral`), and **Theorem 2**
(`spaceFracDiracKernel_eq_pv_foxWright11`, `spaceFracDiracKernel_theta_zero_eq_foxWright11`) hold
simultaneously on a genuine non-degenerate 2D Clifford-valued object. -/
theorem exists_joint_domain_witness_main_theorems :
    ∃ (m n : ℕ) (α θ t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (p : ℝ≥0∞),
      ∃ (hm : 1 ≤ m) (hn : 1 ≤ n) (hadm : IsAdmissibleOrderSkewness m α θ)
        (hadm0 : IsAdmissibleOrderSkewness m α 0) (hθ : |θ| < 1) (ht : 0 < t)
        (_hp : 1 < p ∧ p ≠ ∞) (_hp1 : Fact (1 ≤ p)),
      x ≠ 0 ∧
      (spaceFracDiracKernel α n x t θ =
        (2⁻¹ : ℂ) • (levyKernelClifford α n x
            ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) +
          rieszHilbertFun n (fun y ↦ levyKernelClifford α n y
            ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))) x) +
        (2⁻¹ : ℂ) • (levyKernelClifford α n x
            ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) -
          rieszHilbertFun n (fun y ↦ levyKernelClifford α n y
            ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))) x)) ∧
      (HasDerivAt (fun s : ℝ ↦ spaceFracDiracKernel α n x s θ)
        (-fracLaplacianFromL2 α
          (fracRieszHilbertL2 n θ ((memLp_spaceFracDiracKernel
            (one_lt_alpha_of_isAdmissible hm hadm) n ht hθ (by norm_num)).toLp
              (fun y ↦ spaceFracDiracKernel α n y t θ))) x) t) ∧
      (Tendsto
        (fun ε : ℝ ↦
          (((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) :
              ℂ) •
            (algebraMap ℂ (ComplexClifford n) (((
              Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
                Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
                  (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
                    Complex.exp (-(Complex.I * Real.pi * θ / α))))).re : ℝ) : ℂ) +
              Complex.I • rieszHilbertTruncatedRight n
                (fun y ↦ algebraMap ℂ (ComplexClifford n) (((
                  Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
                    Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
                      (-(((‖y‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
                        Complex.exp (-(Complex.I * Real.pi * θ / α))))).im : ℝ) : ℂ)) ε x))
        (𝓝[>] 0)
        (𝓝 (spaceFracDiracKernel α n x t θ))) ∧
      (spaceFracDiracKernel α n x t 0 =
        algebraMap ℂ (ComplexClifford n)
          ((((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) :
              ℂ) *
            Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
              (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))))) := by
  have hadm : IsAdmissibleOrderSkewness 1 3 (1 / 2) := by
    rw [isAdmissibleOrderSkewness_iff]; norm_num
  have hadm0 : IsAdmissibleOrderSkewness 1 3 0 := by
    rw [isAdmissibleOrderSkewness_iff]; norm_num
  refine ⟨1, 2, 3, 1 / 2, 1, stdBasisVec 2 0, 2, le_rfl, by norm_num, hadm, hadm0,
    by norm_num, zero_lt_one, ⟨by norm_num, by norm_num⟩, ⟨by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have hn0 := congr_arg norm h0; simp at hn0
  · exact spaceFracDiracKernel_eq_rieszHilbert_levyKernel le_rfl (by norm_num)
      hadm (by norm_num) zero_lt_one _
  · exact hasDerivAt_spaceFracDiracKernel_time (α := 3) (by norm_num) (by norm_num)
      zero_lt_one (by norm_num) (stdBasisVec 2 0)
  · exact spaceFracDiracKernel_eq_pv_foxWright11 (m := 1) (n := 2) (α := 3) (θ := 1 / 2)
      (t := 1) le_rfl (by norm_num) hadm zero_lt_one (by norm_num) (stdBasisVec 2 0)
  · exact spaceFracDiracKernel_theta_zero_eq_foxWright11 (m := 1) (n := 2) (α := 3) (t := 1)
      le_rfl (by norm_num) hadm0 zero_lt_one (stdBasisVec 2 0)

end Papers.arxiv_2104_01500
