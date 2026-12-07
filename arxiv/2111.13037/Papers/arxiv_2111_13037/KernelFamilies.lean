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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2111_13037.ReproducingKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Standard Kernel Families, Composite Kernel, Refutations, and Sharp Repairs

Formalization of the seven standard kernel families from Appendix 5.1 (`submitted2.tex`,
`arXiv:2111.13037v2`) and the five-term composite time-series kernel from Section 3, Equation (7)
of the earlier v1 preprint (replaced in `v2` by the unnumbered 24-parameter kernel formalized in
`Papers/arxiv_2111_13037/ExperimentalKernel.lean`) of *Learning dynamical systems from data: A
simple cross-validation perspective, part III: Irregularly-Sampled Time Series* (J. Lee, E. De
Brouwer, B. Hamzi, H. Owhadi) under standard Lean axioms. See `README.md#formalization-notes` for
details on the refuted formulas and their sharp positive-semidefinite repairs.

## Main declarations

- **Standard kernels (Appendix 5.1, Examples (1)--(7))**: `constKernel`, `linearKernel`,
  `polynomialKernel`, `laplaceKernel`, `gaussianKernel`, `triangularKernel`, `tentKernel`,
  `locallyPeriodicKernel`, `prodLocallyPeriodicKernel`, with PSD proofs for (1)--(5), 1D (7),
  `tentKernel`, and `prodLocallyPeriodicKernel`, and standard-axiom disproofs for (6)
  (`not_posSemidef_triangularKernel_Icc`, `_real`, `_euclid`) and 2D (7)
  (`not_posSemidef_locallyPeriodicKernel_unitSquare`, `_euclid2`).
- **Section 3, Equation (7) (earlier v1 preprint) composite kernel**: `l1VecNorm`,
  `CompositeKernelParams`, `defaultCompositeKernelParams`, `compositeKernel`, disproofs
  `not_posSemidef_compositeKernel_of_gamma4` and `not_posSemidef_compositeKernel_default`, and
  sharp PSD repair `repairedCompositeKernel` (`posSemidef_repairedCompositeKernel`).

## Source correspondence

- Appendix 5.1, Examples (1)--(7) (`submitted2.tex`, Section 5.1): `constKernel`, `linearKernel`,
  `polynomialKernel`, `laplaceKernel`, `gaussianKernel`, `triangularKernel`,
  `locallyPeriodicKernel`.
- Section 3, Equation (7) (earlier v1 preprint; replaced in `submitted2.tex` Section 3 by the
  24-parameter kernel in `ExperimentalKernel.lean`): `l1VecNorm`, `CompositeKernelParams`,
  `defaultCompositeKernelParams`, `compositeKernel`.
-/

namespace Papers.arxiv_2111_13037

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix

public section

private theorem posSemidef_comp {α β : Type*} {K : β → β → ℝ}
    (hK : Matrix.PosSemidef K) (f : α → β) :
    Matrix.PosSemidef fun x y : α ↦ K (f x) (f y) :=
  hK.submatrix f

private theorem integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum]
    exact hfa.add (ih hfs)

private theorem integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ t : ℝ, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) :=
      integrable_finset_sum_real s hfs
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hsum_int, ih hfs]

/-! ### Standard Reproducing Kernels: Examples (1)--(5) -/

section BasicKernels

variable {X E : Type*}

/-- **Example (1) (Constant kernel).** $K(x, y) = k$. -/
def constKernel (k : ℝ) (_ _ : X) : ℝ := k

/-- Unapplied formula for `constKernel`. -/
theorem constKernel_def (k : ℝ) : constKernel (X := X) k = fun _ _ ↦ k := by rfl

/-- Evaluation of `constKernel`. -/
@[simp, grind =]
theorem constKernel_apply (k : ℝ) (x y : X) : constKernel k x y = k := by rfl

/-- Symmetry of the constant kernel. -/
theorem constKernel_symm (k : ℝ) (x y : X) : constKernel k x y = constKernel k y x := by rfl

/-- The constant kernel $K(x, y) = k$ is positive semidefinite whenever $k \ge 0$. -/
theorem posSemidef_constKernel {k : ℝ} (hk : 0 ≤ k) :
    Matrix.PosSemidef (constKernel (X := X) k) :=
  TauCeti.posSemidef_const_of_nonneg hk

section InnerKernels

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Example (2) (Linear kernel).** $K(x, y) = \langle x, y \rangle_{\mathbb{R}}$. -/
def linearKernel (x y : E) : ℝ := ⟪x, y⟫_ℝ

/-- Unapplied formula for `linearKernel`. -/
theorem linearKernel_def : linearKernel (E := E) = fun x y ↦ ⟪x, y⟫_ℝ := by rfl

/-- Evaluation of `linearKernel`. -/
@[simp, grind =]
theorem linearKernel_apply (x y : E) : linearKernel x y = ⟪x, y⟫_ℝ := by rfl

/-- Symmetry of the linear kernel. -/
theorem linearKernel_symm (x y : E) : linearKernel x y = linearKernel y x := real_inner_comm y x

/-- **Example (3) (Polynomial kernel).** $K(x, y) = (1 + \langle x, y \rangle_{\mathbb{R}})^d$. -/
def polynomialKernel (d : ℕ) (x y : E) : ℝ := (1 + ⟪x, y⟫_ℝ) ^ d

/-- Unapplied formula for `polynomialKernel`. -/
theorem polynomialKernel_def (d : ℕ) :
    polynomialKernel (E := E) d = fun x y ↦ (1 + ⟪x, y⟫_ℝ) ^ d := by rfl

/-- Evaluation of `polynomialKernel`. -/
@[simp, grind =]
theorem polynomialKernel_apply (d : ℕ) (x y : E) :
    polynomialKernel d x y = (1 + ⟪x, y⟫_ℝ) ^ d := by rfl

/-- Symmetry of the polynomial kernel. -/
theorem polynomialKernel_symm (d : ℕ) (x y : E) :
    polynomialKernel d x y = polynomialKernel d y x := by simp [polynomialKernel, real_inner_comm]

end InnerKernels

/-- The linear kernel is positive semidefinite on any real inner-product space. -/
theorem posSemidef_linearKernel [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Matrix.PosSemidef (linearKernel (E := E)) := by
  have hgram : linearKernel (E := E) = Matrix.gram ℝ (id : E → E) := by ext x y; rfl
  rw [hgram]; exact TauCeti.posSemidef_gram ℝ (id : E → E)

/-- The polynomial kernel $(1 + \langle x, y \rangle)^d$ is positive semidefinite for every
degree $d \in \mathbb{N}$. -/
theorem posSemidef_polynomialKernel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) :
    Matrix.PosSemidef (polynomialKernel (E := E) d) :=
  ((posSemidef_constKernel (X := E) zero_le_one).add
    (posSemidef_linearKernel (E := E))).hadamard_pow d

section MetricKernels

variable [SeminormedAddCommGroup E]

/-- **Example (4) (Laplace kernel).** $K(x, y) = \exp(-\|x - y\| / \sigma^2)$. -/
noncomputable def laplaceKernel (σ : ℝ) (x y : E) : ℝ := Real.exp (-‖x - y‖ / σ ^ 2)

/-- Unapplied formula for `laplaceKernel`. -/
theorem laplaceKernel_def (σ : ℝ) :
    laplaceKernel (E := E) σ = fun x y ↦ Real.exp (-‖x - y‖ / σ ^ 2) := by rfl

/-- Evaluation of `laplaceKernel`. -/
@[simp, grind =]
theorem laplaceKernel_apply (σ : ℝ) (x y : E) :
    laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ ^ 2) := by rfl

/-- Symmetry of the Laplace kernel. -/
theorem laplaceKernel_symm (σ : ℝ) (x y : E) : laplaceKernel σ x y = laplaceKernel σ y x := by
  simp [laplaceKernel, norm_sub_rev]

/-- Diagonal value of the Laplace kernel: $K(x, x) = 1$. -/
theorem laplaceKernel_self (σ : ℝ) (x : E) : laplaceKernel σ x x = 1 := by simp [laplaceKernel]

/-- Positivity of the Laplace kernel. -/
theorem laplaceKernel_pos (σ : ℝ) (x y : E) : 0 < laplaceKernel σ x y := Real.exp_pos _

/-- **Example (5) (Gaussian kernel).** $K(x, y) = \exp(-\|x - y\|^2 / \sigma^2)$. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : E) : ℝ := Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)

/-- Unapplied formula for `gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) :
    gaussianKernel (E := E) σ = fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by rfl

/-- Evaluation of `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by rfl

/-- Symmetry of the Gaussian kernel. -/
theorem gaussianKernel_symm (σ : ℝ) (x y : E) : gaussianKernel σ x y = gaussianKernel σ y x := by
  simp [gaussianKernel, norm_sub_rev]

/-- Diagonal value of the Gaussian kernel: $K(x, x) = 1$. -/
theorem gaussianKernel_self (σ : ℝ) (x : E) : gaussianKernel σ x x = 1 := by simp [gaussianKernel]

/-- Positivity of the Gaussian kernel. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : E) : 0 < gaussianKernel σ x y := Real.exp_pos _

end MetricKernels

/-- The Laplace kernel $\exp(-\|x - y\| / \sigma^2)$ is positive semidefinite on any real
inner-product space for all $\sigma \in \mathbb{R}$. -/
theorem posSemidef_laplaceKernel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) :
    Matrix.PosSemidef (laplaceKernel (E := E) σ) := by
  have hEq : laplaceKernel (E := E) σ = RadialBasis.maternC0Kernel (1 / σ ^ 2) := by
    ext x y
    rw [laplaceKernel_apply, RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
    congr 1; ring
  rw [hEq]
  exact RadialBasis.posSemidef_maternC0Kernel (by positivity)

/-- The Gaussian kernel $\exp(-\|x - y\|^2 / \sigma^2)$ is positive semidefinite on any real
inner-product space for all $\sigma \in \mathbb{R}$. -/
theorem posSemidef_gaussianKernel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) :
    Matrix.PosSemidef (gaussianKernel (E := E) σ) := by
  have hprod : Matrix.PosSemidef fun x y : E ↦
      (star (Real.exp (-‖x‖ ^ 2 / σ ^ 2)) * Real.exp (-‖y‖ ^ 2 / σ ^ 2)) *
        Real.exp ((2 / σ ^ 2) * ⟪x, y⟫_ℝ) :=
    (TauCeti.posSemidef_rankOne fun x : E ↦ Real.exp (-‖x‖ ^ 2 / σ ^ 2)).hadamard
      (((posSemidef_linearKernel (E := E)).smul (by positivity : 0 ≤ 2 / σ ^ 2)).real_exp)
  have hEq : gaussianKernel (E := E) σ = fun x y : E ↦
      (star (Real.exp (-‖x‖ ^ 2 / σ ^ 2)) * Real.exp (-‖y‖ ^ 2 / σ ^ 2)) *
        Real.exp ((2 / σ ^ 2) * ⟪x, y⟫_ℝ) := by
    ext x y
    simp only [gaussianKernel_apply, star_trivial, ← Real.exp_add]
    congr 1; rw [norm_sub_sq_real]; ring
  rwa [hEq]

end BasicKernels

/-! ### Example (6): Triangular Kernel Disproof and 1D Tent-Kernel Repair -/

section TriangularAndTent

section TriangularProps

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Example (6) (Printed triangular kernel).**
$K(x, y) = \max(0, 1 - \|x - y\|^2 / \sigma)$. -/
noncomputable def triangularKernel (σ : ℝ) (x y : E) : ℝ := max 0 (1 - ‖x - y‖ ^ 2 / σ)

/-- Unapplied formula for `triangularKernel`. -/
theorem triangularKernel_def (σ : ℝ) :
    triangularKernel (E := E) σ = fun x y ↦ max 0 (1 - ‖x - y‖ ^ 2 / σ) := by rfl

/-- Evaluation of `triangularKernel`. -/
@[simp, grind =]
theorem triangularKernel_apply (σ : ℝ) (x y : E) :
    triangularKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ) := by rfl

/-- Symmetry of `triangularKernel`. -/
theorem triangularKernel_symm (σ : ℝ) (x y : E) :
    triangularKernel σ x y = triangularKernel σ y x := by simp [triangularKernel, norm_sub_rev]

/-- Diagonal value of `triangularKernel`: $K(x, x) = 1$. -/
@[grind =]
theorem triangularKernel_self (σ : ℝ) (x : E) : triangularKernel σ x x = 1 := by
  simp [triangularKernel]

/-- Nonnegativity of `triangularKernel`. -/
theorem triangularKernel_nonneg (σ : ℝ) (x y : E) : 0 ≤ triangularKernel σ x y := le_max_left 0 _

/-- Upper bound $K(x, y) \le 1$ for `triangularKernel` when $\sigma \ge 0$. -/
theorem triangularKernel_le_one {σ : ℝ} (hσ : 0 ≤ σ) (x y : E) :
    triangularKernel σ x y ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg (sq_nonneg ‖x - y‖) hσ])

/-- Support cutoff: if $\sigma \le \|x - y\|^2$ with $\sigma > 0$, then $K(x, y) = 0$. -/
theorem triangularKernel_eq_zero_of_le {σ : ℝ} (hσ : 0 < σ) {x y : E} (h : σ ≤ ‖x - y‖ ^ 2) :
    triangularKernel σ x y = 0 :=
  max_eq_left (by linarith [(one_le_div hσ).mpr h])

/-- **Sharp 1D repair (Tent / Bartlett triangular kernel).**
$K_{\mathrm{tent}}(x, y) = \max(0, 1 - \|x - y\| / \sigma)$. -/
noncomputable def tentKernel (σ : ℝ) (x y : E) : ℝ := max 0 (1 - ‖x - y‖ / σ)

/-- Unapplied formula for `tentKernel`. -/
theorem tentKernel_def (σ : ℝ) :
    tentKernel (E := E) σ = fun x y ↦ max 0 (1 - ‖x - y‖ / σ) := by rfl

/-- Evaluation of `tentKernel`. -/
@[simp, grind =]
theorem tentKernel_apply (σ : ℝ) (x y : E) :
    tentKernel σ x y = max 0 (1 - ‖x - y‖ / σ) := by rfl

/-- Symmetry of `tentKernel`. -/
theorem tentKernel_symm (σ : ℝ) (x y : E) : tentKernel σ x y = tentKernel σ y x := by
  simp [tentKernel, norm_sub_rev]

/-- Diagonal value of `tentKernel`: $K_{\mathrm{tent}}(x, x) = 1$. -/
@[grind =]
theorem tentKernel_self (σ : ℝ) (x : E) : tentKernel σ x x = 1 := by simp [tentKernel]

/-- Nonnegativity of `tentKernel`. -/
theorem tentKernel_nonneg (σ : ℝ) (x y : E) : 0 ≤ tentKernel σ x y := le_max_left 0 _

end TriangularProps

/-- **Source erratum disproof for Example (6) on a compact 1D interval.** For every $\sigma > 0$,
`triangularKernel σ` fails positive semidefiniteness on $[0, \sqrt{\sigma}] \subset \mathbb{R}$,
witnessed by nodes $0, \frac{1}{2}\sqrt{\sigma}, \sqrt{\sigma}$ and weights $(3, -4, 3)$ giving
quadratic form $-2 < 0$. -/
theorem not_posSemidef_triangularKernel_Icc {σ : ℝ} (hσ : 0 < σ) :
    ¬ Matrix.PosSemidef
        (fun x y : Set.Icc (0 : ℝ) (Real.sqrt σ) ↦ triangularKernel σ (x : ℝ) (y : ℝ)) := by
  intro hK
  rw [TauCeti.posSemidef_iff_finite_sum] at hK
  set r : ℝ := Real.sqrt σ
  have hr : 0 ≤ r := Real.sqrt_nonneg σ
  have hr2 : r ^ 2 = σ := Real.sq_sqrt hσ.le
  let p : Fin 3 → Set.Icc (0 : ℝ) r := fun
    | 0 => ⟨0, le_rfl, hr⟩
    | 1 => ⟨r / 2, by linarith, by linarith⟩
    | 2 => ⟨r, hr, le_rfl⟩
  let c : Fin 3 → ℝ := fun | 0 => 3 | 1 => -4 | 2 => 3
  have hquad := hK.2 p c
  have h01 : triangularKernel σ 0 (r / 2) = 3 / 4 := by
    rw [triangularKernel_apply, Real.norm_eq_abs,
      show |0 - r / 2| ^ 2 / σ = 1 / 4 by rw [sq_abs]; field_simp [hσ.ne']; linarith [hr2]]
    norm_num
  have h12 : triangularKernel σ (r / 2) r = 3 / 4 := by
    rw [triangularKernel_apply, Real.norm_eq_abs,
      show |r / 2 - r| ^ 2 / σ = 1 / 4 by rw [sq_abs]; field_simp [hσ.ne']; linarith [hr2]]
    norm_num
  have h02 : triangularKernel σ 0 r = 0 :=
    triangularKernel_eq_zero_of_le hσ (by rw [Real.norm_eq_abs, sq_abs]; linarith [hr2])
  have h10 : triangularKernel σ (r / 2) 0 = 3 / 4 := by rw [triangularKernel_symm, h01]
  have h21 : triangularKernel σ r (r / 2) = 3 / 4 := by rw [triangularKernel_symm, h12]
  have h20 : triangularKernel σ r 0 = 0 := by rw [triangularKernel_symm, h02]
  simp only [Fin.sum_univ_three, star_trivial, p, c, triangularKernel_self, h01, h10, h12, h21,
    h02, h20] at hquad
  norm_num at hquad

/-- **Source erratum disproof for Example (6) on $\mathbb{R}$.** -/
theorem not_posSemidef_triangularKernel_real {σ : ℝ} (hσ : 0 < σ) :
    ¬ Matrix.PosSemidef (triangularKernel (E := ℝ) σ) :=
  fun hK ↦ not_posSemidef_triangularKernel_Icc hσ (posSemidef_comp hK Subtype.val)

/-- **Source erratum disproof for Example (6) on $\mathbb{R}^n$ ($n \ge 1$).** -/
theorem not_posSemidef_triangularKernel_euclid {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    ¬ Matrix.PosSemidef (triangularKernel (E := EuclideanSpace ℝ (Fin n)) σ) := by
  intro hK
  apply not_posSemidef_triangularKernel_real hσ
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpull :
      triangularKernel (E := ℝ) σ = fun x y : ℝ ↦ triangularKernel σ (x • e₀) (y • e₀) := by
    ext x y; simp only [triangularKernel_apply, ← sub_smul, norm_smul, he₀, mul_one]
  rw [hpull]; exact posSemidef_comp hK (fun t : ℝ ↦ t • e₀)

private theorem indicator_Icc_mul (σ x y t : ℝ) :
    Set.indicator (Set.Icc x (x + σ)) (1 : ℝ → ℝ) t *
        Set.indicator (Set.Icc y (y + σ)) (1 : ℝ → ℝ) t =
      Set.indicator (Set.Icc (max x y) (min x y + σ)) (1 : ℝ → ℝ) t := by
  rw [← min_add_add_right x y σ, ← Set.Icc_inter_Icc]
  by_cases hx : t ∈ Set.Icc x (x + σ) <;> by_cases hy : t ∈ Set.Icc y (y + σ) <;> simp [hx, hy]

private theorem tentKernel_eq_integral {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    tentKernel σ x y =
      σ⁻¹ * ∫ t : ℝ,
        Set.indicator (Set.Icc x (x + σ)) (1 : ℝ → ℝ) t *
          Set.indicator (Set.Icc y (y + σ)) (1 : ℝ → ℝ) t := by
  simp_rw [indicator_Icc_mul]
  rw [MeasureTheory.integral_indicator_one measurableSet_Icc, Real.volume_real_Icc]
  have habs : min x y + σ - max x y = σ - |x - y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [habs, tentKernel_apply, Real.norm_eq_abs,
    show σ⁻¹ * max (σ - |x - y|) 0 = max (σ⁻¹ * (σ - |x - y|)) 0 by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hσ.le), mul_zero], max_comm]
  congr 1; field_simp [hσ.ne']

/-- **Positive semidefiniteness of the 1D tent kernel.** For every $\sigma > 0$, `tentKernel σ` is
positive semidefinite on $\mathbb{R}$ via the $L^2(\mathbb{R})$ boxcar-indicator convolution. -/
theorem posSemidef_tentKernel_real {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (tentKernel (E := ℝ) σ) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}]
  refine ⟨fun a b ↦ by simpa using tentKernel_symm σ a b, ?_⟩
  intro ι _ v c
  let g : ι → ℝ → ℝ := fun i ↦ Set.indicator (Set.Icc (v i) (v i + σ)) (1 : ℝ → ℝ)
  have hint : ∀ i j : ι, Integrable (fun t : ℝ ↦ (c i * g i t) * (c j * g j t)) := fun i j ↦ by
    have hEq : (fun t : ℝ ↦ (c i * g i t) * (c j * g j t)) = fun t : ℝ ↦ (c i * c j) *
        Set.indicator (Set.Icc (max (v i) (v j)) (min (v i) (v j) + σ)) (1 : ℝ → ℝ) t := by
      ext t; rw [← indicator_Icc_mul]; dsimp only [g]; ring
    rw [hEq]
    exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).const_mul (c i * c j)
  have hsum : (∑ i : ι, ∑ j : ι, star (c i) * tentKernel σ (v i) (v j) * c j) =
      σ⁻¹ * ∫ t : ℝ, (∑ i : ι, c i * g i t) ^ 2 := by
    have hstep : (∑ i : ι, ∑ j : ι, star (c i) * tentKernel σ (v i) (v j) * c j) =
        σ⁻¹ * ∑ i : ι, ∑ j : ι, ∫ t : ℝ, (c i * g i t) * (c j * g j t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_trivial, tentKernel_eq_integral hσ (v i) (v j)]
      have hpull : (∫ t : ℝ, (c i * g i t) * (c j * g j t)) =
          c i * c j * ∫ t : ℝ, g i t * g j t := by
        rw [← MeasureTheory.integral_const_mul]; congr 1; ext t; ring
      rw [hpull]; ring
    rw [hstep]; congr 1
    simp_rw [← integral_finset_sum_real Finset.univ fun j _ ↦ hint _ j]
    rw [← integral_finset_sum_real Finset.univ fun i _ ↦
      integrable_finset_sum_real Finset.univ fun j _ ↦ hint i j]
    congr 1; ext t; rw [sq, Finset.sum_mul_sum]
  rw [hsum]
  exact mul_nonneg (inv_nonneg.mpr hσ.le) (MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _)

end TriangularAndTent

/-! ### Example (7): Locally Periodic Kernel, 1D PSD, 2D Disproof, and Product Repair -/

section LocallyPeriodic

section LocallyPeriodicProps

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Example (7) (Locally periodic kernel).**
$K(x, y) = \sigma^2 \exp(-2 \sin^2(\pi \|x - y\| / p) / \ell^2) \exp(-\|x - y\|^2 / (2 \ell^2))$. -/
noncomputable def locallyPeriodicKernel (σ ℓ p : ℝ) (x y : E) : ℝ :=
  σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
    Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2))

/-- Unapplied formula for `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_def (σ ℓ p : ℝ) :
    locallyPeriodicKernel (E := E) σ ℓ p = fun x y ↦
      σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) := by rfl

/-- Evaluation of `locallyPeriodicKernel`. -/
@[simp, grind =]
theorem locallyPeriodicKernel_apply (σ ℓ p : ℝ) (x y : E) :
    locallyPeriodicKernel σ ℓ p x y =
      σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) := by rfl

/-- Symmetry of `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_symm (σ ℓ p : ℝ) (x y : E) :
    locallyPeriodicKernel σ ℓ p x y = locallyPeriodicKernel σ ℓ p y x := by
  simp [locallyPeriodicKernel, norm_sub_rev]

/-- Diagonal value of `locallyPeriodicKernel`: $K(x, x) = \sigma^2$. -/
theorem locallyPeriodicKernel_self (σ ℓ p : ℝ) (x : E) :
    locallyPeriodicKernel σ ℓ p x x = σ ^ 2 := by simp [locallyPeriodicKernel]

/-- Nonnegativity of `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_nonneg (σ ℓ p : ℝ) (x y : E) :
    0 ≤ locallyPeriodicKernel σ ℓ p x y := by rw [locallyPeriodicKernel_apply]; positivity

/-- Upper bound $K(x, y) \le \sigma^2$ for `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_le_sq (σ ℓ p : ℝ) (x y : E) :
    locallyPeriodicKernel σ ℓ p x y ≤ σ ^ 2 := by
  rw [locallyPeriodicKernel_apply]
  have he1 : Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_nonneg (Real.sin (Real.pi * ‖x - y‖ / p))]) (sq_nonneg ℓ))
  have he2 : Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hprod : Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he2 (Real.exp_nonneg _)).trans (by linarith)
  nlinarith [sq_nonneg σ]

end LocallyPeriodicProps

/-- **Positive semidefiniteness of the 1D locally periodic kernel on $\mathbb{R}$.** -/
theorem posSemidef_locallyPeriodicKernel_real (σ ℓ p : ℝ) :
    Matrix.PosSemidef (locallyPeriodicKernel (E := ℝ) σ ℓ p) := by
  let fcos : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x / p)
  let fsin : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x / p)
  let Kcos : ℝ → ℝ → ℝ := fun x y ↦ (1 / ℓ ^ 2) * (star (fcos x) * fcos y + star (fsin x) * fsin y)
  have hKcos : Matrix.PosSemidef Kcos :=
    ((TauCeti.posSemidef_rankOne fcos).add (TauCeti.posSemidef_rankOne fsin)).smul
      (by positivity : 0 ≤ 1 / ℓ ^ 2)
  have hprod : Matrix.PosSemidef fun x y : ℝ ↦
      (σ ^ 2 * Real.exp (-1 / ℓ ^ 2)) *
        (Real.exp (Kcos x y) * gaussianKernel (E := ℝ) (Real.sqrt 2 * ℓ) x y) :=
    (hKcos.real_exp.hadamard (posSemidef_gaussianKernel (E := ℝ) (Real.sqrt 2 * ℓ))).smul
      (by positivity : 0 ≤ σ ^ 2 * Real.exp (-1 / ℓ ^ 2))
  have hEq : locallyPeriodicKernel (E := ℝ) σ ℓ p = fun x y : ℝ ↦
      (σ ^ 2 * Real.exp (-1 / ℓ ^ 2)) *
        (Real.exp (Kcos x y) * gaussianKernel (E := ℝ) (Real.sqrt 2 * ℓ) x y) := by
    ext x y
    rw [locallyPeriodicKernel_apply, gaussianKernel_apply,
      show (Real.sqrt 2 * ℓ) ^ 2 = 2 * ℓ ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two]]
    have hsinabs : Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 = Real.sin (Real.pi * (x - y) / p) ^ 2 := by
      rw [Real.norm_eq_abs]
      rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, show Real.pi * -(x - y) / p = -(Real.pi * (x - y) / p) by ring,
          Real.sin_neg, neg_sq]
    have htrig : -2 * Real.sin (Real.pi * (x - y) / p) ^ 2 =
        fcos x * fcos y + fsin x * fsin y - 1 := by
      have hc := Real.cos_two_mul' (Real.pi * (x - y) / p)
      have hcs := Real.cos_sub (2 * Real.pi * x / p) (2 * Real.pi * y / p)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (x - y) / p)
      dsimp only [fcos, fsin]
      rw [show 2 * Real.pi * x / p - 2 * Real.pi * y / p = 2 * (Real.pi * (x - y) / p) by ring]
        at hcs
      linarith
    have hexp : Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) =
        Real.exp (-1 / ℓ ^ 2) * Real.exp (Kcos x y) := by
      rw [hsinabs, htrig, ← Real.exp_add]; congr 1
      dsimp only [Kcos]; simp only [star_trivial]; ring
    rw [hexp]; ring
  rwa [hEq]

/-- **Positive semidefiniteness of the 1D locally periodic kernel on
`EuclideanSpace ℝ (Fin 1)`.** -/
theorem posSemidef_locallyPeriodicKernel_euclid1 (σ ℓ p : ℝ) :
    Matrix.PosSemidef (locallyPeriodicKernel (E := EuclideanSpace ℝ (Fin 1)) σ ℓ p) := by
  have hEq : locallyPeriodicKernel (E := EuclideanSpace ℝ (Fin 1)) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦
        locallyPeriodicKernel (E := ℝ) σ ℓ p (x.ofLp 0) (y.ofLp 0) := by
    ext x y
    have hnorm : ‖x - y‖ = ‖x.ofLp 0 - y.ofLp 0‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simpa [Real.norm_eq_abs] using Real.sqrt_sq_eq_abs (x.ofLp 0 - y.ofLp 0)
    simp [locallyPeriodicKernel_apply, hnorm]
  rw [hEq]
  exact posSemidef_comp (posSemidef_locallyPeriodicKernel_real σ ℓ p)
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)

private lemma locallyPeriodic_unitSquare_profile_bounds :
    let φ : ℝ → ℝ := fun r ↦
      Real.exp (-2 * Real.sin (Real.pi * r / (12 / 100)) ^ 2) * Real.exp (-r ^ 2 / 2)
    1 + φ (5 / 100) - φ (12 / 100) - φ (13 / 100) < 0 := by
  intro φ
  have h5 : φ (5 / 100) ≤ 8 / 29 := by
    have hsin_le : Real.sin (Real.pi / 3) ≤ Real.sin (5 * Real.pi / 12) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsin_sq : 3 / 4 ≤ Real.sin (5 * Real.pi / 12) ^ 2 := by
      rw [Real.sin_pi_div_three] at hsin_le
      have hsq := mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt 3 / 2) hsin_le
      have h34 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      nlinarith [sq (Real.sin (5 * Real.pi / 12))]
    have hexp1 : Real.exp (-2 * Real.sin (5 * Real.pi / 12) ^ 2) ≤ Real.exp (-3 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-(5 / 100 : ℝ) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hinv : Real.exp (-3 / 2) ≤ 8 / 29 := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.exp_neg]
      have hinv' := inv_anti₀ (by norm_num : (0 : ℝ) < 29 / 8)
        (by norm_num at hsum; linarith : (29 / 8 : ℝ) ≤ Real.exp (3 / 2))
      norm_num at hinv' ⊢; exact hinv'
    dsimp only [φ]
    rw [show Real.pi * (5 / 100 : ℝ) / (12 / 100) = 5 * Real.pi / 12 by ring]
    exact ((mul_le_mul hexp1 hexp2 (Real.exp_nonneg _) (Real.exp_nonneg _)).trans
      (mul_one _).le).trans hinv
  have h12 : 1 - 144 / 20000 ≤ φ (12 / 100) := by
    dsimp only [φ]
    rw [show Real.pi * (12 / 100 : ℝ) / (12 / 100) = Real.pi by ring, Real.sin_pi]
    have h1 := Real.add_one_le_exp (-(12 / 100 : ℝ) ^ 2 / 2)
    norm_num at h1 ⊢; linarith
  have h13 : 1 - 2 / 9 - 169 / 20000 ≤ φ (13 / 100) := by
    have hsin_abs : |Real.sin (Real.pi / 12 + Real.pi)| ≤ 1 / 3 := by
      rw [Real.sin_add_pi, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))]
      have hle : Real.sin (Real.pi / 12) ≤ Real.pi / 12 := Real.sin_le (by linarith [Real.pi_pos])
      linarith [Real.pi_lt_four]
    have hsin_sq : Real.sin (Real.pi / 12 + Real.pi) ^ 2 ≤ 1 / 9 := by
      have h := mul_self_le_mul_self (abs_nonneg _) hsin_abs
      rw [← sq, sq_abs] at h; norm_num at h ⊢; exact h
    dsimp only [φ]
    rw [show Real.pi * (13 / 100 : ℝ) / (12 / 100) = Real.pi / 12 + Real.pi by ring,
      ← Real.exp_add]
    have h1 := Real.add_one_le_exp
      (-2 * Real.sin (Real.pi / 12 + Real.pi) ^ 2 + -(13 / 100 : ℝ) ^ 2 / 2)
    linarith
  linarith

/-- **Source erratum disproof for Example (7) on the compact 2D unit square $[0, 1]^2$.**
At $\sigma = 1, \ell = 1, p = 12/100$, `locallyPeriodicKernel` fails positive semidefiniteness
on $[0, 1]^2 \subset \mathbb{R}^2$, witnessed by $(0, 0), (5/100, 0), (0, 12/100),
(5/100, 12/100)$ with weights $(1, 1, -1, -1)$. -/
theorem not_posSemidef_locallyPeriodicKernel_unitSquare :
    ¬ Matrix.PosSemidef
        (fun x y : {q : EuclideanSpace ℝ (Fin 2) // ∀ i, q i ∈ Set.Icc (0 : ℝ) 1} ↦
          locallyPeriodicKernel 1 1 (12 / 100) x.1 y.1) := by
  intro hK
  rw [TauCeti.posSemidef_iff_finite_sum] at hK
  let mkPt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ WithLp.toLp 2 ![a, b]
  have hdist : ∀ a₁ b₁ a₂ b₂ d : ℝ, 0 ≤ d → (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = d ^ 2 →
      ‖mkPt a₁ b₁ - mkPt a₂ b₂‖ = d := fun a₁ b₁ a₂ b₂ d hd hsq ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [mkPt, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_sq hd]
  have hmem : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      ∀ i : Fin 2, mkPt a b i ∈ Set.Icc (0 : ℝ) 1 := by
    intro a b ha hb i; fin_cases i <;> simpa [mkPt]
  let q : Fin 4 → {q : EuclideanSpace ℝ (Fin 2) // ∀ i, q i ∈ Set.Icc (0 : ℝ) 1} := fun
    | 0 => ⟨mkPt 0 0, hmem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
    | 1 => ⟨mkPt (5 / 100) 0, hmem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
    | 2 => ⟨mkPt 0 (12 / 100), hmem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
    | 3 => ⟨mkPt (5 / 100) (12 / 100), hmem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
  let c : Fin 4 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
  have hquad := hK.2 q c
  let φ : ℝ → ℝ := fun r ↦
    Real.exp (-2 * Real.sin (Real.pi * r / (12 / 100)) ^ 2) * Real.exp (-r ^ 2 / 2)
  have hKval : ∀ x y : EuclideanSpace ℝ (Fin 2),
      locallyPeriodicKernel 1 1 (12 / 100) x y = φ ‖x - y‖ :=
    fun x y ↦ by simp [locallyPeriodicKernel_apply, φ]
  have hd01 := hdist 0 0 (5 / 100) 0 (5 / 100) (by norm_num) (by norm_num)
  have hd23 := hdist 0 (12 / 100) (5 / 100) (12 / 100) (5 / 100) (by norm_num) (by norm_num)
  have hd02 := hdist 0 0 0 (12 / 100) (12 / 100) (by norm_num) (by norm_num)
  have hd13 := hdist (5 / 100) 0 (5 / 100) (12 / 100) (12 / 100) (by norm_num) (by norm_num)
  have hd03 := hdist 0 0 (5 / 100) (12 / 100) (13 / 100) (by norm_num) (by norm_num)
  have hd12 := hdist (5 / 100) 0 0 (12 / 100) (13 / 100) (by norm_num) (by norm_num)
  have hphi0 : φ 0 = 1 := by simp [φ]
  simp only [Fin.sum_univ_four, star_trivial, q, c, hKval, sub_self, norm_zero, hphi0,
    hd01, hd23, hd02, hd13, hd03, hd12,
    norm_sub_rev (mkPt (5 / 100) 0) (mkPt 0 0),
    norm_sub_rev (mkPt (5 / 100) (12 / 100)) (mkPt 0 (12 / 100)),
    norm_sub_rev (mkPt 0 (12 / 100)) (mkPt 0 0),
    norm_sub_rev (mkPt (5 / 100) (12 / 100)) (mkPt (5 / 100) 0),
    norm_sub_rev (mkPt (5 / 100) (12 / 100)) (mkPt 0 0),
    norm_sub_rev (mkPt 0 (12 / 100)) (mkPt (5 / 100) 0)] at hquad
  have hneg : 1 + φ (5 / 100) - φ (12 / 100) - φ (13 / 100) < 0 :=
    locallyPeriodic_unitSquare_profile_bounds
  linarith

/-- **Source erratum disproof for Example (7) on $\mathbb{R}^2$.** -/
theorem not_posSemidef_locallyPeriodicKernel_euclid2 :
    ¬ Matrix.PosSemidef
        (locallyPeriodicKernel (E := EuclideanSpace ℝ (Fin 2)) 1 1 (12 / 100)) :=
  fun hK ↦ not_posSemidef_locallyPeriodicKernel_unitSquare (posSemidef_comp hK Subtype.val)

/-- **Sharp multidimensional repair (Coordinate-product locally periodic kernel).**
$K_{\mathrm{prod}}(x, y) = \sigma^2 \prod_{i=1}^d K_{\mathrm{locPer}}(1, \ell, p)(x_i, y_i)$. -/
noncomputable def prodLocallyPeriodicKernel {d : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * ∏ i : Fin d, locallyPeriodicKernel 1 ℓ p (x i) (y i)

/-- Unapplied formula for `prodLocallyPeriodicKernel`. -/
theorem prodLocallyPeriodicKernel_def {d : ℕ} (σ ℓ p : ℝ) :
    prodLocallyPeriodicKernel (d := d) σ ℓ p =
      fun x y ↦ σ ^ 2 * ∏ i : Fin d, locallyPeriodicKernel 1 ℓ p (x i) (y i) := by rfl

/-- Evaluation of `prodLocallyPeriodicKernel`. -/
@[simp, grind =]
theorem prodLocallyPeriodicKernel_apply {d : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    prodLocallyPeriodicKernel σ ℓ p x y =
      σ ^ 2 * ∏ i : Fin d, locallyPeriodicKernel 1 ℓ p (x i) (y i) := by rfl

/-- Symmetry of `prodLocallyPeriodicKernel`. -/
theorem prodLocallyPeriodicKernel_symm {d : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    prodLocallyPeriodicKernel σ ℓ p x y = prodLocallyPeriodicKernel σ ℓ p y x := by
  simp only [prodLocallyPeriodicKernel_apply]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ locallyPeriodicKernel_symm 1 ℓ p (x i) (y i)

/-- Diagonal value of `prodLocallyPeriodicKernel`: $K_{\mathrm{prod}}(x, x) = \sigma^2$. -/
theorem prodLocallyPeriodicKernel_self {d : ℕ} (σ ℓ p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    prodLocallyPeriodicKernel σ ℓ p x x = σ ^ 2 := by simp [prodLocallyPeriodicKernel_apply]

/-- Nonnegativity of `prodLocallyPeriodicKernel`. -/
theorem prodLocallyPeriodicKernel_nonneg {d : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ prodLocallyPeriodicKernel σ ℓ p x y :=
  mul_nonneg (sq_nonneg σ)
    (Finset.prod_nonneg fun i _ ↦ locallyPeriodicKernel_nonneg 1 ℓ p (x i) (y i))

/-- **Positive semidefiniteness of `prodLocallyPeriodicKernel` in arbitrary dimension $d$.** -/
theorem posSemidef_prodLocallyPeriodicKernel {d : ℕ} (σ ℓ p : ℝ) :
    Matrix.PosSemidef (prodLocallyPeriodicKernel (d := d) σ ℓ p) := by
  have hprod : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, locallyPeriodicKernel 1 ℓ p (x.ofLp i) (y.ofLp i)) :=
    TauCeti.posSemidef_schur_finset_prod fun i _ ↦
      posSemidef_comp (posSemidef_locallyPeriodicKernel_real 1 ℓ p)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)
  exact hprod.smul (sq_nonneg σ)

end LocallyPeriodic

/-! ### Section 3, Equation (7): Composite Kernel Disproof and Sharp Repair -/

section CompositeKernel

/-- The $\ell^1$ vector norm $\|v\|_1 = \sum_{i=1}^d |v_i|$ on $\mathbb{R}^d$. -/
def l1VecNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, |v i|

/-- Unapplied formula for `l1VecNorm`. -/
theorem l1VecNorm_def {d : ℕ} : l1VecNorm (d := d) = fun v ↦ ∑ i : Fin d, |v i| := by rfl

/-- Evaluation of `l1VecNorm`. -/
@[simp, grind =]
theorem l1VecNorm_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l1VecNorm v = ∑ i : Fin d, |v i| := by rfl

/-- The $\ell^1$ norm of $0$ is $0$. -/
theorem l1VecNorm_zero {d : ℕ} : l1VecNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1VecNorm_apply]

/-- Negation invariance of `l1VecNorm`. -/
theorem l1VecNorm_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : l1VecNorm (-v) = l1VecNorm v := by
  simp [l1VecNorm_apply]

/-- Symmetry of $\ell^1$ distance: $\|x - y\|_1 = \|y - x\|_1$. -/
theorem l1VecNorm_sub_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    l1VecNorm (x - y) = l1VecNorm (y - x) := by rw [← neg_sub x y, l1VecNorm_neg]

/-- Nonnegativity of `l1VecNorm`. -/
theorem l1VecNorm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Hyperparameter vector $(\gamma_0, \dots, \gamma_4, \sigma_0, \dots, \sigma_5)$ for the
five-term composite kernel in Section 3, Equation (7). -/
@[ext]
structure CompositeKernelParams where
  /-- Amplitude parameter $\gamma_0$. -/
  γ₀ : ℝ
  /-- Amplitude parameter $\gamma_1$. -/
  γ₁ : ℝ
  /-- Amplitude parameter $\gamma_2$. -/
  γ₂ : ℝ
  /-- Amplitude parameter $\gamma_3$. -/
  γ₃ : ℝ
  /-- Amplitude parameter $\gamma_4$. -/
  γ₄ : ℝ
  /-- Length-scale parameter $\sigma_0$. -/
  σ₀ : ℝ
  /-- Length-scale parameter $\sigma_1$. -/
  σ₁ : ℝ
  /-- Length-scale parameter $\sigma_2$. -/
  σ₂ : ℝ
  /-- Periodic smoothness weight $\sigma_3$. -/
  σ₃ : ℝ
  /-- Frequency / period parameter $\sigma_4$. -/
  σ₄ : ℝ
  /-- Decay length-scale parameter $\sigma_5$. -/
  σ₅ : ℝ

/-- Unit hyperparameter vector with every weight and length-scale equal to $1$. -/
def defaultCompositeKernelParams : CompositeKernelParams := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-- **Section 3, Equation (7) (Printed five-term composite kernel).** -/
noncomputable def compositeKernel {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.γ₀ ^ 2 * max 0 (1 - ‖x - y‖ ^ 2 / P.σ₀ ^ 2) +
    P.γ₁ ^ 2 * Real.exp (l1VecNorm (x - y) ^ 2 / P.σ₁ ^ 2) +
    P.γ₂ ^ 2 * Real.exp (-‖x - y‖ / P.σ₂ ^ 2) +
    P.γ₃ ^ 2 * Real.exp (-P.σ₃ * Real.sin (P.σ₄ * Real.pi * ‖x - y‖ ^ 2) ^ 2) *
      Real.exp (-‖x - y‖ ^ 2 / P.σ₅ ^ 2) +
    P.γ₄ ^ 2 * ‖x - y‖ ^ 2

/-- Unapplied formula for `compositeKernel`. -/
theorem compositeKernel_def {d : ℕ} (P : CompositeKernelParams) :
    compositeKernel (d := d) P = fun x y ↦
      P.γ₀ ^ 2 * max 0 (1 - ‖x - y‖ ^ 2 / P.σ₀ ^ 2) +
        P.γ₁ ^ 2 * Real.exp (l1VecNorm (x - y) ^ 2 / P.σ₁ ^ 2) +
        P.γ₂ ^ 2 * Real.exp (-‖x - y‖ / P.σ₂ ^ 2) +
        P.γ₃ ^ 2 * Real.exp (-P.σ₃ * Real.sin (P.σ₄ * Real.pi * ‖x - y‖ ^ 2) ^ 2) *
          Real.exp (-‖x - y‖ ^ 2 / P.σ₅ ^ 2) +
        P.γ₄ ^ 2 * ‖x - y‖ ^ 2 := by rfl

/-- Evaluation of `compositeKernel`. -/
@[simp, grind =]
theorem compositeKernel_apply {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    compositeKernel P x y =
      P.γ₀ ^ 2 * max 0 (1 - ‖x - y‖ ^ 2 / P.σ₀ ^ 2) +
        P.γ₁ ^ 2 * Real.exp (l1VecNorm (x - y) ^ 2 / P.σ₁ ^ 2) +
        P.γ₂ ^ 2 * Real.exp (-‖x - y‖ / P.σ₂ ^ 2) +
        P.γ₃ ^ 2 * Real.exp (-P.σ₃ * Real.sin (P.σ₄ * Real.pi * ‖x - y‖ ^ 2) ^ 2) *
          Real.exp (-‖x - y‖ ^ 2 / P.σ₅ ^ 2) +
        P.γ₄ ^ 2 * ‖x - y‖ ^ 2 := by rfl

/-- Symmetry of `compositeKernel`. -/
theorem compositeKernel_symm {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    compositeKernel P x y = compositeKernel P y x := by
  rw [compositeKernel_apply, compositeKernel_apply, norm_sub_rev, l1VecNorm_sub_comm]

/-- Nonnegativity of `compositeKernel`. -/
theorem compositeKernel_nonneg {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ compositeKernel P x y := by
  rw [compositeKernel_apply]
  have h0 : 0 ≤ P.γ₀ ^ 2 * max 0 (1 - ‖x - y‖ ^ 2 / P.σ₀ ^ 2) :=
    mul_nonneg (sq_nonneg _) (le_max_left 0 _)
  have h1 : 0 ≤ P.γ₁ ^ 2 * Real.exp (l1VecNorm (x - y) ^ 2 / P.σ₁ ^ 2) := by positivity
  have h2 : 0 ≤ P.γ₂ ^ 2 * Real.exp (-‖x - y‖ / P.σ₂ ^ 2) := by positivity
  have h3 : 0 ≤ P.γ₃ ^ 2 * Real.exp (-P.σ₃ * Real.sin (P.σ₄ * Real.pi * ‖x - y‖ ^ 2) ^ 2) *
      Real.exp (-‖x - y‖ ^ 2 / P.σ₅ ^ 2) := by positivity
  have h4 : 0 ≤ P.γ₄ ^ 2 * ‖x - y‖ ^ 2 := by positivity
  linarith

/-- Diagonal value of `compositeKernel`:
$K(x, x) = \gamma_0^2 + \gamma_1^2 + \gamma_2^2 + \gamma_3^2$. -/
@[grind =]
theorem compositeKernel_self {d : ℕ} (P : CompositeKernelParams)
    (x : EuclideanSpace ℝ (Fin d)) :
    compositeKernel P x x = P.γ₀ ^ 2 + P.γ₁ ^ 2 + P.γ₂ ^ 2 + P.γ₃ ^ 2 := by
  simp [compositeKernel_apply]

/-- **Source erratum disproof for Section 3, Equation (7).** Whenever $d \ge 1$ and
$\gamma_4 \ne 0$, `compositeKernel P` fails positive semidefiniteness because its diagonal is
constant ($D = \gamma_0^2 + \gamma_1^2 + \gamma_2^2 + \gamma_3^2$) while off-diagonal values grow
as $\gamma_4^2 \|x - y\|_2^2$, violating $K(x, y) \le D$. -/
theorem not_posSemidef_compositeKernel_of_gamma4 {d : ℕ} (hd : 0 < d)
    (P : CompositeKernelParams) (hγ : P.γ₄ ≠ 0) :
    ¬ Matrix.PosSemidef (compositeKernel (d := d) P) := by
  intro hK
  set D : ℝ := P.γ₀ ^ 2 + P.γ₁ ^ 2 + P.γ₂ ^ 2 + P.γ₃ ^ 2
  have hD0 : 0 ≤ D := by positivity
  have hγ2 : 0 < P.γ₄ ^ 2 := sq_pos_of_ne_zero hγ
  set R : ℝ := Real.sqrt ((D + 1) / P.γ₄ ^ 2)
  have hR2 : R ^ 2 = (D + 1) / P.γ₄ ^ 2 := Real.sq_sqrt (by positivity)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin d) := R • e₀
  have hle : compositeKernel P 0 y ≤ D :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      hK.norm_le_of_re_diag_le (fun x ↦ by simp [D]) 0 y)
  have hnorm_y : ‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 = (D + 1) / P.γ₄ ^ 2 := by
    rw [zero_sub, norm_neg]
    simp only [y, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs, hR2]
  have hge : D + 1 ≤ compositeKernel P 0 y := by
    rw [compositeKernel_apply]
    have h0 : 0 ≤ P.γ₀ ^ 2 * max 0 (1 - ‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 / P.σ₀ ^ 2) :=
      mul_nonneg (sq_nonneg _) (le_max_left 0 _)
    have h1 : 0 ≤ P.γ₁ ^ 2 * Real.exp (l1VecNorm (0 - y) ^ 2 / P.σ₁ ^ 2) := by positivity
    have h2 : 0 ≤ P.γ₂ ^ 2 * Real.exp (-‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ / P.σ₂ ^ 2) := by
      positivity
    have h3 : 0 ≤ P.γ₃ ^ 2 *
        Real.exp (-P.σ₃ * Real.sin (P.σ₄ * Real.pi * ‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2) ^ 2)
        * Real.exp (-‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 / P.σ₅ ^ 2) := by positivity
    have h4 : P.γ₄ ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 = D + 1 := by
      rw [hnorm_y]; field_simp [hγ2.ne']
    linarith
  linarith

/-- **Source erratum disproof for Section 3, Equation (7) at unit parameters.** -/
theorem not_posSemidef_compositeKernel_default {d : ℕ} (hd : 0 < d) :
    ¬ Matrix.PosSemidef (compositeKernel (d := d) defaultCompositeKernelParams) :=
  not_posSemidef_compositeKernel_of_gamma4 hd defaultCompositeKernelParams one_ne_zero

/-- **Sharp positive-semidefinite repair of the Section 3, Equation (7) composite kernel.**
Combines a coordinate-product tent kernel, Gaussian kernel, Laplace kernel, coordinate-product
locally periodic kernel, and degree-2 polynomial kernel. -/
noncomputable def repairedCompositeKernel {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.γ₀ ^ 2 * (∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (x i) (y i)) +
    P.γ₁ ^ 2 * gaussianKernel P.σ₁ x y +
    P.γ₂ ^ 2 * laplaceKernel P.σ₂ x y +
    P.γ₃ ^ 2 * prodLocallyPeriodicKernel 1 P.σ₅ P.σ₄ x y +
    P.γ₄ ^ 2 * polynomialKernel 2 x y

/-- Unapplied formula for `repairedCompositeKernel`. -/
theorem repairedCompositeKernel_def {d : ℕ} (P : CompositeKernelParams) :
    repairedCompositeKernel (d := d) P = fun x y ↦
      P.γ₀ ^ 2 * (∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (x i) (y i)) +
        P.γ₁ ^ 2 * gaussianKernel P.σ₁ x y +
        P.γ₂ ^ 2 * laplaceKernel P.σ₂ x y +
        P.γ₃ ^ 2 * prodLocallyPeriodicKernel 1 P.σ₅ P.σ₄ x y +
        P.γ₄ ^ 2 * polynomialKernel 2 x y := by rfl

/-- Evaluation of `repairedCompositeKernel`. -/
@[simp, grind =]
theorem repairedCompositeKernel_apply {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    repairedCompositeKernel P x y =
      P.γ₀ ^ 2 * (∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (x i) (y i)) +
        P.γ₁ ^ 2 * gaussianKernel P.σ₁ x y +
        P.γ₂ ^ 2 * laplaceKernel P.σ₂ x y +
        P.γ₃ ^ 2 * prodLocallyPeriodicKernel 1 P.σ₅ P.σ₄ x y +
        P.γ₄ ^ 2 * polynomialKernel 2 x y := by rfl

/-- Symmetry of `repairedCompositeKernel`. -/
theorem repairedCompositeKernel_symm {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    repairedCompositeKernel P x y = repairedCompositeKernel P y x := by
  have hprod : (∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (x i) (y i)) =
      ∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (y i) (x i) :=
    Finset.prod_congr rfl fun i _ ↦ tentKernel_symm (P.σ₀ ^ 2) (x i) (y i)
  rw [repairedCompositeKernel_apply, repairedCompositeKernel_apply, hprod, gaussianKernel_symm,
    laplaceKernel_symm, prodLocallyPeriodicKernel_symm, polynomialKernel_symm]

/-- Nonnegativity of `repairedCompositeKernel`. -/
theorem repairedCompositeKernel_nonneg {d : ℕ} (P : CompositeKernelParams)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ repairedCompositeKernel P x y := by
  rw [repairedCompositeKernel_apply]
  have h0 : 0 ≤ P.γ₀ ^ 2 * (∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (x i) (y i)) :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ tentKernel_nonneg _ _ _)
  have h1 : 0 ≤ P.γ₁ ^ 2 * gaussianKernel P.σ₁ x y :=
    mul_nonneg (sq_nonneg _) (gaussianKernel_pos _ _ _).le
  have h2 : 0 ≤ P.γ₂ ^ 2 * laplaceKernel P.σ₂ x y :=
    mul_nonneg (sq_nonneg _) (laplaceKernel_pos _ _ _).le
  have h3 : 0 ≤ P.γ₃ ^ 2 * prodLocallyPeriodicKernel 1 P.σ₅ P.σ₄ x y :=
    mul_nonneg (sq_nonneg _) (prodLocallyPeriodicKernel_nonneg _ _ _ _ _)
  have h4 : 0 ≤ P.γ₄ ^ 2 * polynomialKernel 2 x y := by rw [polynomialKernel_apply]; positivity
  linarith

/-- **Positive semidefiniteness of `repairedCompositeKernel`.** Whenever $\sigma_0 \ne 0$,
`repairedCompositeKernel P` is positive semidefinite on `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_repairedCompositeKernel {d : ℕ} (P : CompositeKernelParams) (hσ₀ : P.σ₀ ≠ 0) :
    Matrix.PosSemidef (repairedCompositeKernel (d := d) P) := by
  have h0 : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
      P.γ₀ ^ 2 * (∏ i : Fin d, tentKernel (P.σ₀ ^ 2) (x.ofLp i) (y.ofLp i))) :=
    (TauCeti.posSemidef_schur_finset_prod fun i _ ↦
      posSemidef_comp (posSemidef_tentKernel_real (sq_pos_of_ne_zero hσ₀))
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)).smul (sq_nonneg P.γ₀)
  exact (((h0.add ((posSemidef_gaussianKernel (E := EuclideanSpace ℝ (Fin d)) P.σ₁).smul
    (sq_nonneg P.γ₁))).add ((posSemidef_laplaceKernel (E := EuclideanSpace ℝ (Fin d)) P.σ₂).smul
    (sq_nonneg P.γ₂))).add ((posSemidef_prodLocallyPeriodicKernel (d := d) 1 P.σ₅ P.σ₄).smul
    (sq_nonneg P.γ₃))).add ((posSemidef_polynomialKernel (E := EuclideanSpace ℝ (Fin d)) 2).smul
    (sq_nonneg P.γ₄))

end CompositeKernel

end

end Papers.arxiv_2111_13037
