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

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import PaperLib.NumericalAnalysis.Approximation.Kernel
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef

/-!
# Reproducing Kernel Hilbert Spaces, Moore--Aronszajn, and Feature Maps

This module formalizes the reproducing kernel Hilbert space (RKHS) foundations from Appendix 5.1 of
*Learning dynamical systems from data: A simple cross-validation perspective, part III:
Irregularly-Sampled Time Series* (J. Lee, E. De Brouwer, B. Hamzi, H. Owhadi,
`arXiv:2111.13037v2`, `submitted2.tex`) under standard Lean axioms.

## Main declarations

- **Reproducing kernel predicate and fundamental properties (non-circular)**:
  - `Papers.«arxiv-2111.13037».IsReproducingKernelOf`: intrinsic predicate stating that
    $K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ is a reproducing kernel of an inner-product
    space of functions $\mathcal{H}$ on $\mathcal{X}$ via a function realization
    `coeFn : H → X → ℝ`, without presupposing an `RKHS` instance.
  - `Papers.«arxiv-2111.13037».reproducingKernel_unique`: uniqueness of the reproducing kernel.
  - `Papers.«arxiv-2111.13037».IsReproducingKernelOf.symm`: symmetry $K(x, y) = K(y, x)$.
  - `Papers.«arxiv-2111.13037».IsReproducingKernelOf.quadForm_nonneg`,
    `Papers.«arxiv-2111.13037».IsReproducingKernelOf.posSemidef`: positive semidefiniteness
    $\sum_{i,j=1}^q \beta_i \beta_j K(x_i, x_j) \ge 0$ and `Matrix.PosSemidef K`.
  - `Papers.«arxiv-2111.13037».IsReproducingKernelOf.inner_sections`: section inner-product
    identity $\langle k_x, k_y \rangle_{\mathcal{H}} = K(x, y)$.
  - `Papers.«arxiv-2111.13037».IsReproducingKernelOf.abs_eval_le`,
    `Papers.«arxiv-2111.13037».IsReproducingKernelOf.exists_eval_bound`: pointwise evaluation
    bounds $|f(x)| \le \sqrt{K(x, x)} \|f\|_{\mathcal{H}}$.
- **Canonical `RKHS` interface**:
  - `Papers.«arxiv-2111.13037».rkhsScalarKernel`, `Papers.«arxiv-2111.13037».rkhsKernelSection`:
    scalar reproducing kernel $K(x, y)$ and kernel section $K_x = K(x, \cdot) \in \mathcal{H}$ for
    a real scalar `RKHS ℝ H X ℝ`.
  - `Papers.«arxiv-2111.13037».rkhs_reproducing`, `Papers.«arxiv-2111.13037».rkhs_span_dense`,
    `Papers.«arxiv-2111.13037».isReproducingKernelOf_rkhsScalarKernel`: verification that every
    `RKHS ℝ H X ℝ` satisfies `IsReproducingKernelOf`.
  - `Papers.«arxiv-2111.13037».rkhsScalarKernel_symm`,
    `Papers.«arxiv-2111.13037».rkhsScalarKernel_quadForm_eq_norm_sq`,
    `Papers.«arxiv-2111.13037».rkhsScalarKernel_quadForm_nonneg`,
    `Papers.«arxiv-2111.13037».posSemidef_rkhsScalarKernel`,
    `Papers.«arxiv-2111.13037».inner_rkhsKernelSection`.
- **Moore--Aronszajn, Riesz point-evaluation, and feature-map theorems**:
  - `Papers.«arxiv-2111.13037».mooreAronszajn_exists_rkhs`: every symmetric positive-semidefinite
    kernel $K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ is the reproducing kernel of its
    canonical Kolmogorov/Moore--Aronszajn Hilbert space `hK.KolmogorovSpace` equipped with
    `hK.rkhs`.
  - `Papers.«arxiv-2111.13037».boundedEvalCLM`, `Papers.«arxiv-2111.13037».rkhsOfBoundedEval`,
    `Papers.«arxiv-2111.13037».rkhsOfReproducingKernel`,
    `Papers.«arxiv-2111.13037».riesz_exists_reproducingKernel_of_eval_bounded`: every Hilbert space
    of real-valued functions on $\mathcal{X}$ with pointwise bounded evaluation functionals
    $|f(x)| \le \kappa_x \|f\|_{\mathcal{H}}$ admits a reproducing kernel.
  - `Papers.«arxiv-2111.13037».exists_featureMap_of_posSemidef`,
    `Papers.«arxiv-2111.13037».posSemidef_iff_exists_featureMap`: characterization of positive
    semidefinite kernels via Hilbert-space feature maps
    $K(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{F}}$.

## Source correspondence

- Appendix 5.1, Definition 5.1 (`submitted2.tex`, Section 5.1): `IsReproducingKernelOf`,
  `rkhsScalarKernel`, `rkhsKernelSection`, `rkhs_span_dense`, `rkhs_reproducing`,
  `isReproducingKernelOf_rkhsScalarKernel`.
- Appendix 5.1, Proposition 5.1 (`submitted2.tex`, Section 5.1):
  - Clause (i): `reproducingKernel_unique`, `IsReproducingKernelOf.eq_rkhsScalarKernel`.
  - Clause (ii): `IsReproducingKernelOf.symm`, `rkhsScalarKernel_symm`.
  - Clause (iii): `IsReproducingKernelOf.quadForm_nonneg`, `IsReproducingKernelOf.posSemidef`,
    `rkhsScalarKernel_quadForm_eq_norm_sq`, `rkhsScalarKernel_quadForm_nonneg`,
    `posSemidef_rkhsScalarKernel`.
  - Clause (iv): `IsReproducingKernelOf.inner_sections`, `inner_rkhsKernelSection`.
- Appendix 5.1, Theorem 5.1 (`submitted2.tex`, Section 5.1):
  `mooreAronszajn_exists_rkhs`, `boundedEvalCLM`, `rkhsOfBoundedEval`,
  `rkhsOfReproducingKernel`, `riesz_exists_reproducingKernel_of_eval_bounded`.
- Appendix 5.1, Theorem 5.2 (`submitted2.tex`, Section 5.1):
  `exists_featureMap_of_posSemidef`, `posSemidef_iff_exists_featureMap`.
-/

namespace Papers.arxiv_2111_13037

open Matrix ContinuousLinearMap InnerProductSpace Submodule
open scoped InnerProductSpace Matrix

public section

/-! ### Reproducing Kernel Predicate and Fundamental Properties -/

section ReproducingKernelDefinition

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bundled predicate stating that $K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ is a
reproducing kernel of a real inner-product space of functions $\mathcal{H}$ on $\mathcal{X}$
realized via `coeFn : H → X → ℝ`: there exists a family of sections
$k : \mathcal{X} \to \mathcal{H}$ such that (i) $k_x(y) = K(x, y)$ for all $x, y \in \mathcal{X}$,
(ii) $\overline{\mathrm{span}\{k_x \mid x \in \mathcal{X}\}} = \mathcal{H}$, and
(iii) $f(x) = \langle f, k_x \rangle_{\mathcal{H}}$ for all $f \in \mathcal{H}$ and
$x \in \mathcal{X}$. -/
def IsReproducingKernelOf (coeFn : H → X → ℝ) (K : X → X → ℝ) : Prop :=
  ∃ k : X → H,
    (∀ x y : X, coeFn (k x) y = K x y) ∧
    (Submodule.span ℝ (Set.range k)).topologicalClosure = ⊤ ∧
    (∀ f : H, ∀ x : X, coeFn f x = ⟪f, k x⟫_ℝ)

/-- Explicit formula for `IsReproducingKernelOf`. -/
theorem isReproducingKernelOf_def (coeFn : H → X → ℝ) (K : X → X → ℝ) :
    IsReproducingKernelOf coeFn K =
      ∃ k : X → H,
        (∀ x y : X, coeFn (k x) y = K x y) ∧
        (Submodule.span ℝ (Set.range k)).topologicalClosure = ⊤ ∧
        (∀ f : H, ∀ x : X, coeFn f x = ⟪f, k x⟫_ℝ) := by
  rfl

/-- Characterization of `IsReproducingKernelOf` in terms of a section family
$k : \mathcal{X} \to \mathcal{H}$. -/
@[simp, grind =]
theorem isReproducingKernelOf_iff (coeFn : H → X → ℝ) (K : X → X → ℝ) :
    IsReproducingKernelOf coeFn K ↔
      ∃ k : X → H,
        (∀ x y : X, coeFn (k x) y = K x y) ∧
        (Submodule.span ℝ (Set.range k)).topologicalClosure = ⊤ ∧
        (∀ f : H, ∀ x : X, coeFn f x = ⟪f, k x⟫_ℝ) := by
  rfl

/-- Any two section families $k_1, k_2 : \mathcal{X} \to \mathcal{H}$ satisfying the reproducing
property $f(x) = \langle f, k_i(x) \rangle_{\mathcal{H}}$ for all $f \in \mathcal{H}$ and
$x \in \mathcal{X}$ coincide pointwise. -/
theorem section_eq_of_reproducing {coeFn : H → X → ℝ} {k₁ k₂ : X → H}
    (hk₁ : ∀ f : H, ∀ x : X, coeFn f x = ⟪f, k₁ x⟫_ℝ)
    (hk₂ : ∀ f : H, ∀ x : X, coeFn f x = ⟪f, k₂ x⟫_ℝ) (x : X) :
    k₁ x = k₂ x := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [← hk₁ f x, ← hk₂ f x]

/-- **Uniqueness of the reproducing kernel.** If $K_1$ and $K_2$ are both reproducing kernels of
$\mathcal{H}$ with respect to `coeFn`, then $K_1 = K_2$. -/
theorem reproducingKernel_unique {coeFn : H → X → ℝ} {K₁ K₂ : X → X → ℝ}
    (h₁ : IsReproducingKernelOf coeFn K₁) (h₂ : IsReproducingKernelOf coeFn K₂) :
    K₁ = K₂ := by
  rcases h₁ with ⟨k₁, hk₁_eval, _, hk₁_rep⟩
  rcases h₂ with ⟨k₂, hk₂_eval, _, hk₂_rep⟩
  ext x y
  rw [← hk₁_eval x y, section_eq_of_reproducing hk₁_rep hk₂_rep x, hk₂_eval x y]

/-- **Inner product of kernel sections.** For any reproducing kernel $K$ of $\mathcal{H}$ and any
section family $k : \mathcal{X} \to \mathcal{H}$ satisfying the reproducing identity
$f(x) = \langle f, k_x \rangle_{\mathcal{H}}$, we have
$\langle k_x, k_y \rangle_{\mathcal{H}} = K(x, y)$ for all $x, y \in \mathcal{X}$. -/
theorem IsReproducingKernelOf.inner_sections {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) {k : X → H}
    (hk_rep : ∀ f : H, ∀ x : X, coeFn f x = ⟪f, k x⟫_ℝ) (x y : X) :
    ⟪k x, k y⟫_ℝ = K x y := by
  rcases hK with ⟨k', hk'_eval, _, hk'_rep⟩
  rw [← hk_rep (k x) y, section_eq_of_reproducing hk_rep hk'_rep x, hk'_eval x y]

/-- **Symmetry of a reproducing kernel.** For any reproducing kernel $K$ of $\mathcal{H}$,
$K(x, y) = K(y, x)$ for all $x, y \in \mathcal{X}$. -/
theorem IsReproducingKernelOf.symm {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) (x y : X) :
    K x y = K y x := by
  rcases hK with ⟨k, hk_eval, _, hk_rep⟩
  have hinner (a b : X) : ⟪k a, k b⟫_ℝ = K a b := by
    rw [← hk_rep (k a) b, hk_eval a b]
  rw [← hinner x y, real_inner_comm, hinner y x]

/-- **Diagonal nonnegativity of a reproducing kernel.** For any reproducing kernel $K$ of
$\mathcal{H}$, $0 \le K(x, x)$ for all $x \in \mathcal{X}$. -/
theorem IsReproducingKernelOf.self_nonneg {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) (x : X) :
    0 ≤ K x x := by
  rcases hK with ⟨k, hk_eval, _, hk_rep⟩
  have hsq : K x x = ‖k x‖ ^ 2 := by
    rw [← hk_eval x x, hk_rep (k x) x, real_inner_self_eq_norm_sq]
  rw [hsq]
  positivity

/-- **Positive semidefiniteness of finite quadratic forms.** For any reproducing kernel $K$ of
$\mathcal{H}$, any $q \in \mathbb{N}$, weights $\beta : \mathrm{Fin}\, q \to \mathbb{R}$, and
points $x : \mathrm{Fin}\, q \to \mathcal{X}$,
$\sum_{i,j=1}^q \beta_i \beta_j K(x_i, x_j) \ge 0$. -/
theorem IsReproducingKernelOf.quadForm_nonneg {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) {q : ℕ} (β : Fin q → ℝ) (x : Fin q → X) :
    0 ≤ ∑ i : Fin q, ∑ j : Fin q, β i * β j * K (x i) (x j) := by
  rcases hK with ⟨k, hk_eval, _, hk_rep⟩
  have hsq :
      (∑ i : Fin q, ∑ j : Fin q, β i * β j * K (x i) (x j)) =
        ‖∑ i : Fin q, β i • k (x i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← hk_rep (k (x i)) (x j),
      hk_eval (x i) (x j), mul_assoc]
  rw [hsq]
  positivity

/-- **Positive semidefiniteness of a reproducing kernel.** Every reproducing kernel $K$ of
$\mathcal{H}$ is positive semidefinite as a kernel indexed by $\mathcal{X}$. -/
theorem IsReproducingKernelOf.posSemidef {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) :
    Matrix.PosSemidef K := by
  rcases hK with ⟨k, hk_eval, _, hk_rep⟩
  have hgram : K = Matrix.gram ℝ k := by
    ext x y
    change K x y = ⟪k x, k y⟫_ℝ
    rw [← hk_rep (k x) y, hk_eval x y]
  rw [hgram]
  exact TauCeti.posSemidef_gram ℝ k

/-- **Pointwise evaluation bound from a reproducing kernel.** If $K$ is a reproducing kernel of
$\mathcal{H}$, then $|f(x)| \le \sqrt{K(x, x)} \|f\|_{\mathcal{H}}$ for every $f \in \mathcal{H}$
and $x \in \mathcal{X}$. -/
theorem IsReproducingKernelOf.abs_eval_le {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) (f : H) (x : X) :
    |coeFn f x| ≤ Real.sqrt (K x x) * ‖f‖ := by
  rcases hK with ⟨k, hk_eval, _, hk_rep⟩
  have hnorm : ‖k x‖ = Real.sqrt (K x x) := by
    have hsq : K x x = ‖k x‖ ^ 2 := by
      rw [← hk_eval x x, hk_rep (k x) x, real_inner_self_eq_norm_sq]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hk_rep f x, ← hnorm, mul_comm]
  exact abs_real_inner_le_norm f (k x)

/-- Every inner-product space of functions admitting a reproducing kernel has bounded point
evaluations with a strictly positive constant $\kappa_x > 0$ at each $x \in \mathcal{X}$. -/
theorem IsReproducingKernelOf.exists_eval_bound {coeFn : H → X → ℝ} {K : X → X → ℝ}
    (hK : IsReproducingKernelOf coeFn K) (x : X) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖ := by
  refine ⟨Real.sqrt (K x x) + 1, by positivity, fun f ↦ ?_⟩
  have hle : |coeFn f x| ≤ Real.sqrt (K x x) * ‖f‖ := hK.abs_eval_le f x
  have hnonneg : 0 ≤ ‖f‖ := norm_nonneg f
  nlinarith

end ReproducingKernelDefinition

/-! ### Canonical `RKHS` Interface -/

section RKHSInterface

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- The scalar reproducing kernel $K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ of a real
scalar reproducing kernel Hilbert space `H` on `X`, defined by $K(x, y) = K_x(y)$ where
$K_x = \mathrm{kerFun}(x)(1) \in \mathcal{H}$. -/
noncomputable def rkhsScalarKernel (x y : X) : ℝ :=
  RKHS.kernel H y x 1

/-- Explicit formula for `rkhsScalarKernel`. -/
theorem rkhsScalarKernel_def (x y : X) :
    rkhsScalarKernel H x y = RKHS.kernel H y x 1 := by
  rfl

/-- The canonical kernel section $K_x := K(x, \cdot) \in \mathcal{H}$ of a real scalar reproducing
kernel Hilbert space `H` at $x \in \mathcal{X}$. -/
noncomputable def rkhsKernelSection (x : X) : H :=
  RKHS.kerFun H x 1

/-- Explicit formula for `rkhsKernelSection`. -/
theorem rkhsKernelSection_def (x : X) :
    rkhsKernelSection H x = RKHS.kerFun H x 1 := by
  rfl

/-- Evaluating the kernel section $K_x \in \mathcal{H}$ at $y \in \mathcal{X}$ recovers the scalar
kernel value $K(x, y)$. -/
@[simp, grind =]
theorem rkhsKernelSection_apply (x y : X) :
    rkhsKernelSection H x y = rkhsScalarKernel H x y := by
  simp [rkhsKernelSection, rkhsScalarKernel]

/-- **Reproducing property (right inner product form).** For every function $f \in \mathcal{H}$ and
point $x \in \mathcal{X}$, $f(x) = \langle f, K_x \rangle_{\mathcal{H}}$. -/
theorem rkhs_reproducing (f : H) (x : X) :
    f x = ⟪f, rkhsKernelSection H x⟫_ℝ := by
  rw [rkhsKernelSection, RKHS.inner_kerFun]
  simp

/-- Taking the inner product of $f \in \mathcal{H}$ with the kernel section $K_x$ on the right
evaluates $f$ at $x$. -/
@[simp, grind =]
theorem inner_rkhsKernelSection_right (f : H) (x : X) :
    ⟪f, rkhsKernelSection H x⟫_ℝ = f x :=
  (rkhs_reproducing H f x).symm

/-- Taking the inner product of the kernel section $K_x$ with $f \in \mathcal{H}$ on the left
evaluates $f$ at $x$. -/
@[simp, grind =]
theorem inner_rkhsKernelSection_left (x : X) (f : H) :
    ⟪rkhsKernelSection H x, f⟫_ℝ = f x := by
  rw [real_inner_comm, inner_rkhsKernelSection_right]

/-- The linear span of the kernel sections $\{K_x \mid x \in \mathcal{X}\}$ is dense in the
reproducing kernel Hilbert space $\mathcal{H}$:
$\overline{\mathrm{span}\{K_x \mid x \in \mathcal{X}\}} = \mathcal{H}$. -/
theorem rkhs_span_dense :
    (Submodule.span ℝ (Set.range (rkhsKernelSection H))).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span ℝ {RKHS.kerFun H x v | (x : X) (v : ℝ)} =
        Submodule.span ℝ (Set.range (rkhsKernelSection H)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, v, rfl⟩
      have hv : RKHS.kerFun H x v = v • rkhsKernelSection H x := by
        rw [rkhsKernelSection, ← map_smul, smul_eq_mul, mul_one]
      rw [hv]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, 1, rfl⟩
  simpa only [hspan] using RKHS.kerFun_dense H

/-- The canonical scalar kernel `rkhsScalarKernel H` satisfies `IsReproducingKernelOf` for the
canonical function coercion of `H`. -/
theorem isReproducingKernelOf_rkhsScalarKernel :
    IsReproducingKernelOf (fun (f : H) x ↦ f x) (rkhsScalarKernel H) :=
  ⟨rkhsKernelSection H, rkhsKernelSection_apply H, rkhs_span_dense H, rkhs_reproducing H⟩

/-- **Inner product of kernel sections.** For any $x, y \in \mathcal{X}$,
$\langle K(x, \cdot), K(y, \cdot) \rangle_{\mathcal{H}} = K(x, y)$. -/
@[grind =]
theorem inner_rkhsKernelSection (x y : X) :
    ⟪rkhsKernelSection H x, rkhsKernelSection H y⟫_ℝ = rkhsScalarKernel H x y := by
  rw [inner_rkhsKernelSection_right, rkhsKernelSection_apply]

/-- **Symmetry of the reproducing kernel.** For all $x, y \in \mathcal{X}$,
$K(x, y) = K(y, x)$. -/
theorem rkhsScalarKernel_symm (x y : X) :
    rkhsScalarKernel H x y = rkhsScalarKernel H y x :=
  (isReproducingKernelOf_rkhsScalarKernel H).symm x y

/-- Due to kernel symmetry, `rkhsScalarKernel H x y` agrees with `RKHS.kernel H x y 1`. -/
theorem rkhsScalarKernel_eq_kernel_one (x y : X) :
    rkhsScalarKernel H x y = RKHS.kernel H x y 1 := by
  rw [rkhsScalarKernel_symm, rkhsScalarKernel]

/-- The diagonal value $K(x, x)$ of the reproducing kernel equals the squared norm $\|K_x\|^2$ of
the kernel section at $x$. -/
theorem rkhsScalarKernel_self_eq_norm_sq (x : X) :
    rkhsScalarKernel H x x = ‖rkhsKernelSection H x‖ ^ 2 := by
  rw [← inner_rkhsKernelSection, real_inner_self_eq_norm_sq]

/-- The diagonal value $K(x, x)$ of the reproducing kernel is always nonnegative. -/
theorem rkhsScalarKernel_self_nonneg (x : X) :
    0 ≤ rkhsScalarKernel H x x :=
  (isReproducingKernelOf_rkhsScalarKernel H).self_nonneg x

/-- The quadratic form $\sum_{i,j=1}^q \beta_i \beta_j K(x_i, x_j)$ of a reproducing kernel equals
the squared $\mathcal{H}$-norm $\|\sum_{i=1}^q \beta_i K_{x_i}\|_{\mathcal{H}}^2$. -/
theorem rkhsScalarKernel_quadForm_eq_norm_sq {q : ℕ} (β : Fin q → ℝ) (x : Fin q → X) :
    (∑ i : Fin q, ∑ j : Fin q, β i * β j * rkhsScalarKernel H (x i) (x j)) =
      ‖∑ i : Fin q, β i • rkhsKernelSection H (x i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_rkhsKernelSection, mul_assoc]

/-- **Positive semidefiniteness of finite quadratic forms.** For any $q \in \mathbb{N}$, weights
$\beta : \mathrm{Fin}\, q \to \mathbb{R}$, and points $x : \mathrm{Fin}\, q \to \mathcal{X}$,
$\sum_{i,j=1}^q \beta_i \beta_j K(x_i, x_j) \ge 0$. -/
theorem rkhsScalarKernel_quadForm_nonneg {q : ℕ} (β : Fin q → ℝ) (x : Fin q → X) :
    0 ≤ ∑ i : Fin q, ∑ j : Fin q, β i * β j * rkhsScalarKernel H (x i) (x j) :=
  (isReproducingKernelOf_rkhsScalarKernel H).quadForm_nonneg β x

/-- **Positive semidefiniteness of the reproducing kernel.** The scalar kernel `rkhsScalarKernel H`
is positive semidefinite as a kernel indexed by $\mathcal{X}$. -/
theorem posSemidef_rkhsScalarKernel :
    Matrix.PosSemidef (rkhsScalarKernel H) :=
  (isReproducingKernelOf_rkhsScalarKernel H).posSemidef

variable {H}

/-- Any section family $k : \mathcal{X} \to \mathcal{H}$ satisfying the reproducing property
$f(x) = \langle f, k_x \rangle_{\mathcal{H}}$ coincides with `rkhsKernelSection H`. -/
theorem eq_rkhsKernelSection_of_reproducing {k : X → H}
    (hk : ∀ f : H, ∀ x : X, f x = ⟪f, k x⟫_ℝ) (x : X) :
    k x = rkhsKernelSection H x :=
  section_eq_of_reproducing hk (rkhs_reproducing H) x

/-- **Uniqueness comparison with the canonical `RKHS` kernel.** Any kernel $K$ satisfying
`IsReproducingKernelOf` for the function coercion of `H` is equal to `rkhsScalarKernel H`. -/
theorem IsReproducingKernelOf.eq_rkhsScalarKernel {K : X → X → ℝ}
    (hK : IsReproducingKernelOf (fun (f : H) x ↦ f x) K) :
    K = rkhsScalarKernel H :=
  reproducingKernel_unique hK (isReproducingKernelOf_rkhsScalarKernel H)

end RKHSInterface

/-! ### Moore--Aronszajn, Riesz Point-Evaluation, and Feature-Map Theorems -/

section MooreAronszajnAndFeatureMap

universe u

variable {X : Type u}

/-- Evaluating the scalar reproducing kernel of `hK.KolmogorovSpace` (with its canonical
`RKHS` structure `hK.rkhs`) at $(x, y)$ recovers $K(x, y)$. -/
theorem rkhsScalarKernel_kolmogorovSpace_apply {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x y : X) :
    let : RKHS ℝ hK.KolmogorovSpace X ℝ := hK.rkhs
    rkhsScalarKernel hK.KolmogorovSpace x y = K x y := by
  intro
  have hsymm : K y x = K x y := by
    simpa using hK.isHermitian.apply x y
  rw [rkhsScalarKernel_def, hK.rkhs_kernel_one, hsymm]

/-- The scalar reproducing kernel of `hK.KolmogorovSpace` (equipped with `hK.rkhs`) is equal
to $K$. -/
theorem rkhsScalarKernel_kolmogorovSpace {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    let : RKHS ℝ hK.KolmogorovSpace X ℝ := hK.rkhs
    rkhsScalarKernel hK.KolmogorovSpace = K := by
  intro
  ext x y
  exact rkhsScalarKernel_kolmogorovSpace_apply hK x y

/-- The positive-semidefinite kernel $K$ satisfies `IsReproducingKernelOf` on its canonical
Kolmogorov/Moore--Aronszajn Hilbert space `hK.KolmogorovSpace` equipped with `hK.rkhs`. -/
theorem isReproducingKernelOf_kolmogorovSpace {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    let : RKHS ℝ hK.KolmogorovSpace X ℝ := hK.rkhs
    IsReproducingKernelOf (fun (f : hK.KolmogorovSpace) x ↦ f x) K := by
  intro
  have h := isReproducingKernelOf_rkhsScalarKernel hK.KolmogorovSpace
  rwa [rkhsScalarKernel_kolmogorovSpace hK] at h

/-- **Moore--Aronszajn theorem (existence of an RKHS for a positive-semidefinite kernel).**
For every symmetric positive-semidefinite kernel $K : \mathcal{X} \times \mathcal{X} \to
\mathbb{R}$, the Hilbert space $\mathcal{H} = \mathrm{KolmogorovSpace}(h_K)$ equipped with its
canonical `RKHS` structure `hK.rkhs` admits $K$ as its reproducing kernel. -/
theorem mooreAronszajn_exists_rkhs {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    let : RKHS ℝ hK.KolmogorovSpace X ℝ := hK.rkhs
    rkhsScalarKernel hK.KolmogorovSpace = K ∧
      IsReproducingKernelOf (fun (f : hK.KolmogorovSpace) x ↦ f x) K := by
  intro
  exact ⟨rkhsScalarKernel_kolmogorovSpace hK, isReproducingKernelOf_kolmogorovSpace hK⟩

/-- Continuous point-evaluation functional $f \mapsto f(x)$ constructed from a linear embedding
`coeFn : H →ₗ[ℝ] (X → ℝ)` satisfying pointwise evaluation bounds
$\forall x \in \mathcal{X},\, \exists \kappa_x > 0,\, \forall f \in \mathcal{H},\,
|f(x)| \le \kappa_x \|f\|_{\mathcal{H}}$. -/
noncomputable def boundedEvalCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ))
    (h_bdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) (x : X) :
    H →L[ℝ] ℝ :=
  ((LinearMap.proj x).comp coeFn).mkContinuous (h_bdd x).choose fun f ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Real.norm_eq_abs] using
      (h_bdd x).choose_spec.2 f

/-- Explicit formula for `boundedEvalCLM`. -/
theorem boundedEvalCLM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ))
    (h_bdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) (x : X) :
    boundedEvalCLM coeFn h_bdd x =
      ((LinearMap.proj x).comp coeFn).mkContinuous (h_bdd x).choose fun f ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Real.norm_eq_abs] using
          (h_bdd x).choose_spec.2 f := by
  rfl

/-- Applying `boundedEvalCLM` at $x$ evaluates `coeFn f x`. -/
@[simp, grind =]
theorem boundedEvalCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ))
    (h_bdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) (x : X) (f : H) :
    boundedEvalCLM coeFn h_bdd x f = coeFn f x := by
  simp [boundedEvalCLM]

/-- `RKHS ℝ H X ℝ` structure induced on a Hilbert space of functions `coeFn : H →ₗ[ℝ] (X → ℝ)`
whose point-evaluation functionals are bounded at every $x \in \mathcal{X}$. -/
@[implicit_reducible]
noncomputable def rkhsOfBoundedEval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (h_inj : Function.Injective coeFn)
    (h_bdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) :
    RKHS ℝ H X ℝ where
  coeCLM := ContinuousLinearMap.pi (boundedEvalCLM coeFn h_bdd)
  coeCLM_injective := by
    have hcoe : (ContinuousLinearMap.pi (boundedEvalCLM coeFn h_bdd) : H → X → ℝ) = coeFn := by
      ext f x
      simp [boundedEvalCLM]
    rw [hcoe]
    exact h_inj

/-- Applying `coeCLM` of `rkhsOfBoundedEval` evaluates `coeFn`. -/
theorem rkhsOfBoundedEval_coeCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (h_inj : Function.Injective coeFn)
    (h_bdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) (f : H) (x : X) :
    (rkhsOfBoundedEval coeFn h_inj h_bdd).coeCLM f x = coeFn f x := by
  change (ContinuousLinearMap.pi (boundedEvalCLM coeFn h_bdd)) f x = coeFn f x
  simp

/-- Any inner-product space of functions embedded injectively via `coeFn : H →ₗ[ℝ] (X → ℝ)` and
admitting a reproducing kernel `K` carries the canonical `RKHS ℝ H X ℝ` structure whose evaluation
map agrees with `coeFn`. -/
@[implicit_reducible]
noncomputable def rkhsOfReproducingKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (coeFn : H →ₗ[ℝ] (X → ℝ)) (h_inj : Function.Injective coeFn)
    {K : X → X → ℝ} (hK : IsReproducingKernelOf (fun f x ↦ coeFn f x) K) :
    RKHS ℝ H X ℝ :=
  rkhsOfBoundedEval coeFn h_inj hK.exists_eval_bound

/-- Applying `coeCLM` of `rkhsOfReproducingKernel` evaluates `coeFn`. -/
theorem rkhsOfReproducingKernel_coeCLM_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (coeFn : H →ₗ[ℝ] (X → ℝ)) (h_inj : Function.Injective coeFn)
    {K : X → X → ℝ} (hK : IsReproducingKernelOf (fun f x ↦ coeFn f x) K) (f : H) (x : X) :
    (rkhsOfReproducingKernel coeFn h_inj hK).coeCLM f x = coeFn f x :=
  rkhsOfBoundedEval_coeCLM_apply coeFn h_inj hK.exists_eval_bound f x

/-- **Riesz point-evaluation characterization of reproducing kernel Hilbert spaces.**
Let $\mathcal{H}$ be a real Hilbert space of functions on $\mathcal{X}$ (given by an injective
linear map `coeFn : H →ₗ[ℝ] (X → ℝ)`) such that for every $x \in \mathcal{X}$ there exists
$\kappa_x > 0$ satisfying $|f(x)| \le \kappa_x \|f\|_{\mathcal{H}}$ for all $f \in \mathcal{H}$.
Then $\mathcal{H}$ admits a positive-semidefinite reproducing kernel
$K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ satisfying `IsReproducingKernelOf`. -/
theorem riesz_exists_reproducingKernel_of_eval_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (h_inj : Function.Injective coeFn)
    (h_bdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) :
    ∃ K : X → X → ℝ,
      IsReproducingKernelOf (fun f x ↦ coeFn f x) K ∧ Matrix.PosSemidef K := by
  let _ : RKHS ℝ H X ℝ := rkhsOfBoundedEval coeFn h_inj h_bdd
  have hcoe : (fun (f : H) x ↦ f x) = (fun f x ↦ coeFn f x) := by
    ext f x
    exact rkhsOfBoundedEval_coeCLM_apply coeFn h_inj h_bdd f x
  refine ⟨rkhsScalarKernel H, ?_, posSemidef_rkhsScalarKernel H⟩
  rw [← hcoe]
  exact isReproducingKernelOf_rkhsScalarKernel H

/-- **Feature-map realization of a positive-semidefinite kernel.** For any positive-semidefinite
kernel $K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$, the canonical Kolmogorov feature map
$\Phi = \mathrm{kolmogorovFeature}(h_K) : \mathcal{X} \to \mathrm{KolmogorovSpace}(h_K)$ into the
complete real Hilbert space $\mathcal{F} = \mathrm{KolmogorovSpace}(h_K)$ satisfies
$K(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{F}}$ for all $x, y \in \mathcal{X}$. -/
theorem exists_featureMap_of_posSemidef {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    ∃ (Φ : X → Matrix.PosSemidef.KolmogorovSpace hK),
      ∀ x y : X, K x y = ⟪Φ x, Φ y⟫_ℝ :=
  ⟨hK.kolmogorovFeature, fun x y ↦ (hK.inner_kolmogorovFeature x y).symm⟩

/-- **Feature-map characterization of positive-semidefinite kernels.** A kernel
$K : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ is positive semidefinite if and only if there
exist a complete real Hilbert space $\mathcal{F}$ and a feature map
$\Phi : \mathcal{X} \to \mathcal{F}$ such that
$K(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{F}}$ for all $x, y \in \mathcal{X}$. -/
theorem posSemidef_iff_exists_featureMap {K : X → X → ℝ} :
    Matrix.PosSemidef K ↔
      ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : CompleteSpace F)
        (Φ : X → F), ∀ x y : X, K x y = ⟪Φ x, Φ y⟫_ℝ := by
  constructor
  · intro hK
    exact ⟨Matrix.PosSemidef.KolmogorovSpace hK, inferInstance, inferInstance, inferInstance,
      hK.kolmogorovFeature, fun x y ↦ (hK.inner_kolmogorovFeature x y).symm⟩
  · rintro ⟨F, _, _, _, Φ, hΦ⟩
    have hgram : K = Matrix.gram ℝ Φ := by
      ext x y
      exact hΦ x y
    rw [hgram]
    exact TauCeti.posSemidef_gram ℝ Φ

end MooreAronszajnAndFeatureMap

end

end Papers.arxiv_2111_13037
