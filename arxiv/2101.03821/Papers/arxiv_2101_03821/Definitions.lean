module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii Novitskii, Alexander Gasnikov,
   "Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
   Bandit", arXiv:2101.03821v2, https://arxiv.org/abs/2101.03821. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.PolyakTsybakovKernel
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Definitions, Problem Setup, and Oracle Assumptions (`arXiv:2101.03821v2`)

Formalizes the definitions, problem formulation, adversarial noise model, higher-order Hölder
smoothness class, smoothing kernel properties, and zero-order stochastic projected gradient
algorithm from Sections 1–2 of Vasilii Novitskii and Alexander Gasnikov,
*Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
Bandit* (`arXiv:2101.03821v2`, 2021).

Reuses `GameTheory.hilbertProjection` (`PaperLib.Optimization.GameTheory.VariationalInequality`)
for Euclidean projections onto closed convex sets and `Metric.cthickening`
(`Mathlib.Topology.MetricSpace.Thickening`) for closed Euclidean neighborhoods `U_r(Q)`.

## Main declarations

* **Higher-order Hölder smoothness (`\mathcal{F}_\beta(L)`) and regularization**:
  `Papers.arxiv_2101_03821.taylorRemainderAt`,
  `Papers.arxiv_2101_03821.IsHigherOrderHolderSmoothOn`,
  `Papers.arxiv_2101_03821.regularizedObj`,
  `Papers.arxiv_2101_03821.strongConvexOn_regularizedObj`,
  `Papers.arxiv_2101_03821.isHigherOrderHolderSmoothOn_regularizedObj_of_contDiffOn`,
  `Papers.arxiv_2101_03821.isHigherOrderHolderSmoothOn_regularizedObj`.
* **Admissible smoothing kernels (`K : ℝ → ℝ`)**:
  `Papers.arxiv_2101_03821.IsPolyakTsybakovKernel`,
  `Papers.arxiv_2101_03821.isPolyakTsybakovKernel_polyakTsybakovKernel`.
* **Algorithm 1 and adversarial noise assumptions**:
  `Papers.arxiv_2101_03821.gradientEstimator`,
  `Papers.arxiv_2101_03821.algorithm1Iterate`,
  `Papers.arxiv_2101_03821.averagedIterate`,
  `Papers.arxiv_2101_03821.AdversarialNoiseAssumptions`.

## Source correspondence

* `main.tex` (`arXiv:2101.03821v2`):
  - Algorithm 1 (lines 214–233): `gradientEstimator`, `algorithm1Iterate`, `averagedIterate`.
  - Section 2.1–2.2 (lines 297–315): `GameTheory.hilbertProjection`, `Metric.cthickening`.
  - Assumption 1 (lines 320–326): `AdversarialNoiseAssumptions`.
  - Section 2.4, eq. (1) (lines 332–339): `taylorRemainderAt`, `IsHigherOrderHolderSmoothOn`.
  - Section 2.5, eqs. (2)–(5) (lines 349–395): `IsPolyakTsybakovKernel`,
    `isPolyakTsybakovKernel_polyakTsybakovKernel`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped InnerProductSpace

namespace Papers.arxiv_2101_03821

/-! ### 1. Higher-Order Hölder Smoothness and Quadratic Regularization -/

section TaylorRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Degree-`l` Taylor remainder `f(x + h) - ∑_{j=0}^l (1 / j!) D^j f(x)[h, ..., h]`. -/
@[expose] noncomputable def taylorRemainderAt (f : E → ℝ) (l : ℕ) (x h : E) : ℝ :=
  f (x + h) - ∑ j ∈ Finset.range (l + 1),
    (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ h)

/-- Definitional expansion of `taylorRemainderAt`. -/
theorem taylorRemainderAt_def (f : E → ℝ) (l : ℕ) (x h : E) :
    taylorRemainderAt f l x h =
      f (x + h) - ∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ h) := rfl

/-- Higher-order Hölder smoothness class `\mathcal{F}_\beta(L)` on a domain `U ⊆ E`:
`f` is `C^l` on `U` for `l = ⌈β⌉₊ - 1`, and its degree-`l` Taylor remainder satisfies
`|f(z) - T_l f(x; z - x)| ≤ L * ‖z - x‖ ^ β` for all `x, z ∈ U`. -/
@[expose] def IsHigherOrderHolderSmoothOn (U : Set E) (β L : ℝ) (f : E → ℝ) : Prop :=
  let l := ⌈β⌉₊ - 1
  ContDiffOn ℝ l f U ∧
    ∀ x ∈ U, ∀ z ∈ U,
      |f z - ∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ z - x)| ≤
        L * ‖z - x‖ ^ β

/-- Definitional characterization of `IsHigherOrderHolderSmoothOn`. -/
theorem isHigherOrderHolderSmoothOn_iff {U : Set E} {β L : ℝ} {f : E → ℝ} :
    IsHigherOrderHolderSmoothOn U β L f ↔
      ContDiffOn ℝ (⌈β⌉₊ - 1) f U ∧
        ∀ x ∈ U, ∀ z ∈ U,
          |f z - ∑ j ∈ Finset.range (⌈β⌉₊ - 1 + 1),
            (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ z - x)| ≤
            L * ‖z - x‖ ^ β := Iff.rfl

/-- Taylor remainder bound along `x + h` for `f ∈ \mathcal{F}_\beta(L)` when `x, x + h ∈ U`. -/
theorem abs_taylorRemainderAt_le {U : Set E} {β L : ℝ} {f : E → ℝ}
    (hf : IsHigherOrderHolderSmoothOn U β L f) {x h : E} (hx : x ∈ U) (hxh : x + h ∈ U) :
    |taylorRemainderAt f (⌈β⌉₊ - 1) x h| ≤ L * ‖h‖ ^ β := by
  have h := hf.2 x hx (x + h) hxh
  simpa [taylorRemainderAt_def, add_sub_cancel_left] using h

end TaylorRemainder

section DirectionalTaylorAndRegularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Directional expansion of `f(x + t • e)` into value, first gradient term, higher-order
polynomial terms `2 ≤ j ≤ l`, and degree-`l` Taylor remainder. -/
theorem apply_add_smul_eq_taylor {f : E → ℝ} {l : ℕ} (hl : 1 ≤ l) (x e : E) (t : ℝ) :
    f (x + t • e) =
      f x + t * ⟪gradient f x, e⟫_ℝ +
        (∑ j ∈ Finset.Icc 2 l,
          (t ^ j / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ e)) +
        taylorRemainderAt f l x (t • e) := by
  have hsplit : Finset.range (l + 1) = insert 0 (insert 1 (Finset.Icc 2 l)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 l) := by simp
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 l := by simp
  have hterm0 : (1 / ((0 : ℕ).factorial : ℝ)) *
      iteratedFDeriv ℝ 0 f x (fun _ : Fin 0 ↦ t • e) = f x := by
    simp [iteratedFDeriv_zero_apply]
  have hterm1 : (1 / ((1 : ℕ).factorial : ℝ)) *
      iteratedFDeriv ℝ 1 f x (fun _ : Fin 1 ↦ t • e) = t * ⟪gradient f x, e⟫_ℝ := by
    rw [Nat.factorial_one, Nat.cast_one, div_one, one_mul, iteratedFDeriv_one_apply]
    have hgrad : fderiv ℝ f x (t • e) = ⟪gradient f x, t • e⟫_ℝ := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad, inner_smul_right]
  have htermj : ∀ j ∈ Finset.Icc 2 l,
      (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ t • e) =
        (t ^ j / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ e) := by
    intro j _
    have hsmul : iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ t • e) =
        t ^ j • iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ e) := by
      simpa using (iteratedFDeriv ℝ j f x).map_smul_univ (fun _ : Fin j ↦ t) (fun _ : Fin j ↦ e)
    rw [hsmul, smul_eq_mul]
    ring
  rw [taylorRemainderAt_def, hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not,
    hterm0, hterm1, Finset.sum_congr rfl htermj]
  ring

end DirectionalTaylorAndRegularization

section Regularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regularized objective `f_\gamma(x) = f(x) + (\gamma / 2) * ‖x - x₀‖ ^ 2` used in Theorem 2. -/
@[expose] noncomputable def regularizedObj (f : E → ℝ) (γ : ℝ) (x₀ x : E) : ℝ :=
  f x + (γ / 2) * ‖x - x₀‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Definitional formula for `regularizedObj`. -/
@[simp, grind =]
theorem regularizedObj_apply (f : E → ℝ) (γ : ℝ) (x₀ x : E) :
    regularizedObj f γ x₀ x = f x + (γ / 2) * ‖x - x₀‖ ^ 2 := by
  unfold regularizedObj; rfl

private lemma norm_sub_convex_comb_sq (x y x₀ : E) {a b : ℝ} (hab : a + b = 1) :
    ‖(a • x + b • y) - x₀‖ ^ 2 =
      a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have hdecomp : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdiff : (x - x₀) - (y - x₀) = x - y := by abel
  rw [hdecomp, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  have hxy : ‖x - y‖ ^ 2 = ‖x - x₀‖ ^ 2 - 2 * ⟪x - x₀, y - x₀⟫_ℝ + ‖y - x₀‖ ^ 2 := by
    rw [← hdiff, norm_sub_sq_real]
  calc a ^ 2 * ‖x - x₀‖ ^ 2 + 2 * (a * (b * ⟪x - x₀, y - x₀⟫_ℝ)) + b ^ 2 * ‖y - x₀‖ ^ 2
      = a * (a + b) * ‖x - x₀‖ ^ 2 + b * (a + b) * ‖y - x₀‖ ^ 2 -
          a * b * (‖x - x₀‖ ^ 2 - 2 * ⟪x - x₀, y - x₀⟫_ℝ + ‖y - x₀‖ ^ 2) := by ring
    _ = a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
        rw [hab, mul_one, mul_one, ← hxy]

/-- Adding `(\gamma / 2) * ‖x - x₀‖ ^ 2` (`0 ≤ \gamma`) to a convex function `f` on a convex set
`Q` produces a `\gamma`-strongly convex function on `Q`. -/
theorem strongConvexOn_regularizedObj {Q : Set E} (hQ : Convex ℝ Q) {f : E → ℝ}
    (hf : ConvexOn ℝ Q f) {γ : ℝ} (hγ : 0 ≤ γ) (x₀ : E) :
    StrongConvexOn Q γ (regularizedObj f γ x₀) := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv := hf.2 hx hy ha hb hab
  have hquad := norm_sub_convex_comb_sq x y x₀ hab
  have hrem : 0 ≤ a * b * (γ / 2 * ‖x - y‖ ^ 2) := by positivity
  simp only [smul_eq_mul] at hconv ⊢
  calc regularizedObj f γ x₀ (a • x + b • y)
      = f (a • x + b • y) +
          (γ / 2) * (a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - a * b * ‖x - y‖ ^ 2) := by
        rw [regularizedObj_apply, hquad]
    _ ≤ (a * f x + b * f y) + (γ / 2) * (a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2) -
          a * b * (γ / 2 * ‖x - y‖ ^ 2) := by linarith
    _ = a * regularizedObj f γ x₀ x + b * regularizedObj f γ x₀ y -
          a * b * (γ / 2 * ‖x - y‖ ^ 2) := by simp only [regularizedObj_apply]; ring

private lemma quadratic_taylor_exact (γ : ℝ) (x₀ x z : E) {l : ℕ} (hl : 2 ≤ l) :
    (γ / 2) * ‖z - x₀‖ ^ 2 =
      ∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) *
          iteratedFDeriv ℝ j (fun y : E ↦ (γ / 2) * ‖y - x₀‖ ^ 2) x (fun _ : Fin j ↦ z - x) := by
  set q : E → ℝ := fun y ↦ (γ / 2) * ‖y - x₀‖ ^ 2
  let B : E →L[ℝ] E →L[ℝ] ℝ := γ • innerSL ℝ
  have hB_apply : ∀ u v : E, B u v = γ * ⟪u, v⟫_ℝ := fun _ _ ↦ rfl
  have hfderiv1 : ∀ y : E, fderiv ℝ q y = B (y - x₀) := by
    intro y
    have h2 := (hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x₀)
    have hB_eq :
        B (y - x₀) = (γ / 2) • ((2 • innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ E)) := by
      ext v
      simp [hB_apply]
      ring
    exact (hB_eq ▸ h2.const_mul (γ / 2)).fderiv
  have hiter1_fn : iteratedFDeriv ℝ 1 q =
      fun y ↦ (continuousMultilinearCurryFin1 ℝ E ℝ).symm (B (y - x₀)) := by
    ext y v
    rw [iteratedFDeriv_one_apply, hfderiv1]
    rfl
  let L1 : E →L[ℝ] E [×1]→L[ℝ] ℝ :=
    ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv :
      (E →L[ℝ] ℝ) →L[ℝ] E [×1]→L[ℝ] ℝ).comp B
  have hiter1_fderiv : ∀ y : E, fderiv ℝ (iteratedFDeriv ℝ 1 q) y = L1 := by
    intro y
    have hd : HasFDerivAt (fun w : E ↦ L1 (w - x₀)) L1 y := by
      have hlin : (fun w : E ↦ L1 (w - x₀)) = fun w : E ↦ L1 w - L1 x₀ := by
        ext w v; simp
      rw [hlin]
      exact L1.hasFDerivAt.sub_const _
    have hfun : iteratedFDeriv ℝ 1 q = fun w : E ↦ L1 (w - x₀) := by
      ext w v
      rw [hiter1_fn]
      rfl
    rw [hfun]
    exact hd.fderiv
  have h2_eq : iteratedFDeriv ℝ 2 q =
      fun _ ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ).symm L1 := by
    ext y v
    rw [iteratedFDeriv_succ_apply_left, hiter1_fderiv]
    rfl
  have hiter0 : iteratedFDeriv ℝ 0 q x (fun _ : Fin 0 ↦ z - x) = q x := by
    simp [iteratedFDeriv_zero_apply]
  have hiter1 : iteratedFDeriv ℝ 1 q x (fun _ : Fin 1 ↦ z - x) = γ * ⟪x - x₀, z - x⟫_ℝ := by
    rw [iteratedFDeriv_one_apply, hfderiv1, hB_apply]
  have hiter2 : iteratedFDeriv ℝ 2 q x (fun _ : Fin 2 ↦ z - x) = γ * ‖z - x‖ ^ 2 := by
    rw [h2_eq]
    change B (z - x) (z - x) = γ * ‖z - x‖ ^ 2
    rw [hB_apply, real_inner_self_eq_norm_sq]
  have hiter_ge3 : ∀ j : ℕ, 3 ≤ j → iteratedFDeriv ℝ j q x = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    have hm : iteratedFDeriv ℝ (m + 3) q = 0 := by
      induction m with
      | zero =>
        rw [show (0 + 3 : ℕ) = 2 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left, h2_eq]
        ext y v
        simp
      | succ k ihk =>
        rw [show k + 1 + 3 = (k + 3) + 1 from by omega, iteratedFDeriv_succ_eq_comp_left,
          ihk (by omega)]
        ext y v
        simp
    rw [hm]
    simp
  have hsplit : Finset.range (l + 1) =
      insert 0 (insert 1 (insert 2 (Finset.Icc 3 l))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)]
  have htail : ∑ j ∈ Finset.Icc 3 l,
      (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j q x (fun _ : Fin j ↦ z - x) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hiter_ge3 j (Finset.mem_Icc.mp hj).1]
    simp
  rw [hiter0, hiter1, hiter2, htail]
  have hnorm_id : ‖z - x₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x - x₀, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
    have hrew : z - x₀ = (x - x₀) + (z - x) := by abel
    rw [hrew, norm_add_sq_real]
  simp only [q, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, div_one, one_mul, add_zero]
  rw [hnorm_id]
  ring

/-- For `\beta > 2`, adding the quadratic regularization `(\gamma / 2) * ‖x - x₀‖ ^ 2` preserves
membership in `\mathcal{F}_\beta(L)` with the exact same Hölder constant `L` on any subset `U` of
an open set `V` on which `f` is `C^l`. -/
theorem isHigherOrderHolderSmoothOn_regularizedObj_of_contDiffOn {U V : Set E} (hV : IsOpen V)
    (hUV : U ⊆ V) {β L : ℝ} (hβ : 2 < β) {f : E → ℝ}
    (hf : IsHigherOrderHolderSmoothOn U β L f)
    (hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V) (γ : ℝ) (x₀ : E) :
    IsHigherOrderHolderSmoothOn U β L (regularizedObj f γ x₀) := by
  set l := ⌈β⌉₊ - 1
  have hl : 2 ≤ l := by
    have hlt : 2 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
    omega
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ (γ / 2) * ‖y - x₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨hf.1.add (hq_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn,
    fun x hx z hz ↦ ?_⟩
  have hsum : ∑ j ∈ Finset.range (l + 1),
      (1 / (j.factorial : ℝ)) *
        iteratedFDeriv ℝ j (regularizedObj f γ x₀) x (fun _ : Fin j ↦ z - x) =
      (∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ z - x)) +
      (∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) *
          iteratedFDeriv ℝ j (fun y : E ↦ (γ / 2) * ‖y - x₀‖ ^ 2) x (fun _ : Fin j ↦ z - x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : (j : WithTop ℕ∞) ≤ (l : ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hderiv_add : iteratedFDeriv ℝ j (regularizedObj f γ x₀) x =
        iteratedFDeriv ℝ j f x +
          iteratedFDeriv ℝ j (fun y : E ↦ (γ / 2) * ‖y - x₀‖ ^ 2) x :=
      iteratedFDeriv_add_apply ((hfV.contDiffAt (hV.mem_nhds (hUV hx))).of_le hjl)
        (hq_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hderiv_add, add_apply]
    ring
  rw [hsum, ← quadratic_taylor_exact γ x₀ x z hl, regularizedObj_apply]
  have hcancel : f z + (γ / 2) * ‖z - x₀‖ ^ 2 -
      ((∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ z - x)) +
        (γ / 2) * ‖z - x₀‖ ^ 2) =
      f z - ∑ j ∈ Finset.range (l + 1),
        (1 / (j.factorial : ℝ)) * iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ z - x) := by ring
  rw [hcancel]
  exact hf.2 x hx z hz

/-- For `\beta > 2`, adding the quadratic regularization `(\gamma / 2) * ‖x - x₀‖ ^ 2` preserves
membership in `\mathcal{F}_\beta(L)` with the exact same Hölder constant `L` on any open set `U`. -/
theorem isHigherOrderHolderSmoothOn_regularizedObj {U : Set E} (hU : IsOpen U) {β L : ℝ}
    (hβ : 2 < β) {f : E → ℝ} (hf : IsHigherOrderHolderSmoothOn U β L f) (γ : ℝ) (x₀ : E) :
    IsHigherOrderHolderSmoothOn U β L (regularizedObj f γ x₀) :=
  isHigherOrderHolderSmoothOn_regularizedObj_of_contDiffOn hU Set.Subset.rfl hβ hf hf.1 γ x₀

end Regularization

/-! ### 2. Admissible Polyak–Tsybakov Smoothing Kernels -/

section SmoothingKernels

/-- Admissibility conditions for a smoothing kernel `K : ℝ → ℝ` of order `\beta` under
`uniformMeasure (-1) 1`: square and `\beta`-moment integrability, zero mean, unit first moment,
and annihilation of moments `2 ≤ j < \beta`. -/
structure IsPolyakTsybakovKernel (β : ℝ) (K : ℝ → ℝ) : Prop where
  integrable : Integrable K (uniformMeasure (-1) 1)
  integrable_sq : Integrable (fun r ↦ K r ^ 2) (uniformMeasure (-1) 1)
  integrable_abs_rpow_mul_abs :
    Integrable (fun r ↦ |r| ^ β * |K r|) (uniformMeasure (-1) 1)
  integral_eq_zero : ∫ r, K r ∂uniformMeasure (-1) 1 = 0
  integral_mul_eq_one : ∫ r, r * K r ∂uniformMeasure (-1) 1 = 1
  integral_pow_mul_eq_zero :
    ∀ j : ℕ, 2 ≤ j → (j : ℝ) < β → ∫ r, r ^ j * K r ∂uniformMeasure (-1) 1 = 0

/-- For any admissible kernel `K`, the kernel energy `\kappa = \int_{-1}^1 K(u)^2\,du` is strictly
positive (otherwise `K = 0` a.e., contradicting `\mathbb{E}[r K(r)] = 1`). -/
theorem IsPolyakTsybakovKernel.polyakTsybakovKappaSq_pos {β : ℝ} {K : ℝ → ℝ}
    (hK : IsPolyakTsybakovKernel β K) :
    0 < Polynomial.polyakTsybakovKappaSq K := by
  have hnonneg : 0 ≤ Polynomial.polyakTsybakovKappaSq K :=
    Polynomial.polyakTsybakovKappaSq_nonneg K
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hint_sq : ∫ r, K r ^ 2 ∂uniformMeasure (-1) 1 = 0 := by
    rw [Polynomial.integral_sq_eq_polyakTsybakovKappaSq_div_two K, ← hzero, zero_div]
  have hae : (fun r ↦ K r ^ 2) =ᵐ[uniformMeasure (-1) 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hK.integrable_sq).mp hint_sq
  have hK0 : K =ᵐ[uniformMeasure (-1) 1] 0 := hae.mono fun r hr ↦ sq_eq_zero_iff.mp hr
  have hrK0 : (fun r ↦ r * K r) =ᵐ[uniformMeasure (-1) 1] fun _ ↦ (0 : ℝ) :=
    hK0.mono fun r hr ↦ by simp [hr]
  have h1 : ∫ r, r * K r ∂uniformMeasure (-1) 1 = 0 := by
    rw [integral_congr_ae hrK0, integral_zero]
  linarith [hK.integral_mul_eq_one]

/-- For any admissible kernel `K` with `0 < \beta`, the weighted moment
`\kappa_\beta = \int_{-1}^1 |u|^\beta |K(u)|\,du` is strictly positive. -/
theorem IsPolyakTsybakovKernel.polyakTsybakovKappaBeta_pos {β : ℝ} (hβ : 0 < β) {K : ℝ → ℝ}
    (hK : IsPolyakTsybakovKernel β K) :
    0 < Polynomial.polyakTsybakovKappaBeta β K := by
  have hnonneg : 0 ≤ Polynomial.polyakTsybakovKappaBeta β K :=
    Polynomial.polyakTsybakovKappaBeta_nonneg β K
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hint : ∫ r, |r| ^ β * |K r| ∂uniformMeasure (-1) 1 = 0 := by
    rw [Polynomial.integral_abs_rpow_mul_abs_eq_polyakTsybakovKappaBeta_div_two β K, ← hzero,
      zero_div]
  have hae : (fun r ↦ |r| ^ β * |K r|) =ᵐ[uniformMeasure (-1) 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      hK.integrable_abs_rpow_mul_abs).mp hint
  have hne : ∀ᵐ r ∂uniformMeasure (-1) 1, r ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hzero_meas : uniformMeasure (-1) 1 ({0} : Set ℝ) = 0 := by
      rw [uniformMeasure_apply]
      have hnull : volume (({0} : Set ℝ) ∩ Set.Ioc (-1) 1) = 0 :=
        measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
      rw [hnull]
      simp
    exact hzero_meas
  have hK0 : K =ᵐ[uniformMeasure (-1) 1] 0 := by
    filter_upwards [hae, hne] with r hr hr0
    rcases mul_eq_zero.mp hr with hpow | habs
    · have habs0 : |r| = 0 := (Real.rpow_eq_zero (abs_nonneg r) hβ.ne').mp hpow
      exact absurd (abs_eq_zero.mp habs0) hr0
    · exact abs_eq_zero.mp habs
  have hrK0 : (fun r ↦ r * K r) =ᵐ[uniformMeasure (-1) 1] fun _ ↦ (0 : ℝ) :=
    hK0.mono fun r hr ↦ by simp [hr]
  have h1 : ∫ r, r * K r ∂uniformMeasure (-1) 1 = 0 := by
    rw [integral_congr_ae hrK0, integral_zero]
  linarith [hK.integral_mul_eq_one]

/-- The Legendre smoothing kernel `Polynomial.polyakTsybakovKernel β` satisfies all admissibility
conditions `IsPolyakTsybakovKernel β` for every `1 < β`. -/
theorem isPolyakTsybakovKernel_polyakTsybakovKernel {β : ℝ} (hβ : 1 < β) :
    IsPolyakTsybakovKernel β (Polynomial.polyakTsybakovKernel β) where
  integrable := integrable_uniformMeasure
    ((Polynomial.continuous_polyakTsybakovKernel β).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  integrable_sq := integrable_uniformMeasure
    (((Polynomial.continuous_polyakTsybakovKernel β).pow 2).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  integrable_abs_rpow_mul_abs :=
    Polynomial.integrable_abs_rpow_mul_abs_polyakTsybakovKernel_uniformMeasure (by linarith)
  integral_eq_zero := Polynomial.integral_polyakTsybakovKernel_uniformMeasure β
  integral_mul_eq_one := Polynomial.integral_mul_polyakTsybakovKernel_uniformMeasure hβ
  integral_pow_mul_eq_zero _ hj hjβ :=
    Polynomial.integral_pow_mul_polyakTsybakovKernel_eq_zero hj hjβ

end SmoothingKernels

/-! ### 3. Algorithm 1 and Adversarial Noise Assumptions -/

section AlgorithmAndNoise

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two-point randomized gradient estimator `\widetilde{g} = \frac{n}{2\tau}(y - y') K(r) e`. -/
@[expose] noncomputable def gradientEstimator (n : ℕ) (K : ℝ → ℝ) (τ r : ℝ)
    (e : Metric.sphere (0 : E) 1) (y y' : ℝ) : E :=
  (((n : ℝ) / (2 * τ)) * (y - y') * K r) • (e : E)

omit [CompleteSpace E] in
/-- Definitional formula for `gradientEstimator`. -/
theorem gradientEstimator_def (n : ℕ) (K : ℝ → ℝ) (τ r : ℝ)
    (e : Metric.sphere (0 : E) 1) (y y' : ℝ) :
    gradientEstimator n K τ r e y y' = (((n : ℝ) / (2 * τ)) * (y - y') * K r) • (e : E) := by
  unfold gradientEstimator; rfl

/-- Iterates `{x_k}_{k ≥ 1}` of Algorithm 1 (indexed `0`-based in Lean: `k = 0` is `x₁ ∈ Q`, and
`k + 1` applies the projected step `GameTheory.hilbertProjection` using parameters `α (k + 1)`,
`τ (k + 1)` and step randomness `r (k + 1)`, `e (k + 1)`, `ξ (k + 1)`, `ξ' (k + 1)`). -/
@[expose] noncomputable def algorithm1Iterate {Q : Set E} (hQ_ne : Q.Nonempty)
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (n : ℕ) (f : E → ℝ) (K : ℝ → ℝ)
    (α τ : ℕ → ℝ) (r ξ ξ' : ℕ → Ω → ℝ) (e : ℕ → Ω → Metric.sphere (0 : E) 1) (x₁ : Ω → E) :
    ℕ → Ω → E
  | 0, ω => x₁ ω
  | k + 1, ω =>
    let xk := algorithm1Iterate hQ_ne hQ_closed hQ_conv n f K α τ r ξ ξ' e x₁ k ω
    let δk := (τ (k + 1) * r (k + 1) ω) • (e (k + 1) ω : E)
    let yk := f (xk + δk) + ξ (k + 1) ω
    let yk' := f (xk - δk) + ξ' (k + 1) ω
    let gk := gradientEstimator n K (τ (k + 1)) (r (k + 1) ω) (e (k + 1) ω) yk yk'
    GameTheory.hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv (xk - α (k + 1) • gk)

/-- Base step of `algorithm1Iterate`. -/
@[simp, grind =]
theorem algorithm1Iterate_zero {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (n : ℕ) (f : E → ℝ) (K : ℝ → ℝ) (α τ : ℕ → ℝ)
    (r ξ ξ' : ℕ → Ω → ℝ) (e : ℕ → Ω → Metric.sphere (0 : E) 1) (x₁ : Ω → E) (ω : Ω) :
    algorithm1Iterate hQ_ne hQ_closed hQ_conv n f K α τ r ξ ξ' e x₁ 0 ω = x₁ ω := by
  unfold algorithm1Iterate; rfl

/-- Recursive step of `algorithm1Iterate`. -/
@[simp, grind =]
theorem algorithm1Iterate_succ {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (n : ℕ) (f : E → ℝ) (K : ℝ → ℝ) (α τ : ℕ → ℝ)
    (r ξ ξ' : ℕ → Ω → ℝ) (e : ℕ → Ω → Metric.sphere (0 : E) 1) (x₁ : Ω → E)
    (k : ℕ) (ω : Ω) :
    algorithm1Iterate hQ_ne hQ_closed hQ_conv n f K α τ r ξ ξ' e x₁ (k + 1) ω =
      let xk := algorithm1Iterate hQ_ne hQ_closed hQ_conv n f K α τ r ξ ξ' e x₁ k ω
      let δk := (τ (k + 1) * r (k + 1) ω) • (e (k + 1) ω : E)
      let yk := f (xk + δk) + ξ (k + 1) ω
      let yk' := f (xk - δk) + ξ' (k + 1) ω
      let gk := gradientEstimator n K (τ (k + 1)) (r (k + 1) ω) (e (k + 1) ω) yk yk'
      GameTheory.hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv
        (xk - α (k + 1) • gk) := by
  conv_lhs => unfold algorithm1Iterate

/-- Every iterate `algorithm1Iterate ... k ω` belongs to `Q` whenever `x₁ ω ∈ Q`. -/
theorem algorithm1Iterate_mem {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (n : ℕ) (f : E → ℝ) (K : ℝ → ℝ) (α τ : ℕ → ℝ)
    (r ξ ξ' : ℕ → Ω → ℝ) (e : ℕ → Ω → Metric.sphere (0 : E) 1) (x₁ : Ω → E)
    {ω : Ω} (hx₁ : x₁ ω ∈ Q) (k : ℕ) :
    algorithm1Iterate hQ_ne hQ_closed hQ_conv n f K α τ r ξ ξ' e x₁ k ω ∈ Q := by
  cases k with
  | zero => exact hx₁
  | succ k => exact GameTheory.hilbertProjection_mem Q hQ_ne hQ_closed.isComplete hQ_conv _

/-- Averaged estimator `\overline{x}_N = \frac{1}{N} \sum_{k=1}^N x_k`. -/
@[expose] noncomputable def averagedIterate (x : ℕ → Ω → E) (N : ℕ) (ω : Ω) : E :=
  (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, x k ω

omit [CompleteSpace E] in
/-- Definitional formula for `averagedIterate`. -/
theorem averagedIterate_def (x : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    averagedIterate x N ω = (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, x k ω := by
  unfold averagedIterate; rfl

omit [CompleteSpace E] in
/-- If `Q` is convex and `x k ω ∈ Q` for all `k < N` (`1 ≤ N`), then `averagedIterate x N ω ∈ Q`. -/
theorem averagedIterate_mem {Q : Set E} (hQ_conv : Convex ℝ Q) {x : ℕ → Ω → E} {N : ℕ}
    (hN : 1 ≤ N) {ω : Ω} (hx : ∀ k ∈ Finset.range N, x k ω ∈ Q) :
    averagedIterate x N ω ∈ Q := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ k ∈ Finset.range N, (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hN_pos.ne']
  simpa [averagedIterate, Finset.smul_sum] using
    hQ_conv.sum_mem (fun _ _ ↦ by positivity) hsum_w hx

/-- Adversarial noise and step-randomness assumptions (Assumption 1 of `arXiv:2101.03821v2`) on a
probability space `(Ω, P)` for iterates `x : ℕ → Ω → E`:
- `r_k` has law `uniformMeasure (-1) 1` and `e_k` has law `uniformSphereMeasure E`;
- `ξ_k, ξ'_k` are square-integrable with `𝔼[ξ_k^2] ≤ σ^2` and `𝔼[(ξ'_k)^2] ≤ σ^2` (neither zero
  mean nor i.i.d. across iterations is assumed);
- At step `k`, `(r_k, e_k)` is independent of `(x_{k-1}, ξ_k, ξ'_k)` and `r_k` is independent
  of `e_k`. -/
structure AdversarialNoiseAssumptions [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (P : Measure Ω) (x : ℕ → Ω → E)
    (r ξ ξ' : ℕ → Ω → ℝ) (e : ℕ → Ω → Metric.sphere (0 : E) 1) (σ : ℝ) : Prop where
  nonneg_sigma : 0 ≤ σ
  hasLaw_r : ∀ k : ℕ, 1 ≤ k → HasLaw (r k) (uniformMeasure (-1) 1) P
  hasLaw_e : ∀ k : ℕ, 1 ≤ k → HasLaw (e k) (uniformSphereMeasure E) P
  measurable_x : ∀ k : ℕ, Measurable (x k)
  memLp_xi : ∀ k : ℕ, 1 ≤ k → MemLp (ξ k) 2 P
  memLp_xi' : ∀ k : ℕ, 1 ≤ k → MemLp (ξ' k) 2 P
  integral_xi_sq_le : ∀ k : ℕ, 1 ≤ k → ∫ ω, (ξ k ω) ^ 2 ∂P ≤ σ ^ 2
  integral_xi'_sq_le : ∀ k : ℕ, 1 ≤ k → ∫ ω, (ξ' k ω) ^ 2 ∂P ≤ σ ^ 2
  indep_re_hist : ∀ k : ℕ, 1 ≤ k →
    IndepFun (fun ω ↦ (r k ω, e k ω)) (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) P
  indep_r_e : ∀ k : ℕ, 1 ≤ k → IndepFun (r k) (e k) P

end AlgorithmAndNoise

end Papers.arxiv_2101_03821
