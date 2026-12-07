/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.HardyMultiplier
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.MeasureTheory.Function.Lp.StrictConvex

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Optimal Polynomial Approximants in $L^p$: Core Definitions, Existence, and Uniqueness

This module sets up the canonical carriers and core API for Raymond Centner's paper
*Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`), formalizing Section 1
(canonical $L^p(\mathbb{T})$ and $H^p(\mathbb{D})$ spaces) and Section 2 (Propositions 2.1
and 2.2, and Definition 2.5):

- `circleMeasure`, `circleZ`, `LpCircle`: $L^p(\mathbb{T})$ with normalized arc-length
  measure `PolydiscHardyCore.unitCircleMeasure` (`AddCircle.haarAddCircle (T := 1)`).
- `polySubspace`, `polyToLp`, `polyMulLp`, `polyMulSubspace`: the polynomial space
  $\mathcal{P}_n = \mathrm{degreeLE}\ \mathbb{C}\ n$, pointwise multiplication $q \mapsto qf$,
  injectivity `polyMulLp_injective` for $f \not\equiv 0$, and the finite-dimensional subspace
  $f\mathcal{P}_n \subseteq L^p(\mathbb{T})$.
- `IsOPA`, `exists_isOPA` (Proposition 2.1), `existsUnique_isOPA` (Proposition 2.2), and
  `opa` (Definition 2.5): existence for $1 \le p \le \infty$, uniqueness for $1 < p < \infty$,
  and the $n$-th optimal polynomial approximant $q_{n,p}[f, g]$.
- `polyMulHardy` and `boundaryLp_polyMulHardy`: compatibility between multiplication by
  polynomials in `Complex.DiskHardySpace p` and in `LpCircle (ENNReal.ofReal p)`.
- `complexSgn`, `ZeroFreeOn`, `opaWeight`, `opaWeightMul`: complex signum and the
  $L^2$-integrable weight $g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2}$ for $2 \le p < \infty$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial

namespace Papers.arxiv_2112_14002

/-! ### Section 1: Circle Measure, $L^p(\mathbb{T})$, and Polynomial Multiplication -/

/-- Normalized arc-length Haar measure on the unit circle `AddCircle (1 : ℝ)`. -/
noncomputable abbrev circleMeasure : Measure (AddCircle (1 : ℝ)) :=
  PolydiscHardyCore.unitCircleMeasure

/-- The coordinate character $\theta \mapsto e^{2\pi i \theta}$ on the unit circle. -/
noncomputable abbrev circleZ (θ : AddCircle (1 : ℝ)) : ℂ :=
  PolydiscHardyCore.circleChar θ

/-- The canonical Banach space $L^p(\mathbb{T})$ with normalized arc-length measure. -/
abbrev LpCircle (p : ℝ≥0∞) : Type :=
  Lp ℂ p circleMeasure

/-- Space $\mathcal{P}_n$ of complex polynomials of degree at most $n$. -/
noncomputable def polySubspace (n : ℕ) : Submodule ℂ ℂ[X] :=
  Polynomial.degreeLE ℂ n

/-- Definitional characterization of `polySubspace`. -/
theorem polySubspace_def (n : ℕ) : polySubspace n = Polynomial.degreeLE ℂ n := by
  simp only [polySubspace]

/-- Membership in `polySubspace n` in terms of `Polynomial.degree`. -/
@[simp]
theorem mem_polySubspace_iff {n : ℕ} {q : ℂ[X]} :
    q ∈ polySubspace n ↔ q.degree ≤ n :=
  Polynomial.mem_degreeLE

/-- Membership in `polySubspace n` in terms of `Polynomial.natDegree`. -/
theorem mem_polySubspace_iff_natDegree {n : ℕ} {q : ℂ[X]} :
    q ∈ polySubspace n ↔ q.natDegree ≤ n := by
  rw [mem_polySubspace_iff, Polynomial.degree_le_iff_coeff_zero]
  constructor
  · intro h
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ h m (WithBot.coe_lt_coe.mpr hm)
  · intro h m hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (WithBot.coe_lt_coe.mp hm))

/-- Monotonicity of polynomial degree subspaces $\mathcal{P}_m \le \mathcal{P}_n$. -/
theorem polySubspace_mono {m n : ℕ} (hmn : m ≤ n) : polySubspace m ≤ polySubspace n := by
  intro q hq
  rw [mem_polySubspace_iff_natDegree] at hq ⊢
  exact hq.trans hmn

/-- Constant polynomials belong to `polySubspace n` for every $n$. -/
theorem C_mem_polySubspace (n : ℕ) (c : ℂ) : Polynomial.C c ∈ polySubspace n := by
  rw [mem_polySubspace_iff_natDegree, Polynomial.natDegree_C]
  exact Nat.zero_le n

/-- Monomials $X^k$ with $k \le n$ belong to `polySubspace n`. -/
theorem X_pow_mem_polySubspace {k n : ℕ} (hk : k ≤ n) : Polynomial.X ^ k ∈ polySubspace n := by
  rw [mem_polySubspace_iff_natDegree, Polynomial.natDegree_X_pow]
  exact hk

/-- `polySubspace n` is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_polySubspace (n : ℕ) : FiniteDimensional ℂ (polySubspace n) := by
  have hle : polySubspace n ≤ Polynomial.degreeLT ℂ (n + 1) := by
    intro q hq
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt (mem_polySubspace_iff.mp hq) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ (n + 1)) := by
    let e := Polynomial.degreeLTEquiv ℂ (n + 1)
    exact Module.Finite.of_basis (Module.Basis.ofEquivFun e)
  exact Submodule.finiteDimensional_of_le hle

private lemma continuous_eval_circleZ (q : ℂ[X]) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ q.eval (circleZ θ) :=
  q.continuous.comp PolydiscHardyCore.continuous_circleChar

private lemma exists_bound_eval_circleZ (q : ℂ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : AddCircle (1 : ℝ), ‖q.eval (circleZ θ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_eval_circleZ q).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun θ ↦ (hC θ (mem_univ θ)).trans (le_max_left _ _)⟩

/-- Continuous map $\theta \mapsto q(e^{2\pi i \theta})$ on the unit circle. -/
noncomputable def polyToContinuousMap (q : ℂ[X]) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun θ ↦ q.eval (circleZ θ), continuous_eval_circleZ q⟩

/-- Pointwise evaluation of `polyToContinuousMap`. -/
@[simp]
theorem polyToContinuousMap_apply (q : ℂ[X]) (θ : AddCircle (1 : ℝ)) :
    polyToContinuousMap q θ = q.eval (circleZ θ) := by
  simp only [polyToContinuousMap, ContinuousMap.coe_mk]

/-- Canonical embedding of complex polynomials into $L^p(\mathbb{T})$. -/
noncomputable def polyToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℂ[X] →ₗ[ℂ] LpCircle p where
  toFun q := ContinuousMap.toLp p circleMeasure ℂ (polyToContinuousMap q)
  map_add' q₁ q₂ := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (μ := circleMeasure) (𝕜 := ℂ)
        (polyToContinuousMap (q₁ + q₂)),
      Lp.coeFn_add (ContinuousMap.toLp p circleMeasure ℂ (polyToContinuousMap q₁))
        (ContinuousMap.toLp p circleMeasure ℂ (polyToContinuousMap q₂)),
      ContinuousMap.coeFn_toLp (p := p) (μ := circleMeasure) (𝕜 := ℂ) (polyToContinuousMap q₁),
      ContinuousMap.coeFn_toLp (p := p) (μ := circleMeasure) (𝕜 := ℂ) (polyToContinuousMap q₂)]
      with θ h12 hadd h1 h2
    simp only [h12, hadd, h1, h2, Pi.add_apply, polyToContinuousMap_apply, Polynomial.eval_add]
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (μ := circleMeasure) (𝕜 := ℂ)
        (polyToContinuousMap (c • q)),
      Lp.coeFn_smul c (ContinuousMap.toLp p circleMeasure ℂ (polyToContinuousMap q)),
      ContinuousMap.coeFn_toLp (p := p) (μ := circleMeasure) (𝕜 := ℂ) (polyToContinuousMap q)]
      with θ hcq hsmul hq
    simp only [hcq, hsmul, hq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      polyToContinuousMap_apply, Polynomial.eval_smul]

/-- Almost-everywhere evaluation of `polyToLp`. -/
theorem polyToLp_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : ℂ[X]) :
    (polyToLp p q : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fun θ ↦ q.eval (circleZ θ) :=
  ContinuousMap.coeFn_toLp (p := p) (μ := circleMeasure) (𝕜 := ℂ) (polyToContinuousMap q)

/-- The constant function $1 \in L^p(\mathbb{T})$. -/
noncomputable def constOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : LpCircle p :=
  polyToLp p 1

/-- Definitional formula for `constOneLp`. -/
theorem constOneLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : constOneLp p = polyToLp p 1 := by
  simp only [constOneLp]

/-- Almost-everywhere evaluation of `constOneLp`. -/
theorem constOneLp_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (constOneLp p : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fun _ ↦ (1 : ℂ) := by
  rw [constOneLp_def]
  filter_upwards [polyToLp_ae_eq p 1] with θ hθ
  simpa using hθ

private lemma isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  infer_instance

private lemma nullSingletonClass_circleMeasure : NullSingletonClass circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
    change PolydiscHardyCore.unitCircleMeasure = _
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  refine ⟨fun θ ↦ ?_⟩
  rw [hvol, ← (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq,
    Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton θ)]
  have hsub : (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {θ} ∩ Set.Ioc (0 : ℝ) (0 + 1)).Subsingleton := by
    intro x ⟨hx, hx0, hx1⟩ y ⟨hy, hy0, hy1⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    have hxy : ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) := hx.trans hy.symm
    rw [QuotientAddGroup.eq] at hxy
    obtain ⟨k, hk⟩ := hxy
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := Int.cast_lt.mp (by simpa using hk_lt)
      have h2 : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using hk_gt)
      omega
    subst hk0
    simp only [Int.cast_zero] at hk
    linarith
  have hzero : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {θ} ∩ Set.Ioc (0 : ℝ) (0 + 1)) = 0 :=
    hsub.finite.measure_zero volume
  rwa [Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton θ))]

/-- The $L^p$ norm of the constant function $1$ on $\mathbb{T}$ is $1$ for $1 \le p \le \infty$. -/
theorem norm_constOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖constOneLp p‖ = 1 := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hne : circleMeasure ≠ 0 := by
    intro h0
    have := hprob.measure_univ
    simp [h0] at this
  rw [Lp.norm_def, eLpNorm_congr_ae (constOneLp_ae_eq p), eLpNorm_const (1 : ℂ) hp0 hne]
  simp [hprob.measure_univ]

private lemma memLp_polyMul (p : ℝ≥0∞) (f : LpCircle p) (q : ℂ[X]) :
    MemLp (fun θ ↦ q.eval (circleZ θ) * f θ) p circleMeasure := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_eval_circleZ q
  have hmeas : AEStronglyMeasurable (fun θ ↦ q.eval (circleZ θ) * f θ) circleMeasure :=
    (continuous_eval_circleZ q).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hle : eLpNorm (fun θ ↦ q.eval (circleZ θ) * f θ) p circleMeasure ≤
      eLpNorm (C • (f : AddCircle (1 : ℝ) → ℂ)) p circleMeasure := by
    refine eLpNorm_mono_ae hmeas (Eventually.of_forall fun θ ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC0, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC θ) (norm_nonneg _)
  refine hle.trans_lt ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC0]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)

/-- Pointwise multiplication $q \mapsto qf$ as a $\mathbb{C}$-linear map
$\mathbb{C}[X] \to L^p(\mathbb{T})$. -/
noncomputable def polyMulLp (p : ℝ≥0∞) (f : LpCircle p) : ℂ[X] →ₗ[ℂ] LpCircle p where
  toFun q := (memLp_polyMul p f q).toLp (fun θ ↦ q.eval (circleZ θ) * f θ)
  map_add' q₁ q₂ := by
    apply Lp.ext
    filter_upwards [(memLp_polyMul p f (q₁ + q₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_polyMul p f q₁).toLp _) ((memLp_polyMul p f q₂).toLp _),
      (memLp_polyMul p f q₁).coeFn_toLp, (memLp_polyMul p f q₂).coeFn_toLp]
      with θ h12 hadd h1 h2
    change ((memLp_polyMul p f (q₁ + q₂)).toLp _ : AddCircle (1 : ℝ) → ℂ) θ = _
    rw [h12, hadd, Pi.add_apply, h1, h2, Polynomial.eval_add, add_mul]
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(memLp_polyMul p f (c • q)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_polyMul p f q).toLp _),
      (memLp_polyMul p f q).coeFn_toLp] with θ hcq hsmul hq
    change ((memLp_polyMul p f (c • q)).toLp _ : AddCircle (1 : ℝ) → ℂ) θ = _
    simp only [RingHom.id_apply]
    rw [hcq, hsmul, Pi.smul_apply, hq, smul_eq_mul, Polynomial.eval_smul]
    ring

/-- Almost-everywhere evaluation of `polyMulLp`. -/
theorem polyMulLp_ae_eq (p : ℝ≥0∞) (f : LpCircle p) (q : ℂ[X]) :
    (polyMulLp p f q : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      fun θ ↦ q.eval (circleZ θ) * f θ :=
  (memLp_polyMul p f q).coeFn_toLp

/-- Multiplication by $1$ is the identity on $L^p(\mathbb{T})$. -/
@[simp]
theorem polyMulLp_one (p : ℝ≥0∞) (f : LpCircle p) : polyMulLp p f 1 = f := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq p f 1] with θ hθ
  simpa using hθ

/-- Multiplication by a constant polynomial `C c` is scalar multiplication by `c`. -/
@[simp]
theorem polyMulLp_C (p : ℝ≥0∞) (f : LpCircle p) (c : ℂ) :
    polyMulLp p f (Polynomial.C c) = c • f := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq p f (Polynomial.C c), Lp.coeFn_smul c f] with θ h1 h2
  simp [h1, h2]

/-- Multiplication of `constOneLp p` by `q` equals `polyToLp p q`. -/
@[simp]
theorem polyMulLp_constOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : ℂ[X]) :
    polyMulLp p (constOneLp p) q = polyToLp p q := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq p (constOneLp p) q, constOneLp_ae_eq p,
    polyToLp_ae_eq p q] with θ h1 h2 h3
  simp [h1, h2, h3]

/-- Associativity of polynomial multiplication on $L^p(\mathbb{T})$. -/
theorem polyMulLp_mul (p : ℝ≥0∞) (f : LpCircle p) (q₁ q₂ : ℂ[X]) :
    polyMulLp p f (q₁ * q₂) = polyMulLp p (polyMulLp p f q₂) q₁ := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq p f (q₁ * q₂),
    polyMulLp_ae_eq p (polyMulLp p f q₂) q₁, polyMulLp_ae_eq p f q₂] with θ h1 h2 h3
  simp only [h1, h2, h3, Polynomial.eval_mul]
  ring

/-- Additivity of `polyMulLp` in the $L^p$ argument. -/
theorem polyMulLp_add_left (p : ℝ≥0∞) (f g : LpCircle p) (q : ℂ[X]) :
    polyMulLp p (f + g) q = polyMulLp p f q + polyMulLp p g q := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq p (f + g) q, Lp.coeFn_add f g,
    Lp.coeFn_add (polyMulLp p f q) (polyMulLp p g q),
    polyMulLp_ae_eq p f q, polyMulLp_ae_eq p g q] with θ h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.add_apply, mul_add]

/-- Homogeneity of `polyMulLp` in the $L^p$ argument. -/
theorem polyMulLp_smul_left (p : ℝ≥0∞) (c : ℂ) (f : LpCircle p) (q : ℂ[X]) :
    polyMulLp p (c • f) q = c • polyMulLp p f q := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq p (c • f) q, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (polyMulLp p f q), polyMulLp_ae_eq p f q] with θ h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
  ring

/-- Multiplication by $z^k$ is an isometry on $L^p(\mathbb{T})$. -/
theorem norm_polyMulLp_X_pow (p : ℝ≥0∞) (f : LpCircle p) (k : ℕ) :
    ‖polyMulLp p f (Polynomial.X ^ k)‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [polyMulLp_ae_eq p f (Polynomial.X ^ k)] with θ hθ
  rw [hθ, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow,
    PolydiscHardyCore.norm_circleChar, one_pow, one_mul]

private lemma circleZ_injective : Function.Injective circleZ := by
  intro θ₁ θ₂ h
  induction θ₁ using QuotientAddGroup.induction_on with | H x₁ =>
  induction θ₂ using QuotientAddGroup.induction_on with | H x₂ =>
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (x₁ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x₂ : ℂ)) := by
    simpa [PolydiscHardyCore.circleChar_coe_real] using h
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨k, hk⟩ := h1
  have hdiff : ((x₁ - x₂ : ℝ) : ℂ) = (k : ℂ) := by
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2pi
    calc
      (2 * Real.pi * Complex.I : ℂ) * ((x₁ - x₂ : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * (x₁ : ℂ) - 2 * Real.pi * Complex.I * (x₂ : ℂ) := by
            push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hk]; ring
      _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
  have hreal : x₁ - x₂ = (k : ℝ) := Complex.ofReal_injective (by simpa using hdiff)
  rw [QuotientAddGroup.eq]
  change -x₁ + x₂ ∈ AddSubgroup.zmultiples (1 : ℝ)
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  linarith

private lemma measure_poly_roots_circleZ_eq_zero {q : ℂ[X]} (hq : q ≠ 0) :
    circleMeasure {θ : AddCircle (1 : ℝ) | q.eval (circleZ θ) = 0} = 0 := by
  have : NullSingletonClass circleMeasure := nullSingletonClass_circleMeasure
  have hfin : {θ : AddCircle (1 : ℝ) | q.eval (circleZ θ) = 0}.Finite := by
    have hsub : {θ : AddCircle (1 : ℝ) | q.eval (circleZ θ) = 0} ⊆
        circleZ ⁻¹' (q.roots.toFinset : Set ℂ) := by
      intro θ hθ
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hq, Polynomial.IsRoot.def]
      exact hθ
    exact ((q.roots.toFinset.finite_toSet).preimage circleZ_injective.injOn).subset hsub
  exact hfin.measure_zero circleMeasure

/-- If $f \in L^p(\mathbb{T})$ is nonzero, then $q \mapsto qf$ is injective on $\mathbb{C}[X]$. -/
theorem polyMulLp_injective {p : ℝ≥0∞} {f : LpCircle p} (hf : f ≠ 0) :
    Function.Injective (polyMulLp p f) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq_ne
  have hzero : (polyMulLp p f q : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 := by
    rw [hq]; exact Lp.coeFn_zero ℂ p circleMeasure
  have hroots : ∀ᵐ θ ∂circleMeasure, q.eval (circleZ θ) ≠ 0 :=
    ae_iff.mpr (by simpa using measure_poly_roots_circleZ_eq_zero hq_ne)
  have hf0 : f = 0 := by
    apply Lp.ext
    filter_upwards [polyMulLp_ae_eq p f q, hzero, hroots, Lp.coeFn_zero ℂ p circleMeasure]
      with θ h1 h2 h3 h4
    have hmul : q.eval (circleZ θ) * f θ = 0 := by rw [← h1, h2]; rfl
    rw [h4]
    exact (mul_eq_zero.mp hmul).resolve_left h3
  exact hf hf0

/-- The finite-dimensional subspace
$f\mathcal{P}_n = \{fq : q \in \mathcal{P}_n\} \subseteq L^p$. -/
noncomputable def polyMulSubspace (p : ℝ≥0∞) (n : ℕ) (f : LpCircle p) :
    Submodule ℂ (LpCircle p) :=
  (polySubspace n).map (polyMulLp p f)

/-- Definitional formula for `polyMulSubspace`. -/
theorem polyMulSubspace_def (p : ℝ≥0∞) (n : ℕ) (f : LpCircle p) :
    polyMulSubspace p n f = (polySubspace n).map (polyMulLp p f) := by
  simp only [polyMulSubspace]

/-- Membership characterization of `polyMulSubspace`. -/
@[simp]
theorem mem_polyMulSubspace_iff {p : ℝ≥0∞} {n : ℕ} {f y : LpCircle p} :
    y ∈ polyMulSubspace p n f ↔ ∃ q ∈ polySubspace n, polyMulLp p f q = y :=
  Submodule.mem_map

/-- `polyMulSubspace p n f` is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_polyMulSubspace (p : ℝ≥0∞) (n : ℕ) (f : LpCircle p) :
    FiniteDimensional ℂ (polyMulSubspace p n f) := by
  have : FiniteDimensional ℂ (polySubspace n) := finiteDimensional_polySubspace n
  exact Module.Finite.map (polySubspace n) (polyMulLp p f)

/-- `polyMulSubspace p n f` is proximinal in $L^p(\mathbb{T})$ for $1 \le p \le \infty$. -/
theorem isProximinal_polyMulSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (f : LpCircle p) :
    NormedSpace.IsProximinal (polyMulSubspace p n f : Set (LpCircle p)) := by
  have : FiniteDimensional ℂ (polyMulSubspace p n f) :=
    finiteDimensional_polyMulSubspace p n f
  exact Submodule.isProximinal_of_finiteDimensional (polyMulSubspace p n f)

/-- `polyMulSubspace p n f` is a Chebyshev subspace of $L^p(\mathbb{T})$ for $1 < p < \infty$. -/
theorem isChebyshev_polyMulSubspace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f : LpCircle p) :
    NormedSpace.IsChebyshev (polyMulSubspace p n f : Set (LpCircle p)) := by
  have : StrictConvexSpace ℝ (LpCircle p) := MeasureTheory.Lp.strictConvexSpace hp1 hp_top
  exact (Submodule.isChebyshev_iff_isProximinal (polyMulSubspace p n f)).mpr
    (isProximinal_polyMulSubspace p n f)

/-! ### Section 2: Existence, Uniqueness, and Definition of OPAs -/

/-- A polynomial $Q \in \mathcal{P}_n$ is an $n$-th optimal polynomial approximant (OPA) to $g/f$
in $L^p(\mathbb{T})$ if $Q$ minimizes $\|qf - g\|_p$ over $q \in \mathcal{P}_n$. -/
def IsOPA (p : ℝ≥0∞) (n : ℕ) (f g : LpCircle p) (Q : ℂ[X]) : Prop :=
  Q ∈ polySubspace n ∧
    ‖polyMulLp p f Q - g‖ = sInf {r : ℝ | ∃ q ∈ polySubspace n, r = ‖polyMulLp p f q - g‖}

/-- Definitional equivalence for `IsOPA`. -/
theorem isOPA_def (p : ℝ≥0∞) (n : ℕ) (f g : LpCircle p) (Q : ℂ[X]) :
    IsOPA p n f g Q ↔
      Q ∈ polySubspace n ∧
        ‖polyMulLp p f Q - g‖ =
          sInf {r : ℝ | ∃ q ∈ polySubspace n, r = ‖polyMulLp p f q - g‖} :=
  Iff.rfl

/-- Characterization of `IsOPA` via pointwise minimality over $q \in \mathcal{P}_n$. -/
theorem isOPA_iff_forall_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {f g : LpCircle p} {Q : ℂ[X]} :
    IsOPA p n f g Q ↔
      Q ∈ polySubspace n ∧ ∀ q ∈ polySubspace n, ‖polyMulLp p f Q - g‖ ≤ ‖polyMulLp p f q - g‖ := by
  constructor
  · rintro ⟨hQ, hinf⟩
    refine ⟨hQ, fun q hq ↦ ?_⟩
    rw [hinf]
    refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
    rintro _ ⟨q', _, rfl⟩
    exact norm_nonneg (polyMulLp p f q' - g)
  · rintro ⟨hQ, hmin⟩
    refine ⟨hQ, le_antisymm ?_ ?_⟩
    · refine le_csInf ⟨‖polyMulLp p f Q - g‖, Q, hQ, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hmin q hq
    · refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
      rintro _ ⟨q', _, rfl⟩
      exact norm_nonneg (polyMulLp p f q' - g)

/-- Characterization of `IsOPA` in terms of `NormedSpace.metricProjSet`. -/
theorem isOPA_iff_mem_metricProjSet {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {f g : LpCircle p}
    {Q : ℂ[X]} :
    IsOPA p n f g Q ↔
      Q ∈ polySubspace n ∧
        polyMulLp p f Q ∈
          NormedSpace.metricProjSet (polyMulSubspace p n f : Set (LpCircle p)) g := by
  have hne : (polyMulSubspace p n f : Set (LpCircle p)).Nonempty := ⟨0, Submodule.zero_mem _⟩
  rw [isOPA_iff_forall_le, NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
  constructor
  · rintro ⟨hQ, hmin⟩
    refine ⟨hQ, ⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    simpa only [norm_sub_rev] using hmin q hq
  · rintro ⟨hQ, _, hmin⟩
    refine ⟨hQ, fun q hq ↦ ?_⟩
    simpa only [norm_sub_rev] using hmin (polyMulLp p f q) ⟨q, hq, rfl⟩

/-- **Proposition 2.1 (Existence)**: For $1 \le p \le \infty$, $n \in \mathbb{N}$, and
$f, g \in L^p(\mathbb{T})$ with $f \not\equiv 0$, there exists $Q \in \mathcal{P}_n$ minimizing
$\|qf - g\|_p$ over $q \in \mathcal{P}_n$. -/
theorem exists_isOPA (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (f g : LpCircle p) (_hf : f ≠ 0) :
    ∃ Q : ℂ[X], IsOPA p n f g Q := by
  obtain ⟨y, hy⟩ := (isProximinal_polyMulSubspace p n f) g
  obtain ⟨Q, hQ, rfl⟩ := mem_polyMulSubspace_iff.mp hy.1
  exact ⟨Q, isOPA_iff_mem_metricProjSet.mpr ⟨hQ, hy⟩⟩

/-- **Proposition 2.2 (Uniqueness)**: For $1 < p < \infty$, $n \in \mathbb{N}$, and
$f, g \in L^p(\mathbb{T})$ with $f \not\equiv 0$, there exists a unique $Q \in \mathcal{P}_n$
minimizing $\|qf - g\|_p$ over $q \in \mathcal{P}_n$. -/
theorem existsUnique_isOPA {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) :
    ∃! Q : ℂ[X], IsOPA p n f g Q := by
  obtain ⟨y, hy, hy_uniq⟩ := (isChebyshev_polyMulSubspace hp1 hp_top n f) g
  obtain ⟨Q, hQ, rfl⟩ := mem_polyMulSubspace_iff.mp hy.1
  refine ⟨Q, isOPA_iff_mem_metricProjSet.mpr ⟨hQ, hy⟩, fun Q' hQ' ↦ ?_⟩
  have hQ'_mem := (isOPA_iff_mem_metricProjSet.mp hQ').2
  exact polyMulLp_injective hf (hy_uniq (polyMulLp p f Q') hQ'_mem)

/-- **Definition 2.5 ($n$-th OPA)**: For $1 < p < \infty$, $n \in \mathbb{N}$, and
$f, g \in L^p(\mathbb{T})$ with $f \not\equiv 0$, `opa p hp1 hp_top n f g hf` denotes the unique
polynomial $q_{n,p}[f, g] \in \mathcal{P}_n$ minimizing $\|qf - g\|_p$. -/
noncomputable def opa (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) : ℂ[X] :=
  (existsUnique_isOPA hp1 hp_top n f g hf).choose

/-- `opa` satisfies `IsOPA`. -/
theorem opa_isOPA {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) :
    IsOPA p n f g (opa p hp1 hp_top n f g hf) :=
  (existsUnique_isOPA hp1 hp_top n f g hf).choose_spec.1

/-- `opa` belongs to $\mathcal{P}_n$. -/
theorem opa_mem_polySubspace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) :
    opa p hp1 hp_top n f g hf ∈ polySubspace n :=
  (opa_isOPA hp1 hp_top n f g hf).1

/-- `opa` achieves the minimum $L^p$ error over all $q \in \mathcal{P}_n$. -/
theorem opa_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) {q : ℂ[X]} (hq : q ∈ polySubspace n) :
    ‖polyMulLp p f (opa p hp1 hp_top n f g hf) - g‖ ≤ ‖polyMulLp p f q - g‖ :=
  (isOPA_iff_forall_le.mp (opa_isOPA hp1 hp_top n f g hf)).2 q hq

/-- Uniqueness characterization: $Q = q_{n,p}[f, g]$ iff $Q$ satisfies `IsOPA`. -/
theorem eq_opa_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) {Q : ℂ[X]} :
    Q = opa p hp1 hp_top n f g hf ↔ IsOPA p n f g Q := by
  constructor
  · rintro rfl; exact opa_isOPA hp1 hp_top n f g hf
  · intro hQ; exact (existsUnique_isOPA hp1 hp_top n f g hf).choose_spec.2 Q hQ

/-- Symmetric uniqueness characterization: $q_{n,p}[f, g] = Q$ iff $Q$ satisfies `IsOPA`. -/
theorem opa_eq_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) {Q : ℂ[X]} :
    opa p hp1 hp_top n f g hf = Q ↔ IsOPA p n f g Q := by
  rw [eq_comm, eq_opa_iff]

/-- Identification of $q_{n,p}[f, g] \cdot f$ with the Chebyshev projection of $g$ onto
$f\mathcal{P}_n$. -/
theorem polyMulLp_opa_eq_chebyshevProj {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) :
    polyMulLp p f (opa p hp1 hp_top n f g hf) =
      NormedSpace.chebyshevProj (isChebyshev_polyMulSubspace hp1 hp_top n f) g :=
  (NormedSpace.eq_chebyshevProj_iff (isChebyshev_polyMulSubspace hp1 hp_top n f)).mpr
    (isOPA_iff_mem_metricProjSet.mp (opa_isOPA hp1 hp_top n f g hf)).2

/-- Monotonicity of the OPA approximation error in the degree $n$. -/
theorem norm_opa_sub_mono {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {m n : ℕ} (hmn : m ≤ n) (f g : LpCircle p) (hf : f ≠ 0) :
    ‖polyMulLp p f (opa p hp1 hp_top n f g hf) - g‖ ≤
      ‖polyMulLp p f (opa p hp1 hp_top m f g hf) - g‖ :=
  opa_norm_le hp1 hp_top n f g hf (polySubspace_mono hmn (opa_mem_polySubspace hp1 hp_top m f g hf))

/-- Comparing with $q = 0$ shows $\|q_{n,p}[f, g] f - g\|_p \le \|g\|_p$. -/
theorem norm_opa_sub_le_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (n : ℕ) (f g : LpCircle p) (hf : f ≠ 0) :
    ‖polyMulLp p f (opa p hp1 hp_top n f g hf) - g‖ ≤ ‖g‖ := by
  have h := opa_norm_le hp1 hp_top n f g hf (Submodule.zero_mem (polySubspace n))
  simpa using h

/-! ### Section 3: Hardy Space Compatibility and Auxiliary Weights -/

private lemma differentiableOn_poly_ball (q : ℂ[X]) :
    DifferentiableOn ℂ (fun z : ℂ ↦ q.eval z) (ball (0 : ℂ) 1) :=
  q.differentiable.differentiableOn

private lemma bddAbove_norm_poly_ball (q : ℂ[X]) :
    BddAbove ((fun z : ℂ ↦ ‖q.eval z‖) '' ball (0 : ℂ) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    q.continuous.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hC z (ball_subset_closedBall hz)

/-- Multiplication of $f \in H^p(\mathbb{D})$ by a polynomial $q \in \mathbb{C}[X]$. -/
noncomputable def polyMulHardy (p : ℝ) [Fact (1 ≤ p)] (q : ℂ[X])
    (f : Complex.DiskHardySpace p) : Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.mulOp p (fun z ↦ q.eval z)
    (differentiableOn_poly_ball q) (bddAbove_norm_poly_ball q) f

/-- Evaluation of `polyMulHardy` inside the open unit disk. -/
@[simp]
theorem polyMulHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (q : ℂ[X])
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    polyMulHardy p q f z = q.eval z * f z :=
  Complex.DiskHardySpace.mulOp_apply_of_mem (differentiableOn_poly_ball q)
    (bddAbove_norm_poly_ball q) f hz

/-- Evaluation of `polyMulHardy` at $0$. -/
theorem polyMulHardy_apply_zero (p : ℝ) [Fact (1 ≤ p)] (q : ℂ[X])
    (f : Complex.DiskHardySpace p) :
    polyMulHardy p q f 0 = q.eval 0 * f 0 :=
  polyMulHardy_apply_of_mem p q f (mem_ball_self zero_lt_one)

/-- The constant function $1$ in `Complex.DiskHardySpace p`. -/
noncomputable def constOneHardy (p : ℝ) [Fact (1 ≤ p)] : Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.monomial p 0

/-- Evaluation of `constOneHardy` inside the open unit disk. -/
@[simp]
theorem constOneHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    constOneHardy p z = 1 := by
  simpa [constOneHardy] using Complex.DiskHardySpace.monomial_apply_of_mem (p := p) 0 hz

/-- The boundary value of `constOneHardy p` is `constOneLp (ENNReal.ofReal p)`. -/
theorem boundaryLp_constOneHardy (p : ℝ) [Fact (1 ≤ p)] :
    Complex.DiskHardySpace.boundaryLp p (constOneHardy p) = constOneLp (ENNReal.ofReal p) := by
  have ht := Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p (constOneHardy p)
  refine tendsto_nhds_unique ht ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [dite_eq_left hr]
  apply Lp.ext
  filter_upwards [Complex.DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2 (constOneHardy p),
    constOneLp_ae_eq (ENNReal.ofReal p)] with θ h1 h2
  have hmem : (r : ℂ) * circleZ θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr.2
  rw [h2, h1, constOneHardy_apply_of_mem p hmem]

private lemma norm_le_mul_norm_of_ae_norm_le {p : ℝ≥0∞} {u v : LpCircle p} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ᵐ θ ∂circleMeasure, ‖u θ‖ ≤ c * ‖v θ‖) :
    ‖u‖ ≤ c * ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have he : eLpNorm (u : AddCircle (1 : ℝ) → ℂ) p circleMeasure ≤
      eLpNorm (c • (v : AddCircle (1 : ℝ) → ℂ)) p circleMeasure := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable u) ?_
    filter_upwards [h] with θ hθ
    simpa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hθ
  have hto : (eLpNorm (u : AddCircle (1 : ℝ) → ℂ) p circleMeasure).toReal ≤
      (ENNReal.ofReal c * eLpNorm (v : AddCircle (1 : ℝ) → ℂ) p circleMeasure).toReal := by
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top v))
      (he.trans ?_)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hto

/-- Compatibility of `polyMulLp` with `polyMulHardy` via `Complex.DiskHardySpace.boundaryLp`. -/
theorem boundaryLp_polyMulHardy (p : ℝ) [Fact (1 ≤ p)] (q : ℂ[X])
    (f : Complex.DiskHardySpace p) :
    Complex.DiskHardySpace.boundaryLp p (polyMulHardy p q f) =
      polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) q := by
  have hbf := Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p f
  have hbq := Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p (polyMulHardy p q f)
  refine tendsto_nhds_unique hbq ?_
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    q.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn (fun z : ℂ ↦ q.eval z) (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous q.continuous.continuousOn
  have hδ_pos : 0 < ε / (2 * (‖f‖ + 1)) := by positivity
  obtain ⟨δ, hδ, hq_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (‖f‖ + 1))) hδ_pos
  have hbf_ev := (Metric.tendsto_nhds.mp hbf) (ε / (2 * (M + 1))) (by positivity)
  have hr_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 1 - δ < r := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hδ)] with r hr
    exact hr.1
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hbf_ev, hr_ev] with r hr hbf_r hr_δ
  rw [dite_eq_left hr] at hbf_r ⊢
  rw [dist_eq_norm] at hbf_r ⊢
  set fr := Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 f
  set g₁ := Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 (polyMulHardy p q f)
  set g₂ := polyMulLp (ENNReal.ofReal p) fr q
  set g₃ := polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) q
  have htri : ‖g₁ - g₃‖ ≤ ‖g₁ - g₂‖ + ‖g₂ - g₃‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (g₁ - g₂) (g₂ - g₃)
  have h12 : ‖g₁ - g₂‖ ≤ ε / (2 * (‖f‖ + 1)) * ‖f‖ := by
    have hle1 : ‖g₁ - g₂‖ ≤ ε / (2 * (‖f‖ + 1)) * ‖fr‖ := by
      refine norm_le_mul_norm_of_ae_norm_le hδ_pos.le ?_
      filter_upwards [Lp.coeFn_sub g₁ g₂,
        Complex.DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2 (polyMulHardy p q f),
        polyMulLp_ae_eq (ENNReal.ofReal p) fr q,
        Complex.DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2 f] with θ hsub hg1 hg2 hf_r
      have hmem : (r : ℂ) * circleZ θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr.2
      rw [hsub, Pi.sub_apply, hg1, hg2, hf_r, polyMulHardy_apply_of_mem p q f hmem, ← sub_mul,
        norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hdist : dist ((r : ℂ) * circleZ θ) (circleZ θ) < δ := by
        rw [dist_eq_norm, show (r : ℂ) * circleZ θ - circleZ θ = ((r - 1 : ℝ) : ℂ) * circleZ θ
          by push_cast; ring, norm_mul, Complex.norm_real, PolydiscHardyCore.norm_circleChar,
          mul_one, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2)]
        linarith
      have hcl1 : (r : ℂ) * circleZ θ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hmem
      have hcl2 : circleZ θ ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]
      simpa only [dist_eq_norm] using (hq_uc _ hcl1 _ hcl2 hdist).le
    have hrad_le : ‖fr‖ ≤ ‖f‖ := by
      rw [Complex.DiskHardySpace.norm_radialSliceLp]
      exact Complex.DiskHardySpace.norm_radDil_le r hr.1 hr.2 f
    exact hle1.trans (mul_le_mul_of_nonneg_left hrad_le hδ_pos.le)
  have h23 : ‖g₂ - g₃‖ ≤ M * ‖fr - Complex.DiskHardySpace.boundaryLp p f‖ := by
    set d := fr - Complex.DiskHardySpace.boundaryLp p f
    have hd : g₂ - g₃ = polyMulLp (ENNReal.ofReal p) d q := by
      have hadd := polyMulLp_add_left (ENNReal.ofReal p) d (Complex.DiskHardySpace.boundaryLp p f) q
      rw [show d + Complex.DiskHardySpace.boundaryLp p f = fr from sub_add_cancel _ _] at hadd
      exact (eq_sub_of_add_eq hadd.symm).symm
    rw [hd]
    refine norm_le_mul_norm_of_ae_norm_le hM0 ?_
    filter_upwards [polyMulLp_ae_eq (ENNReal.ofReal p) d q] with θ hθ
    rw [hθ, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hM (circleZ θ) (by rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]))
      (norm_nonneg _)
  have h12_lt : ‖g₁ - g₂‖ < ε / 2 := by
    refine h12.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg f]
  have h23_lt : ‖g₂ - g₃‖ < ε / 2 := by
    have h1 : M * ‖fr - Complex.DiskHardySpace.boundaryLp p f‖ ≤
        (M + 1) * ‖fr - Complex.DiskHardySpace.boundaryLp p f‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : (M + 1) * ‖fr - Complex.DiskHardySpace.boundaryLp p f‖ <
        (M + 1) * (ε / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_left hbf_r (by positivity)
    have h3 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
      field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
    linarith
  linarith

/-- Complex signum function $\mathrm{sgn}(z) = z / |z|$ for $z \neq 0$ and $0$ for $z = 0$. -/
noncomputable def complexSgn (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / (‖z‖ : ℂ)

/-- Definitional formula for `complexSgn`. -/
theorem complexSgn_def (z : ℂ) :
    complexSgn z = if z = 0 then 0 else z / (‖z‖ : ℂ) := by
  simp only [complexSgn]

/-- `complexSgn 0 = 0`. -/
@[simp]
theorem complexSgn_zero : complexSgn 0 = 0 := by
  simp [complexSgn]

/-- `complexSgn` at a nonzero complex number. -/
theorem complexSgn_of_ne_zero {z : ℂ} (hz : z ≠ 0) : complexSgn z = z / (‖z‖ : ℂ) := by
  simp [complexSgn, hz]

/-- Norm of `complexSgn z` is $1$ when $z \neq 0$. -/
theorem norm_complexSgn_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖complexSgn z‖ = 1 := by
  rw [complexSgn_of_ne_zero hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

/-- Identity $|z|^{p-1} \mathrm{sgn}(z) = |z|^{p-2} z$ for all $p \in \mathbb{R}$ and
$z \in \mathbb{C}$. -/
theorem norm_rpow_mul_complexSgn {p : ℝ} (z : ℂ) :
    ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn z = ((‖z‖ ^ (p - 2) : ℝ) : ℂ) * z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [complexSgn_of_ne_zero hz]
    have hnz : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
    have hnzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
    have hpow : ‖z‖ ^ (p - 1) = ‖z‖ ^ (p - 2) * ‖z‖ := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_one]
    rw [hpow, Complex.ofReal_mul]
    field_simp [hnzC]

/-- Predicate asserting that a polynomial $Q \in \mathbb{C}[X]$ has no zeros in a set $s$. -/
def ZeroFreeOn (s : Set ℂ) (Q : ℂ[X]) : Prop :=
  ∀ z ∈ s, Q.eval z ≠ 0

/-- Definitional equivalence for `ZeroFreeOn`. -/
@[simp]
theorem zeroFreeOn_iff (s : Set ℂ) (Q : ℂ[X]) :
    ZeroFreeOn s Q ↔ ∀ z ∈ s, Q.eval z ≠ 0 := Iff.rfl

private lemma measurable_cpow_real_const (α : ℝ) :
    Measurable fun z : ℂ ↦ z ^ (α : ℂ) := by
  have heq : (fun z : ℂ ↦ z ^ (α : ℂ)) =
      fun z ↦ if z = 0 then (if (α : ℂ) = 0 then 1 else 0)
        else Complex.exp (Complex.log z * α) := by
    funext z; exact Complex.cpow_def z (α : ℂ)
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))

private lemma norm_cpow_half_sub_two_sq {p : ℝ} (hp2 : 2 ≤ p) (z : ℂ) :
    ‖z ^ (((p - 2) / 2 : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ (p - 2) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · simp
  · by_cases hz : z = 0
    · have hne : (((p - 2) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [hz, Complex.zero_cpow hne, norm_zero, zero_pow two_ne_zero,
        Real.zero_rpow (show p - 2 ≠ 0 by linarith)]
    · rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg z)]
      ring_nf

/-- Conversion from `2 ≤ p` to `1 < ENNReal.ofReal p`. -/
theorem one_lt_ofReal_of_two_le {p : ℝ} (hp2 : 2 ≤ p) : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

private lemma memLp_opaWeight {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) :
    let F : LpCircle (ENNReal.ofReal p) :=
      polyMulLp (ENNReal.ofReal p) f (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2)
        ENNReal.ofReal_ne_top n f (constOneLp (ENNReal.ofReal p)) hf) -
        constOneLp (ENNReal.ofReal p)
    MemLp (fun θ ↦ (F θ) ^ (((p - 2) / 2 : ℝ) : ℂ)) 2 circleMeasure := by
  intro F
  have : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hmeas : AEStronglyMeasurable (fun θ ↦ (F θ) ^ (((p - 2) / 2 : ℝ) : ℂ)) circleMeasure :=
    ((measurable_cpow_real_const ((p - 2) / 2)).comp_aemeasurable
      (Lp.aestronglyMeasurable F).aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hF_int : Integrable (fun θ ↦ ‖F θ‖ ^ p) circleMeasure :=
    (Lp.memLp F).integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
      |>.congr (Eventually.of_forall fun θ ↦ by simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)])
  refine (hF_int.add (integrable_const (1 : ℝ))).mono'
    (hmeas.norm.pow 2) (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_cpow_half_sub_two_sq hp2]
  change ‖F θ‖ ^ (p - 2) ≤ ‖F θ‖ ^ p + 1
  by_cases h1 : ‖F θ‖ ≤ 1
  · have hle : ‖F θ‖ ^ (p - 2) ≤ 1 := Real.rpow_le_one (norm_nonneg _) h1 (by linarith)
    linarith [Real.rpow_nonneg (norm_nonneg (F θ)) p]
  · push Not at h1
    have hle : ‖F θ‖ ^ (p - 2) ≤ ‖F θ‖ ^ p :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    linarith

private lemma memLp_opaWeightMul {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) :
    let F : LpCircle (ENNReal.ofReal p) :=
      polyMulLp (ENNReal.ofReal p) f (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2)
        ENNReal.ofReal_ne_top n f (constOneLp (ENNReal.ofReal p)) hf) -
        constOneLp (ENNReal.ofReal p)
    MemLp (fun θ ↦ f θ * (F θ) ^ (((p - 2) / 2 : ℝ) : ℂ)) 2 circleMeasure := by
  intro F
  have hmeas : AEStronglyMeasurable (fun θ ↦ f θ * (F θ) ^ (((p - 2) / 2 : ℝ) : ℂ)) circleMeasure :=
    (Lp.aestronglyMeasurable f).mul
      ((measurable_cpow_real_const ((p - 2) / 2)).comp_aemeasurable
        (Lp.aestronglyMeasurable F).aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hf_int : Integrable (fun θ ↦ ‖f θ‖ ^ p) circleMeasure :=
    (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
      |>.congr (Eventually.of_forall fun θ ↦ by simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)])
  have hF_int : Integrable (fun θ ↦ ‖F θ‖ ^ p) circleMeasure :=
    (Lp.memLp F).integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
      |>.congr (Eventually.of_forall fun θ ↦ by simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)])
  refine (hf_int.add hF_int).mono' (hmeas.norm.pow 2) (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, norm_cpow_half_sub_two_sq hp2]
  change ‖f θ‖ ^ 2 * ‖F θ‖ ^ (p - 2) ≤ ‖f θ‖ ^ p + ‖F θ‖ ^ p
  set a := ‖f θ‖
  set b := ‖F θ‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_two]
    linarith [sq_nonneg b]
  · by_cases hab : a ≤ b
    · have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      have h2 : a ^ 2 * b ^ (p - 2) ≤ b ^ 2 * b ^ (p - 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb _)
      have h3 : b ^ 2 * b ^ (p - 2) = b ^ p := by
        by_cases hb0 : b = 0
        · simp [hb0, Real.zero_rpow (show p - 2 ≠ 0 by linarith),
            Real.zero_rpow (show p ≠ 0 by linarith)]
        · rw [← Real.rpow_natCast b 2, ← Real.rpow_add (lt_of_le_of_ne hb (Ne.symm hb0))]
          congr 1; ring
      linarith [Real.rpow_nonneg ha p]
    · push Not at hab
      have h1 : b ^ (p - 2) ≤ a ^ (p - 2) := Real.rpow_le_rpow hb hab.le (by linarith)
      have h2 : a ^ 2 * b ^ (p - 2) ≤ a ^ 2 * a ^ (p - 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
      have h3 : a ^ 2 * a ^ (p - 2) = a ^ p := by
        have ha0 : 0 < a := lt_of_le_of_lt hb hab
        rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]
        congr 1; ring
      linarith [Real.rpow_nonneg hb p]

/-- For $2 \le p < \infty$, the $L^2(\mathbb{T})$ weight
$g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2}$. -/
noncomputable def opaWeight (p : ℝ) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) : LpCircle 2 :=
  (memLp_opaWeight hp2 n f hf).toLp _

/-- Almost-everywhere evaluation of `opaWeight`. -/
theorem opaWeight_ae_eq {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) :
    let F : LpCircle (ENNReal.ofReal p) :=
      polyMulLp (ENNReal.ofReal p) f (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2)
        ENNReal.ofReal_ne_top n f (constOneLp (ENNReal.ofReal p)) hf) -
        constOneLp (ENNReal.ofReal p)
    (opaWeight p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      fun θ ↦ (F θ) ^ (((p - 2) / 2 : ℝ) : ℂ) :=
  (memLp_opaWeight hp2 n f hf).coeFn_toLp

/-- For $2 \le p < \infty$, the product $f g \in L^2(\mathbb{T})$ where $g = \text{opaWeight}$. -/
noncomputable def opaWeightMul (p : ℝ) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) : LpCircle 2 :=
  (memLp_opaWeightMul hp2 n f hf).toLp _

/-- Almost-everywhere evaluation of `opaWeightMul` as $f \cdot g$. -/
theorem opaWeightMul_ae_eq {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) :
    (opaWeightMul p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      fun θ ↦ f θ * (opaWeight p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) θ := by
  filter_upwards [(memLp_opaWeightMul hp2 n f hf).coeFn_toLp,
    opaWeight_ae_eq hp2 n f hf] with θ h1 h2
  change ((memLp_opaWeightMul hp2 n f hf).toLp _ : AddCircle (1 : ℝ) → ℂ) θ = _
  rw [h1, h2]

/-- Pointwise a.e. identity $|g|^2 = |q_{n,p}[f, 1] f - 1|^{p-2}$. -/
theorem norm_sq_opaWeight_ae_eq {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) :
    let F : LpCircle (ENNReal.ofReal p) :=
      polyMulLp (ENNReal.ofReal p) f (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2)
        ENNReal.ofReal_ne_top n f (constOneLp (ENNReal.ofReal p)) hf) -
        constOneLp (ENNReal.ofReal p)
    ∀ᵐ θ ∂circleMeasure,
      ‖(opaWeight p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 2 = ‖F θ‖ ^ (p - 2) := by
  intro F
  filter_upwards [opaWeight_ae_eq hp2 n f hf] with θ hθ
  rw [hθ, norm_cpow_half_sub_two_sq hp2]

/-- Pointwise a.e. identity $g \cdot \overline{g} = |q_{n,p}[f, 1] f - 1|^{p-2}$. -/
theorem opaWeight_mul_conj_ae_eq {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) :
    let F : LpCircle (ENNReal.ofReal p) :=
      polyMulLp (ENNReal.ofReal p) f (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2)
        ENNReal.ofReal_ne_top n f (constOneLp (ENNReal.ofReal p)) hf) -
        constOneLp (ENNReal.ofReal p)
    ∀ᵐ θ ∂circleMeasure,
      (opaWeight p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) θ *
          star ((opaWeight p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) θ) =
        ((‖F θ‖ ^ (p - 2) : ℝ) : ℂ) := by
  intro F
  filter_upwards [norm_sq_opaWeight_ae_eq hp2 n f hf] with θ hθ
  rw [← hθ, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

end Papers.arxiv_2112_14002
