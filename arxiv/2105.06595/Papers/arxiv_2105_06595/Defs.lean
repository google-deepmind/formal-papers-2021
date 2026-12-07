module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Chen, Thomas Trogdon, Shashanka
   Ubaru, "Analysis of stochastic Lanczos quadrature for spectrum approximation",
   arXiv:2105.06595 (v2), https://arxiv.org/abs/2105.06595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Core Spectral Measure, CDF, Moment, and Distance Definitions

Foundational definitions and API lemmas for `arXiv:2105.06595v2` ("Analysis of stochastic Lanczos
quadrature for spectrum approximation" by Tyler Chen, Thomas Trogdon, and Shashanka Ubaru),
formalized in Lean under standard Lean axioms:

1. **CESM, Weighted CESM, and Extreme Eigenvalues**: `cesm`, `weightedCesm`,
   `weightedCesm_eq_sum_of_orthonormalBasis`, `cesm_eq_sum_of_eigenvalues`, `maxEig`, `minEig`,
   `spectralDiameter`, and `sampleAvg`.
2. **Step CDFs, Support, Moments, and Distances**: `stepCdf`, `measureOfCdf`, `ConstantOffIcc`,
   `MomentsEqualUpTo`, `ksDist`, `wassersteinDist`, and `wassersteinDist_le_mul_ksDist`.

## Source correspondence

- `lanczos_spec_body.tex` Section 1 (lines 14–217).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2105_06595

private lemma ite_one_zero_eq_one {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ℝ) else 0) = 1 := by simp [h]

private lemma ite_one_zero_eq_zero {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (1 : ℝ) else 0) = 0 := by simp [h]

/-! ### 1. Cumulative Empirical Spectral Measure (CESM) and Weighted CESM -/

section SpectralMeasures

/-- Cumulative empirical spectral measure $\Phi[\mathbf{A}](x) =
n^{-1} \sum_{i=1}^n \mathbf{1}[\lambda_i \le x]$ of a real symmetric $n \times n$ matrix. -/
noncomputable def cesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if hA.eigenvalues i ≤ x then 1 else 0

/-- Definitional unfolding of `cesm`. -/
theorem cesm_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    cesm hA = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if hA.eigenvalues i ≤ x then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `cesm`. -/
@[simp, grind =]
theorem cesm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (x : ℝ) :
    cesm hA x = (n : ℝ)⁻¹ * ∑ i : Fin n, if hA.eigenvalues i ≤ x then 1 else 0 := by
  rfl

/-- Weighted CESM $\Psi[\mathbf{A}, \mathbf{v}](x) = \sum_{i=1}^n \langle \mathbf{v},
\mathbf{u}_i \rangle^2 \mathbf{1}[\lambda_i \le x]$ of a real symmetric matrix and vector. -/
noncomputable def weightedCesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) : ℝ :=
  ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 *
    if hA.eigenvalues i ≤ x then 1 else 0

/-- Definitional unfolding of `weightedCesm`. -/
theorem weightedCesm_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedCesm hA v = fun x ↦
      ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 *
        if hA.eigenvalues i ≤ x then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `weightedCesm`. -/
@[simp, grind =]
theorem weightedCesm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    weightedCesm hA v x =
      ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 *
        if hA.eigenvalues i ≤ x then 1 else 0 := by
  rfl

private lemma aeval_toEuclideanLin_eq_eval_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hu : A *ᵥ u.ofLp = μ • u.ofLp) (P : ℝ[X]) :
    Polynomial.aeval A.toEuclideanLin P u = (P.eval μ) • u := by
  have hlin : A.toEuclideanLin u = μ • u := by
    apply WithLp.ofLp_injective 2; ext i; change (A *ᵥ u.ofLp) i = (μ • u.ofLp) i; rw [hu]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial k a =>
    induction k with
    | zero => simp [Algebra.algebraMap_eq_smul_one]
    | succ k ih =>
      rw [← C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc]
      simp only [map_mul, mul_apply_eq_comp, aeval_X, hlin, map_smul, C_mul_X_pow_eq_monomial, ih,
        smul_smul, eval_mul, eval_X, mul_comm (eval μ _)]

private lemma inner_aeval_toEuclideanLin_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hb : ∀ i : Fin n, A *ᵥ (b i).ofLp = lam i • (b i).ofLp)
    (v : EuclideanSpace ℝ (Fin n)) (P : ℝ[X]) :
    inner ℝ v (Polynomial.aeval A.toEuclideanLin P v) =
      ∑ i : Fin n, (inner ℝ v (b i)) ^ 2 * P.eval (lam i) := by
  have hmap : Polynomial.aeval A.toEuclideanLin P v =
      ∑ i : Fin n, (inner ℝ (b i) v * P.eval (lam i)) • b i := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, aeval_toEuclideanLin_eq_eval_smul A (hb i), smul_smul]
  rw [hmap, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, real_inner_comm (b i) v, sq]; ring

/-- Basis-invariance of `weightedCesm` across any orthonormal eigenbasis of `A`. -/
theorem weightedCesm_eq_sum_of_orthonormalBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (hb : ∀ i : Fin n, A *ᵥ (b i).ofLp = lam i • (b i).ofLp)
    (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    weightedCesm hA v x =
      ∑ i : Fin n, (inner ℝ v (b i)) ^ 2 * if lam i ≤ x then 1 else 0 := by
  classical
  let S : Finset ℝ := (Finset.univ.image hA.eigenvalues) ∪ (Finset.univ.image lam)
  let P : ℝ[X] := Lagrange.interpolate S id fun y ↦ if y ≤ x then 1 else 0
  have hP : ∀ y ∈ S, P.eval y = if y ≤ x then 1 else 0 := fun y hy ↦
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hy
  have h1 := inner_aeval_toEuclideanLin_eq_sum A hA.eigenvectorBasis hA.eigenvalues
    hA.mulVec_eigenvectorBasis v P
  have h2 := inner_aeval_toEuclideanLin_eq_sum A b lam hb v P
  rw [weightedCesm_apply]
  calc ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 *
        (if hA.eigenvalues i ≤ x then 1 else 0)
    _ = ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 * P.eval (hA.eigenvalues i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    _ = ∑ i : Fin n, (inner ℝ v (b i)) ^ 2 * P.eval (lam i) := h1.symm.trans h2
    _ = ∑ i : Fin n, (inner ℝ v (b i)) ^ 2 * (if lam i ≤ x then 1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

/-- Two real symmetric matrices with equal characteristic polynomials have the same CESM. -/
theorem cesm_eq_sum_of_eigenvalues {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    cesm hA = cesm hB := by
  have heig : hA.eigenvalues = hB.eigenvalues := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr hchar
  ext x; simp [cesm_apply, heig]

/-- Largest eigenvalue $\lambda_{\max}[\mathbf{A}]$ (totalized to `0` when $n = 0$). -/
noncomputable def maxEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hA.eigenvalues else 0

/-- Definitional unfolding of `maxEig` when $n > 0$. -/
theorem maxEig_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    maxEig hA = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hA.eigenvalues := by
  simp [maxEig, hn]

/-- Smallest eigenvalue $\lambda_{\min}[\mathbf{A}]$ (totalized to `0` when $n = 0$). -/
noncomputable def minEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  if hn : 0 < n then Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hA.eigenvalues else 0

/-- Definitional unfolding of `minEig` when $n > 0$. -/
theorem minEig_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    minEig hA = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hA.eigenvalues := by
  simp [minEig, hn]

/-- Spectral diameter
$I[\mathbf{A}] := |\lambda_{\max}[\mathbf{A}] - \lambda_{\min}[\mathbf{A}]|$. -/
noncomputable def spectralDiameter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  |maxEig hA - minEig hA|

/-- Definitional unfolding of `spectralDiameter`. -/
theorem spectralDiameter_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    spectralDiameter hA = |maxEig hA - minEig hA| := by
  rfl

/-- Every eigenvalue of `A` is at least `minEig hA`. -/
theorem minEig_le_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) : minEig hA ≤ hA.eigenvalues i := by
  rw [minEig]; split_ifs with hn
  · exact Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)
  · exact absurd i.pos hn

/-- Every eigenvalue of `A` is at most `maxEig hA`. -/
theorem eigenvalues_le_maxEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) : hA.eigenvalues i ≤ maxEig hA := by
  rw [maxEig]; split_ifs with hn
  · exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)
  · exact absurd i.pos hn

/-- For $n > 0$, `maxEig hA ≤ b` iff every eigenvalue is at most `b`. -/
theorem maxEig_le_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n)
    {b : ℝ} : maxEig hA ≤ b ↔ ∀ i : Fin n, hA.eigenvalues i ≤ b := by
  refine ⟨fun h i ↦ (eigenvalues_le_maxEig hA i).trans h, fun h ↦ ?_⟩
  rw [maxEig_def hA hn]
  exact Finset.sup'_le _ _ fun i _ ↦ h i

/-- For $n > 0$, `a ≤ minEig hA` iff `a` is at most every eigenvalue. -/
theorem le_minEig_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n)
    {a : ℝ} : a ≤ minEig hA ↔ ∀ i : Fin n, a ≤ hA.eigenvalues i := by
  refine ⟨fun h i ↦ h.trans (minEig_le_eigenvalues hA i), fun h ↦ ?_⟩
  rw [minEig_def hA hn]
  exact Finset.le_inf' _ _ fun i _ ↦ h i

/-- For $n > 0$, `minEig hA ≤ maxEig hA`. -/
theorem minEig_le_maxEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) : minEig hA ≤ maxEig hA :=
  (minEig_le_eigenvalues hA ⟨0, hn⟩).trans (eigenvalues_le_maxEig hA ⟨0, hn⟩)

/-- `spectralDiameter hA` is always nonnegative. -/
theorem spectralDiameter_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    0 ≤ spectralDiameter hA := by
  rw [spectralDiameter_def]; exact abs_nonneg _

/-- For $n > 0$, `spectralDiameter hA = maxEig hA - minEig hA`. -/
theorem spectralDiameter_eq_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) : spectralDiameter hA = maxEig hA - minEig hA :=
  abs_of_nonneg (sub_nonneg.mpr (minEig_le_maxEig hA hn))

/-- Sample average $\langle x_i \rangle := m^{-1} \sum_{i=1}^m x_i$ on `Fin m`. -/
noncomputable def sampleAvg {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f i

/-- Definitional unfolding of `sampleAvg`. -/
theorem sampleAvg_def {m : ℕ} (f : Fin m → ℝ) :
    sampleAvg f = (m : ℝ)⁻¹ * ∑ i : Fin m, f i := by
  rfl

/-- Sample average of a constant family on `Fin m` for $m > 0$. -/
theorem sampleAvg_const {m : ℕ} (hm : 0 < m) (c : ℝ) :
    sampleAvg (fun _ : Fin m ↦ c) = c := by
  rw [sampleAvg_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- Monotonicity of `sampleAvg`. -/
theorem sampleAvg_le_sampleAvg {m : ℕ} {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) :
    sampleAvg f ≤ sampleAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)

/-- Nonnegativity of `sampleAvg`. -/
theorem sampleAvg_nonneg {m : ℕ} {f : Fin m → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ sampleAvg f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h i)

/-- Triangle inequality for `sampleAvg`. -/
theorem abs_sampleAvg_le {m : ℕ} (f : Fin m → ℝ) : |sampleAvg f| ≤ sampleAvg fun i ↦ |f i| := by
  rw [sampleAvg_def, sampleAvg_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f Finset.univ) (by positivity)

end SpectralMeasures

/-! ### 2. Step CDFs, Distribution Functions, Support, Moments, and Distances -/

section CdfAndDistances

/-- Step distribution function $\sum_{j=1}^k d_j \mathbf{1}[\theta_j \le x]$. -/
noncomputable def stepCdf {k : ℕ} (θ d : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin k, d j * if θ j ≤ x then 1 else 0

/-- Definitional unfolding of `stepCdf`. -/
theorem stepCdf_def {k : ℕ} (θ d : Fin k → ℝ) :
    stepCdf θ d = fun x ↦ ∑ j : Fin k, d j * if θ j ≤ x then 1 else 0 := by rfl

/-- Pointwise evaluation of `stepCdf`. -/
@[simp, grind =]
theorem stepCdf_apply {k : ℕ} (θ d : Fin k → ℝ) (x : ℝ) :
    stepCdf θ d x = ∑ j : Fin k, d j * if θ j ≤ x then 1 else 0 := by rfl

private lemma tendsto_sum_univ {m : ℕ} {α : Type*} {l : Filter α} {f : Fin m → α → ℝ}
    {a : Fin m → ℝ} (h : ∀ i, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i : Fin m, f i x) l (𝓝 (∑ i : Fin m, a i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih => simp_rw [Fin.sum_univ_succ]; exact (h 0).add (ih (fun i ↦ h i.succ))

private lemma continuousWithinAt_indicator_le_Ici (c x : ℝ) :
    ContinuousWithinAt (fun y : ℝ ↦ if c ≤ y then (1 : ℝ) else 0) (Set.Ici x) x := by
  by_cases hcx : c ≤ x
  · exact continuousWithinAt_const.congr
      (fun y hy ↦ ite_one_zero_eq_one (hcx.trans hy)) (ite_one_zero_eq_one hcx)
  · have hev : (fun y : ℝ ↦ if c ≤ y then (1 : ℝ) else 0) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hcx)] with y hy
      exact ite_one_zero_eq_zero (not_le_of_gt hy)
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- `stepCdf θ d` is monotone nondecreasing whenever all weights `d j` are nonnegative. -/
theorem monotone_stepCdf {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j) :
    Monotone (stepCdf θ d) := by
  intro x y hxy
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hd j)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hxy) h2
  · exact zero_le_one
  · exact le_rfl

/-- `stepCdf θ d` is right-continuous at every real point. -/
theorem continuousWithinAt_stepCdf_Ici {k : ℕ} (θ d : Fin k → ℝ) (x : ℝ) :
    ContinuousWithinAt (stepCdf θ d) (Set.Ici x) x :=
  tendsto_sum_univ fun j ↦
    continuousWithinAt_const.mul (continuousWithinAt_indicator_le_Ici (θ j) x)

/-- `stepCdf θ d` tends to `0` at `-∞`. -/
theorem tendsto_stepCdf_atBot {k : ℕ} (θ d : Fin k → ℝ) :
    Tendsto (stepCdf θ d) atBot (𝓝 0) := by
  rw [← (by simp : ∑ _j : Fin k, (0 : ℝ) = 0)]
  refine tendsto_sum_univ fun j ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (θ j)] with x hx; simp [not_le_of_gt hx]

/-- `stepCdf θ d` tends to `∑ j, d j` at `+∞`. -/
theorem tendsto_stepCdf_atTop_sum {k : ℕ} (θ d : Fin k → ℝ) :
    Tendsto (stepCdf θ d) atTop (𝓝 (∑ j : Fin k, d j)) := by
  refine tendsto_sum_univ fun j ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (θ j)] with x hx; simp [hx]

/-- `stepCdf θ d` tends to `1` at `+∞` when the weights sum to `1`. -/
theorem tendsto_stepCdf_atTop {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ} (hsum : ∑ j, d j = 1) :
    Tendsto (stepCdf θ d) atTop (𝓝 1) :=
  hsum ▸ tendsto_stepCdf_atTop_sum θ d

/-- `stepCdf θ d` is a CDF whenever all weights are nonnegative and sum to `1`. -/
theorem isCdf_stepCdf {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hsum : ∑ j, d j = 1) : IsCdf (stepCdf θ d) where
  monotone := monotone_stepCdf θ hd
  continuousWithinAt_Ici := continuousWithinAt_stepCdf_Ici θ d
  tendsto_atBot := tendsto_stepCdf_atBot θ d
  tendsto_atTop := tendsto_stepCdf_atTop θ hsum

/-- `cesm hA` equals the step CDF with uniform weights `n⁻¹` at `hA.eigenvalues`. -/
theorem cesm_eq_stepCdf {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    cesm hA = stepCdf hA.eigenvalues (fun _ ↦ (n : ℝ)⁻¹) := by
  ext x; rw [cesm_apply, stepCdf_apply, Finset.mul_sum]

/-- For $n > 0$, `cesm hA` is a CDF. -/
theorem isCdf_cesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    IsCdf (cesm hA) := by
  rw [cesm_eq_stepCdf hA]
  refine isCdf_stepCdf hA.eigenvalues (fun _ ↦ by positivity) ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- For any unit vector `v`, `weightedCesm hA v` is a CDF. -/
theorem isCdf_weightedCesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) : IsCdf (weightedCesm hA v) := by
  have heq : weightedCesm hA v =
      stepCdf hA.eigenvalues (fun i ↦ (inner ℝ v (hA.eigenvectorBasis i)) ^ 2) := rfl
  rw [heq]
  refine isCdf_stepCdf hA.eigenvalues (fun _ ↦ sq_nonneg _) ?_
  have hparseval := hA.eigenvectorBasis.sum_sq_norm_inner_right v
  simp only [Real.norm_eq_abs, sq_abs, hv, one_pow] at hparseval
  simpa only [real_inner_comm v] using hparseval

/-- For $m > 0$, the sample average of $m$ CDFs is a CDF. -/
theorem isCdf_sampleAvg {m : ℕ} (hm : 0 < m) {F : Fin m → ℝ → ℝ} (hF : ∀ i, IsCdf (F i)) :
    IsCdf (fun x ↦ sampleAvg fun i ↦ F i x) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨fun x y hxy ↦ sampleAvg_le_sampleAvg fun i ↦ (hF i).monotone hxy, fun x ↦ ?_, ?_, ?_⟩
  · exact continuousWithinAt_const.mul
      (tendsto_sum_univ fun i ↦ (hF i).continuousWithinAt_Ici x)
  · rw [← (by simp : (m : ℝ)⁻¹ * ∑ _i : Fin m, (0 : ℝ) = 0)]
    exact tendsto_const_nhds.mul (tendsto_sum_univ fun i ↦ (hF i).tendsto_atBot)
  · rw [← (by simp [inv_mul_cancel₀ hm0] : (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) = 1)]
    exact tendsto_const_nhds.mul (tendsto_sum_univ fun i ↦ (hF i).tendsto_atTop)

/-- Canonical Lebesgue–Stieltjes Borel measure induced by a CDF `μ : ℝ → ℝ`. -/
noncomputable def measureOfCdf (μ : ℝ → ℝ) (hμ : IsCdf μ) : Measure ℝ :=
  hμ.toStieltjesFunction.measure

/-- Definitional unfolding of `measureOfCdf`. -/
theorem measureOfCdf_def (μ : ℝ → ℝ) (hμ : IsCdf μ) :
    measureOfCdf μ hμ = hμ.toStieltjesFunction.measure := by rfl

/-- `measureOfCdf μ hμ` is a probability measure. -/
theorem isProbabilityMeasure_measureOfCdf (μ : ℝ → ℝ) (hμ : IsCdf μ) :
    IsProbabilityMeasure (measureOfCdf μ hμ) :=
  hμ.isProbabilityMeasure_measure

/-- The CDF of `measureOfCdf μ hμ` recovers `μ`. -/
@[simp, grind =]
theorem cdf_measureOfCdf (μ : ℝ → ℝ) (hμ : IsCdf μ) :
    (cdf (measureOfCdf μ hμ) : ℝ → ℝ) = μ :=
  hμ.cdf_measure

/-- `measureOfCdf μ hμ` assigns measure `ENNReal.ofReal (μ x)` to `(-∞, x]`. -/
theorem measureOfCdf_Iic (μ : ℝ → ℝ) (hμ : IsCdf μ) (x : ℝ) :
    measureOfCdf μ hμ (Set.Iic x) = ENNReal.ofReal (μ x) := by
  have ht : Tendsto (hμ.toStieltjesFunction : ℝ → ℝ) atBot (𝓝 0) := by
    rw [hμ.coe_toStieltjesFunction]; exact hμ.tendsto_atBot
  rw [measureOfCdf_def, hμ.toStieltjesFunction.measure_Iic ht x, hμ.coe_toStieltjesFunction,
    sub_zero]

/-- `measureOfCdf (stepCdf θ d)` equals the weighted finite sum of Dirac measures. -/
theorem measureOfCdf_stepCdf_eq {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ j, d j = 1) (hν : IsCdf (stepCdf θ d)) :
    measureOfCdf (stepCdf θ d) hν =
      Measure.sum (fun j : Fin k ↦ ENNReal.ofReal (d j) • Measure.dirac (θ j)) := by
  let μs : Fin k → Measure ℝ := fun j ↦ ENNReal.ofReal (d j) • Measure.dirac (θ j)
  have hprob₁ : IsProbabilityMeasure (measureOfCdf (stepCdf θ d) hν) :=
    isProbabilityMeasure_measureOfCdf _ hν
  have hprob₂ : IsProbabilityMeasure (Measure.sum μs) := by
    refine ⟨?_⟩
    rw [Measure.sum_apply μs MeasurableSet.univ, tsum_fintype]
    simp only [μs, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hd j), hsum, ENNReal.ofReal_one]
  refine Measure.ext_of_Iic (measureOfCdf (stepCdf θ d) hν) (Measure.sum μs) fun a ↦ ?_
  rw [measureOfCdf_Iic, stepCdf_apply,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hd j) (by split_ifs <;> norm_num)),
    Measure.sum_apply μs measurableSet_Iic, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [μs, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  split_ifs <;> simp

/-- Integration against `measureOfCdf (stepCdf θ d) hν` reduces to a finite weighted sum. -/
theorem integral_measureOfCdf_stepCdf {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ j, d j = 1) (hν : IsCdf (stepCdf θ d)) (f : ℝ → ℝ) :
    ∫ x, f x ∂(measureOfCdf (stepCdf θ d) hν) = ∑ j : Fin k, d j * f (θ j) := by
  rw [measureOfCdf_stepCdf_eq θ hd hsum hν,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_lt_top.ne), tsum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, ENNReal.toReal_ofReal (hd j)]

/-- Every function `f : ℝ → ℝ` is integrable against `measureOfCdf (stepCdf θ d) hν`. -/
theorem integrable_measureOfCdf_stepCdf {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ j, d j = 1) (hν : IsCdf (stepCdf θ d)) (f : ℝ → ℝ) :
    Integrable f (measureOfCdf (stepCdf θ d) hν) := by
  rw [measureOfCdf_stepCdf_eq θ hd hsum hν]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_lt_top.ne) (hasSum_fintype _).summable

/-- A function `μ : ℝ → ℝ` is constant off `[a, b]` if `μ x = 0` for `x < a` and `μ x = 1`
for `x ≥ b`. -/
def ConstantOffIcc (μ : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x < a, μ x = 0) ∧ (∀ x ≥ b, μ x = 1)

/-- Definitional unfolding of `ConstantOffIcc`. -/
theorem constantOffIcc_def (μ : ℝ → ℝ) (a b : ℝ) :
    ConstantOffIcc μ a b ↔ (∀ x < a, μ x = 0) ∧ (∀ x ≥ b, μ x = 1) := Iff.rfl

/-- If `ConstantOffIcc μ a b` holds, then `a ≤ b`. -/
theorem le_of_constantOffIcc {μ : ℝ → ℝ} {a b : ℝ} (h : ConstantOffIcc μ a b) : a ≤ b := by
  by_contra hba; exact zero_ne_one ((h.1 b (lt_of_not_ge hba)).symm.trans (h.2 b le_rfl))

/-- For a CDF `μ`, `ConstantOffIcc μ a b` is equivalent to `μ` being constant on `(-∞, a)` and
on `(b, +∞)`. -/
theorem constantOffIcc_iff_constantOn {μ : ℝ → ℝ} (hμ : IsCdf μ) (a b : ℝ) :
    ConstantOffIcc μ a b ↔
      (∀ x ∈ Set.Iio a, ∀ y ∈ Set.Iio a, μ x = μ y) ∧
      (∀ x ∈ Set.Ioi b, ∀ y ∈ Set.Ioi b, μ x = μ y) := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun x hx y hy ↦ (h0 x hx).trans (h0 y hy).symm,
    fun x hx y hy ↦ (h1 x (le_of_lt hx)).trans (h1 y (le_of_lt hy)).symm⟩, fun ⟨hIio, hIoi⟩ ↦ ?_⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hev : μ =ᶠ[atBot] fun _ ↦ μ x := by
      filter_upwards [eventually_lt_atBot (min x a)] with y hy
      exact hIio y (hy.trans_le (min_le_right x a)) x hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hμ.tendsto_atBot
  · have hgt : ∀ y > b, μ y = 1 := fun y hy ↦ by
      have hev : μ =ᶠ[atTop] fun _ ↦ μ y := by
        filter_upwards [eventually_gt_atTop y] with z hz; exact hIoi z (hy.trans hz) y hy
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hμ.tendsto_atTop
    rcases eq_or_lt_of_le hx with hbx | hxb
    · subst hbx
      exact tendsto_nhds_unique ((hμ.continuousWithinAt_Ici b).mono Set.Ioi_subset_Ici_self)
        ((tendsto_const_nhds (x := (1 : ℝ))).congr'
          (eventually_nhdsWithin_of_forall fun y (hy : b < y) ↦ (hgt y hy).symm))
    · exact hgt x hxb

/-- `cesm hA` is constant off `[a, b]` for $n > 0$ whenever `a ≤ minEig hA` and
`maxEig hA ≤ b`. -/
theorem constantOffIcc_cesm_of_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {a b : ℝ} (ha : a ≤ minEig hA) (hb : maxEig hA ≤ b) :
    ConstantOffIcc (cesm hA) a b := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [cesm_apply]
    have hsum : ∑ i : Fin n, (if hA.eigenvalues i ≤ x then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_one_zero_eq_zero
        (not_le_of_gt (hx.trans_le (ha.trans (minEig_le_eigenvalues hA i))))
    rw [hsum, mul_zero]
  · rw [cesm_apply]
    have hsum : ∑ i : Fin n, (if hA.eigenvalues i ≤ x then (1 : ℝ) else 0) = n := by
      calc ∑ i : Fin n, (if hA.eigenvalues i ≤ x then (1 : ℝ) else 0)
        _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦
            ite_one_zero_eq_one ((eigenvalues_le_maxEig hA i).trans (hb.trans hx))
        _ = n := by simp
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- `cesm hA` is constant off `[minEig hA, maxEig hA]` for $n > 0$. -/
theorem constantOffIcc_cesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) : ConstantOffIcc (cesm hA) (minEig hA) (maxEig hA) :=
  constantOffIcc_cesm_of_bounds hA hn le_rfl le_rfl

/-- `weightedCesm hA v` is constant off `[a, b]` for unit `v` whenever `a ≤ minEig hA` and
`maxEig hA ≤ b`. -/
theorem constantOffIcc_weightedCesm_of_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {a b : ℝ}
    (ha : a ≤ minEig hA) (hb : maxEig hA ≤ b) :
    ConstantOffIcc (weightedCesm hA v) a b := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [weightedCesm_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [not_le_of_gt (hx.trans_le (ha.trans (minEig_le_eigenvalues hA i)))]
  · rw [weightedCesm_apply]
    have hp := hA.eigenvectorBasis.sum_sq_norm_inner_right v
    simp only [Real.norm_eq_abs, sq_abs, hv, one_pow] at hp
    have hsum : ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 = 1 := by
      simpa only [real_inner_comm v] using hp
    have hsum_ite : ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 *
        (if hA.eigenvalues i ≤ x then 1 else 0) =
        ∑ i : Fin n, (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ite_one_zero_eq_one ((eigenvalues_le_maxEig hA i).trans (hb.trans hx)), mul_one]
    exact hsum_ite.trans hsum

/-- `weightedCesm hA v` is constant off `[minEig hA, maxEig hA]` for any unit vector `v`. -/
theorem constantOffIcc_weightedCesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ConstantOffIcc (weightedCesm hA v) (minEig hA) (maxEig hA) :=
  constantOffIcc_weightedCesm_of_bounds hA hv le_rfl le_rfl

/-- For $m > 0$, `sampleAvg` preserves `ConstantOffIcc`. -/
theorem constantOffIcc_sampleAvg {m : ℕ} (hm : 0 < m) {F : Fin m → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ i, ConstantOffIcc (F i) a b) :
    ConstantOffIcc (fun x ↦ sampleAvg fun i ↦ F i x) a b := by
  refine ⟨fun x hx ↦ by simp [sampleAvg_def, fun i ↦ (hF i).1 x hx], fun x hx ↦ ?_⟩
  simp only [sampleAvg_def]
  have hsum : ∑ i : Fin m, F i x = (m : ℝ) := by
    calc ∑ i : Fin m, F i x = ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ (hF i).2 x hx
      _ = m := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- If `μ` is a CDF with `ConstantOffIcc μ a b`, its Stieltjes measure assigns zero mass to
`[a, b]ᶜ`. -/
theorem measureOfCdf_compl_Icc_eq_zero {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) :
    measureOfCdf μ hμ (Set.Icc a b)ᶜ = 0 := by
  have hprob : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
  have hIoi : measureOfCdf μ hμ (Set.Ioi b) = 0 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      measureOfCdf_Iic, hsupp.2 b le_rfl, ENNReal.ofReal_one, tsub_self]
  have hIio : measureOfCdf μ hμ (Set.Iio a) = 0 := by
    have hunion : Set.Iio a = ⋃ m : ℕ, Set.Iic (a - 1 / ((m : ℝ) + 1)) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); exact ⟨m, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [hunion]
    refine measure_iUnion_null fun m ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    rw [measureOfCdf_Iic, hsupp.1 _ (by linarith), ENNReal.ofReal_zero]
  exact measure_mono_null (fun x hx ↦ (not_and_or.mp hx).imp lt_of_not_ge lt_of_not_ge)
    (measure_union_null hIio hIoi)

/-- Almost every point for `measureOfCdf μ hμ` lies in `[a, b]` when `ConstantOffIcc μ a b`. -/
theorem ae_mem_Icc_measureOfCdf {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) :
    ∀ᵐ x ∂(measureOfCdf μ hμ), x ∈ Set.Icc a b :=
  ae_iff.mpr (measureOfCdf_compl_Icc_eq_zero hμ hsupp)

/-- Restricting `measureOfCdf μ hμ` to `[a, b]` leaves the measure unchanged under
`ConstantOffIcc μ a b`. -/
theorem measureOfCdf_restrict_Icc {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) :
    (measureOfCdf μ hμ).restrict (Set.Icc a b) = measureOfCdf μ hμ :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_measureOfCdf hμ hsupp)

/-- For a CDF `μ` with `ConstantOffIcc μ a b`, every integral over `ℝ` against
`measureOfCdf μ hμ` equals the restricted integral over `[a, b]`. -/
theorem integral_eq_integral_Icc_of_constantOffIcc {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(measureOfCdf μ hμ) = ∫ x in Set.Icc a b, f x ∂(measureOfCdf μ hμ) := by
  nth_rw 1 [← measureOfCdf_restrict_Icc hμ hsupp]

/-- Every function continuous on `[a, b]` is integrable against `measureOfCdf μ hμ` under
`ConstantOffIcc μ a b`. -/
theorem integrable_of_continuousOn_Icc_of_constantOffIcc {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Integrable f (measureOfCdf μ hμ) := by
  have hprob : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
  have h := hf.integrableOn_Icc (μ := measureOfCdf μ hμ)
  rwa [IntegrableOn, measureOfCdf_restrict_Icc hμ hsupp] at h

/-- Every continuous function `f : ℝ → ℝ` is integrable against `measureOfCdf μ hμ` under
`ConstantOffIcc μ a b`. -/
theorem integrable_of_continuous_of_constantOffIcc {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (measureOfCdf μ hμ) :=
  integrable_of_continuousOn_Icc_of_constantOffIcc hμ hsupp hf.continuousOn

/-- Two CDFs `μ` and `ν` have matching moments up to degree `s` if all polynomials of degree `≤ s`
are integrable and have equal integrals against `measureOfCdf μ` and `measureOfCdf ν`. -/
def MomentsEqualUpTo (μ ν : ℝ → ℝ) (s : ℕ) : Prop :=
  ∃ (hμ : IsCdf μ) (hν : IsCdf ν),
    ∀ p ∈ Polynomial.degreeLE ℝ s,
      Integrable (fun x ↦ p.eval x) (measureOfCdf μ hμ) ∧
      Integrable (fun x ↦ p.eval x) (measureOfCdf ν hν) ∧
      ∫ x, p.eval x ∂(measureOfCdf μ hμ) = ∫ x, p.eval x ∂(measureOfCdf ν hν)

/-- Definitional unfolding of `MomentsEqualUpTo`. -/
theorem momentsEqualUpTo_def (μ ν : ℝ → ℝ) (s : ℕ) :
    MomentsEqualUpTo μ ν s ↔
      ∃ (hμ : IsCdf μ) (hν : IsCdf ν),
        ∀ p ∈ Polynomial.degreeLE ℝ s,
          Integrable (fun x ↦ p.eval x) (measureOfCdf μ hμ) ∧
          Integrable (fun x ↦ p.eval x) (measureOfCdf ν hν) ∧
          ∫ x, p.eval x ∂(measureOfCdf μ hμ) = ∫ x, p.eval x ∂(measureOfCdf ν hν) := Iff.rfl

/-- Explicit-witness characterization of `MomentsEqualUpTo`. -/
theorem momentsEqualUpTo_iff {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν) (s : ℕ) :
    MomentsEqualUpTo μ ν s ↔
      ∀ p ∈ Polynomial.degreeLE ℝ s,
        Integrable (fun x ↦ p.eval x) (measureOfCdf μ hμ) ∧
        Integrable (fun x ↦ p.eval x) (measureOfCdf ν hν) ∧
        ∫ x, p.eval x ∂(measureOfCdf μ hμ) = ∫ x, p.eval x ∂(measureOfCdf ν hν) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hμ, hν, h⟩⟩

/-- Simplified characterization of `MomentsEqualUpTo` when both CDFs are constant off `[a, b]`. -/
theorem momentsEqualUpTo_iff_of_constantOffIcc {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b) (s : ℕ) :
    MomentsEqualUpTo μ ν s ↔
      ∀ p ∈ Polynomial.degreeLE ℝ s,
        ∫ x, p.eval x ∂(measureOfCdf μ hμ) = ∫ x, p.eval x ∂(measureOfCdf ν hν) := by
  rw [momentsEqualUpTo_iff hμ hν]
  exact ⟨fun h p hp ↦ (h p hp).2.2, fun h p hp ↦
    ⟨integrable_of_continuous_of_constantOffIcc hμ hμ_supp p.continuous,
     integrable_of_continuous_of_constantOffIcc hν hν_supp p.continuous, h p hp⟩⟩

/-- Left CDF witness from `MomentsEqualUpTo`. -/
theorem MomentsEqualUpTo.isCdf_left {μ ν : ℝ → ℝ} {s : ℕ} (h : MomentsEqualUpTo μ ν s) :
    IsCdf μ := h.1

/-- Right CDF witness from `MomentsEqualUpTo`. -/
theorem MomentsEqualUpTo.isCdf_right {μ ν : ℝ → ℝ} {s : ℕ} (h : MomentsEqualUpTo μ ν s) :
    IsCdf ν := h.2.1

/-- Monotonicity of `MomentsEqualUpTo` in the degree bound `s₁ ≤ s₂`. -/
theorem momentsEqualUpTo_mono {μ ν : ℝ → ℝ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : MomentsEqualUpTo μ ν s₂) : MomentsEqualUpTo μ ν s₁ := by
  rcases h with ⟨hμ, hν, hm⟩
  exact ⟨hμ, hν, fun p hp ↦ hm p (Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr hs) hp)⟩

/-- Symmetry of `MomentsEqualUpTo`. -/
theorem momentsEqualUpTo_symm {μ ν : ℝ → ℝ} {s : ℕ} (h : MomentsEqualUpTo μ ν s) :
    MomentsEqualUpTo ν μ s := by
  rcases h with ⟨hμ, hν, hm⟩
  exact ⟨hν, hμ, fun p hp ↦ ⟨(hm p hp).2.1, (hm p hp).1, (hm p hp).2.2.symm⟩⟩

/-- Transitivity of `MomentsEqualUpTo`. -/
theorem momentsEqualUpTo_trans {μ ν ρ : ℝ → ℝ} {s : ℕ} (h₁ : MomentsEqualUpTo μ ν s)
    (h₂ : MomentsEqualUpTo ν ρ s) : MomentsEqualUpTo μ ρ s := by
  rcases h₁ with ⟨hμ, _, hm₁⟩; rcases h₂ with ⟨_, hρ, hm₂⟩
  exact ⟨hμ, hρ, fun p hp ↦ ⟨(hm₁ p hp).1, (hm₂ p hp).2.1, (hm₁ p hp).2.2.trans (hm₂ p hp).2.2⟩⟩

/-- Kolmogorov–Smirnov distance $d_{\mathrm{KS}}(\mu, \nu) := \sup_{x \in \mathbb{R}}
|\mu(x) - \nu(x)|$. -/
noncomputable def ksDist (μ ν : ℝ → ℝ) : ℝ :=
  ProbabilityTheory.kolmogorovCdfDist μ ν

/-- Definitional unfolding of `ksDist`. -/
theorem ksDist_def (μ ν : ℝ → ℝ) : ksDist μ ν = ProbabilityTheory.kolmogorovCdfDist μ ν := by rfl

/-- `ksDist μ ν` is always nonnegative. -/
theorem ksDist_nonneg (μ ν : ℝ → ℝ) : 0 ≤ ksDist μ ν := by
  rw [ksDist_def, kolmogorovCdfDist_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

/-- `ksDist μ μ = 0`. -/
@[simp]
theorem ksDist_self (μ : ℝ → ℝ) : ksDist μ μ = 0 := kolmogorovCdfDist_self μ

/-- Symmetry of `ksDist`. -/
theorem ksDist_symm (μ ν : ℝ → ℝ) : ksDist μ ν = ksDist ν μ := kolmogorovCdfDist_comm μ ν

/-- Pointwise bound `|μ x - ν x| ≤ ksDist μ ν` under bounded discrepancy range. -/
theorem abs_sub_le_ksDist {μ ν : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun y : ℝ ↦ |μ y - ν y|)) (x : ℝ) :
    |μ x - ν x| ≤ ksDist μ ν :=
  abs_sub_le_kolmogorovCdfDist hbdd x

/-- Pointwise bound `|μ x - ν x| ≤ ksDist μ ν` for CDFs. -/
theorem abs_sub_le_ksDist_of_isCdf {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν) (x : ℝ) :
    |μ x - ν x| ≤ ksDist μ ν :=
  abs_sub_le_ksDist (bddAbove_range_abs_sub_of_Icc hμ.mem_Icc hν.mem_Icc) x

/-- Supremum characterization `ksDist μ ν ≤ c ↔ ∀ x, |μ x - ν x| ≤ c` under bounded range. -/
theorem ksDist_le_iff {μ ν : ℝ → ℝ} {c : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ |μ x - ν x|)) :
    ksDist μ ν ≤ c ↔ ∀ x : ℝ, |μ x - ν x| ≤ c :=
  kolmogorovCdfDist_le_iff hbdd

/-- Supremum characterization `ksDist μ ν ≤ c ↔ ∀ x, |μ x - ν x| ≤ c` for CDFs. -/
theorem ksDist_le_iff_of_isCdf {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν) {c : ℝ} :
    ksDist μ ν ≤ c ↔ ∀ x : ℝ, |μ x - ν x| ≤ c :=
  ksDist_le_iff (bddAbove_range_abs_sub_of_Icc hμ.mem_Icc hν.mem_Icc)

/-- Triangle inequality for `ksDist` under bounded discrepancy ranges. -/
theorem ksDist_triangle {μ ν ρ : ℝ → ℝ}
    (hμν : BddAbove (Set.range fun x : ℝ ↦ |μ x - ν x|))
    (hνρ : BddAbove (Set.range fun x : ℝ ↦ |ν x - ρ x|)) :
    ksDist μ ρ ≤ ksDist μ ν + ksDist ν ρ := by
  have hpt : ∀ x : ℝ, |μ x - ρ x| ≤ ksDist μ ν + ksDist ν ρ := fun x ↦
    (abs_sub_le (μ x) (ν x) (ρ x)).trans
      (add_le_add (abs_sub_le_ksDist hμν x) (abs_sub_le_ksDist hνρ x))
  exact (ksDist_le_iff ⟨ksDist μ ν + ksDist ν ρ, by rintro _ ⟨x, rfl⟩; exact hpt x⟩).mpr hpt

/-- Triangle inequality for `ksDist` on CDFs. -/
theorem ksDist_triangle_of_isCdf {μ ν ρ : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν) (hρ : IsCdf ρ) :
    ksDist μ ρ ≤ ksDist μ ν + ksDist ν ρ :=
  ksDist_triangle (bddAbove_range_abs_sub_of_Icc hμ.mem_Icc hν.mem_Icc)
    (bddAbove_range_abs_sub_of_Icc hν.mem_Icc hρ.mem_Icc)

/-- $1$-Wasserstein distance $d_{\mathrm{W}}(\mu, \nu) :=
\int_{-\infty}^{\infty} |\mu(x) - \nu(x)|\,\mathrm{d}x$. -/
noncomputable def wassersteinDist (μ ν : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, |μ x - ν x|

/-- Definitional unfolding of `wassersteinDist`. -/
theorem wassersteinDist_def (μ ν : ℝ → ℝ) : wassersteinDist μ ν = ∫ x : ℝ, |μ x - ν x| := by rfl

/-- `wassersteinDist μ ν` is always nonnegative. -/
theorem wassersteinDist_nonneg (μ ν : ℝ → ℝ) : 0 ≤ wassersteinDist μ ν :=
  integral_nonneg fun x ↦ abs_nonneg (μ x - ν x)

/-- `wassersteinDist μ μ = 0`. -/
@[simp]
theorem wassersteinDist_self (μ : ℝ → ℝ) : wassersteinDist μ μ = 0 := by
  simp [wassersteinDist_def]

/-- Symmetry of `wassersteinDist`. -/
theorem wassersteinDist_symm (μ ν : ℝ → ℝ) : wassersteinDist μ ν = wassersteinDist ν μ := by
  simp_rw [wassersteinDist_def, abs_sub_comm]

private lemma abs_sub_eq_zero_of_notMem_Icc {μ ν : ℝ → ℝ} {a b x : ℝ}
    (hμ : ConstantOffIcc μ a b) (hν : ConstantOffIcc ν a b) (hx : x ∉ Set.Icc a b) :
    |μ x - ν x| = 0 := by
  rcases not_and_or.mp hx with hlt | hgt
  · rw [hμ.1 x (lt_of_not_ge hlt), hν.1 x (lt_of_not_ge hlt), sub_self, abs_zero]
  · rw [hμ.2 x (le_of_not_ge hgt), hν.2 x (le_of_not_ge hgt), sub_self, abs_zero]

/-- For two CDFs constant off `[a, b]`, `|μ x - ν x|` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_sub_of_constantOffIcc {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b) :
    Integrable (fun x : ℝ ↦ |μ x - ν x|) := by
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ |μ x - ν x|) :=
    (continuous_abs.measurable.comp
      (hμ.monotone.measurable.sub hν.monotone.measurable)).aestronglyMeasurable
  have hind : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine Integrable.mono' hind haes (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [hμ.le_one x, hν.nonneg x], by linarith [hν.le_one x, hμ.nonneg x]⟩
  · rw [Set.indicator_of_notMem hx, abs_sub_eq_zero_of_notMem_Icc hμ_supp hν_supp hx]

/-- Triangle inequality for `wassersteinDist` under integrability hypotheses. -/
theorem wassersteinDist_triangle {μ ν ρ : ℝ → ℝ}
    (hμν : Integrable (fun x : ℝ ↦ |μ x - ν x|))
    (hνρ : Integrable (fun x : ℝ ↦ |ν x - ρ x|))
    (hμρ : Integrable (fun x : ℝ ↦ |μ x - ρ x|)) :
    wassersteinDist μ ρ ≤ wassersteinDist μ ν + wassersteinDist ν ρ := by
  simp_rw [wassersteinDist_def]
  rw [← integral_add hμν hνρ]
  exact integral_mono hμρ (hμν.add hνρ) fun x ↦ abs_sub_le (μ x) (ν x) (ρ x)

/-- Triangle inequality for `wassersteinDist` on CDFs constant off `[a, b]`. -/
theorem wassersteinDist_triangle_of_constantOffIcc {μ ν ρ : ℝ → ℝ}
    (hμ : IsCdf μ) (hν : IsCdf ν) (hρ : IsCdf ρ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b)
    (hρ_supp : ConstantOffIcc ρ a b) :
    wassersteinDist μ ρ ≤ wassersteinDist μ ν + wassersteinDist ν ρ :=
  wassersteinDist_triangle
    (integrable_abs_sub_of_constantOffIcc hμ hν hμ_supp hν_supp)
    (integrable_abs_sub_of_constantOffIcc hν hρ hν_supp hρ_supp)
    (integrable_abs_sub_of_constantOffIcc hμ hρ hμ_supp hρ_supp)

/-- Upper bound `d_W(μ, ν) ≤ (b - a) * d_KS(μ, ν)` for CDFs constant off `[a, b]` with
`a ≤ b`. -/
theorem wassersteinDist_le_mul_ksDist {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hab : a ≤ b) (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b) :
    wassersteinDist μ ν ≤ (b - a) * ksDist μ ν := by
  rw [wassersteinDist_def]
  have hint := integrable_abs_sub_of_constantOffIcc hμ hν hμ_supp hν_supp
  have hconst : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ ksDist μ ν)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmono : ∫ x : ℝ, |μ x - ν x| ≤
      ∫ x : ℝ, (Set.Icc a b).indicator (fun _ : ℝ ↦ ksDist μ ν) x := by
    refine integral_mono hint hconst fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]; exact abs_sub_le_ksDist_of_isCdf hμ hν x
    · rw [Set.indicator_of_notMem hx, abs_sub_eq_zero_of_notMem_Icc hμ_supp hν_supp hx]
  refine hmono.trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hab]

/-- Convexity of `wassersteinDist` under sample averaging:
$d_{\mathrm{W}}(\langle F_i \rangle, \langle G_i \rangle) \le
\langle d_{\mathrm{W}}(F_i, G_i) \rangle$. -/
theorem wassersteinDist_sampleAvg_le {m : ℕ} {F G : Fin m → ℝ → ℝ}
    (hFG : ∀ i, Integrable (fun x : ℝ ↦ |F i x - G i x|))
    (havg : Integrable (fun x : ℝ ↦ |(sampleAvg fun i ↦ F i x) - (sampleAvg fun i ↦ G i x)|)) :
    wassersteinDist (fun x ↦ sampleAvg fun i ↦ F i x) (fun x ↦ sampleAvg fun i ↦ G i x) ≤
      sampleAvg fun i ↦ wassersteinDist (F i) (G i) := by
  simp_rw [wassersteinDist_def, sampleAvg_def]
  have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  have hrhs : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x : ℝ, |F i x - G i x| =
      ∫ x : ℝ, (m : ℝ)⁻¹ * ∑ i : Fin m, |F i x - G i x| := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hFG i), ← integral_const_mul]
  rw [hrhs]
  refine integral_mono havg ((integrable_finsetSum Finset.univ fun i _ ↦ hFG i).const_mul _)
    fun x ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hm0]
  exact mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs (fun i ↦ F i x - G i x) Finset.univ) hm0

/-- Sample-average bound `d_W(⟨F_i⟩, ν) ≤ ⟨d_W(F_i, ν)⟩` for $m > 0$. -/
theorem wassersteinDist_sampleAvg_const_le {m : ℕ} (hm : 0 < m) {F : Fin m → ℝ → ℝ}
    {ν : ℝ → ℝ} (hF : ∀ i, IsCdf (F i)) (hν : IsCdf ν) {a b : ℝ}
    (hF_supp : ∀ i, ConstantOffIcc (F i) a b) (hν_supp : ConstantOffIcc ν a b) :
    wassersteinDist (fun x ↦ sampleAvg fun i ↦ F i x) ν ≤
      sampleAvg fun i ↦ wassersteinDist (F i) ν := by
  have h1 : ∀ i, Integrable (fun x : ℝ ↦ |F i x - ν x|) := fun i ↦
    integrable_abs_sub_of_constantOffIcc (hF i) hν (hF_supp i) hν_supp
  have h2 : Integrable (fun x : ℝ ↦
      |(sampleAvg fun i ↦ F i x) - (sampleAvg fun _ : Fin m ↦ ν x)|) := by
    simpa [sampleAvg_const hm] using
      integrable_abs_sub_of_constantOffIcc (isCdf_sampleAvg hm hF) hν
        (constantOffIcc_sampleAvg hm hF_supp) hν_supp
  simpa [sampleAvg_const hm] using wassersteinDist_sampleAvg_le h1 h2

end CdfAndDistances

end Papers.arxiv_2105_06595
