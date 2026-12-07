module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import Papers.arxiv_2109_13359.Architecture
public import Papers.arxiv_2109_13359.Risk
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Benchmark Dynamical Systems and Comparison Risk Functionals

This module formalizes Section IV-A, Section IV-B, and Section IV-C of Gaby, Zhang, and Ye,
*"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation"*
(`arXiv:2109.13359v2`).

We formalize:
1. **Benchmark dynamical systems**: the two-dimensional curve-tracking dynamical system
   `curveTrackingField` (and its experimental specialization `benchmarkCurveTrackingField`),
   its equilibrium characterizations at `(ρ₀, 0)` (for `e = 0`) and `(ρ₀ - e, 0)` (for general `e`),
   and the `k`-fold block-concatenated high-dimensional synthetic dynamical system
   `concatVectorField` (constructing the `30`-dimensional benchmark from `3` copies of a
   `10`-dimensional system) together with its Euclidean norm identity, Lipschitz preservation,
   and additive block-sum positive-definite Lyapunov candidate `sumBlockCandidate`.
2. **Comparison risk functionals**: the Deep Lyapunov (DL) empirical risk functional of Grüne
   (2020) — both the literal printed expression `gruneEmpiricalRiskLiteral` (with its strict
   positivity counterexample `gruneEmpiricalRiskLiteral_pos_of_ne_zero` on any nonzero sample point)
   and the repaired functional `gruneEmpiricalRisk` enforcing `(1 / 5) ‖x‖^2 ≤ V(x) ≤ 20 ‖x‖^2` and
   `DV(x) · f(x) ≤ -‖x‖^2` — as well as the Neural Lyapunov (NL) empirical risk functional
   `changEmpiricalRisk` of Chang et al. (2020), its reduction on `lyapunovNet` via automatic
   positive definiteness, and its vanishing whenever `empiricalLyapunovRisk` vanishes.

## Source correspondence

From `lyapunov_net.tex`:
- Section IV-A & IV-B (``, Table I ``, Equations (8a)–(8b),
  ``, ``, lines 541–637):
  `curveTrackingField`, `curveTrackingField_at_target_zero_offset`,
  `curveTrackingField_at_target`, `curveTrackingField_at_shifted_target`,
  `curveTrackingField_eq_zero_iff`, `benchmarkCurveTrackingField`, `concatVectorField`,
  `blockVec_concatVectorField`, `concatVectorField_zero`, `norm_concatVectorField_sq`,
  `lipschitzWith_concatVectorField`, `sumBlockCandidate`, `isPositiveDefiniteOn_sumBlockCandidate`.
- Section IV-C (``, Equations (9) and (10), ``,
  ``, lines 641–702): `gruneEmpiricalRiskLiteral`,
  `gruneEmpiricalRiskLiteral_pos_of_ne_zero`, `gruneEmpiricalRisk`, `gruneEmpiricalRisk_nonneg`,
  `gruneEmpiricalRisk_eq_zero_iff`, `changEmpiricalRisk`, `changEmpiricalRisk_nonneg`,
  `changEmpiricalRisk_eq_zero_iff`, `changEmpiricalRisk_lyapunovNet_eq`,
  `changEmpiricalRisk_lyapunovNet_eq_zero_of_empiricalLyapunovRisk_eq_zero`.

## Formalization Notes

- Section IV-C, Equation (9) (``, lines 653–657 of `arXiv:2109.13359v2`):
  the second and third hinge penalty terms in the printed Deep Lyapunov loss are written with
  reversed signs as `(20 ‖x_i‖^2 - V^{DL}_θ(x_i))_+^2 + (V^{DL}_θ(x_i) - 0.2 ‖x_i‖^2)_+^2`,
  which would require `V^{DL}_θ(x_i) ≥ 20 ‖x_i‖^2` and `V^{DL}_θ(x_i) ≤ 0.2 ‖x_i‖^2` to vanish.
  For any sample containing a nonzero point `x_i ≠ 0`, these inequalities are incompatible and
  the literal printed loss is strictly positive for every function `V`
  (`gruneEmpiricalRiskLiteral_pos_of_ne_zero`). Flipping the signs inside both quadratic-bound
  penalties to `(V^{DL}_θ(x_i) - 20 ‖x_i‖^2)_+^2 + (0.2 ‖x_i‖^2 - V^{DL}_θ(x_i))_+^2`
  (`gruneEmpiricalRisk`) matches the target bounds `0.2 ‖x‖^2 ≤ V^{DL}_θ(x) ≤ 20 ‖x‖^2` stated
  on line 657 (`gruneEmpiricalRisk_eq_zero_iff`).
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork

/-! ### 1. Benchmark Dynamical Systems -/

section BenchmarkSystems

/-- The two-dimensional curve-tracking dynamical system for state `x = (ρ, φ)` with target radius
`ρ₀`, damping parameter `μ`, and offset `e`, given by
`x' = (-sin(x 1), (x 0 - ρ₀) * cos(x 1) - μ * sin(x 1) + e)`. -/
noncomputable def curveTrackingField (ρ₀ μ e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin (x 1), (x 0 - ρ₀) * Real.cos (x 1) - μ * Real.sin (x 1) + e]

lemma curveTrackingField_def (ρ₀ μ e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curveTrackingField ρ₀ μ e x =
      WithLp.toLp 2 ![-Real.sin (x 1), (x 0 - ρ₀) * Real.cos (x 1) - μ * Real.sin (x 1) + e] := by
  rfl

@[simp, grind =]
lemma curveTrackingField_apply_zero (ρ₀ μ e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curveTrackingField ρ₀ μ e x 0 = -Real.sin (x 1) := by rfl

@[simp, grind =]
lemma curveTrackingField_apply_one (ρ₀ μ e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curveTrackingField ρ₀ μ e x 1 =
      (x 0 - ρ₀) * Real.cos (x 1) - μ * Real.sin (x 1) + e := by rfl

/-- At `x = (ρ₀, 0)`, `curveTrackingField ρ₀ μ e` evaluates to `(0, e)`. -/
theorem curveTrackingField_at_target (ρ₀ μ e : ℝ) :
    curveTrackingField ρ₀ μ e (WithLp.toLp 2 ![ρ₀, 0]) = WithLp.toLp 2 ![0, e] := by
  ext i
  fin_cases i <;> simp

/-- When the offset `e = 0`, the point `(ρ₀, 0)` is an equilibrium of
`curveTrackingField ρ₀ μ 0`. -/
@[simp, grind =]
theorem curveTrackingField_at_target_zero_offset (ρ₀ μ : ℝ) :
    curveTrackingField ρ₀ μ 0 (WithLp.toLp 2 ![ρ₀, 0]) = 0 := by
  ext i
  fin_cases i <;> simp

/-- For general offset `e`, the shifted point `(ρ₀ - e, 0)` is an equilibrium of
`curveTrackingField ρ₀ μ e`. -/
@[simp, grind =]
theorem curveTrackingField_at_shifted_target (ρ₀ μ e : ℝ) :
    curveTrackingField ρ₀ μ e (WithLp.toLp 2 ![ρ₀ - e, 0]) = 0 := by
  ext i
  fin_cases i <;> simp

/-- General equilibrium characterization for `curveTrackingField ρ₀ μ e`: a state `x` is an
equilibrium if and only if `Real.sin (x 1) = 0` and `(x 0 - ρ₀) * Real.cos (x 1) + e = 0`. -/
theorem curveTrackingField_eq_zero_iff (ρ₀ μ e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curveTrackingField ρ₀ μ e x = 0 ↔
      Real.sin (x 1) = 0 ∧ (x 0 - ρ₀) * Real.cos (x 1) + e = 0 := by
  constructor
  · intro h
    have h0 : curveTrackingField ρ₀ μ e x 0 = 0 := by rw [h]; rfl
    have h1 : curveTrackingField ρ₀ μ e x 1 = 0 := by rw [h]; rfl
    rw [curveTrackingField_apply_zero, neg_eq_zero] at h0
    rw [curveTrackingField_apply_one, h0, mul_zero, sub_zero] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨hsin, hcos⟩
    ext i
    fin_cases i
    · simp [hsin]
    · simp [hsin, hcos]

/-- Experimental specialization of the curve-tracking vector field with `ρ₀ = 1`, `μ = 6.42`, and
`e = 0.15`. -/
noncomputable def benchmarkCurveTrackingField :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  curveTrackingField 1 (642 / 100) (15 / 100)

lemma benchmarkCurveTrackingField_def :
    benchmarkCurveTrackingField = curveTrackingField 1 (642 / 100) (15 / 100) := by rfl

/-- The `k`-fold block-concatenated vector field on `EuclideanSpace ℝ (Fin (k * d))` constructed
by applying a `d`-dimensional vector field
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` independently to each of the `k`
coordinate blocks of length `d`. -/
noncomputable def concatVectorField {k d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (k * d))) : EuclideanSpace ℝ (Fin (k * d)) :=
  WithLp.toLp 2 (concatVec fun j : Fin k ↦ (f (WithLp.toLp 2 (blockVec x.ofLp j))).ofLp)

lemma concatVectorField_def {k d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    concatVectorField (k := k) f x =
      WithLp.toLp 2
        (concatVec fun j : Fin k ↦ (f (WithLp.toLp 2 (blockVec x.ofLp j))).ofLp) := by rfl

/-- Extracting the `j`-th block of `concatVectorField f x` recovers `f` evaluated on the `j`-th
block of `x`. -/
@[simp, grind =]
theorem blockVec_concatVectorField {k d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (k * d))) (j : Fin k) :
    WithLp.toLp 2 (blockVec (concatVectorField (k := k) f x).ofLp j) =
      f (WithLp.toLp 2 (blockVec x.ofLp j)) := by
  rw [concatVectorField_def]
  simp

/-- If `0` is an equilibrium of `f`, then `0` is an equilibrium of the `k`-fold concatenated
vector field `concatVectorField f`. -/
@[simp, grind =]
theorem concatVectorField_zero {k d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf0 : f 0 = 0) :
    concatVectorField (k := k) f 0 = 0 := by
  rw [concatVectorField_def]
  have hzero :
      (fun j : Fin k ↦
        (f (WithLp.toLp 2 (blockVec (0 : EuclideanSpace ℝ (Fin (k * d))).ofLp j))).ofLp) =
      fun _ : Fin k ↦ (0 : Fin d → ℝ) := by
    ext j i
    have hblk :
        WithLp.toLp 2 (blockVec (0 : EuclideanSpace ℝ (Fin (k * d))).ofLp j) = 0 := by
      ext m
      simp [blockVec_apply]
    rw [hblk, hf0]
    rfl
  rw [hzero, concatVec_zero]
  rfl

private lemma norm_sq_eq_sum_blockVec {k d : ℕ} (x : EuclideanSpace ℝ (Fin (k * d))) :
    ‖x‖ ^ 2 = ∑ j : Fin k, ‖WithLp.toLp 2 (blockVec x.ofLp j)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [blockVec_apply]

/-- The squared Euclidean norm of `concatVectorField f x` decomposes as the sum of the squared
Euclidean norms of `f` on each coordinate block. -/
theorem norm_concatVectorField_sq {k d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    ‖concatVectorField (k := k) f x‖ ^ 2 =
      ∑ j : Fin k, ‖f (WithLp.toLp 2 (blockVec x.ofLp j))‖ ^ 2 := by
  rw [norm_sq_eq_sum_blockVec (concatVectorField (k := k) f x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockVec_concatVectorField]

/-- If `f` is `K`-Lipschitz on `EuclideanSpace ℝ (Fin d)`, then its `k`-fold block concatenation
`concatVectorField f` is `K`-Lipschitz on `EuclideanSpace ℝ (Fin (k * d))`. -/
theorem lipschitzWith_concatVectorField {k d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f) :
    LipschitzWith K (concatVectorField (k := k) f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff_sq :
      ‖concatVectorField (k := k) f x - concatVectorField (k := k) f y‖ ^ 2 ≤
        ((K : ℝ) * ‖x - y‖) ^ 2 := by
    rw [norm_sq_eq_sum_blockVec (concatVectorField (k := k) f x - concatVectorField (k := k) f y),
      mul_pow, norm_sq_eq_sum_blockVec (x - y), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hblk_f :
        WithLp.toLp 2
          (blockVec (concatVectorField (k := k) f x - concatVectorField (k := k) f y).ofLp j) =
        f (WithLp.toLp 2 (blockVec x.ofLp j)) - f (WithLp.toLp 2 (blockVec y.ofLp j)) := by
      ext i
      simp [concatVectorField_def, blockVec_apply]
    have hblk_xy :
        WithLp.toLp 2 (blockVec (x - y).ofLp j) =
          WithLp.toLp 2 (blockVec x.ofLp j) - WithLp.toLp 2 (blockVec y.ofLp j) := by
      ext i
      simp [blockVec_apply]
    rw [hblk_f, hblk_xy, ← dist_eq_norm, ← dist_eq_norm, ← mul_pow]
    have hle := hf.dist_le_mul (WithLp.toLp 2 (blockVec x.ofLp j))
      (WithLp.toLp 2 (blockVec y.ofLp j))
    exact pow_le_pow_left₀ dist_nonneg hle 2
  have hnonneg : 0 ≤ (K : ℝ) * ‖x - y‖ := mul_nonneg K.coe_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (concatVectorField (k := k) f x - concatVectorField (k := k) f y)]

/-- Additive block-separable Lyapunov candidate `V_k(x) = ∑ j : Fin k, V(block_j(x))` on the
`k`-fold concatenated state space `EuclideanSpace ℝ (Fin (k * d))`. -/
noncomputable def sumBlockCandidate {k d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k * d))) : ℝ :=
  ∑ j : Fin k, V (WithLp.toLp 2 (blockVec x.ofLp j))

lemma sumBlockCandidate_def {k d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    sumBlockCandidate (k := k) V x =
      ∑ j : Fin k, V (WithLp.toLp 2 (blockVec x.ofLp j)) := by rfl

@[simp, grind =]
lemma sumBlockCandidate_apply {k d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    sumBlockCandidate (k := k) V x =
      ∑ j : Fin k, V (WithLp.toLp 2 (blockVec x.ofLp j)) := by rfl

/-- If `V : EuclideanSpace ℝ (Fin d) → ℝ` is positive definite on `Set.univ`, then the block-sum
candidate `sumBlockCandidate V` is positive definite on `Set.univ`. -/
theorem isPositiveDefiniteOn_sumBlockCandidate {k d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsPositiveDefiniteOn Set.univ V) :
    IsPositiveDefiniteOn Set.univ (sumBlockCandidate (k := k) V) := by
  rw [isPositiveDefiniteOn_iff]
  refine ⟨fun x _ ↦ Finset.sum_nonneg fun j _ ↦ hV.nonneg (Set.mem_univ _), fun x _ ↦ ?_⟩
  rw [sumBlockCandidate_def,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hV.nonneg (Set.mem_univ _)]
  constructor
  · intro h
    ext idx
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hj : WithLp.toLp 2 (blockVec x.ofLp j) = 0 :=
      (hV.eq_zero_iff (Set.mem_univ _)).mp (h j (Finset.mem_univ j))
    have hji : WithLp.toLp 2 (blockVec x.ofLp j) i = 0 := by rw [hj]; rfl
    simpa [blockVec_apply] using hji
  · rintro rfl
    intro j _
    have h0 : WithLp.toLp 2 (blockVec (0 : EuclideanSpace ℝ (Fin (k * d))).ofLp j) = 0 := by
      ext m
      simp [blockVec_apply]
    rw [h0]
    exact hV.apply_zero (Set.mem_univ _)

end BenchmarkSystems

/-! ### 2. Comparison Risk Functionals (Deep Lyapunov and Neural Lyapunov) -/

section ComparisonRisks

/-- The literal Deep Lyapunov empirical risk functional as printed in the comparison section, where
the signs inside the two quadratic-bound hinge penalties are reversed relative to the target bounds
`(1 / 5) * ‖x‖^2 ≤ V(x) ≤ 20 * ‖x‖^2`. -/
noncomputable def gruneEmpiricalRiskLiteral {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ *
    ∑ i : Fin N,
      ((posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 +
        (posPart (20 * ‖pts i‖ ^ 2 - V (pts i))) ^ 2 +
        (posPart (V (pts i) - (1 / 5 : ℝ) * ‖pts i‖ ^ 2)) ^ 2)

lemma gruneEmpiricalRiskLiteral_def {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gruneEmpiricalRiskLiteral pts f V =
      (N : ℝ)⁻¹ *
        ∑ i : Fin N,
          ((posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 +
            (posPart (20 * ‖pts i‖ ^ 2 - V (pts i))) ^ 2 +
            (posPart (V (pts i) - (1 / 5 : ℝ) * ‖pts i‖ ^ 2)) ^ 2) := by rfl

/-- For any sample `pts : Fin N → EuclideanSpace ℝ (Fin d)` containing at least one nonzero point
`pts i₀ ≠ 0`, the literal printed Deep Lyapunov empirical risk `gruneEmpiricalRiskLiteral pts f V`
is strictly positive for every candidate function `V` and vector field `f`, because
`20 * ‖pts i₀‖^2 - V (pts i₀) ≤ 0` and `V (pts i₀) - (1 / 5) * ‖pts i₀‖^2 ≤ 0` cannot hold
simultaneously when `‖pts i₀‖ > 0`. -/
theorem gruneEmpiricalRiskLiteral_pos_of_ne_zero {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {i₀ : Fin N} (hi₀ : pts i₀ ≠ 0) :
    0 < gruneEmpiricalRiskLiteral pts f V := by
  rw [gruneEmpiricalRiskLiteral_def]
  have hN_pos : 0 < (N : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos i₀))
  refine mul_pos hN_pos ?_
  have hterm_pos :
      0 < (posPart (orbitalDeriv V f (pts i₀) + ‖pts i₀‖ ^ 2)) ^ 2 +
        (posPart (20 * ‖pts i₀‖ ^ 2 - V (pts i₀))) ^ 2 +
        (posPart (V (pts i₀) - (1 / 5 : ℝ) * ‖pts i₀‖ ^ 2)) ^ 2 := by
    have hnorm_sq : 0 < ‖pts i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    by_contra hnot
    have hle : (posPart (orbitalDeriv V f (pts i₀) + ‖pts i₀‖ ^ 2)) ^ 2 +
        (posPart (20 * ‖pts i₀‖ ^ 2 - V (pts i₀))) ^ 2 +
        (posPart (V (pts i₀) - (1 / 5 : ℝ) * ‖pts i₀‖ ^ 2)) ^ 2 ≤ 0 := not_lt.mp hnot
    have h1_nonneg :
        0 ≤ (posPart (orbitalDeriv V f (pts i₀) + ‖pts i₀‖ ^ 2)) ^ 2 := sq_nonneg _
    have h2_nonneg : 0 ≤ (posPart (20 * ‖pts i₀‖ ^ 2 - V (pts i₀))) ^ 2 := sq_nonneg _
    have h3_nonneg : 0 ≤ (posPart (V (pts i₀) - (1 / 5 : ℝ) * ‖pts i₀‖ ^ 2)) ^ 2 := sq_nonneg _
    have h2_zero : (posPart (20 * ‖pts i₀‖ ^ 2 - V (pts i₀))) ^ 2 = 0 := by linarith
    have h3_zero : (posPart (V (pts i₀) - (1 / 5 : ℝ) * ‖pts i₀‖ ^ 2)) ^ 2 = 0 := by linarith
    have h2_le : 20 * ‖pts i₀‖ ^ 2 - V (pts i₀) ≤ 0 := posPart_sq_eq_zero_iff.mp h2_zero
    have h3_le : V (pts i₀) - (1 / 5 : ℝ) * ‖pts i₀‖ ^ 2 ≤ 0 := posPart_sq_eq_zero_iff.mp h3_zero
    linarith
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum
      (f := fun i : Fin N ↦
        (posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 +
          (posPart (20 * ‖pts i‖ ^ 2 - V (pts i))) ^ 2 +
          (posPart (V (pts i) - (1 / 5 : ℝ) * ‖pts i‖ ^ 2)) ^ 2)
      (fun _ _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (Finset.mem_univ i₀))

/-- The Deep Lyapunov (DL) empirical risk functional enforcing the target bounds
`DV(x_i) · f(x_i) ≤ -‖x_i‖^2` and `(1 / 5) * ‖x_i‖^2 ≤ V(x_i) ≤ 20 * ‖x_i‖^2` at sampled points
`pts : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gruneEmpiricalRisk {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ *
    ∑ i : Fin N,
      ((posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 +
        (posPart (V (pts i) - 20 * ‖pts i‖ ^ 2)) ^ 2 +
        (posPart ((1 / 5 : ℝ) * ‖pts i‖ ^ 2 - V (pts i))) ^ 2)

lemma gruneEmpiricalRisk_def {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gruneEmpiricalRisk pts f V =
      (N : ℝ)⁻¹ *
        ∑ i : Fin N,
          ((posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 +
            (posPart (V (pts i) - 20 * ‖pts i‖ ^ 2)) ^ 2 +
            (posPart ((1 / 5 : ℝ) * ‖pts i‖ ^ 2 - V (pts i))) ^ 2) := by rfl

/-- The Deep Lyapunov empirical risk is always nonnegative. -/
theorem gruneEmpiricalRisk_nonneg {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ gruneEmpiricalRisk pts f V := by
  rw [gruneEmpiricalRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- For `0 < N`, `gruneEmpiricalRisk pts f V = 0` if and only if at every sampled point `pts i`,
`DV(pts i) · f(pts i) ≤ -‖pts i‖^2` and `(1 / 5) * ‖pts i‖^2 ≤ V(pts i) ≤ 20 * ‖pts i‖^2`. -/
theorem gruneEmpiricalRisk_eq_zero_iff {d N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gruneEmpiricalRisk pts f V = 0 ↔
      ∀ i : Fin N,
        orbitalDeriv V f (pts i) ≤ -‖pts i‖ ^ 2 ∧
          (1 / 5 : ℝ) * ‖pts i‖ ^ 2 ≤ V (pts i) ∧
          V (pts i) ≤ 20 * ‖pts i‖ ^ 2 := by
  have hN_ne : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [gruneEmpiricalRisk_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have h1_nonneg : 0 ≤ (posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 := sq_nonneg _
    have h2_nonneg : 0 ≤ (posPart (V (pts i) - 20 * ‖pts i‖ ^ 2)) ^ 2 := sq_nonneg _
    have h3_nonneg : 0 ≤ (posPart ((1 / 5 : ℝ) * ‖pts i‖ ^ 2 - V (pts i))) ^ 2 := sq_nonneg _
    have h1 : orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2 ≤ 0 :=
      posPart_sq_eq_zero_iff.mp (by linarith)
    have h2 : V (pts i) - 20 * ‖pts i‖ ^ 2 ≤ 0 :=
      posPart_sq_eq_zero_iff.mp (by linarith)
    have h3 : (1 / 5 : ℝ) * ‖pts i‖ ^ 2 - V (pts i) ≤ 0 :=
      posPart_sq_eq_zero_iff.mp (by linarith)
    refine ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3⟩ := h i
    have h1' : (posPart (orbitalDeriv V f (pts i) + ‖pts i‖ ^ 2)) ^ 2 = 0 :=
      posPart_sq_eq_zero_iff.mpr (by linarith)
    have h2' : (posPart (V (pts i) - 20 * ‖pts i‖ ^ 2)) ^ 2 = 0 :=
      posPart_sq_eq_zero_iff.mpr (by linarith)
    have h3' : (posPart ((1 / 5 : ℝ) * ‖pts i‖ ^ 2 - V (pts i))) ^ 2 = 0 :=
      posPart_sq_eq_zero_iff.mpr (by linarith)
    linarith

/-- The Neural Lyapunov (NL) empirical risk functional
`V(0)^2 + (1 / N) * ∑ i : Fin N, ((DV(x_i) · f(x_i))_+ + (-V(x_i))_+)`. -/
noncomputable def changEmpiricalRisk {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (V 0) ^ 2 +
    (N : ℝ)⁻¹ * ∑ i : Fin N, (posPart (orbitalDeriv V f (pts i)) + posPart (-V (pts i)))

lemma changEmpiricalRisk_def {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    changEmpiricalRisk pts f V =
      (V 0) ^ 2 +
        (N : ℝ)⁻¹ *
          ∑ i : Fin N, (posPart (orbitalDeriv V f (pts i)) + posPart (-V (pts i))) := by rfl

/-- The Neural Lyapunov empirical risk is always nonnegative. -/
theorem changEmpiricalRisk_nonneg {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ changEmpiricalRisk pts f V := by
  rw [changEmpiricalRisk_def]
  exact add_nonneg (sq_nonneg (V 0))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (posPart_nonneg _) (posPart_nonneg _)))

/-- For `0 < N`, `changEmpiricalRisk pts f V = 0` if and only if `V 0 = 0` and at every sampled
point `pts i`, `DV(pts i) · f(pts i) ≤ 0` and `0 ≤ V(pts i)`. -/
theorem changEmpiricalRisk_eq_zero_iff {d N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    changEmpiricalRisk pts f V = 0 ↔
      V 0 = 0 ∧ ∀ i : Fin N, orbitalDeriv V f (pts i) ≤ 0 ∧ 0 ≤ V (pts i) := by
  have hN_ne : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  have hsum_nonneg :
      0 ≤ (N : ℝ)⁻¹ *
        ∑ i : Fin N, (posPart (orbitalDeriv V f (pts i)) + posPart (-V (pts i))) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (posPart_nonneg _) (posPart_nonneg _))
  rw [changEmpiricalRisk_def, add_eq_zero_iff_of_nonneg (sq_nonneg (V 0)) hsum_nonneg,
    sq_eq_zero_iff, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ add_nonneg (posPart_nonneg _) (posPart_nonneg _))]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have h1_nonneg : 0 ≤ posPart (orbitalDeriv V f (pts i)) := posPart_nonneg _
    have h2_nonneg : 0 ≤ posPart (-V (pts i)) := posPart_nonneg _
    have h1 : orbitalDeriv V f (pts i) ≤ 0 := posPart_eq_zero_iff.mp (by linarith)
    have h2 : -V (pts i) ≤ 0 := posPart_eq_zero_iff.mp (by linarith)
    exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := h i
    have h1' : posPart (orbitalDeriv V f (pts i)) = 0 := posPart_eq_zero_iff.mpr h1
    have h2' : posPart (-V (pts i)) = 0 := posPart_eq_zero_iff.mpr (by linarith)
    linarith

/-- On any `lyapunovNet φ αbar` with `0 ≤ αbar`, the origin-value and nonnegativity penalties in
`changEmpiricalRisk` vanish identically, reducing `changEmpiricalRisk` to the sample average of
`posPart (orbitalDeriv (lyapunovNet φ αbar) f (pts i))`. -/
theorem changEmpiricalRisk_lyapunovNet_eq {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {αbar : ℝ} (hα : 0 ≤ αbar) :
    changEmpiricalRisk pts f (lyapunovNet φ αbar) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, posPart (orbitalDeriv (lyapunovNet φ αbar) f (pts i)) := by
  rw [changEmpiricalRisk_def, lyapunovNet_zero, zero_pow two_ne_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnonneg : -lyapunovNet φ αbar (pts i) ≤ 0 :=
    neg_nonpos.mpr (lyapunovNet_nonneg φ hα (pts i))
  rw [posPart_eq_zero_iff.mpr hnonneg, add_zero]

/-- If `0 ≤ αbar`, `0 ≤ γ`, and `lyapunovNet φ αbar` achieves zero empirical Lyapunov risk
`empiricalLyapunovRisk pts f γ (lyapunovNet φ αbar) = 0`, then its Neural Lyapunov evaluation risk
`changEmpiricalRisk pts f (lyapunovNet φ αbar)` also vanishes. -/
theorem changEmpiricalRisk_lyapunovNet_eq_zero_of_empiricalLyapunovRisk_eq_zero {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {αbar γ : ℝ}
    (hα : 0 ≤ αbar) (hγ : 0 ≤ γ)
    (hrisk : empiricalLyapunovRisk pts f γ (lyapunovNet φ αbar) = 0) :
    changEmpiricalRisk pts f (lyapunovNet φ αbar) = 0 := by
  rw [changEmpiricalRisk_lyapunovNet_eq pts f φ hα]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have horb := (empiricalLyapunovRisk_eq_zero_iff hN pts f γ (lyapunovNet φ αbar)).mp hrisk
    have hsum : ∑ i : Fin N, posPart (orbitalDeriv (lyapunovNet φ αbar) f (pts i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ posPart_eq_zero_iff.mpr ?_
      have hi := horb i
      have hγ_nonneg : 0 ≤ γ * ‖pts i‖ := mul_nonneg hγ (norm_nonneg _)
      linarith
    rw [hsum, mul_zero]

end ComparisonRisks

end Papers.arxiv_2109_13359
