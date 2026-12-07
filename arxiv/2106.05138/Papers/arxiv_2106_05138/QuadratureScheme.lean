module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.PowerVolterra
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Second-Order Quadrature Scheme for Peeled Power-Law Volterra Equations

Formalizes the peeled-variable transformation, uniform time/space grid, explicit quadrature
recurrences, rectangle rules, and repaired second-order trapezoidal weights (affine exactness,
$O(1/n)$ weight bounds, and $O(h^2)$ truncation error) from Section 3.1 of
Okrasińska-Płociniczak and Płociniczak (`arXiv:2106.05138v2`).

## Main declarations

* `Papers.arxiv_2106_05138.peeledProfile`,
  `Papers.arxiv_2106_05138.unpeelProfile`,
  `Papers.arxiv_2106_05138.IsPeeledVolterraSolOn`,
  `Papers.arxiv_2106_05138.isPowerVolterraSolOn_peeledProfile`,
  `Papers.arxiv_2106_05138.isPeeledVolterraSolOn_iff_isPowerVolterraSolOn`,
  `Papers.arxiv_2106_05138.isPeeledVolterraSolOn_const`: peeled variables
  $y(z) = z^{(\gamma + 1)/m} v(z)$ and solution predicate equivalence on $[0, X]$.
* `Papers.arxiv_2106_05138.gridStep`, `Papers.arxiv_2106_05138.gridNode`,
  `Papers.arxiv_2106_05138.explicitSchemeNext`,
  `Papers.arxiv_2106_05138.explicitVolterraSeq`,
  `Papers.arxiv_2106_05138.explicitVolterraSeq1`,
  `Papers.arxiv_2106_05138.IsExplicitVolterraSeq`: uniform grid $z_n = n / N$ and
  explicit quadrature recurrences.
* `Papers.arxiv_2106_05138.simplestRectWeight`,
  `Papers.arxiv_2106_05138.simplestRect_not_exact_const`,
  `Papers.arxiv_2106_05138.exactConstRectWeight`,
  `Papers.arxiv_2106_05138.exactConstRect_exact_const`,
  `Papers.arxiv_2106_05138.exactConstRect_truncation_tight_le`,
  `Papers.arxiv_2106_05138.exactConstRect_truncation_le`: rectangle rules.
* `Papers.arxiv_2106_05138.secondOrderWeight`,
  `Papers.arxiv_2106_05138.secondOrderWeight_affine_exact`,
  `Papers.arxiv_2106_05138.secondOrderWeight_exact_const`,
  `Papers.arxiv_2106_05138.abs_secondOrderWeight_le`,
  `Papers.arxiv_2106_05138.abs_sub_linearInterp_le`,
  `Papers.arxiv_2106_05138.abs_sub_linearInterp_le_sq`,
  `Papers.arxiv_2106_05138.secondOrder_truncation_tight_le`,
  `Papers.arxiv_2106_05138.secondOrder_truncation_le`: repaired second-order quadrature
  weights, uniform $O(1/n)$ weight bounds, and $O(h^2)$ truncation error bounds.
* `Papers.arxiv_2106_05138.abs_integral_peeledKernel_mul_le`,
  `Papers.arxiv_2106_05138.peeledTruncation_scale_beta`: shared weighted-kernel integral
  and Beta-scaling bounds.

## Source correspondence

`arXiv:2106.05138v2` (`main3.tex`, Section 3–3.1): `\label{eqn:VolterraY}`,
`\label{eqn:Quadrature}`–`\label{eqn:SecondOrderRemainder}`.

## Formalization Notes

* `\label{eqn:VolterraEqV}`: LHS writes $v(z)$ for $v(z)^{m+1}$ (cf. `\label{eqn:NumMet}`).
* After `\label{eqn:RectangleSimplest}`: checks at $n = 2, 3$ omit $2^{-(m+1)(\gamma+1)/m}$,
  $3^{-(m+1)(\gamma+1)/m}$ and misprint $(2h)^{(\gamma+1)/m}$.
* `\label{eqn:SecondOrderEven}`, `\label{eqn:WeightsEven}`: second sum writes $v(z_{2i})$ for
  $v(z_{2i+1})$; weights omit $i = n - 1$ and swap odd-index interval/factor.
* `\label{eqn:SecondOrderOdd}`, `\label{eqn:WeightsOdd}`: remainder omits $\frac{1}{2}$ and prints
  $s^{1+(\gamma+1)/m}$ on $[0, z_1]$; odd $i > 1$ weight swaps $[z_i, z_{i+2}]$ and
  $1 - (s - z_i)/h$ for $[z_{i-1}, z_{i+1}]$ and $1 - (s - z_{i-1})/h$.
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Peeled Variable Transformation -/

section PeeledVariables

/-- Peeled-variable forward transformation $y(z) = z^{(\gamma + 1) / m} v(z)$. -/
noncomputable def peeledProfile (m γ : ℝ) (v : ℝ → ℝ) (z : ℝ) : ℝ := z ^ ((γ + 1) / m) * v z

/-- Definitional unfolding of `peeledProfile`. -/
lemma peeledProfile_def (m γ : ℝ) (v : ℝ → ℝ) (z : ℝ) :
    peeledProfile m γ v z = z ^ ((γ + 1) / m) * v z := rfl

@[simp, grind =] theorem peeledProfile_apply (m γ : ℝ) (v : ℝ → ℝ) (z : ℝ) :
    peeledProfile m γ v z = z ^ ((γ + 1) / m) * v z := rfl

/-- Evaluation of `peeledProfile` at $z = 0$ when $(\gamma + 1) / m \neq 0$. -/
theorem peeledProfile_zero {m γ : ℝ} (hp : (γ + 1) / m ≠ 0) (v : ℝ → ℝ) :
    peeledProfile m γ v 0 = 0 := by simp [Real.zero_rpow hp]

/-- Inverse peeled-variable transformation $v(z) = z^{-(\gamma + 1) / m} y(z)$ for $z > 0$,
extended by $0$ on $z \le 0$. -/
noncomputable def unpeelProfile (m γ : ℝ) (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  if 0 < z then z ^ (-((γ + 1) / m)) * y z else 0

/-- Definitional unfolding of `unpeelProfile`. -/
lemma unpeelProfile_def (m γ : ℝ) (y : ℝ → ℝ) (z : ℝ) :
    unpeelProfile m γ y z = if 0 < z then z ^ (-((γ + 1) / m)) * y z else 0 := rfl

@[simp] theorem unpeelProfile_of_pos {m γ : ℝ} {y : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    unpeelProfile m γ y z = z ^ (-((γ + 1) / m)) * y z := by simp [unpeelProfile_def, hz]

@[simp] theorem unpeelProfile_of_nonpos {m γ : ℝ} {y : ℝ → ℝ} {z : ℝ} (hz : z ≤ 0) :
    unpeelProfile m γ y z = 0 := by simp [unpeelProfile_def, not_lt.mpr hz]

/-- Evaluation of `unpeelProfile` at $z = 0$. -/
theorem unpeelProfile_zero (m γ : ℝ) (y : ℝ → ℝ) : unpeelProfile m γ y 0 = 0 :=
  unpeelProfile_of_nonpos le_rfl

/-- Left inverse identity `unpeelProfile m γ (peeledProfile m γ v) z = v z` for $z > 0$. -/
theorem unpeelProfile_peeledProfile {m γ : ℝ} {v : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    unpeelProfile m γ (peeledProfile m γ v) z = v z := by
  rw [unpeelProfile_of_pos hz, peeledProfile_apply, ← mul_assoc, ← Real.rpow_add hz,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Right inverse identity `peeledProfile m γ (unpeelProfile m γ y) z = y z` for $z > 0$. -/
theorem peeledProfile_unpeelProfile {m γ : ℝ} {y : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    peeledProfile m γ (unpeelProfile m γ y) z = y z := by
  rw [peeledProfile_apply, unpeelProfile_of_pos hz, ← mul_assoc, ← Real.rpow_add hz,
    add_neg_cancel, Real.rpow_zero, one_mul]

/-- Solution predicate on $[0, X]$ for the peeled nonlinear Volterra equation
$v(z)^{m + 1} = z^{-(m + 1)(\gamma + 1) / m} \int_0^z K(z, s)\,s^{(\gamma + 1) / m} v(s)\,
\mathrm{d}s$. -/
def IsPeeledVolterraSolOn (K : ℝ → ℝ → ℝ) (m γ X : ℝ) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc 0 X) ∧ (∀ z ∈ Icc 0 X, 0 ≤ v z) ∧ ∀ z ∈ Ioc 0 X,
    v z ^ (m + 1) = z ^ (-((m + 1) * ((γ + 1) / m))) *
      ∫ s in (0 : ℝ)..z, K z s * s ^ ((γ + 1) / m) * v s

/-- Definitional unfolding of `IsPeeledVolterraSolOn`. -/
lemma isPeeledVolterraSolOn_def (K : ℝ → ℝ → ℝ) (m γ X : ℝ) (v : ℝ → ℝ) :
    IsPeeledVolterraSolOn K m γ X v = (ContinuousOn v (Icc 0 X) ∧ (∀ z ∈ Icc 0 X, 0 ≤ v z) ∧
      ∀ z ∈ Ioc 0 X, v z ^ (m + 1) = z ^ (-((m + 1) * ((γ + 1) / m))) *
        ∫ s in (0 : ℝ)..z, K z s * s ^ ((γ + 1) / m) * v s) := rfl

@[simp, grind =] theorem isPeeledVolterraSolOn_iff {K : ℝ → ℝ → ℝ} {m γ X : ℝ} {v : ℝ → ℝ} :
    IsPeeledVolterraSolOn K m γ X v ↔ ContinuousOn v (Icc 0 X) ∧ (∀ z ∈ Icc 0 X, 0 ≤ v z) ∧
      ∀ z ∈ Ioc 0 X, v z ^ (m + 1) = z ^ (-((m + 1) * ((γ + 1) / m))) *
        ∫ s in (0 : ℝ)..z, K z s * s ^ ((γ + 1) / m) * v s := Iff.rfl

/-- Continuity extracted from `IsPeeledVolterraSolOn`. -/
theorem IsPeeledVolterraSolOn.continuousOn {K : ℝ → ℝ → ℝ} {m γ X : ℝ} {v : ℝ → ℝ}
    (hv : IsPeeledVolterraSolOn K m γ X v) : ContinuousOn v (Icc 0 X) := hv.1

/-- Nonnegativity on $[0, X]$ extracted from `IsPeeledVolterraSolOn`. -/
theorem IsPeeledVolterraSolOn.nonneg {K : ℝ → ℝ → ℝ} {m γ X : ℝ} {v : ℝ → ℝ}
    (hv : IsPeeledVolterraSolOn K m γ X v) {z : ℝ} (hz : z ∈ Icc 0 X) : 0 ≤ v z := hv.2.1 z hz

/-- Integral identity on $(0, X]$ extracted from `IsPeeledVolterraSolOn`. -/
theorem IsPeeledVolterraSolOn.integral_eq {K : ℝ → ℝ → ℝ} {m γ X : ℝ} {v : ℝ → ℝ}
    (hv : IsPeeledVolterraSolOn K m γ X v) {z : ℝ} (hz : z ∈ Ioc 0 X) :
    v z ^ (m + 1) = z ^ (-((m + 1) * ((γ + 1) / m))) *
      ∫ s in (0 : ℝ)..z, K z s * s ^ ((γ + 1) / m) * v s := hv.2.2 z hz

private lemma const_benchmark_eq {K_val γ m z : ℝ} (hK : 0 ≤ K_val) (hγ : 0 ≤ γ)
    (hm : 0 < m) (hz : 0 < z) :
    let c := (powerVolterraBetaConst K_val γ m) ^ (1 / m)
    0 ≤ c ∧ c ^ (m + 1) = z ^ (-((m + 1) * ((γ + 1) / m))) *
      ∫ s in (0 : ℝ)..z, K_val * (z - s) ^ γ * s ^ ((γ + 1) / m) * c := by
  have hC : 0 ≤ powerVolterraBetaConst K_val γ m := mul_nonneg hK
    (ProbabilityTheory.beta_pos (by linarith) (by positivity)).le
  set c := (powerVolterraBetaConst K_val γ m) ^ (1 / m); have hc : 0 ≤ c := Real.rpow_nonneg hC _
  refine ⟨hc, ?_⟩
  rw [show ∫ s in (0 : ℝ)..z, K_val * (z - s) ^ γ * s ^ ((γ + 1) / m) * c =
      K_val * c * ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ ((γ + 1) / m) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring,
    integral_sub_rpow_mul_rpow_eq_beta hm hγ hz.le,
    show z ^ (-((m + 1) * ((γ + 1) / m))) * (K_val * c *
      (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * z ^ ((m + 1) * ((γ + 1) / m)))) =
      (z ^ (-((m + 1) * ((γ + 1) / m))) * z ^ ((m + 1) * ((γ + 1) / m))) *
        (K_val * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * c) by ring,
    ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul, ← powerVolterraBetaConst_def,
    Real.rpow_add' hc (by linarith), show c ^ m = powerVolterraBetaConst K_val γ m by
      dsimp [c]; rw [← Real.rpow_mul hC, one_div_mul_cancel hm.ne', Real.rpow_one], Real.rpow_one]

/-- Every continuous nonnegative solution of the peeled Volterra equation on $[0, X]$ lifts via
`peeledProfile` to a solution of `IsPowerVolterraSolOn`. -/
theorem isPowerVolterraSolOn_peeledProfile {K : ℝ → ℝ → ℝ} {m γ X : ℝ} {v : ℝ → ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hv : IsPeeledVolterraSolOn K m γ X v) :
    IsPowerVolterraSolOn K m X (peeledProfile m γ v) := by
  have hp : 0 < (γ + 1) / m := by positivity
  refine ⟨((Real.continuous_rpow_const hp.le).continuousOn).mul hv.continuousOn,
    fun z hz ↦ mul_nonneg (Real.rpow_nonneg hz.1 _) (hv.nonneg hz), fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : m + 1 ≠ 0)]
  · rw [peeledProfile_apply, Real.mul_rpow (Real.rpow_nonneg hz0.le _) (hv.nonneg hz),
      ← Real.rpow_mul hz0.le, mul_comm ((γ + 1) / m) (m + 1), hv.integral_eq ⟨hz0, hz.2⟩,
      ← mul_assoc, ← Real.rpow_add hz0, add_neg_cancel, Real.rpow_zero, one_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [peeledProfile_apply, mul_assoc]

/-- Exact equivalence on $[0, X]$ ($X > 0$, $m > 0$, $\gamma \ge 0$) between solving the peeled
Volterra equation `IsPeeledVolterraSolOn K m γ X v` and continuity of $v$ on $[0, X]$ together
with `IsPowerVolterraSolOn K m X (peeledProfile m γ v)`. -/
theorem isPeeledVolterraSolOn_iff_isPowerVolterraSolOn {K : ℝ → ℝ → ℝ} {m γ X : ℝ} {v : ℝ → ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) :
    IsPeeledVolterraSolOn K m γ X v ↔
      ContinuousOn v (Icc 0 X) ∧ IsPowerVolterraSolOn K m X (peeledProfile m γ v) := by
  refine ⟨fun hv ↦ ⟨hv.continuousOn, isPowerVolterraSolOn_peeledProfile hm hγ hv⟩, ?_⟩
  rintro ⟨hv_cont, hy⟩
  have hv_pos_nn : ∀ z ∈ Ioc 0 X, 0 ≤ v z := fun z hz ↦
    nonneg_of_mul_nonneg_right (hy.nonneg ⟨hz.1.le, hz.2⟩) (Real.rpow_pos_of_pos hz.1 _)
  have hv_nn : ∀ z ∈ Icc 0 X, 0 ≤ v z := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · have hnhds : Ioc 0 X ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hX
      have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 X] 0 :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset hnhds Ioc_subset_Icc_self)
      have hlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
        (hv_cont 0 ⟨le_rfl, hX.le⟩).tendsto.mono_left hsub
      exact ge_of_tendsto hlim (Filter.eventually_of_mem hnhds hv_pos_nn)
    · exact hv_pos_nn z ⟨hz0, hz.2⟩
  refine ⟨hv_cont, hv_nn, fun z hz ↦ ?_⟩
  have hyeq := hy.integral_eq ⟨hz.1.le, hz.2⟩
  rw [peeledProfile_apply, Real.mul_rpow (Real.rpow_nonneg hz.1.le _) (hv_nn z ⟨hz.1.le, hz.2⟩),
    ← Real.rpow_mul hz.1.le, mul_comm ((γ + 1) / m) (m + 1)] at hyeq
  have hmul := congrArg (fun t ↦ z ^ (-((m + 1) * ((γ + 1) / m))) * t) hyeq
  rw [← mul_assoc, ← Real.rpow_add hz.1, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  rw [hmul]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [peeledProfile_apply, mul_assoc]

/-- For $K(z, s) = K_{\mathrm{val}} (z - s)^\gamma$ ($K_{\mathrm{val}} \ge 0$, $\gamma \ge 0$,
$m > 0$), `(powerVolterraBetaConst K_val γ m) ^ (1 / m)` solves `IsPeeledVolterraSolOn`. -/
theorem isPeeledVolterraSolOn_const {K_val γ m : ℝ} (X : ℝ)
    (hK : 0 ≤ K_val) (hγ : 0 ≤ γ) (hm : 0 < m) :
    IsPeeledVolterraSolOn (fun z s ↦ K_val * (z - s) ^ γ) m γ X
      (fun _ ↦ (powerVolterraBetaConst K_val γ m) ^ (1 / m)) :=
  ⟨continuousOn_const, fun _ _ ↦ Real.rpow_nonneg (mul_nonneg hK
    (ProbabilityTheory.beta_pos (by linarith) (by positivity)).le) _,
    fun z hz ↦ (const_benchmark_eq hK hγ hm hz.1).2⟩

end PeeledVariables

/-! ### 2. Uniform Grid and Explicit Quadrature Sequences -/

section GridAndScheme

/-- Uniform grid step size $h = 1 / N$ on $[0, 1]$. -/
noncomputable def gridStep (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Definitional unfolding of `gridStep`. -/
lemma gridStep_def (N : ℕ) : gridStep N = 1 / (N : ℝ) := rfl

/-- Uniform grid node $z_n = n / N$ on $[0, 1]$. -/
noncomputable def gridNode (N n : ℕ) : ℝ := (n : ℝ) / (N : ℝ)

/-- Definitional unfolding of `gridNode`. -/
lemma gridNode_def (N n : ℕ) : gridNode N n = (n : ℝ) / (N : ℝ) := rfl

@[simp] theorem gridNode_zero (N : ℕ) : gridNode N 0 = 0 := by simp [gridNode_def]

/-- Grid node in step-size form $z_n = n \cdot h$. -/
theorem gridNode_eq_mul_gridStep (N n : ℕ) : gridNode N n = (n : ℝ) * gridStep N := by
  rw [gridNode_def, gridStep_def, mul_one_div]

/-- Nonnegativity of `gridNode`. -/
theorem gridNode_nonneg (N n : ℕ) : 0 ≤ gridNode N n := by rw [gridNode_def]; positivity

/-- Upper bound `gridNode N n ≤ 1` when $n \le N$. -/
theorem gridNode_le_one {N n : ℕ} (hn : n ≤ N) : gridNode N n ≤ 1 := by
  rw [gridNode_def]; exact div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)

/-- Positivity of `gridStep` when $N \ge 1$. -/
theorem gridStep_pos {N : ℕ} (hN : 1 ≤ N) : 0 < gridStep N := one_div_pos.mpr (Nat.cast_pos.mpr hN)

private lemma gridNode_pos {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) : 0 < gridNode N n :=
  div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hN)

private lemma gridNode_mono {N : ℕ} {i j : ℕ} (hij : i ≤ j) : gridNode N i ≤ gridNode N j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N)

/-- Single explicit step $v_n = \max\!\left(0,\, z_n^{-(m + 1)(\gamma + 1)/m}
\sum_{i = 0}^{n - 1} w_{n, i}(h)\, v_i\right)^{1 / (m + 1)}$ for weights `w`. -/
noncomputable def explicitSchemeNext (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ)
    (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (max 0 ((gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
    ∑ i ∈ Finset.range n, w n i (gridStep N) * v i)) ^ (1 / (m + 1))

/-- Definitional unfolding of `explicitSchemeNext`. -/
lemma explicitSchemeNext_def (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v : ℕ → ℝ) (n : ℕ) :
    explicitSchemeNext m γ w N v n = (max 0 ((gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ Finset.range n, w n i (gridStep N) * v i)) ^ (1 / (m + 1)) := rfl

/-- Explicit numerical sequence initialized with `(v₀, v₁)` and advanced for `n ≥ 2`. -/
noncomputable def explicitVolterraSeq (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ)
    (v₀ v₁ : ℝ) : ℕ → ℝ
  | 0 => v₀ | 1 => v₁
  | n + 2 => (max 0 ((gridNode N (n + 2)) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ (Finset.range (n + 2)).attach,
        w (n + 2) i.1 (gridStep N) * explicitVolterraSeq m γ w N v₀ v₁ i.1)) ^ (1 / (m + 1))
decreasing_by exact Finset.mem_range.mp i.2

@[simp] theorem explicitVolterraSeq_zero (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v₀ v₁ : ℝ) :
    explicitVolterraSeq m γ w N v₀ v₁ 0 = v₀ := by simp [explicitVolterraSeq]

@[simp] theorem explicitVolterraSeq_one (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v₀ v₁ : ℝ) :
    explicitVolterraSeq m γ w N v₀ v₁ 1 = v₁ := by simp [explicitVolterraSeq]

/-- Recurrence step for `explicitVolterraSeq` at index $n + 2$. -/
theorem explicitVolterraSeq_succ_succ (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v₀ v₁ : ℝ) (n : ℕ) :
    explicitVolterraSeq m γ w N v₀ v₁ (n + 2) =
      explicitSchemeNext m γ w N (explicitVolterraSeq m γ w N v₀ v₁) (n + 2) := by
  conv_lhs => rw [explicitVolterraSeq]
  rw [explicitSchemeNext_def]; congr 3
  exact Finset.sum_attach (Finset.range (n + 2))
    (fun i ↦ w (n + 2) i (gridStep N) * explicitVolterraSeq m γ w N v₀ v₁ i)

/-- Explicit numerical sequence initialized with `v₀` and advanced for `n ≥ 1`. -/
noncomputable def explicitVolterraSeq1 (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => (max 0 ((gridNode N (n + 1)) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ (Finset.range (n + 1)).attach,
        w (n + 1) i.1 (gridStep N) * explicitVolterraSeq1 m γ w N v₀ i.1)) ^ (1 / (m + 1))
decreasing_by exact Finset.mem_range.mp i.2

@[simp] theorem explicitVolterraSeq1_zero (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v₀ : ℝ) :
    explicitVolterraSeq1 m γ w N v₀ 0 = v₀ := by simp [explicitVolterraSeq1]

/-- Recurrence step for `explicitVolterraSeq1` at index $n + 1$. -/
theorem explicitVolterraSeq1_succ (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v₀ : ℝ) (n : ℕ) :
    explicitVolterraSeq1 m γ w N v₀ (n + 1) =
      explicitSchemeNext m γ w N (explicitVolterraSeq1 m γ w N v₀) (n + 1) := by
  conv_lhs => rw [explicitVolterraSeq1]
  rw [explicitSchemeNext_def]; congr 3
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun i ↦ w (n + 1) i (gridStep N) * explicitVolterraSeq1 m γ w N v₀ i)

/-- Predicate stating that `v : ℕ → ℝ` is nonnegative and satisfies the explicit quadrature
recurrence $v_n^{m + 1} = z_n^{-(m + 1)(\gamma + 1) / m} \sum_{i = 0}^{n - 1} w_{n, i}(h)\,v_i$
for all $1 \le n \le N$. -/
def IsExplicitVolterraSeq (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 1 N, 0 ≤ v n ∧ v n ^ (m + 1) =
    (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) * ∑ i ∈ Finset.range n, w n i (gridStep N) * v i

/-- Definitional unfolding of `IsExplicitVolterraSeq`. -/
lemma isExplicitVolterraSeq_def (m γ : ℝ) (w : ℕ → ℕ → ℝ → ℝ) (N : ℕ) (v : ℕ → ℝ) :
    IsExplicitVolterraSeq m γ w N v = (∀ n ∈ Finset.Icc 1 N, 0 ≤ v n ∧ v n ^ (m + 1) =
      (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
        ∑ i ∈ Finset.range n, w n i (gridStep N) * v i) := rfl

@[simp, grind =] theorem isExplicitVolterraSeq_iff {m γ : ℝ} {w : ℕ → ℕ → ℝ → ℝ} {N : ℕ}
    {v : ℕ → ℝ} : IsExplicitVolterraSeq m γ w N v ↔ ∀ n ∈ Finset.Icc 1 N, 0 ≤ v n ∧
      v n ^ (m + 1) = (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
        ∑ i ∈ Finset.range n, w n i (gridStep N) * v i := Iff.rfl

/-- Unconditional nonnegativity of `explicitVolterraSeq` whenever `0 ≤ v₀` and `0 ≤ v₁`. -/
theorem explicitVolterraSeq_nonneg {m γ : ℝ} {w : ℕ → ℕ → ℝ → ℝ} {N : ℕ} {v₀ v₁ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (n : ℕ) : 0 ≤ explicitVolterraSeq m γ w N v₀ v₁ n := by
  rcases n with _ | _ | k
  · simpa using hv₀
  · simpa using hv₁
  · rw [explicitVolterraSeq_succ_succ, explicitSchemeNext_def]
    exact Real.rpow_nonneg (le_max_left _ _) _

/-- Whenever the weighted sums in `explicitVolterraSeq` are nonnegative for `2 ≤ n ≤ N` (`0 < m`),
`explicitVolterraSeq` satisfies the exact power recurrence for `2 ≤ n ≤ N`. -/
theorem explicitVolterraSeq_rpow_eq {m γ : ℝ} {w : ℕ → ℕ → ℝ → ℝ} {N : ℕ} {v₀ v₁ : ℝ}
    (hm : 0 < m) (hsum : ∀ n ∈ Finset.Icc 2 N,
      0 ≤ ∑ i ∈ Finset.range n, w n i (gridStep N) * explicitVolterraSeq m γ w N v₀ v₁ i) :
    ∀ n ∈ Finset.Icc 2 N, explicitVolterraSeq m γ w N v₀ v₁ n ^ (m + 1) =
      (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
        ∑ i ∈ Finset.range n, w n i (gridStep N) * explicitVolterraSeq m γ w N v₀ v₁ i := by
  intro n hn; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hnn : 0 ≤ (gridNode N (k + 2)) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ Finset.range (k + 2),
        w (k + 2) i (gridStep N) * explicitVolterraSeq m γ w N v₀ v₁ i :=
    mul_nonneg (Real.rpow_nonneg (gridNode_nonneg N (k + 2)) _) (hsum (k + 2) hn)
  rw [explicitVolterraSeq_succ_succ, explicitSchemeNext_def, max_eq_right hnn,
    ← Real.rpow_mul hnn, one_div_mul_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one]

/-- Unconditional nonnegativity of `explicitVolterraSeq1` whenever `0 ≤ v₀`. -/
theorem explicitVolterraSeq1_nonneg {m γ : ℝ} {w : ℕ → ℕ → ℝ → ℝ} {N : ℕ} {v₀ : ℝ}
    (hv₀ : 0 ≤ v₀) (n : ℕ) : 0 ≤ explicitVolterraSeq1 m γ w N v₀ n := by
  rcases n with _ | k
  · simpa using hv₀
  · rw [explicitVolterraSeq1_succ, explicitSchemeNext_def]
    exact Real.rpow_nonneg (le_max_left _ _) _

/-- When `0 < m`, `0 ≤ v₀`, and all weights `w n i (gridStep N)` are nonnegative for
`1 ≤ n ≤ N` and `i < n`, `explicitVolterraSeq1` satisfies `IsExplicitVolterraSeq`. -/
theorem isExplicitVolterraSeq_explicitVolterraSeq1 {m γ : ℝ} {w : ℕ → ℕ → ℝ → ℝ} {N : ℕ}
    {v₀ : ℝ} (hm : 0 < m) (hv₀ : 0 ≤ v₀)
    (hw : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ Finset.range n, 0 ≤ w n i (gridStep N)) :
    IsExplicitVolterraSeq m γ w N (explicitVolterraSeq1 m γ w N v₀) := by
  rw [isExplicitVolterraSeq_iff]; intro n hn; refine ⟨explicitVolterraSeq1_nonneg hv₀ n, ?_⟩
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1),
      w (k + 1) i (gridStep N) * explicitVolterraSeq1 m γ w N v₀ i :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hw (k + 1) hn i hi) (explicitVolterraSeq1_nonneg hv₀ i)
  have hnn : 0 ≤ (gridNode N (k + 1)) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ Finset.range (k + 1),
        w (k + 1) i (gridStep N) * explicitVolterraSeq1 m γ w N v₀ i :=
    mul_nonneg (Real.rpow_nonneg (gridNode_nonneg N (k + 1)) _) hsum_nn
  rw [explicitVolterraSeq1_succ, explicitSchemeNext_def, max_eq_right hnn,
    ← Real.rpow_mul hnn, one_div_mul_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one]

end GridAndScheme

/-! ### 3. Simplest Rectangle Rule -/

section SimplestRectangle

/-- Lower-terminal rectangle quadrature weight
$w_{n, i}(h) = h\,K(z_n, z_i)\,z_i^{(\gamma + 1) / m}$. -/
noncomputable def simplestRectWeight (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) : ℝ :=
  h * K (gridNode N n) (gridNode N i) * (gridNode N i) ^ ((γ + 1) / m)

/-- Definitional unfolding of `simplestRectWeight`. -/
lemma simplestRectWeight_def (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) :
    simplestRectWeight K m γ N n i h =
      h * K (gridNode N n) (gridNode N i) * (gridNode N i) ^ ((γ + 1) / m) := rfl

/-- No positive constant sequence `fun _ ↦ C` satisfies `IsExplicitVolterraSeq` for the
simplest rectangle rule with kernel $K_+(z - s)^\gamma$ when $\gamma \ge 0$, $m > 0$, and
$N \ge 1$. -/
theorem simplestRect_not_exact_const {K_plus γ m : ℝ} {N : ℕ}
    (hγ : 0 ≤ γ) (hm : 0 < m) (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, 0 < C ∧ IsExplicitVolterraSeq m γ
      (simplestRectWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N) N (fun _ ↦ C) := by
  rintro ⟨C, hC, hseq⟩; rw [isExplicitVolterraSeq_iff] at hseq
  have h1 := (hseq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).2
  have hp : (γ + 1) / m ≠ 0 := by positivity
  simp only [Finset.range_one, Finset.sum_singleton, simplestRectWeight_def, gridNode_zero,
    Real.zero_rpow hp, mul_zero, zero_mul] at h1
  exact (Real.rpow_pos_of_pos hC (m + 1)).ne' h1

end SimplestRectangle

/-! ### 4. Exact-Constant Rectangle Scheme -/

section ExactConstantRectangle

private lemma mul_peeledExp_eq {m γ : ℝ} (hm : 0 < m) :
    γ + (γ + 1) / m + 1 = (m + 1) * ((γ + 1) / m) := by field_simp [hm.ne']; ring

private lemma intervalIntegrable_sub_rpow_mul_rpow_local {γ p z : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ (z - s) ^ γ * s ^ p) volume a b :=
  (((Real.continuous_rpow_const hγ).comp (continuous_const.sub continuous_id)).mul
    (Real.continuous_rpow_const hp)).intervalIntegrable a b

private lemma intervalIntegrable_kernel_rpow_mul {K : ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    {p z a b : ℝ} (hp : 0 ≤ p) (hz : z ∈ Icc 0 1) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (uIcc a b)) :
    IntervalIntegrable (fun s ↦ K z s * s ^ p * φ s) volume a b := by
  have hKz : ContinuousOn (K z) (Icc 0 1) :=
    hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hz, hs⟩
  exact (((hKz.mono (uIcc_subset_Icc ha hb)).mul
    (Real.continuous_rpow_const hp).continuousOn).mul hφ).intervalIntegrable

private lemma beta_add_one_right_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a (b + 1) ≤ ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_comm a (b + 1), ProbabilityTheory.beta_comm a b,
    ProbabilityTheory.beta_add_one_left hb.ne' (by linarith)]
  exact mul_le_of_le_one_left (ProbabilityTheory.beta_pos hb ha).le
    ((div_le_one (by linarith)).mpr (by linarith))

private lemma K_plus_nonneg_of_bounds {K : ℝ → ℝ → ℝ} {γ K_plus : ℝ}
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) : 0 ≤ K_plus := by
  have h0 := hK_nonneg 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hK_hi 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, Real.one_rpow, mul_one] at h1; exact h0.trans h1

/-- Weighted kernel integral bound on $[a, b] \subseteq [0, z]$ for kernels dominated by
$K_+(z - s)^\gamma$ and continuous test functions bounded by $B$. -/
theorem abs_integral_peeledKernel_mul_le {K : ℝ → ℝ → ℝ} {m γ K_plus B z a b : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hz : z ∈ Icc 0 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ z)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_le : ∀ s ∈ Icc a b, |φ s| ≤ B) :
    |∫ s in a..b, K z s * s ^ ((γ + 1) / m) * φ s| ≤
      K_plus * B * ∫ s in a..b, (z - s) ^ γ * s ^ ((γ + 1) / m) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hKp := K_plus_nonneg_of_bounds hK_nonneg hK_hi
  have h2 : ∫ s in a..b, |K z s * s ^ ((γ + 1) / m) * φ s| ≤
      ∫ s in a..b, K_plus * B * ((z - s) ^ γ * s ^ ((γ + 1) / m)) := by
    refine intervalIntegral.integral_mono_on hab
      (intervalIntegrable_kernel_rpow_mul hK_cont hp hz ⟨ha, (hab.trans hb).trans hz.2⟩
        ⟨ha.trans hab, hb.trans hz.2⟩ (by rwa [uIcc_of_le hab])).abs
      ((intervalIntegrable_sub_rpow_mul_rpow_local hγ hp (z := z) a b).const_mul _) fun s hs ↦ ?_
    have hs_z : s ∈ Icc 0 z := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hpow := Real.rpow_nonneg hs_z.1 ((γ + 1) / m)
    rw [abs_mul, abs_mul, abs_of_nonneg (hK_nonneg z hz s hs_z), abs_of_nonneg hpow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hK_hi z hz s hs_z) hpow) (hφ_le s hs)
      (abs_nonneg _) (mul_nonneg (mul_nonneg hKp (Real.rpow_nonneg (sub_nonneg.mpr hs_z.2) _))
        hpow)).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul] at h2
  exact (intervalIntegral.abs_integral_le_integral_abs (f := fun s ↦
    K z s * s ^ ((γ + 1) / m) * φ s) (μ := volume) hab).trans h2

private lemma integral_kernel_sub_grid {K : ℝ → ℝ → ℝ} {m γ : ℝ} {N n k l : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hkl : k ≤ l) (hln : l ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    {v φ : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    (hφ : ContinuousOn φ (uIcc (gridNode N k) (gridNode N l))) :
    (∫ s in gridNode N k..gridNode N l, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        (∫ s in gridNode N k..gridNode N l, K (gridNode N n) s * s ^ ((γ + 1) / m) * φ s) =
      ∫ s in gridNode N k..gridNode N l, K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - φ s) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hz : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
  have hka : gridNode N k ∈ Icc 0 1 := ⟨gridNode_nonneg N k, gridNode_le_one (by omega)⟩
  have hkb : gridNode N l ∈ Icc 0 1 := ⟨gridNode_nonneg N l, gridNode_le_one (by omega)⟩
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_kernel_rpow_mul hK_cont hp hz hka hkb (hv.mono (uIcc_subset_Icc hka hkb)))
    (intervalIntegrable_kernel_rpow_mul hK_cont hp hz hka hkb hφ)]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Peeled truncation-error rescaling via the Euler Beta identity: if $|err| \le K_+ M
\int_0^z (z - s)^\gamma s^{(\gamma + 1)/m}\,\mathrm{d}s$ ($z > 0$), then
$|z^{-(m+1)(\gamma+1)/m} err| \le K_+ M \beta(\gamma + 1, (\gamma + 1)/m + 1)$. -/
theorem peeledTruncation_scale_beta {K_plus M err m γ z : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (hz : 0 < z)
    (herr : |err| ≤ K_plus * M * ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ ((γ + 1) / m)) :
    |z ^ (-((m + 1) * ((γ + 1) / m))) * err| ≤
      K_plus * M * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) := by
  have hzpow := Real.rpow_pos_of_pos hz (-((m + 1) * ((γ + 1) / m)))
  rw [abs_mul, abs_of_pos hzpow]
  refine (mul_le_mul_of_nonneg_left herr hzpow.le).trans_eq ?_
  rw [integral_sub_rpow_mul_rpow_eq_beta hm hγ hz.le,
    show z ^ (-((m + 1) * ((γ + 1) / m))) * (K_plus * M *
      (ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * z ^ ((m + 1) * ((γ + 1) / m)))) =
      (z ^ (-((m + 1) * ((γ + 1) / m))) * z ^ ((m + 1) * ((γ + 1) / m))) *
        (K_plus * M * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)) by ring,
    ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Exact-constant rectangle quadrature weight
$w_{n, i}(h) = \int_{i h}^{(i + 1) h} K(z_n, s)\,s^{(\gamma + 1) / m}\,\mathrm{d}s$. -/
noncomputable def exactConstRectWeight (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) : ℝ :=
  ∫ s in (i : ℝ) * h..((i + 1 : ℕ) : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m)

/-- Definitional unfolding of `exactConstRectWeight`. -/
lemma exactConstRectWeight_def (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) :
    exactConstRectWeight K m γ N n i h =
      ∫ s in (i : ℝ) * h..((i + 1 : ℕ) : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) := rfl

/-- The exact-constant rectangle rule reproduces `(powerVolterraBetaConst K_plus γ m) ^ (1 / m)`
for $K(z, s) = K_+ (z - s)^\gamma$ exactly for all $n \in \{1, \dots, N\}$. -/
theorem exactConstRect_exact_const {K_plus γ m : ℝ} {N : ℕ}
    (hKp : 0 ≤ K_plus) (hγ : 0 ≤ γ) (hm : 0 < m) (hN : 1 ≤ N) :
    IsExplicitVolterraSeq m γ (exactConstRectWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N) N
      (fun _ ↦ (powerVolterraBetaConst K_plus γ m) ^ (1 / m)) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  rw [isExplicitVolterraSeq_iff]; intro n hn; obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
  have hbm := const_benchmark_eq (z := gridNode N n) hKp hγ hm (gridNode_pos hN hn1)
  refine ⟨hbm.1, ?_⟩; rw [← Finset.sum_mul]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun s : ℝ ↦ K_plus * (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m))
    (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) * gridStep N) (n := n) fun k _ ↦
      ((intervalIntegrable_sub_rpow_mul_rpow_local hγ hp (z := gridNode N n) _ _).const_mul
        K_plus).congr (fun s _ ↦ by ring)
  have hsum : ∑ i ∈ Finset.range n,
        exactConstRectWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N n i (gridStep N) =
      ∫ s in (0 : ℝ)..gridNode N n, K_plus * (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) := by
    simpa [exactConstRectWeight_def, gridNode_eq_mul_gridStep] using hadj
  rw [hsum, ← intervalIntegral.integral_mul_const]; exact hbm.2

/-- Tight $O(h)$ truncation bound for `exactConstRectWeight` with Beta factor
$\beta(\gamma + 1, (\gamma + 1)/m + 1)$. -/
theorem exactConstRect_truncation_tight_le {K : ℝ → ℝ → ℝ} {v v' : ℝ → ℝ}
    {m γ K_plus M₁ : ℝ} {N n : ℕ} (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N)
    (hn : n ∈ Finset.Icc 1 N) (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
    (hv'_le : ∀ s ∈ Ioo 0 1, |v' s| ≤ M₁) :
    |(gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ((∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n,
          exactConstRectWeight K m γ N n i (gridStep N) * v (gridNode N i))| ≤
      K_plus * M₁ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * gridStep N := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hh := gridStep_pos hN
  have hz : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
  have hsplit : (∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) =
      ∑ i ∈ Finset.range n, ∫ s in gridNode N i..gridNode N (i + 1),
        K (gridNode N n) s * s ^ ((γ + 1) / m) * v s := by
    simpa [gridNode_zero] using (intervalIntegral.sum_integral_adjacent_intervals
      (f := fun s ↦ K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) (μ := volume)
      (a := gridNode N) (n := n) fun k hk ↦ intervalIntegrable_kernel_rpow_mul hK_cont hp hz
        ⟨gridNode_nonneg N k, gridNode_le_one (by omega)⟩
        ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
        (hv_cont.mono (uIcc_subset_Icc ⟨gridNode_nonneg N k, gridNode_le_one (by omega)⟩
          ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩))).symm
  have hdiff : (∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n, exactConstRectWeight K m γ N n i (gridStep N) * v (gridNode N i) =
      ∑ i ∈ Finset.range n, ∫ s in gridNode N i..gridNode N (i + 1),
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - v (gridNode N i)) := by
    rw [hsplit, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show exactConstRectWeight K m γ N n i (gridStep N) * v (gridNode N i) =
      ∫ s in gridNode N i..gridNode N (i + 1),
        K (gridNode N n) s * s ^ ((γ + 1) / m) * v (gridNode N i) by
      rw [exactConstRectWeight_def, ← intervalIntegral.integral_mul_const]
      simp only [gridNode_eq_mul_gridStep]]
    exact integral_kernel_sub_grid hm hγ (Nat.le_succ i) (Finset.mem_range.mp hi) hnN hK_cont
      hv_cont (continuousOn_const (c := v (gridNode N i)))
  have hterm : ∀ i ∈ Finset.range n, |∫ s in gridNode N i..gridNode N (i + 1),
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - v (gridNode N i))| ≤
      K_plus * (M₁ * gridStep N) *
        ∫ s in gridNode N i..gridNode N (i + 1), (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) :=
    fun i hi ↦ by
      have hb : gridNode N (i + 1) ≤ gridNode N n := gridNode_mono (Finset.mem_range.mp hi)
      refine abs_integral_peeledKernel_mul_le hm hγ hz (gridNode_nonneg N i)
        (gridNode_mono (Nat.le_succ i)) hb hK_cont hK_nonneg hK_hi
        ((hv_cont.mono (Icc_subset_Icc (gridNode_nonneg N i) (hb.trans hz.2))).sub
          continuousOn_const) fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hsi
      · simpa using mul_nonneg ((abs_nonneg _).trans
          (hv'_le (1 / 2) ⟨by norm_num, by norm_num⟩)) hh.le
      · have hoo := Ioo_subset_Ioo (gridNode_nonneg N i) ((hs.2.trans hb).trans hz.2)
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v v' hsi
          (hv_cont.mono (Icc_subset_Icc (gridNode_nonneg N i) ((hs.2.trans hb).trans hz.2)))
          fun t ht ↦ hv_deriv t (hoo ht)
        have hlen : s - gridNode N i ≤ gridStep N := by
          have : gridNode N (i + 1) - gridNode N i = gridStep N := by
            rw [gridNode_eq_mul_gridStep, gridNode_eq_mul_gridStep, Nat.cast_succ]; ring
          linarith [hs.2]
        rw [show v s - v (gridNode N i) = v' ξ * (s - gridNode N i) by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hsi.ne')], abs_mul,
          abs_of_pos (sub_pos.mpr hsi)]
        exact mul_le_mul (hv'_le ξ (hoo hξ)) hlen (sub_pos.mpr hsi).le
          ((abs_nonneg _).trans (hv'_le ξ (hoo hξ)))
  have herr : |(∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n, exactConstRectWeight K m γ N n i (gridStep N) * v (gridNode N i)| ≤
      K_plus * (M₁ * gridStep N) *
        ∫ s in (0 : ℝ)..gridNode N n, (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) := by
    rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.mul_sum]; congr 1
    simpa [gridNode_zero] using intervalIntegral.sum_integral_adjacent_intervals
      (f := fun s : ℝ ↦ (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m)) (μ := volume)
      (a := gridNode N) (n := n) fun k _ ↦ intervalIntegrable_sub_rpow_mul_rpow_local hγ hp _ _
  exact (peeledTruncation_scale_beta hm hγ (gridNode_pos hN hn1) herr).trans_eq (by ring)

/-- $O(h)$ truncation bound for `exactConstRectWeight` with Beta factor
$\beta(\gamma + 1, (\gamma + 1)/m)$. -/
theorem exactConstRect_truncation_le {K : ℝ → ℝ → ℝ} {v v' : ℝ → ℝ}
    {m γ K_plus M₁ : ℝ} {N n : ℕ} (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N)
    (hn : n ∈ Finset.Icc 1 N) (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
    (hv'_le : ∀ s ∈ Ioo 0 1, |v' s| ≤ M₁) :
    |(gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ((∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n,
          exactConstRectWeight K m γ N n i (gridStep N) * v (gridNode N i))| ≤
      K_plus * M₁ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) * gridStep N :=
  (exactConstRect_truncation_tight_le hm hγ hN hn hK_cont hK_nonneg hK_hi hv_cont hv_deriv
    hv'_le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (beta_add_one_right_le (a := γ + 1) (b := (γ + 1) / m) (by linarith) (by positivity))
      (mul_nonneg (K_plus_nonneg_of_bounds hK_nonneg hK_hi)
        ((abs_nonneg _).trans (hv'_le (1 / 2) ⟨by norm_num, by norm_num⟩)))) (gridStep_pos hN).le)

end ExactConstantRectangle

/-! ### 5. Repaired Second-Order Trapezoidal Weights -/

section SecondOrderScheme

/-- Repaired second-order explicit quadrature weights $w_{n, i}(h)$ constructed by piecewise
linear interpolation of $v$ on two-step subintervals (preserving explicitness at $z_n$). -/
noncomputable def secondOrderWeight (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) : ℝ :=
  if Even n then
    if Even i then ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
      K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h)
    else ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
      K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h)
  else if i = 0 then ∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - s / h)
  else if i = 1 then (∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / h)) +
    (∫ s in h..(3 : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - h) / h))
  else if Even i then ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
    K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h)
  else ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
    K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h)

/-- Definitional unfolding of `secondOrderWeight`. -/
lemma secondOrderWeight_def (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) :
    secondOrderWeight K m γ N n i h = if Even n then
      if Even i then ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h)
      else ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h)
    else if i = 0 then ∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - s / h)
    else if i = 1 then (∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / h)) +
      (∫ s in h..(3 : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - h) / h))
    else if Even i then ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
      K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h)
    else ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
      K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h) := rfl

@[simp] theorem secondOrderWeight_even_even (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Even n) (hi : Even i) : secondOrderWeight K m γ N n i h =
      ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) *
        (1 - (s - (i : ℝ) * h) / h) := by simp [secondOrderWeight_def, hn, hi]

@[simp] theorem secondOrderWeight_even_odd (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Even n) (hi : Odd i) : secondOrderWeight K m γ N n i h =
      ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) *
        ((s - ((i - 1 : ℕ) : ℝ) * h) / h) := by
  simp [secondOrderWeight_def, hn, Nat.not_even_iff_odd.mpr hi]

@[simp] theorem secondOrderWeight_odd_zero (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n : ℕ} (h : ℝ)
    (hn : Odd n) : secondOrderWeight K m γ N n 0 h = ∫ s in (0 : ℝ)..h,
      K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - s / h) := by
  simp [secondOrderWeight_def, Nat.not_even_iff_odd.mpr hn]

@[simp] theorem secondOrderWeight_odd_one (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n : ℕ} (h : ℝ)
    (hn : Odd n) : secondOrderWeight K m γ N n 1 h =
      (∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / h)) +
        (∫ s in h..(3 : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - h) / h)) := by
  simp [secondOrderWeight_def, Nat.not_even_iff_odd.mpr hn]

@[simp] theorem secondOrderWeight_odd_even (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Odd n) (hi1 : 1 < i) (hi : Even i) : secondOrderWeight K m γ N n i h =
      ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) *
        ((s - ((i - 1 : ℕ) : ℝ) * h) / h) := by
  simp [secondOrderWeight_def, Nat.not_even_iff_odd.mpr hn, hi, show i ≠ 0 by omega,
    show i ≠ 1 by omega]

@[simp] theorem secondOrderWeight_odd_odd (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Odd n) (hi1 : 1 < i) (hi : Odd i) : secondOrderWeight K m γ N n i h =
      ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) *
        (1 - (s - (i : ℝ) * h) / h) := by
  simp [secondOrderWeight_def, Nat.not_even_iff_odd.mpr hn, Nat.not_even_iff_odd.mpr hi,
    show i ≠ 0 by omega, show i ≠ 1 by omega]

private noncomputable def linInterp (v : ℝ → ℝ) (N k : ℕ) (s : ℝ) : ℝ :=
  (1 - (s - gridNode N k) / gridStep N) * v (gridNode N k) +
    ((s - gridNode N k) / gridStep N) * v (gridNode N (k + 1))

private lemma continuous_linInterp (v : ℝ → ℝ) (N k : ℕ) : Continuous (linInterp v N k) :=
  ((continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).mul
    continuous_const).add (((continuous_id.sub continuous_const).div_const _).mul continuous_const)

private lemma sum_range_two_mul (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * k), f i = ∑ j ∈ Finset.range k, (f (2 * j) + f (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

private lemma integral_grid_even_split {f : ℝ → ℝ} {N n q : ℕ} (hq : n = 2 * q)
    (hf : ∀ k < q, IntervalIntegrable f volume (gridNode N (2 * k)) (gridNode N (2 * k + 2))) :
    ∫ s in (0 : ℝ)..gridNode N n, f s =
      ∑ j ∈ Finset.range q, ∫ s in gridNode N (2 * j)..gridNode N (2 * j + 2), f s := by
  rw [hq]; simpa [gridNode_zero, show ∀ j, 2 * (j + 1) = 2 * j + 2 by intro j; ring] using
    (intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k ↦ gridNode N (2 * k)) (n := q) fun k hk ↦ by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring]; exact hf k hk).symm

private lemma integral_grid_odd_split {f : ℝ → ℝ} {N n q : ℕ} (hq : n = 2 * q + 1)
    (hf0 : IntervalIntegrable f volume 0 (gridNode N 1))
    (hf1 : IntervalIntegrable f volume (gridNode N 1) (gridNode N n))
    (hf : ∀ k < q,
      IntervalIntegrable f volume (gridNode N (2 * k + 1)) (gridNode N (2 * k + 3))) :
    ∫ s in (0 : ℝ)..gridNode N n, f s = (∫ s in (0 : ℝ)..gridNode N 1, f s) +
      ∑ j ∈ Finset.range q, ∫ s in gridNode N (2 * j + 1)..gridNode N (2 * j + 3), f s := by
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k ↦ gridNode N (2 * k + 1)) (n := q) fun k hk ↦ by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]; exact hf k hk
  simp only [mul_zero, zero_add, ← hq] at hadj
  rw [← intervalIntegral.integral_add_adjacent_intervals hf0 hf1]; congr 1
  simpa [show ∀ j, 2 * (j + 1) + 1 = 2 * j + 3 by intro j; ring] using hadj.symm

private lemma pair_interp_integral_eq {K : ℝ → ℝ → ℝ} {m γ : ℝ} {N n : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (v : ℝ → ℝ) {k l : ℕ} (hl : l ≤ n) (hk : k ≤ l) :
    (∫ s in gridNode N k..gridNode N l,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - gridNode N k) / gridStep N)) *
        v (gridNode N k) +
      (∫ s in gridNode N k..gridNode N l,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - gridNode N k) / gridStep N)) *
        v (gridNode N (k + 1)) =
      ∫ s in gridNode N k..gridNode N l,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * linInterp v N k s := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hz : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
  have hka : gridNode N k ∈ Icc 0 1 := ⟨gridNode_nonneg N k, gridNode_le_one (by omega)⟩
  have hkb : gridNode N l ∈ Icc 0 1 := ⟨gridNode_nonneg N l, gridNode_le_one (by omega)⟩
  have hc1 : ContinuousOn (fun s ↦ 1 - (s - gridNode N k) / gridStep N)
      (uIcc (gridNode N k) (gridNode N l)) :=
    continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const _)
  have hc2 : ContinuousOn (fun s ↦ (s - gridNode N k) / gridStep N)
      (uIcc (gridNode N k) (gridNode N l)) :=
    (continuousOn_id.sub continuousOn_const).div_const _
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_kernel_rpow_mul hK_cont hp hz hka hkb hc1).mul_const _)
      ((intervalIntegrable_kernel_rpow_mul hK_cont hp hz hka hkb hc2).mul_const _)]
  exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [linInterp]; ring

private lemma secondOrder_err_split {K : ℝ → ℝ → ℝ} {m γ : ℝ} {N n : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) :
    (Even n → ∃ q : ℕ, n = 2 * q ∧
      (∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
          ∑ i ∈ Finset.range n, secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i) =
        ∑ j ∈ Finset.range q, ∫ s in gridNode N (2 * j)..gridNode N (2 * j + 2),
          K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - linInterp v N (2 * j) s)) ∧
    (Odd n → ∃ q : ℕ, n = 2 * q + 1 ∧ 1 ≤ q ∧
      (∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
          ∑ i ∈ Finset.range n, secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i) =
        (∫ s in (0 : ℝ)..gridNode N 1,
            K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - linInterp v N 0 s)) +
          ∑ j ∈ Finset.range q, ∫ s in gridNode N (2 * j + 1)..gridNode N (2 * j + 3),
            K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - linInterp v N (2 * j + 1) s)) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hz : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
  refine ⟨fun hn_even ↦ ?_, fun hn_odd ↦ ?_⟩
  · obtain ⟨q, hq⟩ := even_iff_exists_two_mul.mp hn_even
    have hsum : ∑ i ∈ Finset.range n,
          secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i) =
        ∑ j ∈ Finset.range q, ∫ s in gridNode N (2 * j)..gridNode N (2 * j + 2),
          K (gridNode N n) s * s ^ ((γ + 1) / m) * linInterp v N (2 * j) s := by
      rw [hq, sum_range_two_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq := Finset.mem_range.mp hj
      rw [← hq, secondOrderWeight_even_even K m γ (gridStep N) hn_even (even_two_mul j),
        secondOrderWeight_even_odd K m γ (gridStep N) hn_even (odd_two_mul_add_one j)]
      simp only [Nat.add_sub_cancel, show 2 * j + 1 + 1 = 2 * j + 2 by omega,
        ← gridNode_eq_mul_gridStep]
      exact pair_interp_integral_eq hm hγ hnN hK_cont v (by omega) (by omega)
    have hsplit_v := integral_grid_even_split hq
      (f := fun s ↦ K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) fun j hj ↦
        intervalIntegrable_kernel_rpow_mul hK_cont hp hz
          ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
          ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
          (hv.mono (uIcc_subset_Icc ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
            ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩))
    refine ⟨q, hq, ?_⟩; rw [hsum, hsplit_v, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ integral_kernel_sub_grid hm hγ (by omega)
      (by have := Finset.mem_range.mp hj; omega) hnN hK_cont hv
      (continuous_linInterp v N (2 * j)).continuousOn
  · rcases hn_odd with ⟨q, hq⟩; have hn_odd' : Odd n := ⟨q, hq⟩; have hq1 : 1 ≤ q := by omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    let term : ℕ → ℝ := fun j ↦
      secondOrderWeight K m γ N n (2 * j + 1) (gridStep N) * v (gridNode N (2 * j + 1)) +
        secondOrderWeight K m γ N n (2 * j + 2) (gridStep N) * v (gridNode N (2 * j + 2))
    let rhsTerm : ℕ → ℝ := fun j ↦ ∫ s in gridNode N (2 * j + 1)..gridNode N (2 * j + 3),
      K (gridNode N n) s * s ^ ((γ + 1) / m) * linInterp v N (2 * j + 1) s
    have h0_eq : term 0 = (∫ s in (0 : ℝ)..gridStep N, K (gridNode N n) s * s ^ ((γ + 1) / m) *
          (s / gridStep N)) * v (gridNode N 1) + rhsTerm 0 := by
      dsimp only [term, rhsTerm]
      rw [secondOrderWeight_odd_one K m γ (gridStep N) hn_odd',
        secondOrderWeight_odd_even K m γ (gridStep N) hn_odd' (by norm_num) (by decide),
        add_mul, add_assoc]; congr 1
      have h13 : (3 : ℝ) * gridStep N = gridNode N 3 := by rw [gridNode_eq_mul_gridStep]; norm_num
      have h11 : gridStep N = gridNode N 1 := by rw [gridNode_eq_mul_gridStep]; norm_num
      simpa [← h13, ← h11] using pair_interp_integral_eq hm hγ hnN hK_cont v
        (k := 1) (l := 3) (by omega) (by omega)
    have hsum_tail : ∑ j ∈ Finset.range q', term (j + 1) =
        ∑ j ∈ Finset.range q', rhsTerm (j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjq := Finset.mem_range.mp hj
      dsimp only [term, rhsTerm]
      rw [secondOrderWeight_odd_odd K m γ (gridStep N) hn_odd' (by omega) ⟨j + 1, by ring⟩,
        secondOrderWeight_odd_even K m γ (gridStep N) hn_odd' (by omega) ⟨j + 2, by ring⟩,
        show 2 * (j + 1) + 2 - 1 = 2 * (j + 1) + 1 by omega,
        show 2 * (j + 1) + 2 + 1 = 2 * (j + 1) + 3 by omega,
        show 2 * (j + 1) + 1 + 2 = 2 * (j + 1) + 3 by omega,
        show 2 * (j + 1) + 2 = (2 * (j + 1) + 1) + 1 by omega,
        ← gridNode_eq_mul_gridStep, ← gridNode_eq_mul_gridStep]
      exact pair_interp_integral_eq hm hγ hnN hK_cont v (k := 2 * (j + 1) + 1)
        (l := 2 * (j + 1) + 3) (by omega) (by omega)
    have hsum :
        ∑ i ∈ Finset.range n, secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i) =
        (∫ s in (0 : ℝ)..gridNode N 1, K (gridNode N n) s * s ^ ((γ + 1) / m) * linInterp v N 0 s) +
          ∑ j ∈ Finset.range (q' + 1), rhsTerm j := by
      rw [show Finset.range n = Finset.range (2 * (q' + 1) + 1) by rw [hq], Finset.sum_range_succ',
        sum_range_two_mul, add_comm, Finset.sum_range_succ' term, Finset.sum_range_succ' rhsTerm,
        h0_eq, hsum_tail, show secondOrderWeight K m γ N n 0 (gridStep N) * v (gridNode N 0) +
          (∑ j ∈ Finset.range q', rhsTerm (j + 1) + ((∫ s in (0 : ℝ)..gridStep N,
            K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / gridStep N)) * v (gridNode N 1) +
            rhsTerm 0)) = (secondOrderWeight K m γ N n 0 (gridStep N) * v (gridNode N 0) +
            (∫ s in (0 : ℝ)..gridStep N,
              K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / gridStep N)) * v (gridNode N 1)) +
            (∑ j ∈ Finset.range q', rhsTerm (j + 1) + rhsTerm 0) by ring]
      congr 1; rw [secondOrderWeight_odd_zero K m γ (gridStep N) hn_odd']
      simpa [gridNode_zero, gridNode_eq_mul_gridStep] using
        pair_interp_integral_eq hm hγ hnN hK_cont v (k := 0) (l := 1) (by omega) (by omega)
    have hn1 : gridNode N 1 ∈ Icc 0 1 := ⟨gridNode_nonneg N 1, gridNode_le_one (by omega)⟩
    have hsplit_v := integral_grid_odd_split hq
      (f := fun s ↦ K (gridNode N n) s * s ^ ((γ + 1) / m) * v s)
      (intervalIntegrable_kernel_rpow_mul hK_cont hp hz ⟨le_rfl, zero_le_one⟩ hn1
        (hv.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hn1)))
      (intervalIntegrable_kernel_rpow_mul hK_cont hp hz hn1 hz (hv.mono (uIcc_subset_Icc hn1 hz)))
      fun j hj ↦ intervalIntegrable_kernel_rpow_mul hK_cont hp hz
        ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
        ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
        (hv.mono (uIcc_subset_Icc ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩
          ⟨gridNode_nonneg N _, gridNode_le_one (by omega)⟩))
    refine ⟨q' + 1, hq, hq1, ?_⟩
    rw [hsum, hsplit_v, add_sub_add_comm, ← Finset.sum_sub_distrib]
    have h01 := integral_kernel_sub_grid hm hγ (k := 0) (l := 1) (by omega) (by omega) hnN
      hK_cont hv (continuous_linInterp v N 0).continuousOn
    rw [gridNode_zero] at h01; rw [h01]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ integral_kernel_sub_grid hm hγ (by omega)
      (by have := Finset.mem_range.mp hj; omega) hnN hK_cont hv
      (continuous_linInterp v N (2 * j + 1)).continuousOn

/-- Exactness of `secondOrderWeight` on all affine functions $v(s) = \alpha + \beta s$ for
$2 \le n \le N$. -/
theorem secondOrderWeight_affine_exact {K : ℝ → ℝ → ℝ} {m γ α β : ℝ} {N n : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1)) :
    ∑ i ∈ Finset.range n, secondOrderWeight K m γ N n i (gridStep N) * (α + β * gridNode N i) =
      ∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * (α + β * s) := by
  have hh_ne : gridStep N ≠ 0 := (gridStep_pos hN).ne'
  have hL_zero : ∀ k s, (α + β * s) - linInterp (fun x ↦ α + β * x) N k s = 0 := fun k s ↦ by
    dsimp [linInterp]; rw [gridNode_eq_mul_gridStep, gridNode_eq_mul_gridStep, Nat.cast_succ]
    field_simp [hh_ne]; ring
  have hv_cont : ContinuousOn (fun x : ℝ ↦ α + β * x) (Icc 0 1) := by fun_prop
  obtain ⟨hEven, hOdd⟩ := secondOrder_err_split hm hγ hn2 hnN hK_cont hv_cont
  have hzero : (∫ s in (0 : ℝ)..gridNode N n,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (α + β * s)) -
      ∑ i ∈ Finset.range n, secondOrderWeight K m γ N n i (gridStep N) * (α + β * gridNode N i) =
      0 := by
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨q, _, heq⟩ := hEven hn_even; rw [heq]; simp [hL_zero]
    · obtain ⟨q, _, _, heq⟩ := hOdd hn_odd; rw [heq]; simp [hL_zero]
  linarith

/-- For $K(z, s) = K_+ (z - s)^\gamma$ ($K_+ \ge 0$, $\gamma \ge 0$, $m > 0$) and $2 \le n \le N$,
the second-order trapezoidal recurrence reproduces `(powerVolterraBetaConst K_plus γ m) ^ (1 / m)`
exactly. -/
theorem secondOrderWeight_exact_const {K_plus γ m : ℝ} {N n : ℕ}
    (hKp : 0 ≤ K_plus) (hγ : 0 ≤ γ) (hm : 0 < m) (hN : 1 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    let c := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
    c ^ (m + 1) = (gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ∑ i ∈ Finset.range n,
        secondOrderWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N n i (gridStep N) * c := by
  dsimp only
  have hK_cont : ContinuousOn (Function.uncurry fun z s : ℝ ↦ K_plus * (z - s) ^ γ)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuous_const.mul ((Real.continuous_rpow_const hγ).comp
      (continuous_fst.sub continuous_snd))).continuousOn
  have haff := secondOrderWeight_affine_exact (α := (powerVolterraBetaConst K_plus γ m) ^ (1 / m))
    (β := 0) hm hγ hN hn2 hnN hK_cont
  simp only [zero_mul, add_zero] at haff; rw [haff]
  exact (const_benchmark_eq (z := gridNode N n) hKp hγ hm (gridNode_pos hN (by omega))).2

private lemma abs_secondOrder_piece_le {K : ℝ → ℝ → ℝ} {m γ K_plus B L : ℝ} {N n : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ gridNode N n) (hbL : b - a ≤ L * gridStep N)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_le : ∀ s ∈ Icc a b, |φ s| ≤ B) :
    |∫ s in a..b, K (gridNode N n) s * s ^ ((γ + 1) / m) * φ s| ≤
      L * B * K_plus * gridStep N * (gridNode N n) ^ (γ + (γ + 1) / m) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hKp := K_plus_nonneg_of_bounds hK_nonneg hK_hi
  have hB : 0 ≤ B := (abs_nonneg (φ a)).trans (hφ_le a ⟨le_rfl, hab⟩)
  have h1 := abs_integral_peeledKernel_mul_le hm hγ ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
    ha hab hb hK_cont hK_nonneg hK_hi hφ_cont hφ_le
  have hmono : ∫ s in a..b, (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) ≤
      (b - a) * (gridNode N n) ^ (γ + (γ + 1) / m) := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hab
      (intervalIntegrable_sub_rpow_mul_rpow_local hγ hp a b) intervalIntegrable_const fun s hs ↦ by
        rw [Real.rpow_add (gridNode_pos hN hn1) γ ((γ + 1) / m)]
        exact mul_le_mul (Real.rpow_le_rpow (sub_nonneg.mpr (hs.2.trans hb))
          (sub_le_self _ (ha.trans hs.1)) hγ) (Real.rpow_le_rpow (ha.trans hs.1)
          (hs.2.trans hb) hp) (Real.rpow_nonneg (ha.trans hs.1) _)
          (Real.rpow_nonneg (gridNode_nonneg N n) _)
  exact (h1.trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg hKp hB))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbL
      (Real.rpow_nonneg (gridNode_nonneg N n) _)) (mul_nonneg hKp hB)).trans_eq (by ring))

/-- Uniform bound $|w_{n, i}(h)| \le \frac{4 K_+}{n}\, z_n^{(m+1)(\gamma+1)/m}$ for all
$2 \le n \le N$ and $i < n$. -/
theorem abs_secondOrderWeight_le {K : ℝ → ℝ → ℝ} {m γ K_plus : ℝ} {N n i : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hin : i < n)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    |secondOrderWeight K m γ N n i (gridStep N)| ≤
      4 * K_plus / (n : ℝ) * (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) := by
  have hh := gridStep_pos hN; have hKp := K_plus_nonneg_of_bounds hK_nonneg hK_hi
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h4 : ∀ c : ℝ, c ≤ 4 → c * K_plus * gridStep N * (gridNode N n) ^ (γ + (γ + 1) / m) ≤
      4 * K_plus / (n : ℝ) * (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) := fun c hc ↦ by
    have hhz : gridStep N * (gridNode N n) ^ (γ + (γ + 1) / m) =
        (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) / (n : ℝ) := by
      rw [← mul_peeledExp_eq hm, Real.rpow_add (gridNode_pos hN hn1) (γ + (γ + 1) / m) 1,
        Real.rpow_one, show (gridNode N n) ^ (γ + (γ + 1) / m) * gridNode N n =
          (n : ℝ) * gridStep N * (gridNode N n) ^ (γ + (γ + 1) / m) by
            rw [← gridNode_eq_mul_gridStep]; ring]
      field_simp [hn_pos.ne']
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hKp)
      (div_nonneg (Real.rpow_nonneg (gridNode_nonneg N n) _) hn_pos.le)).trans_eq'
      (by rw [← hhz]; ring) |>.trans_eq (by ring)
  have bnd_sub : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ gridNode N n → b - a ≤ 2 * gridStep N →
      |∫ s in a..b, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - a) / gridStep N)| ≤
        2 * K_plus * gridStep N * (gridNode N n) ^ (γ + (γ + 1) / m) := fun a b ha hab hb hb2 ↦ by
    have hφ_cont : ContinuousOn (fun s ↦ 1 - (s - a) / gridStep N) (Icc a b) := by fun_prop
    exact (abs_secondOrder_piece_le hm hγ hN hn1 hnN hK_cont hK_nonneg hK_hi ha hab hb hb2
      hφ_cont (B := 1) fun s hs ↦ by
        have hdiv : (s - a) / gridStep N ≤ 2 := (div_le_iff₀ hh).mpr (by linarith [hs.2, hb2])
        have hdiv0 : 0 ≤ (s - a) / gridStep N := div_nonneg (sub_nonneg.mpr hs.1) hh.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩).trans_eq (by ring)
  have step2_sub : ∀ j : ℕ, j + 2 ≤ n →
      |∫ s in (j : ℝ) * gridStep N..((j + 2 : ℕ) : ℝ) * gridStep N,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (j : ℝ) * gridStep N) / gridStep N)| ≤
      4 * K_plus / (n : ℝ) * (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) := fun j hj2 ↦
    (bnd_sub _ _ (by positivity) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right j 2) hh.le)
      (by simpa [gridNode_eq_mul_gridStep] using gridNode_mono (N := N) hj2)
      (by push_cast; linarith)).trans (h4 2 (by norm_num))
  have step2_add : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ n →
      |∫ s in ((j - 1 : ℕ) : ℝ) * gridStep N..((j + 1 : ℕ) : ℝ) * gridStep N, K (gridNode N n) s *
        s ^ ((γ + 1) / m) * ((s - ((j - 1 : ℕ) : ℝ) * gridStep N) / gridStep N)| ≤
      4 * K_plus / (n : ℝ) * (gridNode N n) ^ ((m + 1) * ((γ + 1) / m)) := fun j hj1 hj ↦ by
    have hb2 :
        ((j + 1 : ℕ) : ℝ) * gridStep N - ((j - 1 : ℕ) : ℝ) * gridStep N ≤ 2 * gridStep N := by
      rw [← sub_mul, show ((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) = 2 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]
    have hφ_cont : ContinuousOn (fun s ↦ (s - ((j - 1 : ℕ) : ℝ) * gridStep N) / gridStep N)
        (Icc (((j - 1 : ℕ) : ℝ) * gridStep N) (((j + 1 : ℕ) : ℝ) * gridStep N)) := by fun_prop
    exact ((abs_secondOrder_piece_le hm hγ hN hn1 hnN hK_cont hK_nonneg hK_hi (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast show j - 1 ≤ j + 1 by omega) hh.le)
      (by simpa [gridNode_eq_mul_gridStep] using gridNode_mono (N := N) hj) hb2
      hφ_cont (B := 2) fun s hs ↦ by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs.1) hh.le)]
        exact (div_le_iff₀ hh).mpr (by linarith [hs.2, hb2])).trans_eq
          (by ring)).trans (h4 4 le_rfl)
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rcases Nat.even_or_odd i with hi_even | hi_odd
    · rw [secondOrderWeight_even_even K m γ (gridStep N) hn_even hi_even]
      have ⟨k, hk⟩ := hn_even; have ⟨j, hj⟩ := hi_even; exact step2_sub i (by omega)
    · rw [secondOrderWeight_even_odd K m γ (gridStep N) hn_even hi_odd]
      exact step2_add i (Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hi_odd)) hin
  · have ⟨k, hk⟩ := hn_odd; have hn3 : 3 ≤ n := by omega
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [secondOrderWeight_odd_zero K m γ (gridStep N) hn_odd]
      simpa only [sub_zero] using (bnd_sub 0 (gridStep N) le_rfl hh.le
        (by simpa [gridNode_eq_mul_gridStep] using gridNode_mono (N := N) hn1)
        (by linarith)).trans (h4 2 (by norm_num))
    · rcases eq_or_ne i 1 with rfl | hi1
      · rw [secondOrderWeight_odd_one K m γ (gridStep N) hn_odd]
        have hφ_cont : ContinuousOn (fun s ↦ s / gridStep N) (Icc 0 (gridStep N)) := by fun_prop
        have h1 := abs_secondOrder_piece_le hm hγ hN hn1 hnN hK_cont hK_nonneg hK_hi
          (a := 0) (b := gridStep N) le_rfl hh.le
          (by simpa [gridNode_eq_mul_gridStep] using gridNode_mono (N := N) hn1)
          (by linarith : gridStep N - 0 ≤ 1 * gridStep N) hφ_cont
          (B := 1) fun s hs ↦ by
            rw [abs_of_nonneg (div_nonneg hs.1 hh.le)]; exact (div_le_one hh).mpr hs.2
        have h2 := bnd_sub (gridStep N) ((3 : ℝ) * gridStep N) hh.le (by linarith)
          (by simpa [gridNode_eq_mul_gridStep] using gridNode_mono (N := N) hn3) (by linarith)
        exact ((abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))).trans
          (h4 3 (by norm_num))
      · rcases Nat.even_or_odd i with hi_even | hi_odd
        · rw [secondOrderWeight_odd_even K m γ (gridStep N) hn_odd (by omega) hi_even]
          exact step2_add i (by omega) hin
        · rw [secondOrderWeight_odd_odd K m γ (gridStep N) hn_odd (by omega) hi_odd]
          have ⟨j, hj⟩ := hi_odd; exact step2_sub i (by omega)

private lemma rolle_three_nodes {v v' v'' : ℝ → ℝ} {a h b M₂ s t₁ t₂ t₃ : ℝ}
    (ht1 : a ≤ t₁) (ht12 : t₁ < t₂) (ht23 : t₂ < t₃) (ht3 : t₃ ≤ b)
    (hv_cont : ContinuousOn v (Icc a b)) (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (hv'_deriv : ∀ t ∈ Ioo a b, HasDerivAt v' (v'' t) t) (hv''_le : ∀ t ∈ Ioo a b, |v'' t| ≤ M₂)
    (hzero : ∀ t, t ∈ ({t₁, t₂, t₃} : Set ℝ) →
      (v t - ((1 - (t - a) / h) * v a + ((t - a) / h) * v (a + h))) * (s - a) * (s - (a + h)) -
      (v s - ((1 - (s - a) / h) * v a + ((s - a) / h) * v (a + h))) * (t - a) * (t - (a + h)) =
        0) :
    |v s - ((1 - (s - a) / h) * v a + ((s - a) / h) * v (a + h))| ≤
      (1 / 2) * M₂ * |s - a| * |s - (a + h)| := by
  let L : ℝ → ℝ := fun t ↦ (1 - (t - a) / h) * v a + ((t - a) / h) * v (a + h)
  let R : ℝ := v s - L s; let c₀ : ℝ := (v (a + h) - v a) / h
  let φ : ℝ → ℝ := fun t ↦ (v t - L t) * (s - a) * (s - (a + h)) - R * (t - a) * (t - (a + h))
  let φ' : ℝ → ℝ := fun t ↦ (v' t - c₀) * (s - a) * (s - (a + h)) - R * ((t - a) + (t - (a + h)))
  let φ'' : ℝ → ℝ := fun t ↦ v'' t * (s - a) * (s - (a + h)) - 2 * R
  have hL_cont : Continuous L := ((continuous_const.sub
    ((continuous_id.sub continuous_const).div_const h)).mul continuous_const).add
    (((continuous_id.sub continuous_const).div_const h).mul continuous_const)
  have hL_deriv : ∀ t : ℝ, HasDerivAt L c₀ t := fun t ↦ by
    have hd1 : HasDerivAt (fun x ↦ (1 - (x - a) / h) * v a) ((0 - 1 / h) * v a) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).sub_const a).div_const h)).mul_const
        (v a)
    have hd2 : HasDerivAt (fun x ↦ ((x - a) / h) * v (a + h)) ((1 / h) * v (a + h)) t :=
      (((hasDerivAt_id t).sub_const a).div_const h).mul_const (v (a + h))
    exact (hd1.add hd2).congr_deriv (by dsimp [c₀]; ring)
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (((hv_cont.sub hL_cont.continuousOn).mul continuousOn_const).mul continuousOn_const).sub
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
        (continuousOn_id.sub (continuousOn_const (c := a + h))))
  have hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t := fun t ht ↦
    ((((hv_deriv t ht).sub (hL_deriv t)).mul_const (s - a)).mul_const (s - (a + h))).sub
      (((((hasDerivAt_id t).sub_const a).const_mul R).mul
        ((hasDerivAt_id t).sub_const (a + h))).congr_deriv (by simp only [id_eq]; ring))
  have hφ12 : φ t₁ = φ t₂ := by
    have hz1 := hzero t₁ (by simp); have hz2 := hzero t₂ (by simp); dsimp only [φ, R, L]; linarith
  have hφ23 : φ t₂ = φ t₃ := by
    have hz2 := hzero t₂ (by simp); have hz3 := hzero t₃ (by simp); dsimp only [φ, R, L]; linarith
  obtain ⟨c₁, hc₁, hφ'₁⟩ := exists_hasDerivAt_eq_zero ht12
    (hφ_cont.mono (Icc_subset_Icc ht1 (ht23.le.trans ht3))) hφ12
    fun t ht ↦ hφ_deriv t (Ioo_subset_Ioo ht1 (ht23.le.trans ht3) ht)
  obtain ⟨c₂, hc₂, hφ'₂⟩ := exists_hasDerivAt_eq_zero ht23
    (hφ_cont.mono (Icc_subset_Icc (ht1.trans ht12.le) ht3)) hφ23
    fun t ht ↦ hφ_deriv t (Ioo_subset_Ioo (ht1.trans ht12.le) ht3 ht)
  have hc_sub : Icc c₁ c₂ ⊆ Ioo a b := Icc_subset_Ioo (ht1.trans_lt hc₁.1) (hc₂.2.trans_le ht3)
  have hφ'_deriv : ∀ t ∈ Icc c₁ c₂, HasDerivAt φ' (φ'' t) t := fun t ht ↦
    (((((hv'_deriv t (hc_sub ht)).sub_const c₀).mul_const (s - a)).mul_const (s - (a + h)))).sub
      (((((hasDerivAt_id t).sub_const a).add
        ((hasDerivAt_id t).sub_const (a + h))).const_mul R).congr_deriv (by ring))
  obtain ⟨ξ, hξ, hφ''ξ⟩ := exists_hasDerivAt_eq_zero (hc₁.2.trans hc₂.1)
    (fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt) (hφ'₁.trans hφ'₂.symm)
    fun t ht ↦ hφ'_deriv t (Ioo_subset_Icc_self ht)
  have hR_eq : R = (1 / 2) * v'' ξ * (s - a) * (s - (a + h)) := by
    dsimp only [φ''] at hφ''ξ; linarith
  dsimp only [R, L] at hR_eq
  rw [hR_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hle := hv''_le ξ (hc_sub (Ioo_subset_Icc_self hξ)); gcongr

/-- Quadratic linear-interpolation remainder estimate via two applications of Rolle's theorem
on `[a, b]` when $a < a + h \le b$. -/
theorem abs_sub_linearInterp_le {v v' v'' : ℝ → ℝ} {a h b M₂ s : ℝ}
    (hh : 0 < h) (hab : a + h ≤ b) (hs : s ∈ Icc a b) (hv_cont : ContinuousOn v (Icc a b))
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (hv'_deriv : ∀ t ∈ Ioo a b, HasDerivAt v' (v'' t) t) (hv''_le : ∀ t ∈ Ioo a b, |v'' t| ≤ M₂) :
    |v s - ((1 - (s - a) / h) * v a + ((s - a) / h) * v (a + h))| ≤
      (1 / 2) * M₂ * |s - a| * |s - (a + h)| := by
  have hh_ne : h ≠ 0 := hh.ne'
  rcases eq_or_lt_of_le hs.1 with rfl | h_as
  · simp [sub_self, zero_div]
  · rcases lt_trichotomy s (a + h) with h_sah | rfl | h_ahs
    · refine rolle_three_nodes le_rfl h_as h_sah hab hv_cont hv_deriv hv'_deriv hv''_le
        fun t ht ↦ ?_
      rcases ht with rfl | rfl | rfl
      · simp [sub_self, zero_div]
      · ring
      · simp [add_sub_cancel_left, div_self hh_ne]
    · simp [add_sub_cancel_left, div_self hh_ne]
    · refine rolle_three_nodes le_rfl (by linarith) h_ahs hs.2 hv_cont hv_deriv hv'_deriv hv''_le
        fun t ht ↦ ?_
      rcases ht with rfl | rfl | rfl
      · simp [sub_self, zero_div]
      · simp [add_sub_cancel_left, div_self hh_ne]
      · ring

/-- Uniform $M_2 h^2$ bound for linear interpolation on $[a, b]$ with $a + h \le b \le a + 2h$. -/
theorem abs_sub_linearInterp_le_sq {v v' v'' : ℝ → ℝ} {a h b M₂ s : ℝ}
    (hh : 0 < h) (hab : a + h ≤ b) (hb2 : b ≤ a + 2 * h) (hs : s ∈ Icc a b)
    (hv_cont : ContinuousOn v (Icc a b)) (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (hv'_deriv : ∀ t ∈ Ioo a b, HasDerivAt v' (v'' t) t) (hv''_le : ∀ t ∈ Ioo a b, |v'' t| ≤ M₂) :
    |v s - ((1 - (s - a) / h) * v a + ((s - a) / h) * v (a + h))| ≤ M₂ * h ^ 2 := by
  have hsa : |s - a| ≤ 2 * h := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
  have hsah : |s - (a + h)| ≤ h := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hv''_le ((a + b) / 2) ⟨by linarith, by linarith⟩)
  exact (abs_sub_linearInterp_le hh hab hs hv_cont hv_deriv hv'_deriv hv''_le).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hsa (by positivity))
      hsah (abs_nonneg _) (by positivity)).trans_eq (by ring))

private lemma abs_integral_kernel_interp_err_le {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ}
    {m γ K_plus M₂ : ℝ} {N n k l : ℕ} (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N)
    (hkl : k + 1 ≤ l) (hl2 : l ≤ k + 2) (hln : l ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂) :
    |∫ s in gridNode N k..gridNode N l,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - linInterp v N k s)| ≤
      K_plus * (M₂ * (gridStep N) ^ 2) *
        ∫ s in gridNode N k..gridNode N l, (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) := by
  have hb : gridNode N l ≤ gridNode N n := gridNode_mono hln
  have hz_mem : gridNode N n ∈ Icc 0 1 := ⟨gridNode_nonneg N n, gridNode_le_one hnN⟩
  refine abs_integral_peeledKernel_mul_le hm hγ hz_mem (gridNode_nonneg N k)
    (gridNode_mono (by omega)) hb hK_cont hK_nonneg hK_hi
    ((hv_cont.mono (Icc_subset_Icc (gridNode_nonneg N k) (hb.trans hz_mem.2))).sub
      (continuous_linInterp v N k).continuousOn) fun s hs ↦ ?_
  have hk_add : gridNode N k + gridStep N ≤ gridNode N l := by
    rw [show gridNode N k + gridStep N = gridNode N (k + 1) by
      rw [gridNode_eq_mul_gridStep, gridNode_eq_mul_gridStep, Nat.cast_succ]; ring]
    exact gridNode_mono hkl
  have hk_two : gridNode N l ≤ gridNode N k + 2 * gridStep N := by
    rw [show gridNode N k + 2 * gridStep N = gridNode N (k + 2) by
      rw [gridNode_eq_mul_gridStep, gridNode_eq_mul_gridStep, Nat.cast_add, Nat.cast_ofNat]; ring]
    exact gridNode_mono hl2
  simpa [linInterp, show gridNode N k + gridStep N = gridNode N (k + 1) by
    rw [gridNode_eq_mul_gridStep, gridNode_eq_mul_gridStep, Nat.cast_succ]; ring] using
    abs_sub_linearInterp_le_sq (gridStep_pos hN) hk_add hk_two hs
      (hv_cont.mono (Icc_subset_Icc (gridNode_nonneg N k) (hb.trans hz_mem.2)))
      (fun t ht ↦ hv_deriv t (Ioo_subset_Ioo (gridNode_nonneg N k) (hb.trans hz_mem.2) ht))
      (fun t ht ↦ hv'_deriv t (Ioo_subset_Ioo (gridNode_nonneg N k) (hb.trans hz_mem.2) ht))
      fun t ht ↦ hv''_le t (Ioo_subset_Ioo (gridNode_nonneg N k) (hb.trans hz_mem.2) ht)

/-- Tight $O(h^2)$ truncation bound for `secondOrderWeight` with Beta factor
$\beta(\gamma + 1, (\gamma + 1)/m + 1)$. -/
theorem secondOrder_truncation_tight_le {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ}
    {m γ K_plus M₂ : ℝ} {N n : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂) :
    |(gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ((∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n,
          secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i))| ≤
      K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * (gridStep N) ^ 2 := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hEven, hOdd⟩ := secondOrder_err_split hm hγ hn2 hnN hK_cont hv_cont
  have herr : |(∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n, secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i)| ≤
      K_plus * (M₂ * (gridStep N) ^ 2) *
        ∫ s in (0 : ℝ)..gridNode N n, (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) := by
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨q, hq, heq⟩ := hEven hn_even; rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
        abs_integral_kernel_interp_err_le (m := m) hm hγ hN (by omega) le_rfl
          (by have := Finset.mem_range.mp hj; omega) hnN hK_cont hK_nonneg hK_hi
          hv_cont hv_deriv hv'_deriv hv''_le).trans_eq ?_)
      rw [← Finset.mul_sum]; congr 1
      exact (integral_grid_even_split hq fun _ _ ↦
        intervalIntegrable_sub_rpow_mul_rpow_local hγ hp _ _).symm
    · obtain ⟨q, hq, _, heq⟩ := hOdd hn_odd; rw [heq]
      have h01 := abs_integral_kernel_interp_err_le (m := m) hm hγ hN (k := 0) (l := 1)
        le_rfl (by omega) hn1 hnN hK_cont hK_nonneg hK_hi hv_cont hv_deriv hv'_deriv hv''_le
      rw [gridNode_zero] at h01
      have hrest : |∑ j ∈ Finset.range q,
            ∫ s in gridNode N (2 * j + 1)..gridNode N (2 * j + 3),
              K (gridNode N n) s * s ^ ((γ + 1) / m) * (v s - linInterp v N (2 * j + 1) s)| ≤
          K_plus * (M₂ * (gridStep N) ^ 2) *
            ∑ j ∈ Finset.range q, ∫ s in gridNode N (2 * j + 1)..gridNode N (2 * j + 3),
              (gridNode N n - s) ^ γ * s ^ ((γ + 1) / m) := by
        rw [Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦
          abs_integral_kernel_interp_err_le (m := m) hm hγ hN (by omega) le_rfl
            (by have := Finset.mem_range.mp hj; omega) hnN hK_cont hK_nonneg hK_hi
            hv_cont hv_deriv hv'_deriv hv''_le)
      refine (abs_add_le _ _).trans ((add_le_add h01 hrest).trans_eq ?_); rw [← mul_add]; congr 1
      exact (integral_grid_odd_split hq (intervalIntegrable_sub_rpow_mul_rpow_local hγ hp _ _)
        (intervalIntegrable_sub_rpow_mul_rpow_local hγ hp _ _)
        fun _ _ ↦ intervalIntegrable_sub_rpow_mul_rpow_local hγ hp _ _).symm
  exact (peeledTruncation_scale_beta hm hγ (gridNode_pos hN hn1) herr).trans_eq (by ring)

/-- $O(h^2)$ truncation bound for `secondOrderWeight` with Beta factor
$\beta(\gamma + 1, (\gamma + 1)/m)$. -/
theorem secondOrder_truncation_le {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ}
    {m γ K_plus M₂ : ℝ} {N n : ℕ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hN : 1 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 1, |v'' s| ≤ M₂) :
    |(gridNode N n) ^ (-((m + 1) * ((γ + 1) / m))) *
      ((∫ s in (0 : ℝ)..gridNode N n, K (gridNode N n) s * s ^ ((γ + 1) / m) * v s) -
        ∑ i ∈ Finset.range n,
          secondOrderWeight K m γ N n i (gridStep N) * v (gridNode N i))| ≤
      K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) * (gridStep N) ^ 2 :=
  (secondOrder_truncation_tight_le hm hγ hN hn2 hnN hK_cont hK_nonneg hK_hi hv_cont hv_deriv
    hv'_deriv hv''_le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (beta_add_one_right_le (a := γ + 1) (b := (γ + 1) / m) (by linarith) (by positivity))
      (mul_nonneg (K_plus_nonneg_of_bounds hK_nonneg hK_hi)
        ((abs_nonneg _).trans (hv''_le (1 / 2) ⟨by norm_num, by norm_num⟩)))) (sq_nonneg _))

end SecondOrderScheme

end Papers.arxiv_2106_05138
