module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Galanos, "Genericity of a result in
   Nevanlinna Theory", arXiv:2111.11990, https://arxiv.org/abs/2111.11990. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11990.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Explicit Disk Algebra Function Whose Derivative Lies Outside $N^+$

This module constructs an explicit function $f \in A(\mathbb{D})$ whose complex derivative $f'$
does not belong to the Nevanlinna class $N^+$, proving unconditionally under standard Lean axioms
that the Bloch--Nevanlinna property fails on the disk algebra $A(\mathbb{D})$ and supplying the
nonemptiness witness required for the genericity theorem.

Specifically, we define the lacunary power series
$$f(z) = \sum_{k=0}^{\infty} 10^{-(k+1)} z^{100^{k+1}}$$
as the uniform limit of its partial sums in `Complex.DiskAlgebra`, verify term-by-term
differentiation on $B(0, 1)$, and establish the uniform radial lower bound
$$|f'(r_n e^{i\theta})| \ge \frac{10^{n+1}}{6} \quad \text{for }
  r_n = 1 - \frac{1}{2 \cdot 100^{n+1}}$$
for all $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, which forces
$\sup_{0 < r < 1} T(f')(r) = +\infty$.

## Main declarations

* `Papers.«arxiv-2111.11990».lacunaryPartialSum`,
  `Papers.«arxiv-2111.11990».lacunaryPartialSum_def`,
  `Papers.«arxiv-2111.11990».cauchySeq_lacunaryPartialSum`: partial sums of the lacunary series in
  $A(\mathbb{D})$ and proof that they form a Cauchy sequence.
* `Papers.«arxiv-2111.11990».lacunaryDiskFun`,
  `Papers.«arxiv-2111.11990».tendsto_lacunaryPartialSum`,
  `Papers.«arxiv-2111.11990».lacunaryDiskFun_apply`: limit function $f \in A(\mathbb{D})$, norm
  convergence of the partial sums, and pointwise series representation on $\overline{B(0, 1)}$.
* `Papers.«arxiv-2111.11990».diskDeriv_lacunaryDiskFun`: term-by-term differentiation formula
  $f'(z) = \sum_{k=0}^{\infty} 10^{k+1} z^{100^{k+1}-1}$ on $B(0, 1)$.
* `Papers.«arxiv-2111.11990».norm_diskDeriv_lacunaryDiskFun_ge`: uniform lower bound
  $\frac{10^{n+1}}{6} \le \|f'(r_n e^{i\theta})\|$ along $r_n = 1 - (2 \cdot 100^{n+1})^{-1}$.
* `Papers.«arxiv-2111.11990».not_inNevanlinnaClass_diskDeriv_lacunaryDiskFun`,
  `Papers.«arxiv-2111.11990».exists_diskAlgebra_deriv_not_inNevanlinnaClass`: proof that
  $f' \notin N^+$ and existence of $f \in A(\mathbb{D})$ with $f' \notin N^+$.

## Source correspondence

* `arXiv:2111.11990v2`, Abstract and Section 3 opening: existence of $f \in A(\mathbb{D})$ with
  $f' \notin N^+$, proved unconditionally via a lacunary power series (`lacunaryDiskFun`,
  `not_inNevanlinnaClass_diskDeriv_lacunaryDiskFun`,
  `exists_diskAlgebra_deriv_not_inNevanlinnaClass`).
-/

@[expose] public section

open Filter Metric Real
open scoped Topology

namespace Papers.arxiv_2111_11990

section LacunarySeries

/-- Partial sums $\sum_{k=0}^{N-1} 10^{-(k+1)} z^{100^{k+1}}$ in `Complex.DiskAlgebra`. -/
noncomputable def lacunaryPartialSum (N : ℕ) : Complex.DiskAlgebra :=
  ∑ k ∈ Finset.range N,
    (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) • Complex.diskCoord ^ (100 ^ (k + 1))

/-- Definitional formula for `lacunaryPartialSum`. -/
lemma lacunaryPartialSum_def (N : ℕ) :
    lacunaryPartialSum N =
      ∑ k ∈ Finset.range N,
        (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) • Complex.diskCoord ^ (100 ^ (k + 1)) :=
  rfl

private lemma norm_lacunaryTerm_le (k : ℕ) :
    ‖(((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) • Complex.diskCoord ^ (100 ^ (k + 1))‖ ≤
      (10 : ℝ)⁻¹ ^ (k + 1) := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpow : ‖Complex.diskCoord ^ (100 ^ (k + 1))‖ ≤ 1 := by
    have hpos : 0 < 100 ^ (k + 1) := pow_pos (by decide) (k + 1)
    calc ‖Complex.diskCoord ^ (100 ^ (k + 1))‖
      _ ≤ ‖Complex.diskCoord‖ ^ (100 ^ (k + 1)) := norm_pow_le' _ hpos
      _ = 1 ^ (100 ^ (k + 1)) := by rw [Complex.norm_diskCoord]
      _ = 1 := one_pow _
  calc (10 : ℝ)⁻¹ ^ (k + 1) * ‖Complex.diskCoord ^ (100 ^ (k + 1))‖
    _ ≤ (10 : ℝ)⁻¹ ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (10 : ℝ)⁻¹ ^ (k + 1) := mul_one _

/-- The partial sums `lacunaryPartialSum` form a Cauchy sequence in `Complex.DiskAlgebra`. -/
theorem cauchySeq_lacunaryPartialSum : CauchySeq lacunaryPartialSum := by
  refine cauchySeq_of_le_geometric (10 : ℝ)⁻¹ (10 : ℝ)⁻¹ (by norm_num) fun n ↦ ?_
  rw [dist_eq_norm, lacunaryPartialSum_def (n + 1), Finset.sum_range_succ,
    ← lacunaryPartialSum_def n, sub_add_cancel_left, norm_neg]
  exact (norm_lacunaryTerm_le n).trans_eq (pow_succ' _ _)

/-- Explicit lacunary function $f(z) = \sum_{k=0}^{\infty} 10^{-(k+1)} z^{100^{k+1}}$ in
`Complex.DiskAlgebra`. -/
noncomputable def lacunaryDiskFun : Complex.DiskAlgebra :=
  Classical.choose (cauchySeq_tendsto_of_complete cauchySeq_lacunaryPartialSum)

/-- The partial sums `lacunaryPartialSum N` converge in norm to `lacunaryDiskFun` in
`Complex.DiskAlgebra`. -/
theorem tendsto_lacunaryPartialSum :
    Filter.Tendsto lacunaryPartialSum Filter.atTop (𝓝 lacunaryDiskFun) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete cauchySeq_lacunaryPartialSum)

private lemma lacunaryPartialSum_apply (N : ℕ) (z : Metric.closedBall (0 : ℂ) 1) :
    (lacunaryPartialSum N).1 z =
      ∑ k ∈ Finset.range N, (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * z.1 ^ (100 ^ (k + 1)) := by
  let ev : Complex.DiskAlgebra →ₐ[ℂ] ℂ :=
    WeakDual.CharacterSpace.toAlgHom (Complex.diskAlgebraEvalCharacter z)
  have hev : ∀ f : Complex.DiskAlgebra, ev f = f.1 z := fun _ ↦ rfl
  rw [← hev, lacunaryPartialSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [ev, Algebra.smul_def]

/-- Pointwise series representation of `lacunaryDiskFun` on `Metric.closedBall 0 1`. -/
theorem lacunaryDiskFun_apply (z : Metric.closedBall (0 : ℂ) 1) :
    lacunaryDiskFun.1 z =
      ∑' k : ℕ, (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * z.1 ^ (100 ^ (k + 1)) := by
  let term : ℕ → ℂ := fun k ↦ (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * z.1 ^ (100 ^ (k + 1))
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖term k‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (10 : ℝ)⁻¹ ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    dsimp only [term]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    calc (10 : ℝ)⁻¹ ^ (k + 1) * ‖z.1‖ ^ (100 ^ (k + 1))
      _ ≤ (10 : ℝ)⁻¹ ^ (k + 1) * 1 ^ (100 ^ (k + 1)) := by gcongr
      _ = (10 : ℝ)⁻¹ ^ (k + 1) := by rw [one_pow, mul_one]
  have htsum : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, term k) Filter.atTop
      (𝓝 (∑' k : ℕ, term k)) :=
    (Summable.of_norm hnorm_sum).hasSum.tendsto_sum_nat
  have hlim : Filter.Tendsto (fun N ↦ (lacunaryPartialSum N).1 z) Filter.atTop
      (𝓝 (lacunaryDiskFun.1 z)) :=
    (Complex.diskAlgebraEvalCharacter z).1.continuous.continuousAt.tendsto.comp
      tendsto_lacunaryPartialSum
  have hlim' : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, term k) Filter.atTop
      (𝓝 (lacunaryDiskFun.1 z)) :=
    hlim.congr fun N ↦ lacunaryPartialSum_apply N z
  exact tendsto_nhds_unique hlim' htsum

end LacunarySeries

section TermByTermDerivative

private lemma summable_lacunaryDeriv_norm {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun k : ℕ ↦ (10 : ℝ) ^ (k + 1) * R ^ (100 ^ (k + 1) - 1)) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ R ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (1 / 20 : ℝ) (by norm_num)
  have hRK : R ^ K ≤ 1 / 20 := by
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hR0 K)] at h
    exact h.le
  have hquad : ∀ k : ℕ, (k + 1) ^ 2 + 1 ≤ 100 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc (k + 1 + 1) ^ 2 + 1
        _ ≤ 4 * ((k + 1) ^ 2 + 1) := by nlinarith
        _ ≤ 4 * 100 ^ (k + 1) := by gcongr
        _ ≤ 100 * 100 ^ (k + 1) := by gcongr; norm_num
        _ = 100 ^ (k + 1 + 1) := by ring
  have htail : Summable (fun j : ℕ ↦
      (10 : ℝ) ^ (j + K + 1) * R ^ (100 ^ (j + K + 1) - 1)) := by
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + K + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun a b hab ↦ by omega)
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hgeom
    let k : ℕ := j + K
    have hexp : K * (k + 1) ≤ 100 ^ (k + 1) - 1 := by
      have h1 : K * (k + 1) ≤ (k + 1) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) ((Nat.le_add_left K j).trans (Nat.le_succ k))
      have h2 : (k + 1) ^ 2 ≤ 100 ^ (k + 1) - 1 := Nat.le_sub_of_add_le (hquad k)
      linarith [show (k + 1) * (k + 1) = (k + 1) ^ 2 by ring]
    have hpow : R ^ (100 ^ (k + 1) - 1) ≤ (1 / 20 : ℝ) ^ (k + 1) := by
      calc R ^ (100 ^ (k + 1) - 1)
        _ ≤ R ^ (K * (k + 1)) := pow_le_pow_of_le_one hR0 hR1.le hexp
        _ = (R ^ K) ^ (k + 1) := pow_mul R K (k + 1)
        _ ≤ (1 / 20 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (pow_nonneg hR0 K) hRK (k + 1)
    calc (10 : ℝ) ^ (k + 1) * R ^ (100 ^ (k + 1) - 1)
      _ ≤ (10 : ℝ) ^ (k + 1) * (1 / 20 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (10 * (1 / 20 : ℝ)) ^ (k + 1) := (mul_pow 10 (1 / 20) (k + 1)).symm
      _ = (1 / 2 : ℝ) ^ (k + 1) := by norm_num
  exact (summable_nat_add_iff K).mp htail

private lemma summable_lacunaryDeriv_term {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun k : ℕ ↦ (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z ^ (100 ^ (k + 1) - 1)) := by
  have hnorm : Summable (fun k : ℕ ↦
      ‖(((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z ^ (100 ^ (k + 1) - 1)‖) := by
    have hs := summable_lacunaryDeriv_norm (norm_nonneg z) (mem_ball_zero_iff.mp hz)
    refine hs.congr fun k ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Summable.of_norm hnorm

/-- Term-by-term differentiation of `lacunaryDiskFun` on `Metric.ball 0 1`. -/
theorem diskDeriv_lacunaryDiskFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskDeriv lacunaryDiskFun z =
      ∑' k : ℕ, (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z ^ (100 ^ (k + 1) - 1) := by
  let F : ℕ → ℂ → ℂ := fun N w ↦
    ∑ k ∈ Finset.range N, (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * w ^ (100 ^ (k + 1))
  have hhasDeriv : ∀ N : ℕ, ∀ w : ℂ, HasDerivAt (F N)
      (∑ k ∈ Finset.range N, (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * w ^ (100 ^ (k + 1) - 1)) w := by
    intro N w
    dsimp only [F]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow := (hasDerivAt_pow (100 ^ (k + 1)) w).const_mul (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ)
    have hcoeff : (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * ((100 ^ (k + 1) : ℕ) : ℂ) =
        (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      push_cast
      rw [← mul_pow]
      norm_num
    refine hpow.congr_deriv ?_
    calc (((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) *
          (((100 ^ (k + 1) : ℕ) : ℂ) * w ^ (100 ^ (k + 1) - 1))
      _ = ((((10 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * ((100 ^ (k + 1) : ℕ) : ℂ)) *
          w ^ (100 ^ (k + 1) - 1) := by ring
      _ = (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * w ^ (100 ^ (k + 1) - 1) := by rw [hcoeff]
  have hunif : TendstoUniformlyOn F (Complex.diskZeroExtend lacunaryDiskFun.1)
      Filter.atTop (Metric.ball (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp tendsto_lacunaryPartialSum ε hε] with N hN w hw
    have hwc : w ∈ Metric.closedBall (0 : ℂ) 1 := ball_subset_closedBall hw
    dsimp only [F]
    rw [Complex.diskZeroExtend_of_mem _ hwc, ← lacunaryPartialSum_apply N ⟨w, hwc⟩, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist ⟨w, hwc⟩).trans_lt hN
  have hderiv_lim := hunif.tendstoLocallyUniformlyOn.deriv
    (Filter.Eventually.of_forall fun N w _ ↦
      (hhasDeriv N w).differentiableAt.differentiableWithinAt)
    isOpen_ball
  have hlim_z : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z ^ (100 ^ (k + 1) - 1))
      Filter.atTop (𝓝 (diskDeriv lacunaryDiskFun z)) := by
    rw [diskDeriv_def]
    exact (hderiv_lim.tendsto_at hz).congr fun N ↦ (hhasDeriv N z).deriv
  exact tendsto_nhds_unique hlim_z (summable_lacunaryDeriv_term hz).hasSum.tendsto_sum_nat

end TermByTermDerivative

section RadialLowerBoundAndCounterexample

private lemma lacunary_r_mem_Ioo (n : ℕ) :
    (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hN : (100 : ℝ) ≤ (100 : ℝ) ^ (n + 1) :=
    le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have hinv_pos : 0 < (2 * (100 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have hinv_lt : (2 * (100 : ℝ) ^ (n + 1))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma lacunary_head_sum_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ k ∈ Finset.range n, (10 : ℝ) ^ (k + 1) * r ^ (100 ^ (k + 1) - 1) ≤
      (1 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) := by
  have hterm : ∀ k : ℕ, (10 : ℝ) ^ (k + 1) * r ^ (100 ^ (k + 1) - 1) ≤ (10 : ℝ) ^ (k + 1) :=
    fun k ↦ mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0 hr1)
  have hgeom : ∑ k ∈ Finset.range n, (10 : ℝ) ^ (k + 1) ≤ (1 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc (∑ k ∈ Finset.range n, (10 : ℝ) ^ (k + 1)) + (10 : ℝ) ^ (n + 1)
        _ ≤ (1 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) + (10 : ℝ) ^ (n + 1) := by gcongr
        _ = (1 / 9 : ℝ) * (10 : ℝ) ^ (n + 1 + 1) := by ring
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans hgeom

private lemma lacunary_main_term_ge (n : ℕ) :
    (1 / 2 : ℝ) * (10 : ℝ) ^ (n + 1) ≤
      (10 : ℝ) ^ (n + 1) * (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹) ^ (100 ^ (n + 1) - 1) := by
  set N : ℝ := (100 : ℝ) ^ (n + 1)
  have hN100 : (100 : ℝ) ≤ N := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have hN_ne : N ≠ 0 := by linarith
  have hr := lacunary_r_mem_Ioo n
  have hbern : (1 / 2 : ℝ) ≤ (1 - (2 * N)⁻¹) ^ (100 ^ (n + 1)) := by
    have hx : (-2 : ℝ) ≤ -(2 * N)⁻¹ := by
      have hle : (2 * N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have h1 := one_add_mul_le_pow hx (100 ^ (n + 1))
    have hcast : ((100 ^ (n + 1) : ℕ) : ℝ) = N := by push_cast; rfl
    have hrew : (1 : ℝ) + N * (-(2 * N)⁻¹) = 1 / 2 := by
      field_simp [hN_ne]
      ring
    have hrew2 : (1 : ℝ) + (-(2 * N)⁻¹) = 1 - (2 * N)⁻¹ := sub_eq_add_neg 1 _
    rw [hcast, hrew, hrew2] at h1
    exact h1
  have hpow : (1 - (2 * N)⁻¹) ^ (100 ^ (n + 1)) ≤ (1 - (2 * N)⁻¹) ^ (100 ^ (n + 1) - 1) :=
    pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.sub_le (100 ^ (n + 1)) 1)
  have hhalf : (1 / 2 : ℝ) ≤ (1 - (2 * N)⁻¹) ^ (100 ^ (n + 1) - 1) := hbern.trans hpow
  calc (1 / 2 : ℝ) * (10 : ℝ) ^ (n + 1)
    _ = (10 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) := mul_comm _ _
    _ ≤ (10 : ℝ) ^ (n + 1) * (1 - (2 * N)⁻¹) ^ (100 ^ (n + 1) - 1) :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)

private lemma lacunary_tail_term_le (n j : ℕ) :
    (10 : ℝ) ^ (n + 2 + j) * (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹) ^ (100 ^ (n + 2 + j) - 1) ≤
      2 * (10 : ℝ) ^ (n + 1) * (10 : ℝ)⁻¹ ^ (j + 1) := by
  set N : ℝ := (100 : ℝ) ^ (n + 1)
  set r : ℝ := 1 - (2 * N)⁻¹
  set M : ℕ := 100 ^ (n + 2 + j) - 1
  have hN100 : (100 : ℝ) ≤ N := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have hN_ne : N ≠ 0 := by linarith
  have h2N1_pos : 0 < 2 * N - 1 := by linarith
  have hr_pos : 0 < r := (lacunary_r_mem_Ioo n).1
  have hrinv_eq : r⁻¹ = 1 + (2 * N - 1)⁻¹ := by
    dsimp only [r]
    field_simp [hN_ne, h2N1_pos.ne']
    ring
  have hbern : 1 + (M : ℝ) * (2 * N - 1)⁻¹ ≤ (r ^ M)⁻¹ := by
    have hx : (-2 : ℝ) ≤ (2 * N - 1)⁻¹ := by
      have hpos : 0 ≤ (2 * N - 1)⁻¹ := inv_nonneg.mpr h2N1_pos.le
      linarith
    have h1 := one_add_mul_le_pow hx M
    rwa [← hrinv_eq, inv_pow] at h1
  have hM_eq : (M : ℝ) = N * (100 : ℝ) ^ (j + 1) - 1 := by
    have h1 : 1 ≤ 100 ^ (n + 2 + j) := Nat.one_le_pow _ _ (by decide)
    have hM_cast : (M : ℝ) + 1 = (100 : ℝ) ^ (n + 2 + j) := by
      exact_mod_cast Nat.sub_add_cancel h1
    have hpow_eq : (100 : ℝ) ^ (n + 2 + j) = N * (100 : ℝ) ^ (j + 1) := by
      dsimp only [N]
      rw [← pow_add]
      ring_nf
    linarith
  have hlower : (100 : ℝ) ^ (j + 1) / 2 ≤ 1 + (M : ℝ) * (2 * N - 1)⁻¹ := by
    have hrew : 1 + (M : ℝ) * (2 * N - 1)⁻¹ = (2 * N - 1 + (M : ℝ)) / (2 * N - 1) := by
      field_simp [h2N1_pos.ne']
    rw [hrew, div_le_div_iff₀ (by norm_num) h2N1_pos, hM_eq]
    have h100j : (0 : ℝ) ≤ (100 : ℝ) ^ (j + 1) := by positivity
    nlinarith
  have hrM_le : r ^ M ≤ 2 / (100 : ℝ) ^ (j + 1) := by
    have hpos : (0 : ℝ) < (100 : ℝ) ^ (j + 1) / 2 := by positivity
    have hinv := inv_anti₀ hpos (hlower.trans hbern)
    rw [inv_inv] at hinv
    calc r ^ M
      _ ≤ ((100 : ℝ) ^ (j + 1) / 2)⁻¹ := hinv
      _ = 2 / (100 : ℝ) ^ (j + 1) := by ring
  calc (10 : ℝ) ^ (n + 2 + j) * r ^ M
    _ ≤ (10 : ℝ) ^ (n + 2 + j) * (2 / (100 : ℝ) ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left hrM_le (by positivity)
    _ = 2 * (10 : ℝ) ^ (n + 1) * (10 : ℝ)⁻¹ ^ (j + 1) := by
      have h100 : (100 : ℝ) ^ (j + 1) = (10 : ℝ) ^ (j + 1) * (10 : ℝ) ^ (j + 1) := by
        rw [← mul_pow]
        norm_num
      have h10 : (10 : ℝ) ^ (n + 2 + j) = (10 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (j + 1) := by
        rw [← pow_add]
        ring_nf
      rw [h100, h10]
      field_simp
      rw [← mul_pow]
      norm_num

private lemma lacunary_tail_sum_le (n : ℕ)
    (ha : Summable (fun k : ℕ ↦
      (10 : ℝ) ^ (k + 1) * (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹) ^ (100 ^ (k + 1) - 1))) :
    ∑' j : ℕ, (10 : ℝ) ^ (n + 2 + j) *
        (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹) ^ (100 ^ (n + 2 + j) - 1) ≤
      (2 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) := by
  have ha_shift : Summable (fun j : ℕ ↦
      (10 : ℝ) ^ (n + 2 + j) *
        (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹) ^ (100 ^ (n + 2 + j) - 1)) := by
    have hs := (summable_nat_add_iff (n + 1)).mpr ha
    refine hs.congr fun j ↦ ?_
    have hidx : j + (n + 1) + 1 = n + 2 + j := by ring
    rw [hidx]
  have hgeom_j : Summable (fun j : ℕ ↦ (10 : ℝ)⁻¹ ^ (j + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hrhs_sum : Summable (fun j : ℕ ↦ 2 * (10 : ℝ) ^ (n + 1) * (10 : ℝ)⁻¹ ^ (j + 1)) :=
    hgeom_j.mul_left (2 * (10 : ℝ) ^ (n + 1))
  have htsum_le := ha_shift.tsum_le_tsum (lacunary_tail_term_le n) hrhs_sum
  have htsum_geom : (∑' j : ℕ, (10 : ℝ)⁻¹ ^ (j + 1)) = 1 / 9 := by
    have h1 : (fun j : ℕ ↦ (10 : ℝ)⁻¹ ^ (j + 1)) = fun j : ℕ ↦ (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ j :=
      funext fun j ↦ pow_succ' (10 : ℝ)⁻¹ j
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc ∑' j : ℕ, (10 : ℝ) ^ (n + 2 + j) *
        (1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹) ^ (100 ^ (n + 2 + j) - 1)
    _ ≤ ∑' j : ℕ, 2 * (10 : ℝ) ^ (n + 1) * (10 : ℝ)⁻¹ ^ (j + 1) := htsum_le
    _ = 2 * (10 : ℝ) ^ (n + 1) * ∑' j : ℕ, (10 : ℝ)⁻¹ ^ (j + 1) := tsum_mul_left
    _ = (2 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) := by rw [htsum_geom]; ring

/-- Uniform radial lower bound for the derivative of `lacunaryDiskFun` on circles of radius
$r_n = 1 - (2 \cdot 100^{n+1})^{-1}$. -/
theorem norm_diskDeriv_lacunaryDiskFun_ge (n : ℕ) (θ : ℝ) :
    (10 : ℝ) ^ (n + 1) / 6 ≤
      ‖diskDeriv lacunaryDiskFun
        (((1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  set r : ℝ := 1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr := lacunary_r_mem_Ioo n
  have hznorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hznorm]
    exact hr.2
  let a : ℕ → ℂ := fun k ↦ (((10 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z ^ (100 ^ (k + 1) - 1)
  have ha : Summable a := summable_lacunaryDeriv_term hz_ball
  have ha_norm : ∀ k : ℕ, ‖a k‖ = (10 : ℝ) ^ (k + 1) * r ^ (100 ^ (k + 1) - 1) := by
    intro k
    dsimp only [a]
    rw [norm_mul, norm_pow, hznorm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsplit1 : (∑' k : ℕ, a k) = (∑ k ∈ Finset.range n, a k) + ∑' m : ℕ, a (m + n) :=
    (ha.sum_add_tsum_nat_add n).symm
  have hsplit2 : (∑' m : ℕ, a (m + n)) = a n + ∑' j : ℕ, a (n + 2 + j - 1) := by
    have h0 := ((summable_nat_add_iff n).mpr ha).tsum_eq_zero_add
    have hidx : (fun j : ℕ ↦ a (j + 1 + n)) = fun j : ℕ ↦ a (n + 2 + j - 1) := by
      ext j
      congr 1
      omega
    simpa [zero_add, hidx] using h0
  have hderiv_eq : diskDeriv lacunaryDiskFun z =
      (∑ k ∈ Finset.range n, a k) + (a n + ∑' j : ℕ, a (n + 2 + j - 1)) := by
    rw [diskDeriv_lacunaryDiskFun hz_ball, hsplit1, hsplit2]
  have ha_eq : a n =
      diskDeriv lacunaryDiskFun z -
        ((∑ k ∈ Finset.range n, a k) + ∑' j : ℕ, a (n + 2 + j - 1)) := by
    rw [hderiv_eq]
    ring
  have ha_tail_sum : Summable (fun j : ℕ ↦ ‖a (n + 2 + j - 1)‖) := by
    have hs := (summable_nat_add_iff (n + 1)).mpr ha.norm
    refine hs.congr fun j ↦ ?_
    congr 2
    omega
  have htri : ‖a n‖ ≤ ‖diskDeriv lacunaryDiskFun z‖ +
      (∑ k ∈ Finset.range n, ‖a k‖) + ∑' j : ℕ, ‖a (n + 2 + j - 1)‖ := by
    calc ‖a n‖
      _ = ‖diskDeriv lacunaryDiskFun z -
            ((∑ k ∈ Finset.range n, a k) + ∑' j : ℕ, a (n + 2 + j - 1))‖ := by rw [ha_eq]
      _ ≤ ‖diskDeriv lacunaryDiskFun z‖ +
            ‖(∑ k ∈ Finset.range n, a k) + ∑' j : ℕ, a (n + 2 + j - 1)‖ := norm_sub_le _ _
      _ ≤ ‖diskDeriv lacunaryDiskFun z‖ +
            (‖∑ k ∈ Finset.range n, a k‖ + ‖∑' j : ℕ, a (n + 2 + j - 1)‖) := by
        gcongr
        exact norm_add_le _ _
      _ ≤ ‖diskDeriv lacunaryDiskFun z‖ +
            ((∑ k ∈ Finset.range n, ‖a k‖) + ∑' j : ℕ, ‖a (n + 2 + j - 1)‖) := by
        gcongr
        · exact norm_sum_le _ _
        · exact norm_tsum_le_tsum_norm ha_tail_sum
      _ = ‖diskDeriv lacunaryDiskFun z‖ +
            (∑ k ∈ Finset.range n, ‖a k‖) + ∑' j : ℕ, ‖a (n + 2 + j - 1)‖ := by ring
  have hmain : (1 / 2 : ℝ) * (10 : ℝ) ^ (n + 1) ≤ ‖a n‖ := by
    rw [ha_norm n]
    exact lacunary_main_term_ge n
  have hhead : (∑ k ∈ Finset.range n, ‖a k‖) ≤ (1 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) := by
    simp_rw [ha_norm]
    exact lacunary_head_sum_le n hr.1.le hr.2.le
  have htail : (∑' j : ℕ, ‖a (n + 2 + j - 1)‖) ≤ (2 / 9 : ℝ) * (10 : ℝ) ^ (n + 1) := by
    have heq : (fun j : ℕ ↦ ‖a (n + 2 + j - 1)‖) =
        fun j : ℕ ↦ (10 : ℝ) ^ (n + 2 + j) * r ^ (100 ^ (n + 2 + j) - 1) := by
      ext j
      rw [ha_norm (n + 2 + j - 1)]
      have hidx : n + 2 + j - 1 + 1 = n + 2 + j := by omega
      rw [hidx]
    rw [heq]
    exact lacunary_tail_sum_le n (summable_lacunaryDeriv_norm hr.1.le hr.2)
  linarith

/-- The complex derivative of `lacunaryDiskFun` does not belong to the Nevanlinna class $N^+$. -/
theorem not_inNevanlinnaClass_diskDeriv_lacunaryDiskFun :
    ¬ InNevanlinnaClass (diskDeriv lacunaryDiskFun) := by
  intro hN
  rw [inNevanlinnaClass_iff] at hN
  obtain ⟨_, M, hM⟩ := hN
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (6 * max 1 (Real.exp M)) (by norm_num : (1 : ℝ) < 10)
  have h10n : (10 : ℝ) ^ n ≤ (10 : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  have hdiv_gt : max 1 (Real.exp M) < (10 : ℝ) ^ (n + 1) / 6 := by linarith
  have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ (n + 1) / 6 :=
    (le_max_left 1 (Real.exp M)).trans hdiv_gt.le
  have hexp_lt : Real.exp M < (10 : ℝ) ^ (n + 1) / 6 :=
    (le_max_right 1 (Real.exp M)).trans_lt hdiv_gt
  have hM_lt : M < logPlus ((10 : ℝ) ^ (n + 1) / 6) := by
    rw [logPlus_eq_log h1_le, ← Real.log_exp M]
    exact Real.log_lt_log (Real.exp_pos M) hexp_lt
  set r : ℝ := 1 - (2 * (100 : ℝ) ^ (n + 1))⁻¹
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := lacunary_r_mem_Ioo n
  have hint := intervalIntegrable_logPlus_norm_diskDeriv 0 (2 * Real.pi) lacunaryDiskFun hr
  have hmono :
      (∫ _ in (0 : ℝ)..2 * Real.pi, logPlus ((10 : ℝ) ^ (n + 1) / 6)) ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          logPlus ‖diskDeriv lacunaryDiskFun ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      intervalIntegrable_const hint fun θ _ ↦ ?_
    exact logPlus_le_logPlus (norm_diskDeriv_lacunaryDiskFun_ge n θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hchar_ge : logPlus ((10 : ℝ) ^ (n + 1) / 6) ≤
      nevanlinnaChar (diskDeriv lacunaryDiskFun) r := by
    rw [nevanlinnaChar_def]
    calc logPlus ((10 : ℝ) ^ (n + 1) / 6)
      _ = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * logPlus ((10 : ℝ) ^ (n + 1) / 6)) := by
        rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            logPlus ‖diskDeriv lacunaryDiskFun ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
        gcongr
  linarith [hM r hr]

/-- There exists $f \in A(\mathbb{D})$ whose derivative does not belong to $N^+$. -/
theorem exists_diskAlgebra_deriv_not_inNevanlinnaClass :
    ∃ f : Complex.DiskAlgebra, ¬ InNevanlinnaClass (diskDeriv f) :=
  ⟨lacunaryDiskFun, not_inNevanlinnaClass_diskDeriv_lacunaryDiskFun⟩

end RadialLowerBoundAndCounterexample

end Papers.arxiv_2111_11990
