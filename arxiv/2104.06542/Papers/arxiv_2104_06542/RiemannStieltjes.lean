module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.CameronMartinAlgebra

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dyadic Riemann--Stieltjes Integral `∫_0^t g(s) dx(s)` for Bounded-Variation Kernels

This module constructs the Riemann--Stieltjes integral `∫_0^t g(s) dx(s)` (`rsIntegral0`) for
bounded-variation kernels `g : ℝ → ℝ` and continuous paths `x ∈ C_{a,b}[0, T]` (`x(0) = 0`),
supporting Section 2 (`\label{sec:GP}`, `main.tex` lines 427--430) of Jae Gil Choi,
*Cameron--Storvick theorem associated with Gaussian paths on function space*
(`arXiv:2104.06542v2`):

* Uniform Cauchy convergence of dyadic Riemann--Stieltjes sums via Abel summation by parts;
* Linearity in `x` and `g`, exact evaluation `∫_0^t 1 dx(s) = x(t)`, and exact evaluation
  `∫_0^t g(s) du(s) = ∫_0^t g(s) Du(s) b'(s) ds` on Cameron--Martin paths `u ∈ C'_{a,b}[0, T]`;
* Sample-path continuity `t ↦ ∫_0^t g(s) dx(s)` for **every** `x ∈ C_{a,b}[0, T]` via uniform
  dyadic piecewise-linear Cameron--Martin approximation (`main.tex` line 428).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 2 (lines 427--430).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PathSpace

variable {P : GBMPParams}

/-- Clamped real extension of a path `x ∈ C_{a,b}[0, T]`, constant on `(-∞, 0]` and `[T, ∞)`. -/
noncomputable def extendReal (x : PathSpace P) (s : ℝ) : ℝ :=
  x.1 (projIcc 0 P.T P.hT.le s)

theorem extendReal_def (x : PathSpace P) (s : ℝ) :
    x.extendReal s = x.1 (projIcc 0 P.T P.hT.le s) := by
  rfl

theorem measurable_extendReal (s : ℝ) : Measurable (fun x : PathSpace P ↦ x.extendReal s) := by
  simpa only [extendReal, ← eval_apply] using measurable_eval (projIcc 0 P.T P.hT.le s)

@[simp, grind =]
theorem extendReal_coe (x : PathSpace P) (t : P.TimeInterval) :
    x.extendReal t.1 = eval t x := by
  rw [extendReal, projIcc_of_mem P.hT.le t.2, eval_apply]

theorem extendReal_of_le_zero (x : PathSpace P) {s : ℝ} (hs : s ≤ 0) :
    x.extendReal s = 0 := by
  have hp : projIcc 0 P.T P.hT.le s = P.zeroTime := by
    ext; simp [projIcc_of_le_left P.hT.le hs]
  simp [extendReal, hp, x.map_zero']

theorem continuous_extendReal (x : PathSpace P) : Continuous x.extendReal :=
  x.toContinuousMap.continuous.comp continuous_projIcc

private theorem abs_projIcc_sub_projIcc_le (a b : ℝ) (hab : a ≤ b) (s₁ s₂ : ℝ) :
    |(projIcc a b hab s₁ : ℝ) - (projIcc a b hab s₂ : ℝ)| ≤ |s₁ - s₂| := by
  rcases le_total s₁ a with h1a | ha1 <;> rcases le_total s₂ a with h2a | ha2
  · simp [projIcc_of_le_left hab h1a, projIcc_of_le_left hab h2a]
  · rcases le_total s₂ b with h2b | hb2
    · rw [projIcc_of_le_left hab h1a, projIcc_of_mem hab ⟨ha2, h2b⟩,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [projIcc_of_le_left hab h1a, projIcc_of_right_le hab hb2,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rcases le_total s₁ b with h1b | hb1
    · rw [projIcc_of_mem hab ⟨ha1, h1b⟩, projIcc_of_le_left hab h2a,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [projIcc_of_right_le hab hb1, projIcc_of_le_left hab h2a,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rcases le_total s₁ b with h1b | hb1 <;> rcases le_total s₂ b with h2b | hb2
    · simp [projIcc_of_mem hab ⟨ha1, h1b⟩, projIcc_of_mem hab ⟨ha2, h2b⟩]
    · rw [projIcc_of_mem hab ⟨ha1, h1b⟩, projIcc_of_right_le hab hb2,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [projIcc_of_right_le hab hb1, projIcc_of_mem hab ⟨ha2, h2b⟩,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [projIcc_of_right_le hab hb1, projIcc_of_right_le hab hb2]

theorem uniformContinuous_extendReal (x : PathSpace P) : UniformContinuous x.extendReal := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have huc := isCompact_univ.uniformContinuousOn_of_continuous x.1.continuous.continuousOn
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ, fun s₁ s₂ hs ↦ ?_⟩
  have hp_dist : dist (projIcc 0 P.T P.hT.le s₁) (projIcc 0 P.T P.hT.le s₂) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    rw [Real.dist_eq] at hs
    exact (abs_projIcc_sub_projIcc_le 0 P.T P.hT.le s₁ s₂).trans_lt hs
  exact hδ_bound _ (mem_univ _) _ (mem_univ _) hp_dist

end PathSpace

namespace GBMPParams

variable (P : GBMPParams)

/-- Uniform dyadic subdivision point `(j / 2^n) * t` of `[0, t]`. -/
noncomputable def dyadicSubdiv (t : ℝ) (n j : ℕ) : ℝ :=
  ((j : ℝ) / (2 : ℝ) ^ n) * t

theorem dyadicSubdiv_def (t : ℝ) (n j : ℕ) :
    dyadicSubdiv t n j = ((j : ℝ) / (2 : ℝ) ^ n) * t := by
  rfl

private theorem dyadicSubdiv_zero (t : ℝ) (n : ℕ) : dyadicSubdiv t n 0 = 0 := by
  simp [dyadicSubdiv]

private theorem dyadicSubdiv_two_pow (t : ℝ) (n : ℕ) : dyadicSubdiv t n (2 ^ n) = t := by
  simp [dyadicSubdiv, ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n)]

private theorem dyadicSubdiv_mono {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    dyadicSubdiv t n j₁ ≤ dyadicSubdiv t n j₂ := by
  simp only [dyadicSubdiv]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ht

private theorem dyadicSubdiv_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 P.T) (n : ℕ) {j : ℕ}
    (hj : j ≤ 2 ^ n) : dyadicSubdiv t n j ∈ Icc 0 P.T := by
  have ht0 : 0 ≤ t := ht.1
  refine ⟨by simp only [dyadicSubdiv]; positivity, ?_⟩
  calc dyadicSubdiv t n j ≤ dyadicSubdiv t n (2 ^ n) := dyadicSubdiv_mono ht.1 n hj
    _ = t := dyadicSubdiv_two_pow t n
    _ ≤ P.T := ht.2

private theorem dyadicSubdiv_shift (t : ℝ) (n d j : ℕ) :
    dyadicSubdiv t (n + d) (j * 2 ^ d) = dyadicSubdiv t n j := by
  simp only [dyadicSubdiv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

private theorem sum_range_mul (f : ℕ → ℝ) (M D : ℕ) :
    (∑ r ∈ Finset.range (M * D), f r) =
      ∑ j ∈ Finset.range M, ∑ q ∈ Finset.range D, f (j * D + q) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `n`-th dyadic Riemann--Stieltjes sum `∑_{j=0}^{2^n - 1} g(t_j) (x(t_{j+1}) - x(t_j))` on
`[0, t]`. -/
noncomputable def rsSum (g : ℝ → ℝ) (x : PathSpace P) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n),
    g (dyadicSubdiv t n j) *
      (x.extendReal (dyadicSubdiv t n (j + 1)) - x.extendReal (dyadicSubdiv t n j))

theorem rsSum_def (g : ℝ → ℝ) (x : PathSpace P) (t : ℝ) (n : ℕ) :
    P.rsSum g x t n =
      ∑ j ∈ Finset.range (2 ^ n),
        g (dyadicSubdiv t n j) *
          (x.extendReal (dyadicSubdiv t n (j + 1)) - x.extendReal (dyadicSubdiv t n j)) := by
  rfl

private theorem abel_sum_range (a b : ℕ → ℝ) (K : ℕ) :
    (∑ q ∈ Finset.range K, a q * (b (q + 1) - b q)) =
      a K * b K - a 0 * b 0 - ∑ q ∈ Finset.range K, (a (q + 1) - a q) * b (q + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem variation_monotone_sum_le {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    {N : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Iic N)) (hus : ∀ i ≤ N, u i ∈ Icc 0 P.T) :
    (∑ i ∈ Finset.range N, |g (u (i + 1)) - g (u i)|) ≤
      (eVariationOn g (Icc 0 P.T)).toReal := by
  have h1 := eVariationOn.sum_le_of_monotoneOn_Iic (f := g) hu hus
  have h2 := ENNReal.toReal_mono hg h1
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at h2
  refine (le_of_eq ?_).trans h2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm]

private theorem rsSum_sub_rsSum_le {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (x : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) {n d : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ s₁ s₂ : ℝ, |s₁ - s₂| ≤ P.T / (2 : ℝ) ^ n → |x.extendReal s₁ - x.extendReal s₂| ≤ η) :
    |P.rsSum g x t (n + d) - P.rsSum g x t n| ≤
      2 * (eVariationOn g (Icc 0 P.T)).toReal * η := by
  let D := 2 ^ d
  have hsplit_sum : P.rsSum g x t (n + d) =
      ∑ j ∈ Finset.range (2 ^ n), ∑ q ∈ Finset.range D,
        g (dyadicSubdiv t (n + d) (j * D + q)) *
          (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
            x.extendReal (dyadicSubdiv t (n + d) (j * D + q))) := by
    unfold rsSum
    rw [pow_add, sum_range_mul]
  have hblock_n (j : ℕ) :
      g (dyadicSubdiv t n j) *
          (x.extendReal (dyadicSubdiv t n (j + 1)) - x.extendReal (dyadicSubdiv t n j)) =
        ∑ q ∈ Finset.range D,
          g (dyadicSubdiv t n j) *
            (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
              x.extendReal (dyadicSubdiv t (n + d) (j * D + q))) := by
    rw [← Finset.mul_sum]
    congr 1
    have htele := Finset.sum_range_sub
      (fun q ↦ x.extendReal (dyadicSubdiv t (n + d) (j * D + q))) D
    have h0 : dyadicSubdiv t (n + d) (j * D + 0) = dyadicSubdiv t n j := by
      simpa [D] using dyadicSubdiv_shift t n d j
    have h1 : dyadicSubdiv t (n + d) (j * D + D) = dyadicSubdiv t n (j + 1) := by
      have : j * D + D = (j + 1) * D := by ring
      rw [this]
      simpa [D] using dyadicSubdiv_shift t n d (j + 1)
    rw [h0, h1] at htele
    exact htele.symm
  have hdiff_blocks : P.rsSum g x t (n + d) - P.rsSum g x t n =
      ∑ j ∈ Finset.range (2 ^ n), ∑ q ∈ Finset.range D,
        (g (dyadicSubdiv t (n + d) (j * D + q)) - g (dyadicSubdiv t n j)) *
          (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
            x.extendReal (dyadicSubdiv t (n + d) (j * D + q))) := by
    rw [hsplit_sum, rsSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hblock_n j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hblock_bound (j : ℕ) (_ : j ∈ Finset.range (2 ^ n)) :
      |∑ q ∈ Finset.range D,
        (g (dyadicSubdiv t (n + d) (j * D + q)) - g (dyadicSubdiv t n j)) *
          (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
            x.extendReal (dyadicSubdiv t (n + d) (j * D + q)))| ≤
      (|g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)| +
        ∑ q ∈ Finset.range D,
          |g (dyadicSubdiv t (n + d) (j * D + q + 1)) -
            g (dyadicSubdiv t (n + d) (j * D + q))|) * η := by
    let a : ℕ → ℝ := fun q ↦ g (dyadicSubdiv t (n + d) (j * D + q)) - g (dyadicSubdiv t n j)
    let b : ℕ → ℝ := fun q ↦
      x.extendReal (dyadicSubdiv t (n + d) (j * D + q)) - x.extendReal (dyadicSubdiv t n j)
    have ha0 : a 0 = 0 := by
      have h0 : dyadicSubdiv t (n + d) (j * D) = dyadicSubdiv t n j := by
        simpa [D] using dyadicSubdiv_shift t n d j
      simp [a, h0]
    have hb0 : b 0 = 0 := by
      have h0 : dyadicSubdiv t (n + d) (j * D) = dyadicSubdiv t n j := by
        simpa [D] using dyadicSubdiv_shift t n d j
      simp [b, h0]
    have haD : a D = g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j) := by
      have h1 : dyadicSubdiv t (n + d) (j * D + D) = dyadicSubdiv t n (j + 1) := by
        have : j * D + D = (j + 1) * D := by ring
        rw [this]
        simpa [D] using dyadicSubdiv_shift t n d (j + 1)
      simp [a, h1]
    have hb_le (q : ℕ) (hq : q ≤ D) : |b q| ≤ η := by
      refine hosc _ _ ?_
      have hge : dyadicSubdiv t n j ≤ dyadicSubdiv t (n + d) (j * D + q) := by
        have h0 : dyadicSubdiv t n j = dyadicSubdiv t (n + d) (j * D) := by
          simpa [D] using (dyadicSubdiv_shift t n d j).symm
        rw [h0]
        exact dyadicSubdiv_mono ht.1 (n + d) (Nat.le_add_right _ _)
      have hle : dyadicSubdiv t (n + d) (j * D + q) ≤ dyadicSubdiv t n (j + 1) := by
        have h1 : dyadicSubdiv t n (j + 1) = dyadicSubdiv t (n + d) (j * D + D) := by
          have : (j + 1) * D = j * D + D := by ring
          rw [← this]
          simpa [D] using (dyadicSubdiv_shift t n d (j + 1)).symm
        rw [h1]
        exact dyadicSubdiv_mono ht.1 (n + d) (Nat.add_le_add_left hq _)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have hstep : dyadicSubdiv t n (j + 1) - dyadicSubdiv t n j ≤ P.T / (2 : ℝ) ^ n := by
        simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]
        have : ((j : ℝ) + 1) / (2 : ℝ) ^ n * t - (j : ℝ) / (2 : ℝ) ^ n * t =
            t / (2 : ℝ) ^ n := by ring
        rw [this]
        exact div_le_div_of_nonneg_right ht.2 (by positivity)
      linarith
    have hsum_id : (∑ q ∈ Finset.range D, a q * (b (q + 1) - b q)) =
        a D * b D - ∑ q ∈ Finset.range D, (a (q + 1) - a q) * b (q + 1) := by
      have hab := abel_sum_range a b D
      rw [ha0, hb0, zero_mul, sub_zero] at hab
      exact hab
    have hlhs : (∑ q ∈ Finset.range D,
        (g (dyadicSubdiv t (n + d) (j * D + q)) - g (dyadicSubdiv t n j)) *
          (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
            x.extendReal (dyadicSubdiv t (n + d) (j * D + q)))) =
        ∑ q ∈ Finset.range D, a q * (b (q + 1) - b q) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hidx : j * D + (q + 1) = j * D + q + 1 := by ring
      dsimp only [a, b]
      rw [hidx]
      ring
    rw [hlhs, hsum_id]
    calc |a D * b D - ∑ q ∈ Finset.range D, (a (q + 1) - a q) * b (q + 1)|
        ≤ |a D * b D| + |∑ q ∈ Finset.range D, (a (q + 1) - a q) * b (q + 1)| :=
          abs_sub _ _
      _ ≤ |a D| * |b D| + ∑ q ∈ Finset.range D, |(a (q + 1) - a q) * b (q + 1)| := by
          rw [abs_mul]
          exact add_le_add_right
            (Finset.abs_sum_le_sum_abs (fun q ↦ (a (q + 1) - a q) * b (q + 1)) (Finset.range D)) _
      _ ≤ |a D| * η + ∑ q ∈ Finset.range D, |a (q + 1) - a q| * η := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hb_le D le_rfl) (abs_nonneg _))
            (Finset.sum_le_sum fun q hq ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hb_le (q + 1) (Finset.mem_range.mp hq)) (abs_nonneg _)
      _ = (|g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)| +
            ∑ q ∈ Finset.range D,
              |g (dyadicSubdiv t (n + d) (j * D + q + 1)) -
                g (dyadicSubdiv t (n + d) (j * D + q))|) * η := by
          rw [haD, ← Finset.sum_mul, ← add_mul]
          congr 2
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hsub : a (q + 1) - a q =
              g (dyadicSubdiv t (n + d) (j * D + q + 1)) -
                g (dyadicSubdiv t (n + d) (j * D + q)) := by
            dsimp only [a]; ring
          rw [hsub]
  rw [hdiff_blocks]
  calc |∑ j ∈ Finset.range (2 ^ n), ∑ q ∈ Finset.range D,
          (g (dyadicSubdiv t (n + d) (j * D + q)) - g (dyadicSubdiv t n j)) *
            (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
              x.extendReal (dyadicSubdiv t (n + d) (j * D + q)))|
      ≤ ∑ j ∈ Finset.range (2 ^ n), |∑ q ∈ Finset.range D,
          (g (dyadicSubdiv t (n + d) (j * D + q)) - g (dyadicSubdiv t n j)) *
            (x.extendReal (dyadicSubdiv t (n + d) (j * D + q + 1)) -
              x.extendReal (dyadicSubdiv t (n + d) (j * D + q)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 ^ n),
          (|g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)| +
            ∑ q ∈ Finset.range D,
              |g (dyadicSubdiv t (n + d) (j * D + q + 1)) -
                g (dyadicSubdiv t (n + d) (j * D + q))|) * η :=
        Finset.sum_le_sum hblock_bound
    _ = ((∑ j ∈ Finset.range (2 ^ n), |g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)|) +
          ∑ r ∈ Finset.range (2 ^ (n + d)),
            |g (dyadicSubdiv t (n + d) (r + 1)) - g (dyadicSubdiv t (n + d) r)|) * η := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        congr 2
        rw [pow_add, sum_range_mul]
    _ ≤ ((eVariationOn g (Icc 0 P.T)).toReal + (eVariationOn g (Icc 0 P.T)).toReal) * η := by
        gcongr
        · exact variation_monotone_sum_le P hg
            (fun i _ j _ hij ↦ dyadicSubdiv_mono ht.1 n hij)
            (fun i hi ↦ dyadicSubdiv_mem_Icc P ht n hi)
        · exact variation_monotone_sum_le P hg
            (fun i _ j _ hij ↦ dyadicSubdiv_mono ht.1 (n + d) hij)
            (fun i hi ↦ dyadicSubdiv_mem_Icc P ht (n + d) hi)
    _ = 2 * (eVariationOn g (Icc 0 P.T)).toReal * η := by ring

/-- Cauchy convergence of dyadic Riemann--Stieltjes sums for bounded-variation `g` and
continuous `x ∈ C_{a,b}[0, T]`. -/
theorem cauchySeq_rsSum {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (x : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    CauchySeq (fun n ↦ P.rsSum g x t n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set V := (eVariationOn g (Icc 0 P.T)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let η := ε / (4 * V + 2)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp x.uniformContinuous_extendReal η hη
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hδ) P.T
  refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
  have hstep (k : ℕ) (hk : N + 1 ≤ k) : P.T / (2 : ℝ) ^ k < δ := by
    have hk_pow : P.T < (2 : ℝ) ^ k * δ := by
      have h1 : P.T ≤ (2 : ℝ) ^ N * δ := hN N le_rfl
      have h2 : (2 : ℝ) ^ N < (2 : ℝ) ^ k :=
        pow_lt_pow_right₀ one_lt_two (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hk)
      nlinarith
    exact (div_lt_iff₀ (pow_pos (by norm_num) k)).mpr (by linarith)
  have hosc (k : ℕ) (hk : N + 1 ≤ k) (s₁ s₂ : ℝ) (hs : |s₁ - s₂| ≤ P.T / (2 : ℝ) ^ k) :
      |x.extendReal s₁ - x.extendReal s₂| ≤ η := by
    have hdist : dist s₁ s₂ < δ := by
      rw [Real.dist_eq]; exact hs.trans_lt (hstep k hk)
    exact (hδ_uc hdist).le
  let M := max m n
  obtain ⟨dm, hdm⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
  obtain ⟨dn, hdn⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
  have h1 : |P.rsSum g x t M - P.rsSum g x t m| ≤ 2 * V * η := by
    dsimp only [M]; rw [hdm]; exact P.rsSum_sub_rsSum_le hg x ht hη.le (hosc m hm)
  have h2 : |P.rsSum g x t M - P.rsSum g x t n| ≤ 2 * V * η := by
    dsimp only [M]; rw [hdn]; exact P.rsSum_sub_rsSum_le hg x ht hη.le (hosc n hn)
  rw [Real.dist_eq]
  have htri : |P.rsSum g x t m - P.rsSum g x t n| ≤
      |P.rsSum g x t M - P.rsSum g x t m| + |P.rsSum g x t M - P.rsSum g x t n| := by
    have : P.rsSum g x t m - P.rsSum g x t n =
        (P.rsSum g x t M - P.rsSum g x t n) - (P.rsSum g x t M - P.rsSum g x t m) := by ring
    rw [this, add_comm]
    exact abs_sub _ _
  have hlt : 4 * V * η < ε := by
    dsimp only [η]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Riemann--Stieltjes integral `∫_0^t g(s) dx(s)` for bounded-variation `g` and continuous
`x ∈ C_{a,b}[0, T]`. -/
noncomputable def rsIntegral0 (g : ℝ → ℝ) (x : PathSpace P) (t : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ P.rsSum g x t n)

theorem rsIntegral0_def (g : ℝ → ℝ) (x : PathSpace P) (t : ℝ) :
    P.rsIntegral0 g x t = limUnder atTop (fun n ↦ P.rsSum g x t n) := by
  rfl

theorem tendsto_rsSum {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (x : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    Tendsto (fun n ↦ P.rsSum g x t n) atTop (𝓝 (P.rsIntegral0 g x t)) :=
  (P.cauchySeq_rsSum hg x ht).tendsto_limUnder

@[simp, grind =]
theorem rsIntegral0_zero_time (g : ℝ → ℝ) (x : PathSpace P) :
    P.rsIntegral0 g x 0 = 0 := by
  have h0 : (fun n ↦ P.rsSum g x 0 n) = fun _ ↦ 0 := by
    ext n; simp [rsSum, dyadicSubdiv]
  rw [rsIntegral0, h0, tendsto_const_nhds.limUnder_eq]

theorem rsIntegral0_one (x : PathSpace P) (t : P.TimeInterval) :
    P.rsIntegral0 (fun _ ↦ 1) x t.1 = PathSpace.eval t x := by
  have h1 : (fun n ↦ P.rsSum (fun _ ↦ 1) x t.1 n) = fun _ ↦ PathSpace.eval t x := by
    ext n
    simp only [rsSum, one_mul]
    rw [Finset.sum_range_sub (fun j ↦ x.extendReal (dyadicSubdiv t.1 n j)) (2 ^ n),
      dyadicSubdiv_two_pow, dyadicSubdiv_zero, x.extendReal_coe,
      x.extendReal_of_le_zero le_rfl, sub_zero]
  rw [rsIntegral0, h1, tendsto_const_nhds.limUnder_eq]

theorem rsIntegral0_add_path {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (x y : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.rsIntegral0 g (x + y) t = P.rsIntegral0 g x t + P.rsIntegral0 g y t := by
  have hsum : Tendsto (fun n ↦ P.rsSum g (x + y) t n) atTop
      (𝓝 (P.rsIntegral0 g x t + P.rsIntegral0 g y t)) := by
    have heq (n : ℕ) : P.rsSum g (x + y) t n = P.rsSum g x t n + P.rsSum g y t n := by
      have h1 : (x + y).1 = x.1 + y.1 := rfl
      simp only [rsSum, PathSpace.extendReal, h1, ContinuousMap.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq]
    exact (P.tendsto_rsSum hg x ht).add (P.tendsto_rsSum hg y ht)
  rw [rsIntegral0, hsum.limUnder_eq]

theorem rsIntegral0_smul_path {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (c : ℝ) (x : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.rsIntegral0 g (c • x) t = c * P.rsIntegral0 g x t := by
  have hsmul : Tendsto (fun n ↦ P.rsSum g (c • x) t n) atTop
      (𝓝 (c * P.rsIntegral0 g x t)) := by
    have heq (n : ℕ) : P.rsSum g (c • x) t n = c * P.rsSum g x t n := by
      have h1 : (c • x).1 = c • x.1 := rfl
      simp only [rsSum, PathSpace.extendReal, h1, ContinuousMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq]
    exact (P.tendsto_rsSum hg x ht).const_mul c
  rw [rsIntegral0, hsmul.limUnder_eq]

theorem rsIntegral0_sub_path {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (x y : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.rsIntegral0 g (x - y) t = P.rsIntegral0 g x t - P.rsIntegral0 g y t := by
  have hneg : x - y = x + (-1 : ℝ) • y := by ext s; simp [sub_eq_add_neg]
  rw [hneg, P.rsIntegral0_add_path hg x _ ht, P.rsIntegral0_smul_path hg (-1) y ht]
  ring

private theorem abs_rsIntegral0_le_of_sup_le {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 P.T))
    (y : PathSpace P) {t : ℝ} (ht : t ∈ Icc 0 P.T) {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ s : P.TimeInterval, |PathSpace.eval s y| ≤ B) :
    |P.rsIntegral0 g y t| ≤ 2 * (|g 0| + (eVariationOn g (Icc 0 P.T)).toReal) * B := by
  have hterm (n : ℕ) : |P.rsSum g y t n| ≤
      2 * (|g 0| + (eVariationOn g (Icc 0 P.T)).toReal) * B := by
    have hab := abel_sum_range (fun j ↦ g (dyadicSubdiv t n j))
      (fun j ↦ y.extendReal (dyadicSubdiv t n j)) (2 ^ n)
    have h0 : y.extendReal (dyadicSubdiv t n 0) = 0 := by
      rw [dyadicSubdiv_zero, y.extendReal_of_le_zero le_rfl]
    rw [h0, mul_zero, sub_zero, dyadicSubdiv_two_pow] at hab
    change |∑ j ∈ Finset.range (2 ^ n), _ * _| ≤ _
    rw [hab]
    have hg_bd {s : ℝ} (hs : s ∈ Icc 0 P.T) :
        |g s| ≤ |g 0| + (eVariationOn g (Icc 0 P.T)).toReal := by
      have h0_mem : (0 : ℝ) ∈ Icc 0 P.T := left_mem_Icc.mpr P.hT.le
      have hd : |g s - g 0| ≤ (eVariationOn g (Icc 0 P.T)).toReal := by
        simpa [Real.dist_eq] using hg.dist_le hs h0_mem
      linarith [abs_sub_abs_le_abs_sub (g s) (g 0)]
    have hy_bd (s : ℝ) : |y.extendReal s| ≤ B := by
      simpa [PathSpace.extendReal, ← PathSpace.eval_apply] using hy (projIcc 0 P.T P.hT.le s)
    calc |g t * y.extendReal t -
            ∑ j ∈ Finset.range (2 ^ n),
              (g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)) *
                y.extendReal (dyadicSubdiv t n (j + 1))|
        ≤ |g t * y.extendReal t| +
            |∑ j ∈ Finset.range (2 ^ n),
              (g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)) *
                y.extendReal (dyadicSubdiv t n (j + 1))| := abs_sub _ _
      _ ≤ |g t| * |y.extendReal t| +
            ∑ j ∈ Finset.range (2 ^ n),
              |(g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)) *
                y.extendReal (dyadicSubdiv t n (j + 1))| := by
          rw [abs_mul]
          exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
      _ ≤ (|g 0| + (eVariationOn g (Icc 0 P.T)).toReal) * B +
            ∑ j ∈ Finset.range (2 ^ n),
              |g (dyadicSubdiv t n (j + 1)) - g (dyadicSubdiv t n j)| * B := by
          refine add_le_add (mul_le_mul (hg_bd ht) (hy_bd t) (abs_nonneg _) (by positivity))
            (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hy_bd _) (abs_nonneg _)
      _ ≤ (|g 0| + (eVariationOn g (Icc 0 P.T)).toReal) * B +
            (eVariationOn g (Icc 0 P.T)).toReal * B := by
          rw [← Finset.sum_mul]
          gcongr
          exact P.variation_monotone_sum_le hg
            (fun i _ j _ hij ↦ dyadicSubdiv_mono ht.1 n hij)
            (fun i hi ↦ dyadicSubdiv_mem_Icc P ht n hi)
      _ ≤ 2 * (|g 0| + (eVariationOn g (Icc 0 P.T)).toReal) * B := by
          nlinarith [abs_nonneg (g 0), ENNReal.toReal_nonneg (a := eVariationOn g (Icc 0 P.T))]
  exact le_of_tendsto ((continuous_abs.tendsto _).comp (P.tendsto_rsSum hg y ht))
    (Eventually.of_forall hterm)

/-- On a Cameron--Martin path `u.toPath`, `∫_0^t g(s) du(s) = ∫_0^t g(s) Du(s) b'(s) ds` for
every piecewise-continuous bounded-variation kernel `g`. -/
theorem rsIntegral0_toPath {g : ℝ → ℝ} (hg : P.IsPiecewiseContBVOn g)
    (u : P.CameronMartinSpace) (t : P.TimeInterval) :
    P.rsIntegral0 g u.toPath t.1 = ∫ s in (0 : ℝ)..t.1, g s * u.derivOp s * P.bDeriv s := by
  by_cases ht0 : t.1 = 0
  · simp [ht0]
  have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  obtain ⟨M, hM0, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn hg
  obtain ⟨hbv, S, hcont⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg
  have hint_all : IntegrableOn (fun s ↦ u.derivOp s * P.bDeriv s) (Icc 0 P.T) volume :=
    P.integrableOn_mul_bDeriv_of_isMemL2ab u.isMemL2ab_derivOp
  let approx (n : ℕ) (s : ℝ) : ℝ :=
    let j := min (2 ^ n - 1) ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊
    g (dyadicSubdiv t.1 n j) * u.derivOp s * P.bDeriv s
  have hsplit (n : ℕ) : Ico (0 : ℝ) t.1 =
      ⋃ j ∈ Finset.range (2 ^ n), Ico (dyadicSubdiv t.1 n j) (dyadicSubdiv t.1 n (j + 1)) := by
    ext s
    simp only [mem_Ico, Finset.mem_range, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hs0, hst⟩
      let j := ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊
      have hj_lt : j < 2 ^ n := by
        rw [Nat.floor_lt (by positivity)]
        have h1 : s / t.1 < 1 := (div_lt_one ht_pos).mpr hst
        have h2 : (s / t.1) * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
          push_cast
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        exact h2
      refine ⟨j, hj_lt, ?_, ?_⟩
      · simp only [dyadicSubdiv]
        have hfl : (j : ℝ) ≤ (s / t.1) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
        calc ((j : ℝ) / (2 : ℝ) ^ n) * t.1
            ≤ (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by gcongr
          _ = s := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero),
                div_mul_cancel₀ _ ht_pos.ne']
      · simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]
        have hfl : (s / t.1) * (2 : ℝ) ^ n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        calc s = (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero),
                div_mul_cancel₀ _ ht_pos.ne']
          _ < (((j : ℝ) + 1) / (2 : ℝ) ^ n) * t.1 := by gcongr
    · rintro ⟨j, hj, hs1, hs2⟩
      refine ⟨le_trans (by simp only [dyadicSubdiv]; positivity) hs1, lt_of_lt_of_le hs2 ?_⟩
      calc dyadicSubdiv t.1 n (j + 1) ≤ dyadicSubdiv t.1 n (2 ^ n) :=
            dyadicSubdiv_mono t.2.1 n (Nat.succ_le_of_lt hj)
        _ = t.1 := dyadicSubdiv_two_pow t.1 n
  have hdisj (n : ℕ) : PairwiseDisjoint (Finset.range (2 ^ n))
      (fun j ↦ Ico (dyadicSubdiv t.1 n j) (dyadicSubdiv t.1 n (j + 1))) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.disjoint_left.mpr fun s hsi hsj ↦
        not_le.mpr (lt_of_lt_of_le hsi.2 (dyadicSubdiv_mono t.2.1 n (Nat.succ_le_of_lt hlt))) hsj.1
    · exact Set.disjoint_left.mpr fun s hsi hsj ↦
        not_le.mpr (lt_of_lt_of_le hsj.2 (dyadicSubdiv_mono t.2.1 n (Nat.succ_le_of_lt hlt))) hsi.1
  have hcongr_block (n j : ℕ) (hj : j ∈ Finset.range (2 ^ n)) :
      EqOn (approx n) (fun s ↦ g (dyadicSubdiv t.1 n j) * u.derivOp s * P.bDeriv s)
        (Ico (dyadicSubdiv t.1 n j) (dyadicSubdiv t.1 n (j + 1))) := by
    intro s hs
    have hs0 : 0 ≤ s :=
      le_trans (by simp only [dyadicSubdiv]; positivity) hs.1
    have hj_lt : j < 2 ^ n := Finset.mem_range.mp hj
    have hfl_ge : j ≤ ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have h1 := hs.1
      simp only [dyadicSubdiv] at h1
      exact (div_le_iff₀ (pow_pos (by norm_num) n)).mp ((le_div_iff₀ ht_pos).mpr h1)
    have hfl_lt : ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ < j + 1 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      have h1 : s < ((j : ℝ) + 1) / (2 : ℝ) ^ n * t.1 := by
        simpa [dyadicSubdiv, Nat.cast_add, Nat.cast_one] using hs.2
      exact (lt_div_iff₀ (pow_pos (by norm_num) n)).mp ((div_lt_iff₀ ht_pos).mpr h1)
    have hfl_eq : ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ = j := by omega
    have hmin_eq : min (2 ^ n - 1) ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ = j := by omega
    simp only [approx, hmin_eq]
  have hint_j (n j : ℕ) (hj : j ∈ Finset.range (2 ^ n)) :
      IntegrableOn
        (fun s ↦ g (dyadicSubdiv t.1 n j) * u.derivOp s * P.bDeriv s)
        (Ico (dyadicSubdiv t.1 n j) (dyadicSubdiv t.1 n (j + 1))) volume := by
    have hsub : Ico (dyadicSubdiv t.1 n j) (dyadicSubdiv t.1 n (j + 1)) ⊆ Icc 0 P.T := by
      intro s hs
      exact ⟨(dyadicSubdiv_mem_Icc P t.2 n (Nat.le_of_lt (Finset.mem_range.mp hj))).1.trans hs.1,
        hs.2.le.trans
          (dyadicSubdiv_mem_Icc P t.2 n (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).2⟩
    have heq_mul : (fun s ↦ g (dyadicSubdiv t.1 n j) * u.derivOp s * P.bDeriv s) =
        fun s ↦ g (dyadicSubdiv t.1 n j) * (u.derivOp s * P.bDeriv s) := by ext s; ring
    rw [heq_mul]
    exact (hint_all.mono_set hsub).const_mul _
  have hint_approx_all (n : ℕ) : IntegrableOn (approx n) (Ico 0 t.1) volume := by
    rw [hsplit n]
    refine integrableOn_finset_iUnion.mpr fun j hj ↦ ?_
    exact (hint_j n j hj).congr_fun (hcongr_block n j hj).symm measurableSet_Ico
  have hsum_eq (n : ℕ) :
      P.rsSum g u.toPath t.1 n = ∫ s in Ico (0 : ℝ) t.1, approx n s := by
    rw [hsplit n, integral_biUnion_finset (Finset.range (2 ^ n))
      (fun _ _ ↦ measurableSet_Ico) (hdisj n) (fun j hj ↦ (hint_approx_all n).mono_set
        (by rw [hsplit n]; exact subset_iUnion₂_of_subset j hj subset_rfl))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ico (hcongr_block n j hj),
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (dyadicSubdiv_mono t.2.1 n (Nat.le_succ j))]
    have h0_mem := dyadicSubdiv_mem_Icc P t.2 n (Nat.le_of_lt (Finset.mem_range.mp hj))
    have h1_mem := dyadicSubdiv_mem_Icc P t.2 n (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have h0_ext : u.toPath.extendReal (dyadicSubdiv t.1 n j) =
        PathSpace.eval ⟨dyadicSubdiv t.1 n j, h0_mem⟩ u.toPath :=
      u.toPath.extendReal_coe ⟨dyadicSubdiv t.1 n j, h0_mem⟩
    have h1_ext : u.toPath.extendReal (dyadicSubdiv t.1 n (j + 1)) =
        PathSpace.eval ⟨dyadicSubdiv t.1 n (j + 1), h1_mem⟩ u.toPath :=
      u.toPath.extendReal_coe ⟨dyadicSubdiv t.1 n (j + 1), h1_mem⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h0_mem.1).mpr
        (hint_all.mono_set (Icc_subset_Icc_right h0_mem.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (dyadicSubdiv_mono t.2.1 n (Nat.le_succ j))).mpr
        (hint_all.mono_set (Icc_subset_Icc h0_mem.1 h1_mem.2)))
    rw [h0_ext, h1_ext, u.eval_eq_integral_derivOp, u.eval_eq_integral_derivOp, ← hadj]
    have hdiff : (∫ s in (0 : ℝ)..dyadicSubdiv t.1 n j, u.derivOp s * P.bDeriv s) +
        (∫ s in dyadicSubdiv t.1 n j..dyadicSubdiv t.1 n (j + 1), u.derivOp s * P.bDeriv s) -
        (∫ s in (0 : ℝ)..dyadicSubdiv t.1 n j, u.derivOp s * P.bDeriv s) =
        ∫ s in dyadicSubdiv t.1 n j..dyadicSubdiv t.1 n (j + 1), u.derivOp s * P.bDeriv s := by
      ring
    rw [hdiff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  have hlim : Tendsto (fun n ↦ ∫ s in Ico (0 : ℝ) t.1, approx n s) atTop
      (𝓝 (∫ s in Ico (0 : ℝ) t.1, g s * u.derivOp s * P.bDeriv s)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun s ↦ M * |u.derivOp s * P.bDeriv s|) ?_ ?_ ?_ ?_
    · intro n
      exact (hint_approx_all n).aestronglyMeasurable
    · exact (hint_all.mono_set
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2))).norm.const_mul M
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      have hs0 : 0 ≤ s := hs.1
      let j := min (2 ^ n - 1) ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊
      have hj_le : j ≤ 2 ^ n := by
        have : 0 < 2 ^ n := pow_pos (by norm_num) n
        omega
      have hmem_j : dyadicSubdiv t.1 n j ∈ Icc 0 P.T := dyadicSubdiv_mem_Icc P t.2 n hj_le
      have heq_abs : ‖approx n s‖ =
          |g (dyadicSubdiv t.1 n j)| * |u.derivOp s * P.bDeriv s| := by
        dsimp only [approx, j]
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      rw [heq_abs]
      exact mul_le_mul_of_nonneg_right (hM _ hmem_j) (abs_nonneg _)
    · have hnull : volume ((↑S : Set ℝ) ∪ {0}) = 0 :=
        measure_mono_null Subset.rfl
          (measure_union_null (S.finite_toSet.measure_zero volume) (measure_singleton 0))
      refine (ae_restrict_iff' measurableSet_Ico).mpr ?_
      have hae_not : ∀ᵐ s ∂volume, s ∉ ((↑S : Set ℝ) ∪ {0}) :=
        compl_mem_ae_iff.mpr hnull
      filter_upwards [hae_not] with s hs_not hs_ico
      have hs0 : 0 ≤ s := hs_ico.1
      have hs_notS : s ∉ (↑S : Set ℝ) := fun h ↦ hs_not (Or.inl h)
      have hs_ne0 : s ≠ 0 := fun h ↦ hs_not (Or.inr h)
      have hs_pos : 0 < s := lt_of_le_of_ne hs_ico.1 (Ne.symm hs_ne0)
      have hs_open : s ∈ Ioo 0 P.T \ ↑S :=
        ⟨⟨hs_pos, hs_ico.2.trans_le t.2.2⟩, hs_notS⟩
      have hopen_set : IsOpen (Ioo 0 P.T \ ↑S) :=
        isOpen_Ioo.sdiff S.finite_toSet.isClosed
      have hcont_at : ContinuousAt g s :=
        (hcont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)).continuousAt
          (hopen_set.mem_nhds hs_open)
      have hgrid_tend : Tendsto
          (fun n ↦ dyadicSubdiv t.1 n (min (2 ^ n - 1) ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊))
          atTop (𝓝 s) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (g := fun n ↦ t.1 / (2 : ℝ) ^ n) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          ((tendsto_const_nhds (x := t.1)).div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
        let j := ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊
        have hj_lt : j < 2 ^ n := by
          rw [Nat.floor_lt (by positivity)]
          have h1 : s / t.1 < 1 := (div_lt_one ht_pos).mpr hs_ico.2
          have h2 : (s / t.1) * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
            push_cast
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
          exact h2
        have hmin_eq : min (2 ^ n - 1) j = j := by omega
        rw [hmin_eq, Real.dist_eq]
        have hge : dyadicSubdiv t.1 n j ≤ s := by
          simp only [dyadicSubdiv]
          have hfl : (j : ℝ) ≤ (s / t.1) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
          calc ((j : ℝ) / (2 : ℝ) ^ n) * t.1
              ≤ (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by gcongr
            _ = s := by field_simp [ht_pos.ne']
        have hlt : s ≤ dyadicSubdiv t.1 n (j + 1) := by
          simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]
          have hfl : (s / t.1) * (2 : ℝ) ^ n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          calc s = (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by
                  field_simp [ht_pos.ne']
            _ ≤ (((j : ℝ) + 1) / (2 : ℝ) ^ n) * t.1 := by gcongr
        rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
        have hwidth : dyadicSubdiv t.1 n (j + 1) - dyadicSubdiv t.1 n j = t.1 / (2 : ℝ) ^ n := by
          simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]; ring
        linarith
      exact ((hcont_at.tendsto.comp hgrid_tend).mul_const _).mul_const _
  have hlim_rs : Tendsto (fun n ↦ P.rsSum g u.toPath t.1 n) atTop
      (𝓝 (∫ s in (0 : ℝ)..t.1, g s * u.derivOp s * P.bDeriv s)) := by
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_of_le t.2.1, ← integral_Ico_eq_integral_Ioc]
    exact hlim
  rw [rsIntegral0]
  exact hlim_rs.limUnder_eq

private noncomputable def pwlSlope (x : PathSpace P) (N : ℕ) (s : ℝ) : ℝ :=
  let j := min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊
  (x.extendReal (dyadicSubdiv P.T N (j + 1)) - x.extendReal (dyadicSubdiv P.T N j)) /
    (P.T / (2 : ℝ) ^ N)

private theorem isMemL2ab_pwlDensity (x : PathSpace P) (N : ℕ) :
    P.IsMemL2ab (fun s ↦ P.pwlSlope x N s / P.bDeriv s) := by
  obtain ⟨cb, _, hcb, _, hbd⟩ := P.exists_bDeriv_bounds
  obtain ⟨Cx, hCx⟩ :=
    isCompact_univ.exists_bound_of_continuousOn x.toContinuousMap.continuous.continuousOn
  let Bx := max Cx 0
  have hBx_s (s : ℝ) : |x.extendReal s| ≤ Bx := by
    have h1 := hCx (projIcc 0 P.T P.hT.le s) (mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let M := (2 * Bx / (P.T / (2 : ℝ) ^ N)) / cb
  have hmeas_num : Measurable (fun s ↦ P.pwlSlope x N s) := by
    have hmeas_j : Measurable (fun s : ℝ ↦ min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊) :=
      Measurable.min measurable_const
        (Nat.floor_mono.measurable.comp ((measurable_id.div_const P.T).mul_const ((2 : ℝ) ^ N)))
    have hmeas_g : Measurable (fun k : ℕ ↦
        (x.extendReal (dyadicSubdiv P.T N (k + 1)) - x.extendReal (dyadicSubdiv P.T N k)) /
          (P.T / (2 : ℝ) ^ N)) :=
      measurable_of_countable _
    exact hmeas_g.comp hmeas_j
  refine P.isMemL2ab_of_bdd (M := M)
    (hmeas_num.aemeasurable.div P.aemeasurable_bDeriv).aestronglyMeasurable fun s hs ↦ ?_
  have hden : 0 < P.T / (2 : ℝ) ^ N := div_pos P.hT (pow_pos (by norm_num) N)
  have hb_pos : cb ≤ P.bDeriv s := (hbd s hs).1
  rw [abs_div, abs_of_pos (P.bDeriv_pos hs)]
  refine div_le_div₀ (by positivity) ?_ hcb hb_pos
  dsimp only [pwlSlope]
  rw [abs_div, abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  calc |x.extendReal (dyadicSubdiv P.T N (min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ + 1)) -
          x.extendReal (dyadicSubdiv P.T N (min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊))|
      ≤ |x.extendReal (dyadicSubdiv P.T N (min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ + 1))| +
          |x.extendReal (dyadicSubdiv P.T N (min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊))| :=
        abs_sub _ _
    _ ≤ Bx + Bx := add_le_add (hBx_s _) (hBx_s _)
    _ = 2 * Bx := by ring

private noncomputable def pwlApproxCM (x : PathSpace P) (N : ℕ) : P.CameronMartinSpace :=
  CameronMartinSpace.ofDensity (P.isMemL2ab_pwlDensity x N)

private theorem eval_pwlApproxCM (x : PathSpace P) (N : ℕ) (t : P.TimeInterval) :
    PathSpace.eval t (P.pwlApproxCM x N).toPath =
      let j := min (2 ^ N - 1) ⌊(t.1 / P.T) * (2 : ℝ) ^ N⌋₊
      x.extendReal (dyadicSubdiv P.T N j) +
        ((t.1 - dyadicSubdiv P.T N j) / (P.T / (2 : ℝ) ^ N)) *
          (x.extendReal (dyadicSubdiv P.T N (j + 1)) - x.extendReal (dyadicSubdiv P.T N j)) := by
  have hT0 : 0 ≤ P.T := P.hT.le
  have ht0 : 0 ≤ t.1 := t.2.1
  have hint_all : IntegrableOn (P.pwlSlope x N) (Icc 0 P.T) volume := by
    have heq : EqOn (fun s ↦ (P.pwlSlope x N s / P.bDeriv s) * P.bDeriv s)
        (P.pwlSlope x N) (Icc 0 P.T) := fun s hs ↦
      div_mul_cancel₀ _ (P.bDeriv_pos hs).ne'
    exact (P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_pwlDensity x N)).congr_fun
      heq measurableSet_Icc
  have heval_int : PathSpace.eval t (P.pwlApproxCM x N).toPath =
      ∫ s in (0 : ℝ)..t.1, P.pwlSlope x N s := by
    rw [pwlApproxCM, CameronMartinSpace.toPath_ofDensity, P.eval_integralOp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.2.1] at hs
    exact div_mul_cancel₀ _ (P.bDeriv_pos ⟨hs.1, hs.2.trans t.2.2⟩).ne'
  rw [heval_int]
  let j := min (2 ^ N - 1) ⌊(t.1 / P.T) * (2 : ℝ) ^ N⌋₊
  have hj_lt : j < 2 ^ N := by
    have : 0 < 2 ^ N := pow_pos (by norm_num) N
    omega
  have hj_mem : dyadicSubdiv P.T N j ∈ Icc 0 P.T :=
    dyadicSubdiv_mem_Icc (P := P) (right_mem_Icc.mpr P.hT.le) N hj_lt.le
  have hge_j : dyadicSubdiv P.T N j ≤ t.1 := by
    simp only [dyadicSubdiv]
    have hfl : (j : ℝ) ≤ (t.1 / P.T) * (2 : ℝ) ^ N :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    calc ((j : ℝ) / (2 : ℝ) ^ N) * P.T
        ≤ (((t.1 / P.T) * (2 : ℝ) ^ N) / (2 : ℝ) ^ N) * P.T := by gcongr
      _ = t.1 := by field_simp [P.hT.ne']
  have hle_j1 : t.1 ≤ dyadicSubdiv P.T N (j + 1) := by
    simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]
    by_cases htop : ⌊(t.1 / P.T) * (2 : ℝ) ^ N⌋₊ < 2 ^ N - 1
    · have hj_eq : j = ⌊(t.1 / P.T) * (2 : ℝ) ^ N⌋₊ := min_eq_right htop.le
      rw [hj_eq]
      have hfl : (t.1 / P.T) * (2 : ℝ) ^ N < (⌊(t.1 / P.T) * (2 : ℝ) ^ N⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      calc t.1 = (((t.1 / P.T) * (2 : ℝ) ^ N) / (2 : ℝ) ^ N) * P.T := by
              field_simp [P.hT.ne']
        _ ≤ (((⌊(t.1 / P.T) * (2 : ℝ) ^ N⌋₊ : ℝ) + 1) / (2 : ℝ) ^ N) * P.T := by
              gcongr
    · push Not at htop
      have hj_eq : j = 2 ^ N - 1 := min_eq_left htop
      have hj1 : ((2 ^ N - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ N := by
        have h1 : (2 ^ N - 1) + 1 = 2 ^ N := by omega
        have h2 : (((2 ^ N - 1) + 1 : ℕ) : ℝ) = ((2 ^ N : ℕ) : ℝ) := congrArg Nat.cast h1
        push_cast at h2
        exact h2
      rw [hj_eq, hj1]
      have h2p : (2 : ℝ) ^ N / (2 : ℝ) ^ N * P.T = P.T := by
        simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) N)]
      rw [h2p]
      exact t.2.2
  have hprefix (r : ℕ) (hr : r ≤ 2 ^ N) :
      (∫ s in (0 : ℝ)..dyadicSubdiv P.T N r, P.pwlSlope x N s) =
        x.extendReal (dyadicSubdiv P.T N r) := by
    induction r with
    | zero =>
      rw [dyadicSubdiv_zero, intervalIntegral.integral_same, x.extendReal_of_le_zero le_rfl]
    | succ r ihr =>
      have hr_lt : r < 2 ^ N := Nat.lt_of_succ_le hr
      have hr_mem : dyadicSubdiv P.T N r ∈ Icc 0 P.T :=
        dyadicSubdiv_mem_Icc (P := P) (right_mem_Icc.mpr P.hT.le) N hr_lt.le
      have hr1_mem : dyadicSubdiv P.T N (r + 1) ∈ Icc 0 P.T :=
        dyadicSubdiv_mem_Icc (P := P) (right_mem_Icc.mpr P.hT.le) N hr
      have hstep_le : dyadicSubdiv P.T N r ≤ dyadicSubdiv P.T N (r + 1) :=
        dyadicSubdiv_mono P.hT.le N (Nat.le_succ r)
      rw [← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr_mem.1).mpr
              (hint_all.mono_set (Icc_subset_Icc_right hr_mem.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hstep_le).mpr
              (hint_all.mono_set (Icc_subset_Icc hr_mem.1 hr1_mem.2))),
        ihr hr_lt.le, intervalIntegral.integral_of_le hstep_le, ← integral_Ico_eq_integral_Ioc]
      have hcongr_r : EqOn (P.pwlSlope x N)
          (fun _ ↦ (x.extendReal (dyadicSubdiv P.T N (r + 1)) -
            x.extendReal (dyadicSubdiv P.T N r)) / (P.T / (2 : ℝ) ^ N))
          (Ico (dyadicSubdiv P.T N r) (dyadicSubdiv P.T N (r + 1))) := by
        intro s hs
        have hs0 : 0 ≤ s := hr_mem.1.trans hs.1
        have hfl_ge : r ≤ ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ := by
          rw [Nat.le_floor_iff (by positivity)]
          have h1 := hs.1
          simp only [dyadicSubdiv] at h1
          exact (div_le_iff₀ (pow_pos (by norm_num) N)).mp ((le_div_iff₀ P.hT).mpr h1)
        have hfl_lt : ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ < r + 1 := by
          rw [Nat.floor_lt (by positivity)]
          push_cast
          have h1 : s < ((r : ℝ) + 1) / (2 : ℝ) ^ N * P.T := by
            simpa [dyadicSubdiv, Nat.cast_add, Nat.cast_one] using hs.2
          exact (lt_div_iff₀ (pow_pos (by norm_num) N)).mp ((div_lt_iff₀ P.hT).mpr h1)
        have hmin_eq : min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ = r := by omega
        simp only [pwlSlope, hmin_eq]
      rw [setIntegral_congr_fun measurableSet_Ico hcongr_r, setIntegral_const,
        Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hstep_le), smul_eq_mul]
      have hwidth : dyadicSubdiv P.T N (r + 1) - dyadicSubdiv P.T N r = P.T / (2 : ℝ) ^ N := by
        simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]; ring
      rw [hwidth, mul_div_cancel₀ _ (div_pos P.hT (pow_pos (by norm_num) N)).ne']
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hj_mem.1).mpr
          (hint_all.mono_set (Icc_subset_Icc_right hj_mem.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hge_j).mpr
          (hint_all.mono_set (Icc_subset_Icc hj_mem.1 t.2.2))),
    hprefix j hj_lt.le, intervalIntegral.integral_of_le hge_j, ← integral_Ico_eq_integral_Ioc]
  have hcongr_t : EqOn (P.pwlSlope x N)
      (fun _ ↦ (x.extendReal (dyadicSubdiv P.T N (j + 1)) -
        x.extendReal (dyadicSubdiv P.T N j)) / (P.T / (2 : ℝ) ^ N))
      (Ico (dyadicSubdiv P.T N j) t.1) := by
    intro s hs
    have hs0 : 0 ≤ s := hj_mem.1.trans hs.1
    have hfl_ge : j ≤ ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have h1 := hs.1
      simp only [dyadicSubdiv] at h1
      exact (div_le_iff₀ (pow_pos (by norm_num) N)).mp ((le_div_iff₀ P.hT).mpr h1)
    have hfl_lt : ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ < j + 1 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      have h1 : s < ((j : ℝ) + 1) / (2 : ℝ) ^ N * P.T := by
        simpa [dyadicSubdiv, Nat.cast_add, Nat.cast_one] using hs.2.trans_le hle_j1
      exact (lt_div_iff₀ (pow_pos (by norm_num) N)).mp ((div_lt_iff₀ P.hT).mpr h1)
    have hmin_eq : min (2 ^ N - 1) ⌊(s / P.T) * (2 : ℝ) ^ N⌋₊ = j := by omega
    simp only [pwlSlope, hmin_eq]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr_t, setIntegral_const,
    Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hge_j), smul_eq_mul]
  dsimp only [j]
  ring

/-- Sample-path continuity of `t ↦ ∫_0^t g(s) dx(s)` for **every** `x ∈ C_{a,b}[0, T]` when `g`
is of bounded variation and piecewise continuous on `[0, T]` (`main.tex` line 428). -/
theorem continuous_rsIntegral0 {g : ℝ → ℝ} (hg : P.IsPiecewiseContBVOn g) (x : PathSpace P) :
    Continuous (fun t : P.TimeInterval ↦ P.rsIntegral0 g x t.1) := by
  have hcont_N (N : ℕ) : Continuous (fun t : P.TimeInterval ↦
      P.rsIntegral0 g (P.pwlApproxCM x N).toPath t.1) := by
    have heq : (fun t : P.TimeInterval ↦ P.rsIntegral0 g (P.pwlApproxCM x N).toPath t.1) =
        fun t : P.TimeInterval ↦
          ∫ s in (0 : ℝ)..t.1, g s * (P.pwlApproxCM x N).derivOp s * P.bDeriv s := by
      ext t; exact P.rsIntegral0_toPath hg (P.pwlApproxCM x N) t
    rw [heq]
    have hint : IntegrableOn
        (fun s ↦ g s * (P.pwlApproxCM x N).derivOp s * P.bDeriv s) (uIcc 0 P.T) volume := by
      rw [uIcc_of_le P.hT.le]
      obtain ⟨M, _, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn hg
      have heq_mul : (fun s ↦ g s * (P.pwlApproxCM x N).derivOp s * P.bDeriv s) =
          fun s ↦ g s * ((P.pwlApproxCM x N).derivOp s * P.bDeriv s) := by ext s; ring
      rw [heq_mul]
      refine Integrable.mono'
        ((P.integrableOn_mul_bDeriv_of_isMemL2ab
          (P.pwlApproxCM x N).isMemL2ab_derivOp).norm.const_mul M)
        ((P.aestronglyMeasurable_of_isPiecewiseContBVOn hg).mul
          (P.integrableOn_mul_bDeriv_of_isMemL2ab
            (P.pwlApproxCM x N).isMemL2ab_derivOp).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM s hs) (abs_nonneg _)
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le P.hT.le] at hprim
    exact hprim.comp_continuous continuous_subtype_val Subtype.prop
  have hunif : TendstoUniformly
      (fun N (t : P.TimeInterval) ↦ P.rsIntegral0 g (P.pwlApproxCM x N).toPath t.1)
      (fun t : P.TimeInterval ↦ P.rsIntegral0 g x t.1) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    set C := 2 * (|g 0| + (eVariationOn g (Icc 0 P.T)).toReal)
    have hC : 0 ≤ C := by
      dsimp only [C]; positivity
    let η := ε / (2 * C + 2)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp x.uniformContinuous_extendReal η hη
    obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hδ) P.T
    filter_upwards [eventually_ge_atTop (M₀ + 1)] with N hN t
    have hstep : P.T / (2 : ℝ) ^ N < δ := by
      have hk_pow : P.T < (2 : ℝ) ^ N * δ := by
        have h1 : P.T ≤ (2 : ℝ) ^ M₀ * δ := hM₀ M₀ le_rfl
        have h2 : (2 : ℝ) ^ M₀ < (2 : ℝ) ^ N :=
          pow_lt_pow_right₀ one_lt_two (Nat.lt_of_lt_of_le (Nat.lt_succ_self M₀) hN)
        nlinarith
      exact (div_lt_iff₀ (pow_pos (by norm_num) N)).mpr (by linarith)
    have hT0 : 0 ≤ P.T := P.hT.le
    have hsup (s : P.TimeInterval) :
        |PathSpace.eval s (x - (P.pwlApproxCM x N).toPath)| ≤ 2 * η := by
      have hs0 : 0 ≤ s.1 := s.2.1
      rw [PathSpace.eval_sub, P.eval_pwlApproxCM x N s]
      let j := min (2 ^ N - 1) ⌊(s.1 / P.T) * (2 : ℝ) ^ N⌋₊
      have hj_lt : j < 2 ^ N := by
        have : 0 < 2 ^ N := pow_pos (by norm_num) N
        omega
      have hge_j : dyadicSubdiv P.T N j ≤ s.1 := by
        simp only [dyadicSubdiv]
        have hfl : (j : ℝ) ≤ (s.1 / P.T) * (2 : ℝ) ^ N :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
        calc ((j : ℝ) / (2 : ℝ) ^ N) * P.T
            ≤ (((s.1 / P.T) * (2 : ℝ) ^ N) / (2 : ℝ) ^ N) * P.T := by gcongr
          _ = s.1 := by field_simp [P.hT.ne']
      have hle_j1 : s.1 ≤ dyadicSubdiv P.T N (j + 1) := by
        simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]
        by_cases htop : ⌊(s.1 / P.T) * (2 : ℝ) ^ N⌋₊ < 2 ^ N - 1
        · have hj_eq : j = ⌊(s.1 / P.T) * (2 : ℝ) ^ N⌋₊ := min_eq_right htop.le
          rw [hj_eq]
          have hfl : (s.1 / P.T) * (2 : ℝ) ^ N < (⌊(s.1 / P.T) * (2 : ℝ) ^ N⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          calc s.1 = (((s.1 / P.T) * (2 : ℝ) ^ N) / (2 : ℝ) ^ N) * P.T := by
                  field_simp [P.hT.ne']
            _ ≤ (((⌊(s.1 / P.T) * (2 : ℝ) ^ N⌋₊ : ℝ) + 1) / (2 : ℝ) ^ N) * P.T := by
                  gcongr
        · push Not at htop
          have hj_eq : j = 2 ^ N - 1 := min_eq_left htop
          have hj1 : ((2 ^ N - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ N := by
            have h1 : (2 ^ N - 1) + 1 = 2 ^ N := by omega
            have h2 : (((2 ^ N - 1) + 1 : ℕ) : ℝ) = ((2 ^ N : ℕ) : ℝ) := congrArg Nat.cast h1
            push_cast at h2
            exact h2
          rw [hj_eq, hj1]
          have h2p : (2 : ℝ) ^ N / (2 : ℝ) ^ N * P.T = P.T := by
            simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) N)]
          rw [h2p]
          exact s.2.2
      have hwidth : dyadicSubdiv P.T N (j + 1) - dyadicSubdiv P.T N j = P.T / (2 : ℝ) ^ N := by
        simp only [dyadicSubdiv, Nat.cast_add, Nat.cast_one]; ring
      have hden : 0 < P.T / (2 : ℝ) ^ N := div_pos P.hT (pow_pos (by norm_num) N)
      have hα0 : 0 ≤ (s.1 - dyadicSubdiv P.T N j) / (P.T / (2 : ℝ) ^ N) :=
        div_nonneg (sub_nonneg.mpr hge_j) hden.le
      have hα1 : (s.1 - dyadicSubdiv P.T N j) / (P.T / (2 : ℝ) ^ N) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have hd0 : |x.extendReal (dyadicSubdiv P.T N j) - x.extendReal s.1| ≤ η := by
        have hdist : dist (dyadicSubdiv P.T N j) s.1 < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hge_j), neg_sub]
          linarith
        exact (hδ_uc hdist).le
      have hd1 : |x.extendReal (dyadicSubdiv P.T N (j + 1)) - x.extendReal s.1| ≤ η := by
        have hdist : dist (dyadicSubdiv P.T N (j + 1)) s.1 < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_j1)]
          linarith
        exact (hδ_uc hdist).le
      set α := (s.1 - dyadicSubdiv P.T N j) / (P.T / (2 : ℝ) ^ N)
      have hdecomp : PathSpace.eval s x -
          (x.extendReal (dyadicSubdiv P.T N j) +
            α * (x.extendReal (dyadicSubdiv P.T N (j + 1)) -
              x.extendReal (dyadicSubdiv P.T N j))) =
          (1 - α) * (x.extendReal s.1 - x.extendReal (dyadicSubdiv P.T N j)) +
            α * (x.extendReal s.1 - x.extendReal (dyadicSubdiv P.T N (j + 1))) := by
        rw [← x.extendReal_coe s]; ring
      dsimp only [j] at hdecomp ⊢
      rw [hdecomp]
      calc |(1 - α) * (x.extendReal s.1 - x.extendReal (dyadicSubdiv P.T N j)) +
              α * (x.extendReal s.1 - x.extendReal (dyadicSubdiv P.T N (j + 1)))|
          ≤ |(1 - α) * (x.extendReal s.1 - x.extendReal (dyadicSubdiv P.T N j))| +
              |α * (x.extendReal s.1 - x.extendReal (dyadicSubdiv P.T N (j + 1)))| :=
            abs_add_le _ _
        _ = (1 - α) * |x.extendReal (dyadicSubdiv P.T N j) - x.extendReal s.1| +
              α * |x.extendReal (dyadicSubdiv P.T N (j + 1)) - x.extendReal s.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0,
              abs_sub_comm (x.extendReal s.1), abs_sub_comm (x.extendReal s.1)]
        _ ≤ 1 * η + 1 * η := by
            nlinarith [abs_nonneg (x.extendReal (dyadicSubdiv P.T N j) - x.extendReal s.1),
              abs_nonneg (x.extendReal (dyadicSubdiv P.T N (j + 1)) - x.extendReal s.1)]
        _ = 2 * η := by ring
    obtain ⟨hbv, _⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg
    rw [Real.dist_eq, ← P.rsIntegral0_sub_path hbv x _ t.2]
    have hbd := P.abs_rsIntegral0_le_of_sup_le hbv (x - (P.pwlApproxCM x N).toPath) t.2
      (by positivity) hsup
    have hlt : C * (2 * η) < ε := by
      dsimp only [η]
      have : C * (2 * (ε / (2 * C + 2))) = (2 * C) * ε / (2 * C + 2) := by ring
      rw [this, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  exact hunif.continuous (Filter.Frequently.of_forall hcont_N)

end GBMPParams

end Papers.arxiv_2104_06542
