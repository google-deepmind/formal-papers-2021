module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "Joint Delay
   and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO", arXiv:2111.10365
   (v1), https://arxiv.org/abs/2111.10365. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10365.HybridModel
public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Phase-Domain Reduction, Matrix Reformulation, and Decoupled LCQP

This module formalizes the unit-circle chord-to-phase reduction, the phase-domain quadratic
approximation, the composite matrix reformulation, and the per-TTD decoupled linearly constrained
quadratic program (LCQP) from Section V and Appendix A of Dang Qua Nguyen and Taejoon Kim,
*Joint Delay and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO*
(`arXiv:2111.10365v4`), under standard Lean axioms.

## Main declarations

* `realMod`, `norm_exp_sub_exp_eq`, `norm_exp_sub_exp_sq_eq`: real modulo remainder and exact
  unit-circle chord identities $|e^{j x_0} - e^{j y}| = 2 |\sin((x_0 - y)/2)|$.
* `argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub`,
  `argminOn_norm_exp_sub_exp_sq_eq_argminOn_abs_sub_sq`: repaired phase-reduction minimizer
  equivalence on any feasible subset $S \subseteq [x_0 - \pi, x_0 + \pi]$.
* `lemma2_unconstrained_counterexample`, `lemma2_mod_domain_counterexample`: explicit
  counterexamples showing that restricting only by $\bmod(y, \pi) \neq x_0$ without a local
  interval bound fails both when $x_0 \notin [0, \pi)$ and when $x_0 = 0 \in [0, \pi)$.
* `phaseExpObj`, `frobeniusApproxObj_eq_phaseExpObj`, `delayBox`,
  `isMinOn_frobeniusApproxObj_iff_phaseExpObj`: phase-domain exponential objective (7) and box
  minimizer equivalence with `frobeniusApproxObj`.
* `phaseQuadObj`, `lemma_eq6_eq7_not_equivalent`: phase-domain quadratic objective (8) and an
  explicit counterexample showing that its box minimizer need not minimize (6)--(7).
* `compositeVec`, `compositeMat`, `compositeMatEquiv`, `subcarrierDesignMat`, `phaseRefMat`,
  `unitLastVec`, `matrixPhaseObj`, `matrixDelayBox`, `matrixPhaseObj_compositeMat`,
  `isMinOn_phaseQuadObj_iff_matrixPhaseObj`: matrix reformulation (9) and exact equivalence
  with (8).
* `hessianMat`, `linearTermMat`, `linearTermVec`, `lcqpConstraintMat`, `lcqpConstraintRhs`,
  `isQPFeasible_lcqp_iff`, `lcqpObj`, `lcqpObj_eq_two_mul_qpObj`,
  `isMinOn_lcqpObj_iff_isQPPrimalOpt`, `phaseRefConst`, `matrixPhaseObj_eq_add_sum_lcqpObj`,
  `isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt`,
  `isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt`: decoupled LCQP (10) and its exact equivalence
  with (8) and (9) via `Optimization.qpObj`, `Optimization.IsQPFeasible`, and
  `Optimization.IsQPPrimalOpt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.10365v4`):
* Appendix A and Section V: `realMod`,
  `norm_exp_sub_exp_eq`, `argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub`,
  `lemma2_unconstrained_counterexample`, `lemma2_mod_domain_counterexample`.
* Section V: `phaseExpObj`,
  `frobeniusApproxObj_eq_phaseExpObj`, `isMinOn_frobeniusApproxObj_iff_phaseExpObj`,
  `phaseQuadObj`, `lemma_eq6_eq7_not_equivalent`.
* Section V: `compositeVec`, `compositeMat`,
  `compositeMatEquiv`, `subcarrierDesignMat`, `phaseRefMat`, `unitLastVec`, `matrixPhaseObj`,
  `matrixDelayBox`, `matrixPhaseObj_compositeMat`, `isMinOn_phaseQuadObj_iff_matrixPhaseObj`.
* Section V: `hessianMat`, `linearTermMat`,
  `linearTermVec`, `lcqpConstraintMat`, `lcqpConstraintRhs`, `isQPFeasible_lcqp_iff`,
  `lcqpObj`, `lcqpObj_eq_two_mul_qpObj`, `isMinOn_lcqpObj_iff_isQPPrimalOpt`,
  `matrixPhaseObj_eq_add_sum_lcqpObj`, `isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt`,
  `isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt`.

## Formalization Notes

* In Section V of `arXiv:2111.10365v4`, it is asserted for all $x_0 \in \mathbb{R}$
  that $\arg\min_{y : \bmod(y,\pi) \neq x_0} |e^{jx_0} - e^{jy}| =
  \arg\min_{y : \bmod(y,\pi) \neq x_0} |x_0 - y|$. This fails when $x_0 = 2\pi$ (where
  $S = \mathbb{R}$ and $0$ minimizes $|e^{j 2\pi} - e^{jy}|$ but not $|2\pi - y|$,
  `lemma2_unconstrained_counterexample`), and even when $x_0 = 0 \in [0, \pi)$ on the feasible
  subset $S = \{1, 2\pi - \frac{1}{2}\} \subseteq \{y : \bmod(y,\pi) \neq 0\}$
  (`lemma2_mod_domain_counterexample`). The proof in Appendix A implicitly restricts to
  $|x_0 - y| \le \pi$, on which the equality holds
  (`argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub`).
* In Section V of `arXiv:2111.10365v4`, problem (8) is claimed to be
  equivalent to (6)--(7) by applying the phase-reduction
  lemma termwise. Because phase wrapping occurs over $2\pi$ while the delay box bounds
  $\vartheta_m^{(l)} \in [0, \vartheta_{\max}]$ do not restrict each per-subcarrier phase
  difference to $[-\pi, \pi]$, (8) is not equivalent to (6)--(7): for $f_c = 10$, $B = 2$,
  $K = 3$, $M = 1$, $N = 33$, $N_{RF} = 1$, $\psi_c = 1/2$, $t_{\max} = 1/20$, the unique
  global minimizer of (8) on $\vartheta \in [0, 1]$ gives a strictly larger objective value in
  both (6) and (7) than an alternative feasible phase choice (`lemma_eq6_eq7_not_equivalent`).
-/

@[expose] public section

namespace Papers.arxiv_2111_10365

open PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Real Modulo, Unit-Circle Chord Identity, and Repaired Phase Reduction -/

section RealModAndChordLemma

/-- Real modulo remainder $y - m \lfloor y / m \rfloor$ for `y m : ℝ`. -/
noncomputable def realMod (y m : ℝ) : ℝ :=
  y - m * (⌊y / m⌋ : ℝ)

/-- Definitional unfolding lemma for `realMod`. -/
theorem realMod_def (y m : ℝ) : realMod y m = y - m * (⌊y / m⌋ : ℝ) := rfl

/-- `realMod y m` is non-negative whenever `0 < m`. -/
theorem realMod_nonneg {m : ℝ} (hm : 0 < m) (y : ℝ) : 0 ≤ realMod y m := by
  rw [realMod_def]
  have hfl : m * (⌊y / m⌋ : ℝ) ≤ y := (le_div_iff₀' hm).mp (Int.floor_le (y / m))
  linarith

/-- `realMod y m` is strictly smaller than `m` whenever `0 < m`. -/
theorem realMod_lt {m : ℝ} (hm : 0 < m) (y : ℝ) : realMod y m < m := by
  rw [realMod_def]
  have hlt : y < m * ((⌊y / m⌋ : ℝ) + 1) := (div_lt_iff₀' hm).mp (Int.lt_floor_add_one (y / m))
  linarith

private lemma norm_exp_real_mul_I (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by
  have hmul : Complex.I * (x : ℂ) = ((x : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

private lemma exp_sub_exp_eq_mul_sin (x₀ y : ℝ) :
    Complex.exp (Complex.I * (x₀ : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (((x₀ + y) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin ((x₀ - y) / 2) : ℂ)) := by
  let m : ℝ := (x₀ + y) / 2
  let d : ℝ := (x₀ - y) / 2
  have hsin : (2 * Complex.I * (Real.sin d : ℂ)) =
      Complex.exp (Complex.I * (d : ℂ)) - Complex.exp (-Complex.I * (d : ℂ)) := by
    have hmul1 : Complex.I * (d : ℂ) = (d : ℂ) * Complex.I := mul_comm _ _
    have hmul2 : -Complex.I * (d : ℂ) = ((-d : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul1, hmul2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have ha : Complex.I * (m : ℂ) + Complex.I * (d : ℂ) = Complex.I * (x₀ : ℂ) := by
    dsimp [m, d]; push_cast; ring
  have hb : Complex.I * (m : ℂ) + -Complex.I * (d : ℂ) = Complex.I * (y : ℂ) := by
    dsimp [m, d]; push_cast; ring
  rw [ha, hb]

/-- Unit-circle chord identity: $\|e^{i x_0} - e^{i y}\| = 2 |\sin((x_0 - y)/2)|$. -/
theorem norm_exp_sub_exp_eq (x₀ y : ℝ) :
    ‖Complex.exp (Complex.I * x₀) - Complex.exp (Complex.I * y)‖ =
      2 * |Real.sin ((x₀ - y) / 2)| := by
  rw [exp_sub_exp_eq_mul_sin x₀ y, norm_mul, norm_exp_real_mul_I, one_mul,
    norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Squared unit-circle chord identity: $\|e^{i x_0} - e^{i y}\|^2 = 4 \sin^2((x_0 - y)/2)$. -/
theorem norm_exp_sub_exp_sq_eq (x₀ y : ℝ) :
    ‖Complex.exp (Complex.I * x₀) - Complex.exp (Complex.I * y)‖ ^ 2 =
      4 * Real.sin ((x₀ - y) / 2) ^ 2 := by
  rw [norm_exp_sub_exp_eq, mul_pow, sq_abs]; norm_num

private lemma abs_sin_eq_sin_abs_of_abs_le_pi {t : ℝ} (ht : |t| ≤ Real.pi) :
    |Real.sin t| = Real.sin |t| := by
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [abs_of_nonneg ht0]))
  · have hneg : 0 ≤ -t := neg_nonneg.mpr ht0
    have hle : -t ≤ Real.pi := by rwa [abs_of_nonpos ht0] at ht
    have hs : Real.sin t = -Real.sin (-t) := by rw [Real.sin_neg, neg_neg]
    rw [abs_of_nonpos ht0, hs, abs_neg]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg hle)

private lemma norm_exp_sub_exp_eq_two_sin_abs_half {x₀ y : ℝ}
    (hy : y ∈ Set.Icc (x₀ - Real.pi) (x₀ + Real.pi)) :
    ‖Complex.exp (Complex.I * x₀) - Complex.exp (Complex.I * y)‖ =
      2 * Real.sin (|x₀ - y| / 2) := by
  have hsub : |(x₀ - y) / 2| ≤ Real.pi := by
    have h1 : |x₀ - y| ≤ Real.pi := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [Real.pi_pos]
  rw [norm_exp_sub_exp_eq, abs_sin_eq_sin_abs_of_abs_le_pi hsub, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]

private lemma argminOn_sq_of_nonneg {E : Type*} (S : Set E) {f : E → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    Optimization.argminOn S (fun x ↦ f x ^ 2) = Optimization.argminOn S f := by
  ext x
  simp only [Optimization.mem_argminOn_iff, and_congr_right_iff]
  intro hx
  exact forall₂_congr fun y hy ↦ sq_le_sq₀ (hf x hx) (hf y hy)

/-- Repaired phase-reduction minimizer equivalence: on any subset `S ⊆ [x₀ - π, x₀ + π]`,
the global minimizers of `y ↦ ‖exp (I * x₀) - exp (I * y)‖` on `S` coincide with the global
minimizers of `y ↦ |x₀ - y|` on `S`. -/
theorem argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub (x₀ : ℝ) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (x₀ - Real.pi) (x₀ + Real.pi)) :
    Optimization.argminOn S (fun y ↦ ‖Complex.exp (Complex.I * x₀) - Complex.exp (Complex.I * y)‖) =
      Optimization.argminOn S (fun y ↦ |x₀ - y|) := by
  ext y
  simp only [Optimization.mem_argminOn_iff, and_congr_right_iff]
  intro hy
  refine forall₂_congr fun z hz ↦ ?_
  have hyIcc := hS hy
  have hzIcc := hS hz
  rw [norm_exp_sub_exp_eq_two_sin_abs_half hyIcc, norm_exp_sub_exp_eq_two_sin_abs_half hzIcc]
  have hy_mem : |x₀ - y| / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : |x₀ - y| ≤ Real.pi := abs_le.mpr ⟨by linarith [hyIcc.2], by linarith [hyIcc.1]⟩
    exact ⟨by linarith [abs_nonneg (x₀ - y), Real.pi_pos], by linarith⟩
  have hz_mem : |x₀ - z| / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : |x₀ - z| ≤ Real.pi := abs_le.mpr ⟨by linarith [hzIcc.2], by linarith [hzIcc.1]⟩
    exact ⟨by linarith [abs_nonneg (x₀ - z), Real.pi_pos], by linarith⟩
  have hmul :
      2 * Real.sin (|x₀ - y| / 2) ≤ 2 * Real.sin (|x₀ - z| / 2) ↔
        Real.sin (|x₀ - y| / 2) ≤ Real.sin (|x₀ - z| / 2) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmul, Real.strictMonoOn_sin.le_iff_le hy_mem hz_mem]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Squared version of the repaired phase-reduction minimizer equivalence on any subset
`S ⊆ [x₀ - π, x₀ + π]`. -/
theorem argminOn_norm_exp_sub_exp_sq_eq_argminOn_abs_sub_sq (x₀ : ℝ) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (x₀ - Real.pi) (x₀ + Real.pi)) :
    Optimization.argminOn S
        (fun y ↦ ‖Complex.exp (Complex.I * x₀) - Complex.exp (Complex.I * y)‖ ^ 2) =
      Optimization.argminOn S (fun y ↦ |x₀ - y| ^ 2) := by
  rw [argminOn_sq_of_nonneg S (fun _ _ ↦ norm_nonneg _),
    argminOn_sq_of_nonneg S (fun _ _ ↦ abs_nonneg _)]
  exact argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub x₀ hS

/-- Counterexample showing that without restricting `x₀` and `y` to a neighborhood of radius `π`,
the modulo condition `realMod y π ≠ x₀` is vacuous at `x₀ = 2π`: `0` minimizes
`‖exp (I * 2π) - exp (I * y)‖` over `{y | realMod y π ≠ 2π}` but does not minimize `|2π - y|`. -/
theorem lemma2_unconstrained_counterexample :
    (0 : ℝ) ∈ Optimization.argminOn {y : ℝ | realMod y Real.pi ≠ 2 * Real.pi}
        (fun y ↦ ‖Complex.exp (Complex.I * (2 * Real.pi)) - Complex.exp (Complex.I * y)‖) ∧
      (0 : ℝ) ∉ Optimization.argminOn {y : ℝ | realMod y Real.pi ≠ 2 * Real.pi}
        (fun y ↦ |2 * Real.pi - y|) := by
  have hS_univ : ∀ y : ℝ, y ∈ {y : ℝ | realMod y Real.pi ≠ 2 * Real.pi} := fun y ↦ by
    change realMod y Real.pi ≠ 2 * Real.pi
    linarith [realMod_lt Real.pi_pos y, Real.pi_pos]
  constructor
  · refine ⟨hS_univ 0, fun y _ ↦ ?_⟩
    have h0 : Complex.exp (Complex.I * (2 * Real.pi : ℂ)) - Complex.exp (Complex.I * (0 : ℂ)) =
        0 := by
      have h2pi : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
      rw [h2pi, Complex.exp_two_pi_mul_I, mul_zero, Complex.exp_zero, sub_self]
    change ‖Complex.exp (Complex.I * (2 * Real.pi)) - Complex.exp (Complex.I * (0 : ℝ))‖ ≤ _
    rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, h0, norm_zero]
    exact norm_nonneg _
  · intro hmin
    have hle := hmin.2 (hS_univ (2 * Real.pi))
    change |2 * Real.pi - 0| ≤ |2 * Real.pi - 2 * Real.pi| at hle
    rw [sub_zero, sub_self, abs_zero, abs_of_pos (by linarith [Real.pi_pos])] at hle
    linarith [Real.pi_pos]

/-- Counterexample showing that even when `x₀ = 0 ∈ [0, π)` on the finite feasible subset
`S = {1, 2π - 1/2} ⊆ {y | realMod y π ≠ 0}`, the phase-chord and linear-phase minimizers disagree:
`2π - 1/2` minimizes `‖exp (I * 0) - exp (I * y)‖` on `S` while `1` does not, whereas `1`
minimizes `|0 - y|` on `S` while `2π - 1/2` does not. -/
theorem lemma2_mod_domain_counterexample :
    (0 : ℝ) ∈ Set.Ico 0 Real.pi ∧
      ({(1 : ℝ), 2 * Real.pi - 1 / 2} : Set ℝ) ⊆ {y : ℝ | realMod y Real.pi ≠ 0} ∧
      (2 * Real.pi - 1 / 2) ∈ Optimization.argminOn ({(1 : ℝ), 2 * Real.pi - 1 / 2} : Set ℝ)
        (fun y ↦ ‖Complex.exp (Complex.I * 0) - Complex.exp (Complex.I * y)‖) ∧
      (1 : ℝ) ∉ Optimization.argminOn ({(1 : ℝ), 2 * Real.pi - 1 / 2} : Set ℝ)
        (fun y ↦ ‖Complex.exp (Complex.I * 0) - Complex.exp (Complex.I * y)‖) ∧
      (1 : ℝ) ∈ Optimization.argminOn ({(1 : ℝ), 2 * Real.pi - 1 / 2} : Set ℝ)
        (fun y ↦ |(0 : ℝ) - y|) ∧
      (2 * Real.pi - 1 / 2) ∉ Optimization.argminOn ({(1 : ℝ), 2 * Real.pi - 1 / 2} : Set ℝ)
        (fun y ↦ |(0 : ℝ) - y|) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let S : Set ℝ := {(1 : ℝ), 2 * Real.pi - 1 / 2}
  have h1S : (1 : ℝ) ∈ S := by simp [S]
  have h2S : (2 * Real.pi - 1 / 2 : ℝ) ∈ S := by simp [S]
  have hmod1 : realMod 1 Real.pi = 1 := by
    rw [realMod_def]
    have hfl : ⌊(1 : ℝ) / Real.pi⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by rw [Int.cast_zero]; exact div_nonneg zero_le_one Real.pi_pos.le,
       by rw [Int.cast_zero, zero_add]; exact (div_lt_one Real.pi_pos).mpr (by linarith)⟩
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]
  have hmod2 : realMod (2 * Real.pi - 1 / 2) Real.pi = Real.pi - 1 / 2 := by
    rw [realMod_def]
    have hfl : ⌊(2 * Real.pi - 1 / 2) / Real.pi⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by rw [Int.cast_one]; exact (le_div_iff₀ Real.pi_pos).mpr (by linarith),
       by rw [Int.cast_one]; exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩
    rw [hfl, Int.cast_one, mul_one]; ring
  have hsub : S ⊆ {y : ℝ | realMod y Real.pi ≠ 0} := by
    intro y hy
    rcases hy with rfl | rfl
    · change realMod 1 Real.pi ≠ 0; rw [hmod1]; norm_num
    · change realMod (2 * Real.pi - 1 / 2) Real.pi ≠ 0; rw [hmod2]; linarith
  have hval1 :
      ‖Complex.exp (Complex.I * 0) - Complex.exp (Complex.I * (1 : ℝ))‖ =
        2 * Real.sin (1 / 2) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, norm_exp_sub_exp_eq 0 1,
      show (0 - (1 : ℝ)) / 2 = -(1 / 2 : ℝ) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith))]
  have hval2 :
      ‖Complex.exp (Complex.I * 0) - Complex.exp (Complex.I * (2 * Real.pi - 1 / 2 : ℝ))‖ =
        2 * Real.sin (1 / 4) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, norm_exp_sub_exp_eq 0 (2 * Real.pi - 1 / 2),
      show (0 - (2 * Real.pi - 1 / 2)) / 2 = -(Real.pi - 1 / 4) by ring,
      Real.sin_neg, abs_neg, Real.sin_pi_sub,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith))]
  have hsin_lt : Real.sin (1 / 4) < Real.sin (1 / 2) := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ (by norm_num)
  have hchord_lt :
      ‖Complex.exp (Complex.I * 0) - Complex.exp (Complex.I * (2 * Real.pi - 1 / 2 : ℝ))‖ <
        ‖Complex.exp (Complex.I * 0) - Complex.exp (Complex.I * (1 : ℝ))‖ := by
    rw [hval1, hval2]; linarith
  have hlin_lt : |(0 : ℝ) - 1| < |(0 : ℝ) - (2 * Real.pi - 1 / 2)| := by
    rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos one_pos, abs_of_pos (by linarith)]
    linarith
  refine ⟨⟨le_rfl, Real.pi_pos⟩, hsub, ⟨h2S, fun y hy ↦ ?_⟩, fun h ↦ ?_, ⟨h1S, fun y hy ↦ ?_⟩,
      fun h ↦ ?_⟩
  · rcases hy with rfl | rfl <;> [exact hchord_lt.le; exact le_rfl]
  · exact not_lt_of_ge (h.2 h2S) hchord_lt
  · rcases hy with rfl | rfl <;> [exact le_rfl; exact hlin_lt.le]
  · exact not_lt_of_ge (h.2 h1S) hlin_lt

end RealModAndChordLemma

/-! ### Phase-Domain Exponential and Quadratic Objectives -/

section PhaseDomainProblems

/-- Phase-domain exponential approximation objective corresponding to the normalized-delay
rewriting of the average squared Frobenius error. -/
noncomputable def phaseExpObj (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) : ℝ :=
  (1 / ((M * N : ℕ) : ℝ)) * (1 / (K : ℝ)) *
    ∑ k : Fin K, ∑ l : Fin nRF, ∑ m : Fin M, ∑ n : Fin N,
      ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
          pathPhaseCoeff M N (ψc l) m n) -
        Complex.exp (Complex.I * Real.pi * x l m n) *
          Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k * ϑ l m)‖ ^ 2

/-- Definitional unfolding lemma for `phaseExpObj`. -/
theorem phaseExpObj_def (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    phaseExpObj fc B K M N nRF ψc x ϑ =
      (1 / ((M * N : ℕ) : ℝ)) * (1 / (K : ℝ)) *
        ∑ k : Fin K, ∑ l : Fin nRF, ∑ m : Fin M, ∑ n : Fin N,
          ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
              pathPhaseCoeff M N (ψc l) m n) -
            Complex.exp (Complex.I * Real.pi * x l m n) *
              Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k * ϑ l m)‖ ^ 2 :=
  rfl

/-- `phaseExpObj` is always non-negative. -/
theorem phaseExpObj_nonneg (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    0 ≤ phaseExpObj fc B K M N nRF ψc x ϑ := by
  rw [phaseExpObj_def]; positivity

/-- Exact identity between `frobeniusApproxObj` and `phaseExpObj` evaluated at normalized delays
`normDelay fc (t l m)` when `0 < M`, `0 < N`, and `fc ≠ 0`. -/
theorem frobeniusApproxObj_eq_phaseExpObj {fc : ℝ} (B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : fc ≠ 0) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) :
    frobeniusApproxObj fc B K M N nRF ψc x t =
      phaseExpObj fc B K M N nRF ψc x (fun l m ↦ normDelay fc (t l m)) :=
  frobeniusApproxObj_eq_phaseExpSum B hM hN hfc ψc x t

/-- Feasible box `{p | ∀ l m, p.2 l m ∈ Set.Icc 0 ϑmax}` for joint phase-shifter and delay
variables `(x, ϑ)` (or `(x, t)`). -/
def delayBox {N : ℕ} (M nRF : ℕ) (ϑmax : ℝ) :
    Set ((Fin nRF → Fin M → Fin N → ℝ) × (Fin nRF → Fin M → ℝ)) :=
  {p | ∀ l m, p.2 l m ∈ Set.Icc 0 ϑmax}

/-- Definitional unfolding lemma for `delayBox`. -/
theorem delayBox_def {N : ℕ} (M nRF : ℕ) (ϑmax : ℝ) :
    delayBox (N := N) M nRF ϑmax = {p | ∀ l m, p.2 l m ∈ Set.Icc 0 ϑmax} := rfl

/-- Membership characterization for `delayBox`. -/
@[simp, grind =]
theorem mem_delayBox_iff {N M nRF : ℕ} {ϑmax : ℝ}
    {p : (Fin nRF → Fin M → Fin N → ℝ) × (Fin nRF → Fin M → ℝ)} :
    p ∈ delayBox M nRF ϑmax ↔ ∀ l m, p.2 l m ∈ Set.Icc 0 ϑmax := Iff.rfl

/-- Equivalence of box-constrained global minimizers between `frobeniusApproxObj` on
`delayBox M nRF tmax` and `phaseExpObj` on `delayBox M nRF (normDelayMax fc tmax)` when
`0 < M`, `0 < N`, and `0 < fc`. -/
theorem isMinOn_frobeniusApproxObj_iff_phaseExpObj {fc : ℝ} (B tmax : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : 0 < fc) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) :
    ((x, t) ∈ delayBox M nRF tmax ∧
      IsMinOn (fun p ↦ frobeniusApproxObj fc B K M N nRF ψc p.1 p.2)
        (delayBox M nRF tmax) (x, t)) ↔
      ((x, fun l m ↦ normDelay fc (t l m)) ∈ delayBox M nRF (normDelayMax fc tmax) ∧
        IsMinOn (fun p ↦ phaseExpObj fc B K M N nRF ψc p.1 p.2)
          (delayBox M nRF (normDelayMax fc tmax)) (x, fun l m ↦ normDelay fc (t l m))) := by
  have h2fc : 0 < 2 * fc := by positivity
  have hbox : (x, t) ∈ delayBox M nRF tmax ↔
      (x, fun l m ↦ normDelay fc (t l m)) ∈ delayBox M nRF (normDelayMax fc tmax) := by
    simp only [mem_delayBox_iff]
    exact forall₂_congr fun l m ↦ normDelay_mem_Icc_iff hfc (t l m) tmax
  constructor
  · rintro ⟨ht_mem, ht_min⟩
    refine ⟨hbox.mp ht_mem, fun ⟨x', ϑ'⟩ hϑ'_mem ↦ ?_⟩
    dsimp only at ht_min ⊢
    let t' : Fin nRF → Fin M → ℝ := fun l m ↦ ϑ' l m / (2 * fc)
    have hnd_eq : (fun l m ↦ normDelay fc (t' l m)) = ϑ' := by
      ext l m; simp only [t', normDelay_def]; field_simp [h2fc.ne']
    have ht'_mem : (x', t') ∈ delayBox M nRF tmax := fun l m ↦
      (normDelay_mem_Icc_iff hfc (t' l m) tmax).mpr
        (by rw [congrFun (congrFun hnd_eq l) m]; exact hϑ'_mem l m)
    have hle := ht_min ht'_mem
    change frobeniusApproxObj fc B K M N nRF ψc x t ≤
      frobeniusApproxObj fc B K M N nRF ψc x' t' at hle
    change phaseExpObj fc B K M N nRF ψc x (fun l m ↦ normDelay fc (t l m)) ≤
      phaseExpObj fc B K M N nRF ψc x' ϑ'
    rwa [frobeniusApproxObj_eq_phaseExpObj B hM hN hfc.ne' ψc x t,
      frobeniusApproxObj_eq_phaseExpObj B hM hN hfc.ne' ψc x' t', hnd_eq] at hle
  · rintro ⟨hϑ_mem, hϑ_min⟩
    refine ⟨hbox.mpr hϑ_mem, fun ⟨x', t'⟩ ht'_mem ↦ ?_⟩
    dsimp only at hϑ_min ⊢
    have hnd'_mem : (x', fun l m ↦ normDelay fc (t' l m)) ∈
        delayBox M nRF (normDelayMax fc tmax) := fun l m ↦
      (normDelay_mem_Icc_iff hfc (t' l m) tmax).mp (ht'_mem l m)
    have hle := hϑ_min hnd'_mem
    change phaseExpObj fc B K M N nRF ψc x (fun l m ↦ normDelay fc (t l m)) ≤
      phaseExpObj fc B K M N nRF ψc x' (fun l m ↦ normDelay fc (t' l m)) at hle
    change frobeniusApproxObj fc B K M N nRF ψc x t ≤
      frobeniusApproxObj fc B K M N nRF ψc x' t'
    rwa [← frobeniusApproxObj_eq_phaseExpObj B hM hN hfc.ne' ψc x t,
      ← frobeniusApproxObj_eq_phaseExpObj B hM hN hfc.ne' ψc x' t'] at hle

/-- `Optimization.argminOn` form of `isMinOn_frobeniusApproxObj_iff_phaseExpObj`. -/
theorem mem_argminOn_frobeniusApproxObj_iff_phaseExpObj {fc : ℝ} (B tmax : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : 0 < fc) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) :
    (x, t) ∈ Optimization.argminOn (delayBox M nRF tmax)
        (fun p ↦ frobeniusApproxObj fc B K M N nRF ψc p.1 p.2) ↔
      (x, fun l m ↦ normDelay fc (t l m)) ∈
        Optimization.argminOn (delayBox M nRF (normDelayMax fc tmax))
          (fun p ↦ phaseExpObj fc B K M N nRF ψc p.1 p.2) :=
  isMinOn_frobeniusApproxObj_iff_phaseExpObj B tmax hM hN hfc ψc x t

/-- Phase-domain quadratic approximation objective:
$\frac{1}{K} \sum_{k,l,m,n} (x_{n,m}^{(l)} - \zeta_k \vartheta_m^{(l)} +
\zeta_k \gamma_{n,m}^{(l)})^2$. -/
noncomputable def phaseQuadObj (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF, ∑ m : Fin M, ∑ n : Fin N,
    (x l m n - subcarrierRatio fc B K k * ϑ l m +
      subcarrierRatio fc B K k * pathPhaseCoeff M N (ψc l) m n) ^ 2

/-- Definitional unfolding lemma for `phaseQuadObj`. -/
theorem phaseQuadObj_def (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    phaseQuadObj fc B K M N nRF ψc x ϑ =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF, ∑ m : Fin M, ∑ n : Fin N,
        (x l m n - subcarrierRatio fc B K k * ϑ l m +
          subcarrierRatio fc B K k * pathPhaseCoeff M N (ψc l) m n) ^ 2 :=
  rfl

/-- `phaseQuadObj` is always non-negative. -/
theorem phaseQuadObj_nonneg (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    0 ≤ phaseQuadObj fc B K M N nRF ψc x ϑ := by
  rw [phaseQuadObj_def]; positivity

private lemma subcarrierRatio_witness_0 :
    subcarrierRatio 10 2 3 ⟨0, by decide⟩ = 14 / 15 := by
  rw [subcarrierRatio_def, subcarrierFreq_def]; norm_num

private lemma subcarrierRatio_witness_1 :
    subcarrierRatio 10 2 3 ⟨1, by decide⟩ = 1 := by
  rw [subcarrierRatio_def, subcarrierFreq_def]; norm_num

private lemma subcarrierRatio_witness_2 :
    subcarrierRatio 10 2 3 ⟨2, by decide⟩ = 16 / 15 := by
  rw [subcarrierRatio_def, subcarrierFreq_def]; norm_num

private lemma sum_fin33_real : (∑ n : Fin 33, (n : ℝ)) = 528 := by
  exact_mod_cast (by decide : (∑ n : Fin 33, (n : ℕ)) = 528)

private lemma phaseQuadObj_witness_sub (x : Fin 1 → Fin 1 → Fin 33 → ℝ) (ϑ : Fin 1 → Fin 1 → ℝ) :
    phaseQuadObj 10 2 3 1 33 1 (fun _ ↦ 1 / 2) x ϑ -
        phaseQuadObj 10 2 3 1 33 1 (fun _ ↦ 1 / 2) (fun _ _ n ↦ 1 - (n : ℝ) / 2) (fun _ _ ↦ 1) =
      (∑ n : Fin 33, (x 0 0 n - ϑ 0 0 + (n : ℝ) / 2) ^ 2) +
        (22 / 225 : ℝ) * (1 - ϑ 0 0) * (15 - ϑ 0 0) := by
  let θ : ℝ := ϑ 0 0
  have hpath : ∀ n : Fin 33, pathPhaseCoeff 1 33 (1 / 2) 0 n = (n : ℝ) / 2 := fun n ↦ by
    rw [pathPhaseCoeff_def]; simp only [Fin.val_zero, zero_mul, zero_add]; ring
  have hsingle : ∀ (x' : Fin 1 → Fin 1 → Fin 33 → ℝ) (ϑ' : Fin 1 → Fin 1 → ℝ),
      phaseQuadObj 10 2 3 1 33 1 (fun _ ↦ 1 / 2) x' ϑ' =
        (∑ n : Fin 33, (x' 0 0 n - ϑ' 0 0 + (n : ℝ) / 2) ^ 2) +
          (2 / 675 : ℝ) * ∑ n : Fin 33, ((n : ℝ) / 2 - ϑ' 0 0) ^ 2 := by
    intro x' ϑ'
    rw [phaseQuadObj_def]
    simp only [Fin.sum_univ_one]
    rw [Finset.sum_comm]
    have hinner : ∀ n : Fin 33,
        ∑ k : Fin 3,
          (x' 0 0 n - subcarrierRatio 10 2 3 k * ϑ' 0 0 +
            subcarrierRatio 10 2 3 k * pathPhaseCoeff 1 33 (1 / 2) 0 n) ^ 2 =
          3 * (x' 0 0 n - ϑ' 0 0 + (n : ℝ) / 2) ^ 2 +
            (2 / 225 : ℝ) * ((n : ℝ) / 2 - ϑ' 0 0) ^ 2 := by
      intro n
      rw [Fin.sum_univ_three]
      change (x' 0 0 n - subcarrierRatio 10 2 3 ⟨0, by decide⟩ * ϑ' 0 0 +
          subcarrierRatio 10 2 3 ⟨0, by decide⟩ * pathPhaseCoeff 1 33 (1 / 2) 0 n) ^ 2 +
        (x' 0 0 n - subcarrierRatio 10 2 3 ⟨1, by decide⟩ * ϑ' 0 0 +
          subcarrierRatio 10 2 3 ⟨1, by decide⟩ * pathPhaseCoeff 1 33 (1 / 2) 0 n) ^ 2 +
        (x' 0 0 n - subcarrierRatio 10 2 3 ⟨2, by decide⟩ * ϑ' 0 0 +
          subcarrierRatio 10 2 3 ⟨2, by decide⟩ * pathPhaseCoeff 1 33 (1 / 2) 0 n) ^ 2 = _
      rw [subcarrierRatio_witness_0, subcarrierRatio_witness_1, subcarrierRatio_witness_2, hpath n]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsingle x ϑ, hsingle (fun _ _ n ↦ 1 - (n : ℝ) / 2) (fun _ _ ↦ 1)]
  have hstar_zero : ∑ n : Fin 33, ((1 - (n : ℝ) / 2) - (1 : ℝ) + (n : ℝ) / 2) ^ 2 = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by ring
  have hdiff_sum :
      ∑ n : Fin 33, ((n : ℝ) / 2 - θ) ^ 2 - ∑ n : Fin 33, ((n : ℝ) / 2 - 1) ^ 2 =
        33 * (1 - θ) * (15 - θ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ n : Fin 33, ((n : ℝ) / 2 - θ) ^ 2 - ((n : ℝ) / 2 - 1) ^ 2 =
        (1 - θ) * ((n : ℝ) - (θ + 1)) := fun n ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_fin33_real,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hstar_zero, zero_add]
  change (∑ n : Fin 33, (x 0 0 n - θ + (n : ℝ) / 2) ^ 2) +
      (2 / 675 : ℝ) * ∑ n : Fin 33, ((n : ℝ) / 2 - θ) ^ 2 -
      (2 / 675 : ℝ) * ∑ n : Fin 33, ((n : ℝ) / 2 - 1) ^ 2 = _
  have hmul :
      (2 / 675 : ℝ) * ∑ n : Fin 33, ((n : ℝ) / 2 - θ) ^ 2 -
          (2 / 675 : ℝ) * ∑ n : Fin 33, ((n : ℝ) / 2 - 1) ^ 2 =
        (2 / 675 : ℝ) * (∑ n : Fin 33, ((n : ℝ) / 2 - θ) ^ 2 -
          ∑ n : Fin 33, ((n : ℝ) / 2 - 1) ^ 2) := by ring
  linarith [hmul, hdiff_sum]

private lemma exp_phase_term_eq (ζ γ x ϑ : ℝ) :
    ‖Complex.exp (-Complex.I * Real.pi * ζ * γ) -
        Complex.exp (Complex.I * Real.pi * x) * Complex.exp (-Complex.I * Real.pi * ζ * ϑ)‖ ^ 2 =
      4 * Real.sin ((Real.pi / 2) * (x - ζ * ϑ + ζ * γ)) ^ 2 := by
  have hmul : Complex.exp (Complex.I * Real.pi * x) * Complex.exp (-Complex.I * Real.pi * ζ * ϑ) =
      Complex.exp (Complex.I * ((Real.pi * (x - ζ * ϑ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hleft : Complex.exp (-Complex.I * Real.pi * ζ * γ) =
      Complex.exp (Complex.I * ((-Real.pi * ζ * γ : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hleft, hmul, norm_exp_sub_exp_sq_eq]
  have harg : ((-Real.pi * ζ * γ) - Real.pi * (x - ζ * ϑ)) / 2 =
      -((Real.pi / 2) * (x - ζ * ϑ + ζ * γ)) := by ring
  rw [harg, Real.sin_neg, neg_sq]

private lemma witness_last32_sum (x : ℝ) :
    ∑ k : Fin 3, ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k *
          pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32)) -
        Complex.exp (Complex.I * Real.pi * x) *
          Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k * ((1 : ℝ) : ℂ))‖ ^ 2 =
      4 * Real.sin ((Real.pi / 2) * (x - 14 / 15 + 14 / 15 * 16)) ^ 2 +
        4 * Real.sin ((Real.pi / 2) * (x - 1 + 1 * 16)) ^ 2 +
        4 * Real.sin ((Real.pi / 2) * (x - 16 / 15 + 16 / 15 * 16)) ^ 2 := by
  have hγ32 : pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32) = 16 := by
    rw [pathPhaseCoeff_def]; simp; norm_num
  rw [Fin.sum_univ_three]
  change ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 ⟨0, by decide⟩ *
          pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32)) -
        Complex.exp (Complex.I * Real.pi * x) *
          Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 ⟨0, by decide⟩ *
            ((1 : ℝ) : ℂ))‖ ^ 2 +
      ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 ⟨1, by decide⟩ *
          pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32)) -
        Complex.exp (Complex.I * Real.pi * x) *
          Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 ⟨1, by decide⟩ *
            ((1 : ℝ) : ℂ))‖ ^ 2 +
      ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 ⟨2, by decide⟩ *
          pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32)) -
        Complex.exp (Complex.I * Real.pi * x) *
          Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 ⟨2, by decide⟩ *
            ((1 : ℝ) : ℂ))‖ ^ 2 = _
  rw [exp_phase_term_eq, exp_phase_term_eq, exp_phase_term_eq,
    subcarrierRatio_witness_0, subcarrierRatio_witness_1, subcarrierRatio_witness_2, hγ32]
  simp only [mul_one]

/-- Counterexample showing that minimizing the phase-domain quadratic objective `phaseQuadObj` on
`delayBox` is not equivalent to minimizing `frobeniusApproxObj` or `phaseExpObj`: for `fc = 10`,
`B = 2`, `K = 3`, `M = 1`, `N = 33`, `nRF = 1`, `ψc = 1/2`, and `tmax = 1/20` (`ϑmax = 1`),
`(xStar, ϑMaxMat)` is the unique strict global minimizer of `phaseQuadObj` on `delayBox 1 1 1`,
yet `(xAlt, tMaxMat)` (resp. `(xAlt, ϑMaxMat)`) is box-feasible and attains a strictly smaller
`frobeniusApproxObj` (resp. `phaseExpObj`) value than `(xStar, tMaxMat)`. -/
theorem lemma_eq6_eq7_not_equivalent :
    let ψc : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let tMaxMat : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (1 / 20 : ℝ)
    let ϑMaxMat : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ)
    let xStar : Fin 1 → Fin 1 → Fin 33 → ℝ := fun _ _ n ↦ 1 - (n : ℝ) / 2
    let xAlt : Fin 1 → Fin 1 → Fin 33 → ℝ :=
      fun l m n ↦ if (n : ℕ) = 32 then xStar l m n + 1 else xStar l m n
    (xStar, ϑMaxMat) ∈ delayBox 1 1 1 ∧
      (∀ (x : Fin 1 → Fin 1 → Fin 33 → ℝ) (ϑ : Fin 1 → Fin 1 → ℝ),
        (x, ϑ) ∈ delayBox 1 1 1 → (x, ϑ) ≠ (xStar, ϑMaxMat) →
        phaseQuadObj 10 2 3 1 33 1 ψc xStar ϑMaxMat <
          phaseQuadObj 10 2 3 1 33 1 ψc x ϑ) ∧
      (xStar, tMaxMat) ∈ delayBox 1 1 (1 / 20) ∧
      (xAlt, tMaxMat) ∈ delayBox 1 1 (1 / 20) ∧
      frobeniusApproxObj 10 2 3 1 33 1 ψc xAlt tMaxMat <
        frobeniusApproxObj 10 2 3 1 33 1 ψc xStar tMaxMat ∧
      phaseExpObj 10 2 3 1 33 1 ψc xAlt ϑMaxMat <
        phaseExpObj 10 2 3 1 33 1 ψc xStar ϑMaxMat := by
  dsimp only
  let ψc : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let tMaxMat : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (1 / 20 : ℝ)
  let ϑMaxMat : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ)
  let xStar : Fin 1 → Fin 1 → Fin 33 → ℝ := fun _ _ n ↦ 1 - (n : ℝ) / 2
  let xAlt : Fin 1 → Fin 1 → Fin 33 → ℝ :=
    fun l m n ↦ if (n : ℕ) = 32 then xStar l m n + 1 else xStar l m n
  have hθ_mem : (xStar, ϑMaxMat) ∈ delayBox 1 1 1 := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have ht_mem : (xStar, tMaxMat) ∈ delayBox 1 1 (1 / 20) := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have ht_alt_mem : (xAlt, tMaxMat) ∈ delayBox 1 1 (1 / 20) := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hstrict : ∀ (x : Fin 1 → Fin 1 → Fin 33 → ℝ) (ϑ : Fin 1 → Fin 1 → ℝ),
      (x, ϑ) ∈ delayBox 1 1 1 → (x, ϑ) ≠ (xStar, ϑMaxMat) →
      phaseQuadObj 10 2 3 1 33 1 ψc xStar ϑMaxMat <
        phaseQuadObj 10 2 3 1 33 1 ψc x ϑ := by
    intro x ϑ hmem hne
    have hdiff := phaseQuadObj_witness_sub x ϑ
    rcases hmem 0 0 with ⟨h0, h1⟩
    have hsum_nn : 0 ≤ ∑ n : Fin 33, (x 0 0 n - ϑ 0 0 + (n : ℝ) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpen_nn : 0 ≤ (22 / 225 : ℝ) * (1 - ϑ 0 0) * (15 - ϑ 0 0) := by
      have ha : 0 ≤ 1 - ϑ 0 0 := sub_nonneg.mpr h1
      have hb : 0 ≤ 15 - ϑ 0 0 := by linarith
      positivity
    by_cases hθ1 : ϑ 0 0 = 1
    · have hx_ne : x ≠ xStar := fun hx ↦ hne <| by
        ext l m n
        · simp [hx]
        · have hl := Subsingleton.elim l 0; have hm := Subsingleton.elim m 0
          subst hl hm; exact hθ1
      have hcoord : ∃ n : Fin 33, x 0 0 n ≠ xStar 0 0 n := by
        by_contra hnot; push Not at hnot; apply hx_ne
        ext l m n; have hl := Subsingleton.elim l 0; have hm := Subsingleton.elim m 0
        subst hl hm; exact hnot n
      obtain ⟨n₀, hn₀⟩ := hcoord
      have hterm_pos : 0 < (x 0 0 n₀ - ϑ 0 0 + (n₀ : ℝ) / 2) ^ 2 :=
        sq_pos_of_ne_zero fun heq ↦ hn₀ (by dsimp [xStar]; linarith [hθ1])
      have hsum_pos : 0 < ∑ n : Fin 33, (x 0 0 n - ϑ 0 0 + (n : ℝ) / 2) ^ 2 :=
        lt_of_lt_of_le hterm_pos <| Finset.single_le_sum
          (f := fun n : Fin 33 ↦ (x 0 0 n - ϑ 0 0 + (n : ℝ) / 2) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n₀)
      linarith
    · have ha : 0 < 1 - ϑ 0 0 := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
      have hb : 0 < 15 - ϑ 0 0 := by linarith
      have hpen_pos : 0 < (22 / 225 : ℝ) * (1 - ϑ 0 0) * (15 - ϑ 0 0) := by positivity
      linarith
  have hphase_lt : phaseExpObj 10 2 3 1 33 1 ψc xAlt ϑMaxMat <
      phaseExpObj 10 2 3 1 33 1 ψc xStar ϑMaxMat := by
    let term : (Fin 1 → Fin 1 → Fin 33 → ℝ) → Fin 33 → ℝ := fun x n ↦
      ∑ k : Fin 3, ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k *
          pathPhaseCoeff 1 33 (1 / 2) 0 n) -
        Complex.exp (Complex.I * Real.pi * x 0 0 n) *
          Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k * ((1 : ℝ) : ℂ))‖ ^ 2
    have hrewrite : ∀ x : Fin 1 → Fin 1 → Fin 33 → ℝ,
        phaseExpObj 10 2 3 1 33 1 ψc x ϑMaxMat =
          (1 / 99 : ℝ) * ((∑ n : Fin 32, term x n.castSucc) + term x (Fin.last 32)) := by
      intro x
      rw [phaseExpObj_def]
      simp only [Fin.sum_univ_one]
      rw [Finset.sum_comm]
      have hsplit := Fin.sum_univ_castSucc (term x)
      change (1 / ((1 * 33 : ℕ) : ℝ)) * (1 / (3 : ℝ)) * (∑ n : Fin 33, term x n) = _
      rw [hsplit]; norm_num
    have hinit : ∑ n : Fin 32, term xAlt n.castSucc = ∑ n : Fin 32, term xStar n.castSucc := by
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hx : xAlt 0 0 n.castSucc = xStar 0 0 n.castSucc := by
        dsimp [xAlt]; exact ite_eq_right (Nat.ne_of_lt n.isLt)
      rw [hx]
    have hx_alt32 : xAlt 0 0 (Fin.last 32) = -14 := by
      dsimp [xAlt, xStar]; norm_num
    have hx_star32 : xStar 0 0 (Fin.last 32) = -15 := by
      dsimp [xStar]; norm_num
    have hlast_alt : term xAlt (Fin.last 32) = 4 := by
      change (∑ k : Fin 3, ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k *
            pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32)) -
          Complex.exp (Complex.I * Real.pi * xAlt 0 0 (Fin.last 32)) *
            Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k *
              ((1 : ℝ) : ℂ))‖ ^ 2) = 4
      rw [witness_last32_sum, hx_alt32]
      rw [show (Real.pi / 2) * (-14 - 14 / 15 + 14 / 15 * 16) = 0 by ring,
        show (Real.pi / 2) * (-14 - 1 + 1 * 16) = Real.pi / 2 by ring,
        show (Real.pi / 2) * (-14 - 16 / 15 + 16 / 15 * 16) = Real.pi by ring,
        Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi]
      norm_num
    have hlast_star : term xStar (Fin.last 32) = 8 := by
      change (∑ k : Fin 3, ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k *
            pathPhaseCoeff 1 33 (1 / 2) 0 (Fin.last 32)) -
          Complex.exp (Complex.I * Real.pi * xStar 0 0 (Fin.last 32)) *
            Complex.exp (-Complex.I * Real.pi * subcarrierRatio 10 2 3 k *
              ((1 : ℝ) : ℂ))‖ ^ 2) = 8
      rw [witness_last32_sum, hx_star32]
      rw [show (Real.pi / 2) * (-15 - 14 / 15 + 14 / 15 * 16) = -(Real.pi / 2) by ring,
        show (Real.pi / 2) * (-15 - 1 + 1 * 16) = 0 by ring,
        show (Real.pi / 2) * (-15 - 16 / 15 + 16 / 15 * 16) = Real.pi / 2 by ring,
        Real.sin_neg, neg_sq, Real.sin_zero, Real.sin_pi_div_two]
      norm_num
    rw [hrewrite xAlt, hrewrite xStar, hinit, hlast_alt, hlast_star]
    linarith
  have hnd : (fun l m ↦ normDelay 10 (tMaxMat l m)) = ϑMaxMat := by
    ext l m; dsimp [tMaxMat, ϑMaxMat]; rw [normDelay_def]; norm_num
  have hfrob_lt : frobeniusApproxObj 10 2 3 1 33 1 ψc xAlt tMaxMat <
      frobeniusApproxObj 10 2 3 1 33 1 ψc xStar tMaxMat := by
    rw [frobeniusApproxObj_eq_phaseExpObj 2 (by decide) (by decide) (by norm_num) ψc xAlt tMaxMat,
      frobeniusApproxObj_eq_phaseExpObj 2 (by decide) (by decide) (by norm_num) ψc xStar tMaxMat,
      hnd]
    exact hphase_lt
  exact ⟨hθ_mem, hstrict, ht_mem, ht_alt_mem, hfrob_lt, hphase_lt⟩

end PhaseDomainProblems

/-! ### Composite Matrix Reformulation -/

section MatrixReformulation

/-- Composite column vector $\mathbf{a}_m^{(l)} = [\mathbf{x}_m^{(l)T}, \vartheta_m^{(l)}]^T \in
\mathbb{R}^{N+1}$ formed by appending scalar `ϑ` to `x : Fin N → ℝ`. -/
def compositeVec {N : ℕ} (x : Fin N → ℝ) (ϑ : ℝ) : Fin (N + 1) → ℝ := Fin.snoc x ϑ

/-- Definitional unfolding lemma for `compositeVec`. -/
theorem compositeVec_def {N : ℕ} (x : Fin N → ℝ) (ϑ : ℝ) :
    compositeVec x ϑ = Fin.snoc x ϑ := rfl

/-- Leading `N` entries of `compositeVec x ϑ` recover `x`. -/
@[simp]
theorem compositeVec_castSucc {N : ℕ} (x : Fin N → ℝ) (ϑ : ℝ) (n : Fin N) :
    compositeVec x ϑ n.castSucc = x n := by
  rw [compositeVec_def, Fin.snoc_castSucc]

/-- Last entry of `compositeVec x ϑ` recovers `ϑ`. -/
@[simp]
theorem compositeVec_last {N : ℕ} (x : Fin N → ℝ) (ϑ : ℝ) :
    compositeVec x ϑ (Fin.last N) = ϑ := by
  rw [compositeVec_def, Fin.snoc_last]

/-- Composite `(N + 1) × M` matrix whose `m`-th column is `compositeVec (x m) (ϑ m)`. -/
def compositeMat {M N : ℕ} (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) :
    Matrix (Fin (N + 1)) (Fin M) ℝ :=
  Matrix.of fun r m ↦ compositeVec (x m) (ϑ m) r

/-- Definitional unfolding lemma for `compositeMat`. -/
theorem compositeMat_def {M N : ℕ} (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) :
    compositeMat x ϑ = Matrix.of fun r m ↦ compositeVec (x m) (ϑ m) r := rfl

/-- Entrywise evaluation of `compositeMat`. -/
@[simp]
theorem compositeMat_apply {M N : ℕ} (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ)
    (r : Fin (N + 1)) (m : Fin M) :
    compositeMat x ϑ r m = compositeVec (x m) (ϑ m) r := rfl

/-- Entry `(n.castSucc, m)` of `compositeMat x ϑ` equals `x m n`. -/
theorem compositeMat_castSucc {M N : ℕ} (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ)
    (n : Fin N) (m : Fin M) :
    compositeMat x ϑ n.castSucc m = x m n := by simp

/-- Entry `(Fin.last N, m)` of `compositeMat x ϑ` equals `ϑ m`. -/
theorem compositeMat_last {M N : ℕ} (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) (m : Fin M) :
    compositeMat x ϑ (Fin.last N) m = ϑ m := by simp

/-- Equivalence between `(Fin M → Fin N → ℝ) × (Fin M → ℝ)` and `Matrix (Fin (N + 1)) (Fin M) ℝ`
via `compositeMat`. -/
def compositeMatEquiv (M N : ℕ) :
    ((Fin M → Fin N → ℝ) × (Fin M → ℝ)) ≃ Matrix (Fin (N + 1)) (Fin M) ℝ where
  toFun p := compositeMat p.1 p.2
  invFun A := (fun m n ↦ A n.castSucc m, fun m ↦ A (Fin.last N) m)
  left_inv p := by rcases p with ⟨x, ϑ⟩; ext m n <;> simp
  right_inv A := by ext r m; refine Fin.lastCases ?_ (fun n ↦ ?_) r <;> simp

/-- Forward evaluation of `compositeMatEquiv`. -/
@[simp]
theorem compositeMatEquiv_apply (M N : ℕ) (p : (Fin M → Fin N → ℝ) × (Fin M → ℝ)) :
    compositeMatEquiv M N p = compositeMat p.1 p.2 := rfl

/-- Inverse evaluation of `compositeMatEquiv`. -/
@[simp]
theorem compositeMatEquiv_symm_apply (M N : ℕ) (A : Matrix (Fin (N + 1)) (Fin M) ℝ) :
    (compositeMatEquiv M N).symm A = (fun m n ↦ A n.castSucc m, fun m ↦ A (Fin.last N) m) := rfl

/-- Family equivalence across `nRF` RF chains induced by `compositeMatEquiv`. -/
def compositeMatFamilyEquiv (M N nRF : ℕ) :
    ((Fin nRF → Fin M → Fin N → ℝ) × (Fin nRF → Fin M → ℝ)) ≃
      (Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) where
  toFun p l := compositeMat (p.1 l) (p.2 l)
  invFun A := (fun l m n ↦ A l n.castSucc m, fun l m ↦ A l (Fin.last N) m)
  left_inv p := by rcases p with ⟨x, ϑ⟩; ext l m n <;> simp
  right_inv A := by ext l r m; refine Fin.lastCases ?_ (fun n ↦ ?_) r <;> simp

/-- Forward evaluation of `compositeMatFamilyEquiv`. -/
@[simp]
theorem compositeMatFamilyEquiv_apply (M N nRF : ℕ)
    (p : (Fin nRF → Fin M → Fin N → ℝ) × (Fin nRF → Fin M → ℝ)) (l : Fin nRF) :
    compositeMatFamilyEquiv M N nRF p l = compositeMat (p.1 l) (p.2 l) := rfl

/-- Inverse evaluation of `compositeMatFamilyEquiv`. -/
@[simp]
theorem compositeMatFamilyEquiv_symm_apply (M N nRF : ℕ)
    (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :
    (compositeMatFamilyEquiv M N nRF).symm A =
      (fun l m n ↦ A l n.castSucc m, fun l m ↦ A l (Fin.last N) m) := rfl

/-- Subcarrier design matrix $\mathbf{C}_k = [\mathbf{I}_N, -\zeta_k \mathbf{1}_N]$ of size
`N × (N + 1)`. -/
noncomputable def subcarrierDesignMat (fc B : ℝ) (K N : ℕ) (k : Fin K) :
    Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i r ↦ Fin.lastCases (-subcarrierRatio fc B K k) (fun j ↦ if i = j then 1 else 0) r

/-- Definitional unfolding lemma for `subcarrierDesignMat`. -/
theorem subcarrierDesignMat_def (fc B : ℝ) (K N : ℕ) (k : Fin K) :
    subcarrierDesignMat fc B K N k =
      Matrix.of fun i r ↦
        Fin.lastCases (-subcarrierRatio fc B K k) (fun j ↦ if i = j then 1 else 0) r := rfl

/-- Entrywise evaluation of `subcarrierDesignMat`. -/
theorem subcarrierDesignMat_apply (fc B : ℝ) (K N : ℕ) (k : Fin K)
    (i : Fin N) (r : Fin (N + 1)) :
    subcarrierDesignMat fc B K N k i r =
      Fin.lastCases (-subcarrierRatio fc B K k) (fun j ↦ if i = j then 1 else 0) r := rfl

/-- Entry `(i, j.castSucc)` of `subcarrierDesignMat` equals `(1 : Matrix (Fin N) (Fin N) ℝ) i j`. -/
@[simp]
theorem subcarrierDesignMat_apply_castSucc (fc B : ℝ) (K N : ℕ) (k : Fin K) (i j : Fin N) :
    subcarrierDesignMat fc B K N k i j.castSucc = if i = j then 1 else 0 := by
  rw [subcarrierDesignMat_apply, Fin.lastCases_castSucc]

/-- Entry `(i, Fin.last N)` of `subcarrierDesignMat` equals `-subcarrierRatio fc B K k`. -/
@[simp]
theorem subcarrierDesignMat_apply_last (fc B : ℝ) (K N : ℕ) (k : Fin K) (i : Fin N) :
    subcarrierDesignMat fc B K N k i (Fin.last N) = -subcarrierRatio fc B K k := by
  rw [subcarrierDesignMat_apply, Fin.lastCases_last]

/-- Reference phase matrix $\mathbf{B}_k^{(l)}$ of size `N × M` with `(n, m)` entry
$-\zeta_k \gamma_{n,m}^{(l)}$. -/
noncomputable def phaseRefMat (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (k : Fin K) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun n m ↦ -subcarrierRatio fc B K k * pathPhaseCoeff M N ψc m n

/-- Definitional unfolding lemma for `phaseRefMat`. -/
theorem phaseRefMat_def (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (k : Fin K) :
    phaseRefMat fc B K M N ψc k =
      Matrix.of fun n m ↦ -subcarrierRatio fc B K k * pathPhaseCoeff M N ψc m n := rfl

/-- Entrywise evaluation of `phaseRefMat`. -/
@[simp]
theorem phaseRefMat_apply (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (k : Fin K)
    (n : Fin N) (m : Fin M) :
    phaseRefMat fc B K M N ψc k n m = -subcarrierRatio fc B K k * pathPhaseCoeff M N ψc m n := rfl

/-- Standard basis vector $\mathbf{e}_{N+1} = [\mathbf{0}_N^T, 1]^T \in \mathbb{R}^{N+1}$. -/
def unitLastVec (N : ℕ) : Fin (N + 1) → ℝ := Pi.single (Fin.last N) 1

/-- Definitional unfolding lemma for `unitLastVec`. -/
theorem unitLastVec_def (N : ℕ) : unitLastVec N = Pi.single (Fin.last N) 1 := rfl

/-- Entrywise evaluation of `unitLastVec`. -/
theorem unitLastVec_apply (N : ℕ) (r : Fin (N + 1)) :
    unitLastVec N r = if r = Fin.last N then 1 else 0 := by
  rw [unitLastVec_def, Pi.single_apply]

/-- Every leading coordinate `j.castSucc` of `unitLastVec N` vanishes. -/
@[simp]
theorem unitLastVec_castSucc (N : ℕ) (j : Fin N) : unitLastVec N j.castSucc = 0 := by
  rw [unitLastVec_apply, ite_eq_right (Fin.castSucc_ne_last j)]

/-- The last coordinate of `unitLastVec N` equals `1`. -/
@[simp]
theorem unitLastVec_last (N : ℕ) : unitLastVec N (Fin.last N) = 1 := by
  rw [unitLastVec_apply, ite_eq_left rfl]

/-- Left dot product with `unitLastVec N` extracts the last coordinate `a (Fin.last N)`. -/
@[simp]
theorem unitLastVec_dotProduct {N : ℕ} (a : Fin (N + 1) → ℝ) :
    unitLastVec N ⬝ᵥ a = a (Fin.last N) := by
  rw [unitLastVec_def, single_dotProduct, one_mul]

/-- Right dot product with `unitLastVec N` extracts the last coordinate `a (Fin.last N)`. -/
@[simp]
theorem dotProduct_unitLastVec {N : ℕ} (a : Fin (N + 1) → ℝ) :
    a ⬝ᵥ unitLastVec N = a (Fin.last N) := by
  rw [dotProduct_comm, unitLastVec_dotProduct]

/-- Matrix reformulation objective $\frac{1}{K} \sum_{k,l} \|\mathbf{C}_k \mathbf{A}_l -
\mathbf{B}_k^{(l)}\|_F^2$. -/
noncomputable def matrixPhaseObj (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF,
    ‖subcarrierDesignMat fc B K N k * A l - phaseRefMat fc B K M N (ψc l) k‖ ^ 2

/-- Definitional unfolding lemma for `matrixPhaseObj`. -/
theorem matrixPhaseObj_def (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :
    matrixPhaseObj fc B K M N nRF ψc A =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF,
        ‖subcarrierDesignMat fc B K N k * A l - phaseRefMat fc B K M N (ψc l) k‖ ^ 2 := rfl

/-- `matrixPhaseObj` is always non-negative. -/
theorem matrixPhaseObj_nonneg (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :
    0 ≤ matrixPhaseObj fc B K M N nRF ψc A := by
  rw [matrixPhaseObj_def]; positivity

/-- Delay-box feasible set `{A | ∀ l m, A l (Fin.last N) m ∈ Set.Icc 0 ϑmax}` for matrix
variables `A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ`. -/
def matrixDelayBox (M N nRF : ℕ) (ϑmax : ℝ) :
    Set (Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :=
  {A | ∀ l m, A l (Fin.last N) m ∈ Set.Icc 0 ϑmax}

/-- Definitional unfolding lemma for `matrixDelayBox`. -/
theorem matrixDelayBox_def (M N nRF : ℕ) (ϑmax : ℝ) :
    matrixDelayBox M N nRF ϑmax = {A | ∀ l m, A l (Fin.last N) m ∈ Set.Icc 0 ϑmax} := rfl

/-- Membership characterization for `matrixDelayBox`. -/
@[simp, grind =]
theorem mem_matrixDelayBox_iff {M N nRF : ℕ} {ϑmax : ℝ}
    {A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ} :
    A ∈ matrixDelayBox M N nRF ϑmax ↔ ∀ l m, A l (Fin.last N) m ∈ Set.Icc 0 ϑmax := Iff.rfl

/-- Row-vector form of `matrixDelayBox` matching $\mathbf{0}_M^T \preceq \mathbf{e}_{N+1}^T
\mathbf{A}_l \preceq \vartheta_{\max} \mathbf{1}_M^T$. -/
theorem mem_matrixDelayBox_iff_vecMul {M N nRF : ℕ} {ϑmax : ℝ}
    {A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ} :
    A ∈ matrixDelayBox M N nRF ϑmax ↔
      ∀ l m, (unitLastVec N ᵥ* A l) m ∈ Set.Icc 0 ϑmax := by
  refine forall₂_congr fun l m ↦ ?_
  have hvm : (unitLastVec N ᵥ* A l) m = A l (Fin.last N) m := by
    rw [Matrix.vecMul, unitLastVec_def, single_dotProduct, one_mul]
  rw [hvm]

/-- `compositeMatFamilyEquiv` identifies `delayBox` with `matrixDelayBox`. -/
theorem compositeMatFamilyEquiv_mem_matrixDelayBox_iff {M N nRF : ℕ} {ϑmax : ℝ}
    (p : (Fin nRF → Fin M → Fin N → ℝ) × (Fin nRF → Fin M → ℝ)) :
    compositeMatFamilyEquiv M N nRF p ∈ matrixDelayBox M N nRF ϑmax ↔
      p ∈ delayBox M nRF ϑmax := by
  simp only [mem_matrixDelayBox_iff, compositeMatFamilyEquiv_apply, compositeMat_last,
    mem_delayBox_iff]

private lemma norm_sq_real_matrix {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = ∑ i : m, ∑ j : n, (X i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma subcarrierDesignMat_mul_compositeMat_sub_apply (fc B : ℝ) (K M N : ℕ)
    (ψc : ℝ) (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) (k : Fin K) (n : Fin N) (m : Fin M) :
    (subcarrierDesignMat fc B K N k * compositeMat x ϑ - phaseRefMat fc B K M N ψc k) n m =
      x m n - subcarrierRatio fc B K k * ϑ m +
        subcarrierRatio fc B K k * pathPhaseCoeff M N ψc m n := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, subcarrierDesignMat_apply_last,
    compositeMat_last, phaseRefMat_apply]
  have hsum : ∑ j : Fin N, subcarrierDesignMat fc B K N k n j.castSucc *
        compositeMat x ϑ j.castSucc m = x m n := by
    simp only [subcarrierDesignMat_apply_castSucc, compositeMat_apply, compositeVec_castSucc,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum]; ring

/-- Exact equality between the matrix reformulation objective `matrixPhaseObj` evaluated at
`compositeMat` and the phase-domain quadratic objective `phaseQuadObj`. -/
theorem matrixPhaseObj_compositeMat (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    matrixPhaseObj fc B K M N nRF ψc (fun l ↦ compositeMat (x l) (ϑ l)) =
      phaseQuadObj fc B K M N nRF ψc x ϑ := by
  rw [matrixPhaseObj_def, phaseQuadObj_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [norm_sq_real_matrix, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [subcarrierDesignMat_mul_compositeMat_sub_apply]

/-- Exact equivalence of box-constrained global minimizers between `phaseQuadObj` and
`matrixPhaseObj` via `compositeMatFamilyEquiv`. -/
theorem isMinOn_phaseQuadObj_iff_matrixPhaseObj (fc B ϑmax : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    ((x, ϑ) ∈ delayBox M nRF ϑmax ∧
      IsMinOn (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2)
        (delayBox M nRF ϑmax) (x, ϑ)) ↔
      (compositeMatFamilyEquiv M N nRF (x, ϑ) ∈ matrixDelayBox M N nRF ϑmax ∧
        IsMinOn (matrixPhaseObj fc B K M N nRF ψc)
          (matrixDelayBox M N nRF ϑmax) (compositeMatFamilyEquiv M N nRF (x, ϑ))) := by
  rw [compositeMatFamilyEquiv_mem_matrixDelayBox_iff (M := M) (N := N) (nRF := nRF)]
  refine and_congr_right fun _ ↦ ⟨fun hmin A hA ↦ ?_, fun hmin ⟨x', ϑ'⟩ h' ↦ ?_⟩
  · have hsymm : (compositeMatFamilyEquiv M N nRF).symm A ∈ delayBox M nRF ϑmax := by
      rw [← compositeMatFamilyEquiv_mem_matrixDelayBox_iff, Equiv.apply_symm_apply]; exact hA
    have hle := hmin hsymm
    change phaseQuadObj fc B K M N nRF ψc x ϑ ≤
      phaseQuadObj fc B K M N nRF ψc ((compositeMatFamilyEquiv M N nRF).symm A).1
        ((compositeMatFamilyEquiv M N nRF).symm A).2 at hle
    have hright : matrixPhaseObj fc B K M N nRF ψc A =
        phaseQuadObj fc B K M N nRF ψc ((compositeMatFamilyEquiv M N nRF).symm A).1
          ((compositeMatFamilyEquiv M N nRF).symm A).2 := by
      have happ := congrArg (matrixPhaseObj fc B K M N nRF ψc)
        ((compositeMatFamilyEquiv M N nRF).apply_symm_apply A)
      rw [← happ]; exact matrixPhaseObj_compositeMat fc B K M N nRF ψc _ _
    change matrixPhaseObj fc B K M N nRF ψc (fun l ↦ compositeMat (x l) (ϑ l)) ≤
      matrixPhaseObj fc B K M N nRF ψc A
    rw [matrixPhaseObj_compositeMat, hright]; exact hle
  · have hle := hmin ((compositeMatFamilyEquiv_mem_matrixDelayBox_iff (x', ϑ')).mpr h')
    change matrixPhaseObj fc B K M N nRF ψc (fun l ↦ compositeMat (x l) (ϑ l)) ≤
      matrixPhaseObj fc B K M N nRF ψc (fun l ↦ compositeMat (x' l) (ϑ' l)) at hle
    rwa [matrixPhaseObj_compositeMat, matrixPhaseObj_compositeMat] at hle

/-- `Optimization.argminOn` form of `isMinOn_phaseQuadObj_iff_matrixPhaseObj`. -/
theorem mem_argminOn_phaseQuadObj_iff_matrixPhaseObj (fc B ϑmax : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    (x, ϑ) ∈ Optimization.argminOn (delayBox M nRF ϑmax)
        (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2) ↔
      compositeMatFamilyEquiv M N nRF (x, ϑ) ∈
        Optimization.argminOn (matrixDelayBox M N nRF ϑmax) (matrixPhaseObj fc B K M N nRF ψc) :=
  isMinOn_phaseQuadObj_iff_matrixPhaseObj fc B ϑmax K M N nRF ψc x ϑ

end MatrixReformulation

/-! ### Decoupled Linearly Constrained Quadratic Program -/

section DecoupledLCQP

/-- Averaged Gram matrix $\mathbf{C} = \frac{1}{K} \sum_{k=1}^K \mathbf{C}_k^T \mathbf{C}_k \in
\mathbb{R}^{(N+1) \times (N+1)}$. -/
noncomputable def hessianMat (fc B : ℝ) (K N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / (K : ℝ)) •
    ∑ k : Fin K, (subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k

/-- Definitional unfolding lemma for `hessianMat`. -/
theorem hessianMat_def (fc B : ℝ) (K N : ℕ) :
    hessianMat fc B K N = (1 / (K : ℝ)) •
      ∑ k : Fin K, (subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k := rfl

/-- Entrywise evaluation of `hessianMat`. -/
theorem hessianMat_apply (fc B : ℝ) (K N : ℕ) (i j : Fin (N + 1)) :
    hessianMat fc B K N i j =
      (1 / (K : ℝ)) *
        ∑ k : Fin K, ((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k) i j := by
  simp only [hessianMat_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- `hessianMat fc B K N` is symmetric. -/
theorem hessianMat_isSymm (fc B : ℝ) (K N : ℕ) : (hessianMat fc B K N).IsSymm := by
  rw [Matrix.IsSymm, hessianMat_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_transpose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) (a : n → ℝ) :
    a ⬝ᵥ ((Cᵀ * C) *ᵥ a) = (C *ᵥ a) ⬝ᵥ (C *ᵥ a) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

private lemma hessianMat_quad_eq (fc B : ℝ) (K N : ℕ) (a : Fin (N + 1) → ℝ) :
    a ⬝ᵥ (hessianMat fc B K N *ᵥ a) =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        a ⬝ᵥ (((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k) *ᵥ a) := by
  rw [hessianMat_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hsum_mv : (∑ k : Fin K, (subcarrierDesignMat fc B K N k)ᵀ *
      subcarrierDesignMat fc B K N k) *ᵥ a =
      ∑ k : Fin K, ((subcarrierDesignMat fc B K N k)ᵀ *
        subcarrierDesignMat fc B K N k) *ᵥ a := by
    ext r
    simp only [Matrix.mulVec, Matrix.sum_apply, dotProduct, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [hsum_mv, dotProduct_sum]

/-- `hessianMat fc B K N` is positive semidefinite. -/
theorem hessianMat_posSemidef (fc B : ℝ) (K N : ℕ) : (hessianMat fc B K N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a ↦ ?_
  · ext i j
    simpa [Matrix.conjTranspose] using congr_fun (congr_fun (hessianMat_isSymm fc B K N).eq i) j
  · change 0 ≤ a ⬝ᵥ (hessianMat fc B K N *ᵥ a)
    rw [hessianMat_quad_eq]
    simp_rw [dotProduct_transpose_mul_self_mulVec]
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _)

/-- Averaged cross matrix $\mathbf{D}_l = \frac{1}{K} \sum_{k=1}^K \mathbf{C}_k^T \mathbf{B}_k^{(l)}
\in \mathbb{R}^{(N+1) \times M}$. -/
noncomputable def linearTermMat (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) :
    Matrix (Fin (N + 1)) (Fin M) ℝ :=
  (1 / (K : ℝ)) • ∑ k : Fin K, (subcarrierDesignMat fc B K N k)ᵀ * phaseRefMat fc B K M N ψc k

/-- Definitional unfolding lemma for `linearTermMat`. -/
theorem linearTermMat_def (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) :
    linearTermMat fc B K M N ψc = (1 / (K : ℝ)) •
      ∑ k : Fin K, (subcarrierDesignMat fc B K N k)ᵀ * phaseRefMat fc B K M N ψc k := rfl

/-- Entrywise evaluation of `linearTermMat`. -/
theorem linearTermMat_apply (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (r : Fin (N + 1)) (m : Fin M) :
    linearTermMat fc B K M N ψc r m =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        ((subcarrierDesignMat fc B K N k)ᵀ * phaseRefMat fc B K M N ψc k) r m := by
  simp only [linearTermMat_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- The `m`-th column $\mathbf{d}_m^{(l)} \in \mathbb{R}^{N+1}$ of `linearTermMat`. -/
noncomputable def linearTermVec (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (m : Fin M) :
    Fin (N + 1) → ℝ := fun r ↦ linearTermMat fc B K M N ψc r m

/-- Definitional unfolding lemma for `linearTermVec`. -/
theorem linearTermVec_def (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (m : Fin M) :
    linearTermVec fc B K M N ψc m = fun r ↦ linearTermMat fc B K M N ψc r m := rfl

/-- Entrywise evaluation of `linearTermVec`. -/
@[simp]
theorem linearTermVec_apply (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (m : Fin M) (r : Fin (N + 1)) :
    linearTermVec fc B K M N ψc m r = linearTermMat fc B K M N ψc r m := rfl

private lemma linearTermVec_dot_eq (fc B : ℝ) (K M N : ℕ) (ψc : ℝ) (m : Fin M)
    (a : Fin (N + 1) → ℝ) :
    linearTermVec fc B K M N ψc m ⬝ᵥ a =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (fun r ↦ ((subcarrierDesignMat fc B K N k)ᵀ * phaseRefMat fc B K M N ψc k) r m) ⬝ᵥ a := by
  simp only [dotProduct, linearTermVec_apply, linearTermMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Two-row LCQP constraint matrix encoding $\mathbf{e}_{N+1}^T \mathbf{a} \le \vartheta_{\max}$
and $-\mathbf{e}_{N+1}^T \mathbf{a} \le 0$. -/
def lcqpConstraintMat (N : ℕ) : Matrix (Fin 2) (Fin (N + 1)) ℝ :=
  Matrix.of fun i r ↦ if i = 0 then unitLastVec N r else -unitLastVec N r

/-- Definitional unfolding lemma for `lcqpConstraintMat`. -/
theorem lcqpConstraintMat_def (N : ℕ) :
    lcqpConstraintMat N = Matrix.of fun i r ↦ if i = 0 then unitLastVec N r else -unitLastVec N r :=
  rfl

/-- Entrywise evaluation of `lcqpConstraintMat`. -/
@[simp]
theorem lcqpConstraintMat_apply (N : ℕ) (i : Fin 2) (r : Fin (N + 1)) :
    lcqpConstraintMat N i r = if i = 0 then unitLastVec N r else -unitLastVec N r := rfl

/-- Zero-row evaluation of `lcqpConstraintMat`. -/
theorem lcqpConstraintMat_apply_zero (N : ℕ) (r : Fin (N + 1)) :
    lcqpConstraintMat N 0 r = unitLastVec N r := by simp

/-- Row-one evaluation of `lcqpConstraintMat`. -/
theorem lcqpConstraintMat_apply_one (N : ℕ) (r : Fin (N + 1)) :
    lcqpConstraintMat N 1 r = -unitLastVec N r := by simp

/-- Right-hand side vector $[\vartheta_{\max}, 0]^T$ for the two-sided delay bound
$0 \le \mathbf{e}_{N+1}^T \mathbf{a} \le \vartheta_{\max}$. -/
def lcqpConstraintRhs (ϑmax : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then ϑmax else 0

/-- Definitional unfolding lemma for `lcqpConstraintRhs`. -/
theorem lcqpConstraintRhs_def (ϑmax : ℝ) :
    lcqpConstraintRhs ϑmax = fun i ↦ if i = 0 then ϑmax else 0 := rfl

/-- Entrywise evaluation of `lcqpConstraintRhs`. -/
@[simp]
theorem lcqpConstraintRhs_apply (ϑmax : ℝ) (i : Fin 2) :
    lcqpConstraintRhs ϑmax i = if i = 0 then ϑmax else 0 := rfl

/-- Zero-coordinate evaluation of `lcqpConstraintRhs`. -/
theorem lcqpConstraintRhs_apply_zero (ϑmax : ℝ) : lcqpConstraintRhs ϑmax 0 = ϑmax := by simp

/-- Coordinate-one evaluation of `lcqpConstraintRhs`. -/
theorem lcqpConstraintRhs_apply_one (ϑmax : ℝ) : lcqpConstraintRhs ϑmax 1 = 0 := by simp

/-- Equivalence between `Optimization.IsQPFeasible` for `(lcqpConstraintMat N, lcqpConstraintRhs
ϑmax)` and the delay interval condition `a (Fin.last N) ∈ Set.Icc 0 ϑmax`. -/
theorem isQPFeasible_lcqp_iff {N : ℕ} (ϑmax : ℝ) (a : Fin (N + 1) → ℝ) :
    Optimization.IsQPFeasible (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax) a ↔
      a (Fin.last N) ∈ Set.Icc 0 ϑmax := by
  rw [Optimization.isQPFeasible_iff, Fin.forall_fin_two]
  have h0 : (lcqpConstraintMat N *ᵥ a) 0 = a (Fin.last N) := by
    rw [show (lcqpConstraintMat N *ᵥ a) 0 = (fun r ↦ lcqpConstraintMat N 0 r) ⬝ᵥ a from rfl,
      show (fun r ↦ lcqpConstraintMat N 0 r) = unitLastVec N from
        funext fun _ ↦ lcqpConstraintMat_apply_zero N _, unitLastVec_dotProduct]
  have h1 : (lcqpConstraintMat N *ᵥ a) 1 = -a (Fin.last N) := by
    rw [show (lcqpConstraintMat N *ᵥ a) 1 = (fun r ↦ lcqpConstraintMat N 1 r) ⬝ᵥ a from rfl,
      show (fun r ↦ lcqpConstraintMat N 1 r) = -unitLastVec N from
        funext fun _ ↦ lcqpConstraintMat_apply_one N _, neg_dotProduct, unitLastVec_dotProduct]
  rw [h0, h1, lcqpConstraintRhs_apply_zero, lcqpConstraintRhs_apply_one, Set.mem_Icc, neg_nonpos]
  exact and_comm

/-- LCQP objective $\mathbf{a}^T \mathbf{H} \mathbf{a} - 2 \mathbf{d}^T \mathbf{a}$. -/
def lcqpObj {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d a : Fin (N + 1) → ℝ) : ℝ :=
  a ⬝ᵥ (H *ᵥ a) - 2 * (d ⬝ᵥ a)

/-- Definitional unfolding lemma for `lcqpObj`. -/
theorem lcqpObj_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d a : Fin (N + 1) → ℝ) :
    lcqpObj H d a = a ⬝ᵥ (H *ᵥ a) - 2 * (d ⬝ᵥ a) := rfl

/-- Exact scaling relation `lcqpObj H d a = 2 * Optimization.qpObj H (-d) a`. -/
theorem lcqpObj_eq_two_mul_qpObj {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d a : Fin (N + 1) → ℝ) :
    lcqpObj H d a = 2 * Optimization.qpObj H (-d) a := by
  rw [lcqpObj_def, Optimization.qpObj_def, neg_dotProduct]; ring

/-- Minimizing `lcqpObj H d` over `{q | q (Fin.last N) ∈ Set.Icc 0 ϑmax}` is equivalent to
`Optimization.IsQPPrimalOpt H (-d) (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax)`. -/
theorem isMinOn_lcqpObj_iff_isQPPrimalOpt {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d : Fin (N + 1) → ℝ) (ϑmax : ℝ)
    (a : Fin (N + 1) → ℝ) :
    (a (Fin.last N) ∈ Set.Icc 0 ϑmax ∧
      IsMinOn (lcqpObj H d) {q : Fin (N + 1) → ℝ | q (Fin.last N) ∈ Set.Icc 0 ϑmax} a) ↔
      Optimization.IsQPPrimalOpt H (-d) (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax) a := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_lcqp_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin q hq ↦ ?_, fun hopt q hq ↦ ?_⟩
  · have hle := hmin ((isQPFeasible_lcqp_iff ϑmax q).mp hq)
    change lcqpObj H d a ≤ lcqpObj H d q at hle
    rw [lcqpObj_eq_two_mul_qpObj, lcqpObj_eq_two_mul_qpObj] at hle; linarith
  · have hle := hopt q ((isQPFeasible_lcqp_iff ϑmax q).mpr hq)
    change lcqpObj H d a ≤ lcqpObj H d q
    rw [lcqpObj_eq_two_mul_qpObj, lcqpObj_eq_two_mul_qpObj]; linarith

/-- `Optimization.argminOn` form of `isMinOn_lcqpObj_iff_isQPPrimalOpt`. -/
theorem mem_argminOn_lcqpObj_iff_isQPPrimalOpt {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d : Fin (N + 1) → ℝ) (ϑmax : ℝ)
    (a : Fin (N + 1) → ℝ) :
    a ∈ Optimization.argminOn {q : Fin (N + 1) → ℝ | q (Fin.last N) ∈ Set.Icc 0 ϑmax}
        (lcqpObj H d) ↔
      Optimization.IsQPPrimalOpt H (-d) (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax) a :=
  isMinOn_lcqpObj_iff_isQPPrimalOpt H d ϑmax a

/-- Constant energy term $\frac{1}{K} \sum_{k,l} \|\mathbf{B}_k^{(l)}\|_F^2$ dropped when passing
from the matrix objective (9) to the LCQP objective (10). -/
noncomputable def phaseRefConst (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF, ‖phaseRefMat fc B K M N (ψc l) k‖ ^ 2

/-- Definitional unfolding lemma for `phaseRefConst`. -/
theorem phaseRefConst_def (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ) :
    phaseRefConst fc B K M N nRF ψc =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF, ‖phaseRefMat fc B K M N (ψc l) k‖ ^ 2 := rfl

/-- `phaseRefConst` is always non-negative. -/
theorem phaseRefConst_nonneg (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ) :
    0 ≤ phaseRefConst fc B K M N nRF ψc := by
  rw [phaseRefConst_def]; positivity

private lemma single_mat_frobenius_sq_sub {M N : ℕ}
    (C : Matrix (Fin N) (Fin (N + 1)) ℝ) (A : Matrix (Fin (N + 1)) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) :
    ‖C * A - B‖ ^ 2 =
      (∑ m : Fin M,
          ((fun r ↦ A r m) ⬝ᵥ ((Cᵀ * C) *ᵥ (fun r ↦ A r m)) -
            2 * ((fun r ↦ (Cᵀ * B) r m) ⬝ᵥ (fun r ↦ A r m)))) +
        ‖B‖ ^ 2 := by
  rw [norm_sq_real_matrix, norm_sq_real_matrix, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun n m ↦ ((C * A - B) n m) ^ 2)]
  have hB : (∑ n : Fin N, ∑ m : Fin M, (B n m) ^ 2) =
      ∑ m : Fin M, ∑ n : Fin N, (B n m) ^ 2 := Finset.sum_comm
  rw [hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let a : Fin (N + 1) → ℝ := fun r ↦ A r m
  have hcol : ∀ n : Fin N, (C * A - B) n m = (C *ᵥ a) n - B n m := fun n ↦ by
    rw [Matrix.sub_apply, Matrix.mul_apply]; rfl
  have hterm : ∑ n : Fin N, ((C * A - B) n m) ^ 2 =
      ∑ n : Fin N, (C *ᵥ a) n * (C *ᵥ a) n -
        2 * ∑ n : Fin N, B n m * (C *ᵥ a) n + ∑ n : Fin N, (B n m) ^ 2 := by
    have hexp : ∀ n : Fin N, ((C * A - B) n m) ^ 2 =
        (C *ᵥ a) n * (C *ᵥ a) n - 2 * (B n m * (C *ᵥ a) n) + (B n m) ^ 2 := fun n ↦ by
      rw [hcol n]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hquad : ∑ n : Fin N, (C *ᵥ a) n * (C *ᵥ a) n = a ⬝ᵥ ((Cᵀ * C) *ᵥ a) :=
    (dotProduct_transpose_mul_self_mulVec C a).symm
  have hlin : ∑ n : Fin N, B n m * (C *ᵥ a) n = (fun r ↦ (Cᵀ * B) r m) ⬝ᵥ a := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Matrix.transpose_apply]; ring
  rw [hterm, hquad, hlin]

/-- Exact column-decoupled decomposition of `matrixPhaseObj` into `lcqpObj` terms plus the
constant `phaseRefConst`. -/
theorem matrixPhaseObj_eq_add_sum_lcqpObj (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :
    matrixPhaseObj fc B K M N nRF ψc A =
      (∑ l : Fin nRF, ∑ m : Fin M,
        lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l) m)
          (fun r ↦ A l r m)) +
        phaseRefConst fc B K M N nRF ψc := by
  have hsum_lcqp :
      (∑ l : Fin nRF, ∑ m : Fin M,
        lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l) m)
          (fun r ↦ A l r m)) =
        (1 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin nRF, ∑ m : Fin M,
          ((fun r ↦ A l r m) ⬝ᵥ
              (((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k) *ᵥ
                (fun r ↦ A l r m)) -
            2 * ((fun r ↦ ((subcarrierDesignMat fc B K N k)ᵀ *
              phaseRefMat fc B K M N (ψc l) k) r m) ⬝ᵥ (fun r ↦ A l r m))) := by
    have hterm : ∀ l : Fin nRF, ∀ m : Fin M,
        lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l) m) (fun r ↦ A l r m) =
          (1 / (K : ℝ)) * ∑ k : Fin K,
            ((fun r ↦ A l r m) ⬝ᵥ
                (((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k) *ᵥ
                  (fun r ↦ A l r m)) -
              2 * ((fun r ↦ ((subcarrierDesignMat fc B K N k)ᵀ *
                phaseRefMat fc B K M N (ψc l) k) r m) ⬝ᵥ (fun r ↦ A l r m))) := by
      intro l m
      rw [lcqpObj_def, hessianMat_quad_eq, linearTermVec_dot_eq, Finset.sum_sub_distrib,
        ← Finset.mul_sum, mul_sub]
      congr 1
      ring
    have hswap1 : ∀ l : Fin nRF,
        (∑ m : Fin M, ∑ k : Fin K,
          ((fun r ↦ A l r m) ⬝ᵥ
              (((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k) *ᵥ
                (fun r ↦ A l r m)) -
            2 * ((fun r ↦ ((subcarrierDesignMat fc B K N k)ᵀ *
              phaseRefMat fc B K M N (ψc l) k) r m) ⬝ᵥ (fun r ↦ A l r m)))) =
          ∑ k : Fin K, ∑ m : Fin M,
            ((fun r ↦ A l r m) ⬝ᵥ
                (((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k) *ᵥ
                  (fun r ↦ A l r m)) -
              2 * ((fun r ↦ ((subcarrierDesignMat fc B K N k)ᵀ *
                phaseRefMat fc B K M N (ψc l) k) r m) ⬝ᵥ (fun r ↦ A l r m))) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [hswap1]
    exact Finset.sum_comm
  rw [matrixPhaseObj_def, phaseRefConst_def, hsum_lcqp]
  simp_rw [single_mat_frobenius_sq_sub, Finset.sum_add_distrib, mul_add]

/-- Exact equivalence between the matrix optimization problem (9) and the decoupled per-TTD LCQPs
(10) formulated via `Optimization.IsQPPrimalOpt`. -/
theorem isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt (fc B ϑmax : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :
    (A ∈ matrixDelayBox M N nRF ϑmax ∧
      IsMinOn (matrixPhaseObj fc B K M N nRF ψc) (matrixDelayBox M N nRF ϑmax) A) ↔
      ∀ l : Fin nRF, ∀ m : Fin M,
        Optimization.IsQPPrimalOpt (hessianMat fc B K N)
          (-linearTermVec fc B K M N (ψc l) m)
          (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax)
          (fun r ↦ A l r m) := by
  classical
  constructor
  · rintro ⟨hA_mem, hA_min⟩ l₀ m₀
    rw [← isMinOn_lcqpObj_iff_isQPPrimalOpt]
    refine ⟨hA_mem l₀ m₀, fun q hq ↦ ?_⟩
    let A' : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ := fun l ↦
      Matrix.of fun r m ↦ if l = l₀ ∧ m = m₀ then q r else A l r m
    have hA'_mem : A' ∈ matrixDelayBox M N nRF ϑmax := fun l m ↦ by
      dsimp [A']; split_ifs <;> [exact hq; exact hA_mem l m]
    have hle := hA_min hA'_mem
    change matrixPhaseObj fc B K M N nRF ψc A ≤ matrixPhaseObj fc B K M N nRF ψc A' at hle
    rw [matrixPhaseObj_eq_add_sum_lcqpObj, matrixPhaseObj_eq_add_sum_lcqpObj] at hle
    have hsum_le := le_of_add_le_add_right hle
    have hcol₀ : (fun r ↦ A' l₀ r m₀) = q := by ext r; simp [A']
    have hsum_split : ∀ f : Fin nRF → Fin M → ℝ,
        (∑ l : Fin nRF, ∑ m : Fin M, f l m) =
          (∑ l ∈ Finset.univ.erase l₀, ∑ m : Fin M, f l m) +
            ((∑ m ∈ Finset.univ.erase m₀, f l₀ m) + f l₀ m₀) := fun f ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ ∑ m : Fin M, f l m) (Finset.mem_univ l₀),
        ← Finset.add_sum_erase Finset.univ (f l₀) (Finset.mem_univ m₀)]
      ring
    rw [hsum_split, hsum_split] at hsum_le
    have heq1 :
        (∑ l ∈ Finset.univ.erase l₀, ∑ m : Fin M,
          lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l) m)
            (fun r ↦ A' l r m)) =
          ∑ l ∈ Finset.univ.erase l₀, ∑ m : Fin M,
            lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l) m)
              (fun r ↦ A l r m) := by
      refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show (fun r ↦ A' l r m) = (fun r ↦ A l r m) from
        funext fun r ↦ ite_eq_right fun h ↦ Finset.ne_of_mem_erase hl h.1]
    have heq2 :
        (∑ m ∈ Finset.univ.erase m₀,
          lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l₀) m)
            (fun r ↦ A' l₀ r m)) =
          ∑ m ∈ Finset.univ.erase m₀,
            lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l₀) m)
              (fun r ↦ A l₀ r m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [show (fun r ↦ A' l₀ r m) = (fun r ↦ A l₀ r m) from
        funext fun r ↦ ite_eq_right fun h ↦ Finset.ne_of_mem_erase hm h.2]
    rw [heq1, heq2, hcol₀] at hsum_le
    exact le_of_add_le_add_left (le_of_add_le_add_left hsum_le)
  · intro hopt
    have hmin_each : ∀ l : Fin nRF, ∀ m : Fin M,
        A l (Fin.last N) m ∈ Set.Icc 0 ϑmax ∧
          IsMinOn (lcqpObj (hessianMat fc B K N) (linearTermVec fc B K M N (ψc l) m))
            {q : Fin (N + 1) → ℝ | q (Fin.last N) ∈ Set.Icc 0 ϑmax} (fun r ↦ A l r m) :=
      fun l m ↦ (isMinOn_lcqpObj_iff_isQPPrimalOpt _ _ ϑmax _).mpr (hopt l m)
    refine ⟨fun l m ↦ (hmin_each l m).1, fun A' hA' ↦ ?_⟩
    change matrixPhaseObj fc B K M N nRF ψc A ≤ matrixPhaseObj fc B K M N nRF ψc A'
    rw [matrixPhaseObj_eq_add_sum_lcqpObj, matrixPhaseObj_eq_add_sum_lcqpObj]
    gcongr with l _ m _
    exact (hmin_each l m).2 (hA' l m)

/-- `Optimization.argminOn` form of `isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt`. -/
theorem mem_argminOn_matrixPhaseObj_iff_forall_isQPPrimalOpt (fc B ϑmax : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ) :
    A ∈ Optimization.argminOn (matrixDelayBox M N nRF ϑmax) (matrixPhaseObj fc B K M N nRF ψc) ↔
      ∀ l : Fin nRF, ∀ m : Fin M,
        Optimization.IsQPPrimalOpt (hessianMat fc B K N)
          (-linearTermVec fc B K M N (ψc l) m)
          (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax)
          (fun r ↦ A l r m) :=
  isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt fc B ϑmax K M N nRF ψc A

/-- Exact equivalence between the phase-domain quadratic problem (8) and the decoupled per-TTD
LCQPs (10). -/
theorem isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt (fc B ϑmax : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    ((x, ϑ) ∈ delayBox M nRF ϑmax ∧
      IsMinOn (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2)
        (delayBox M nRF ϑmax) (x, ϑ)) ↔
      ∀ l : Fin nRF, ∀ m : Fin M,
        Optimization.IsQPPrimalOpt (hessianMat fc B K N)
          (-linearTermVec fc B K M N (ψc l) m)
          (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax)
          (compositeVec (x l m) (ϑ l m)) := by
  rw [isMinOn_phaseQuadObj_iff_matrixPhaseObj, isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt]
  rfl

/-- `Optimization.argminOn` form of `isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt`. -/
theorem mem_argminOn_phaseQuadObj_iff_forall_isQPPrimalOpt (fc B ϑmax : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (x : Fin nRF → Fin M → Fin N → ℝ) (ϑ : Fin nRF → Fin M → ℝ) :
    (x, ϑ) ∈ Optimization.argminOn (delayBox M nRF ϑmax)
        (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2) ↔
      ∀ l : Fin nRF, ∀ m : Fin M,
        Optimization.IsQPPrimalOpt (hessianMat fc B K N)
          (-linearTermVec fc B K M N (ψc l) m)
          (lcqpConstraintMat N) (lcqpConstraintRhs ϑmax)
          (compositeVec (x l m) (ϑ l m)) :=
  isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt fc B ϑmax K M N nRF ψc x ϑ

end DecoupledLCQP

end Papers.arxiv_2111_10365
