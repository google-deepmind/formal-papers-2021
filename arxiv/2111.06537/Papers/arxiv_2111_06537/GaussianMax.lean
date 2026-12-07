module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Astudillo, Daniel R. Jiang, Maximilian
   Balandat, Eytan Bakshy, Peter I. Frazier, "Multi-Step Budgeted Bayesian Optimization with
   Unknown Evaluation Costs", arXiv:2111.06537 (v1), https://arxiv.org/abs/2111.06537. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.SudakovMinoration
public import Papers.arxiv_2111_06537.Acquisition
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete Counterexample Domain and Gaussian Maximum Inequalities

This module formalizes the discrete arm domain $\mathbb{X} = \{0, 1, \dots, K + 1\}$, step counts
$K = \lceil (1 + \delta)/\varepsilon \rceil$ and $N = \lfloor (1 + \delta)/\varepsilon \rfloor$,
and the Gaussian maximum upper and lower bounds used in the proof of Theorem 1 (Supplement
Section 1) of Astudillo, Jiang, Balandat, Bakshy, and Frazier, *Multi-Step Budgeted Bayesian
Optimization with Unknown Evaluation Costs* (`arXiv:2111.06537v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_06537.lowCostArmCount`, `budgetedLowCostSteps`, `CounterexampleArm`,
  `baselineArm`, `highCostArm`, `lowCostArm`: discrete arm domain and step count inequalities.
- `Papers.arxiv_2111_06537.iidGaussianMeasure` and `maxZeroCoord`: product Gaussian law
  $\mathcal{N}(0, \sigma^2)^{\otimes N}$ and positive-part maximum $M(y) = \max\{0, y_1, \dots,
  y_N\}$.
- `Papers.arxiv_2111_06537.exp_mul_integral_maxZeroCoord_le`,
  `integral_maxZeroCoord_le_log_div_add`, `integral_maxZeroCoord_le_mul_sqrt_two_log`,
  `integral_maxZeroCoord_budgetedLowCostSteps_le`,
  `tendsto_integral_maxZeroCoord_budgetedLowCostSteps_atZero`,
  `integral_maxZeroCoord_lowCostArmCount_le`, and
  `tendsto_integral_maxZeroCoord_lowCostArmCount_atZero`: Jensen/MGF upper bounds and vanishing
  limits as $\varepsilon \to 0^+$ (Equation (4), ``).
- `Papers.arxiv_2111_06537.mul_inv_sqrt_two_pi_le_integral_maxZeroCoord`,
  `integral_maxZeroCoord_ge_sudakovMaxConst`, and
  `integral_maxZeroCoord_budgetedLowCostSteps_ge`: Gaussian maximum lower bounds via finite
  Sudakov minoration.

## Source correspondence

- Supplement Section 1 (``, lines 11–90, Equation (4) ``).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_06537

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-- Helper instance allowing typeclass synthesis to resolve
`IsProbabilityMeasure (gaussianReal μ v)` when `v` is elaborated via `⟨_, _⟩ : {r : ℝ // 0 ≤ r}`. -/
private instance instIsProbabilityMeasureGaussianRealSubtype (μ : ℝ) (v : {r : ℝ // 0 ≤ r}) :
    IsProbabilityMeasure (gaussianReal μ v) :=
  instIsProbabilityMeasureGaussianReal μ v

/-! ### Section 1: Discrete Arm Domain and Step Counts $K$ and $N$ -/

/-- Number of low-variance, low-cost arms $K = \lceil (1 + \delta) / \varepsilon \rceil$. -/
noncomputable def lowCostArmCount (ε δ : ℝ) : ℕ := Nat.ceil ((1 + δ) / ε)

/-- Unfolding definition of `lowCostArmCount`. -/
theorem lowCostArmCount_def (ε δ : ℝ) : lowCostArmCount ε δ = Nat.ceil ((1 + δ) / ε) := by rfl

/-- Number of low-cost evaluations $N = \lfloor (1 + \delta) / \varepsilon \rfloor$ that fit within
the remaining evaluation budget $1 + \delta$ at per-step cost $\varepsilon$. -/
noncomputable def budgetedLowCostSteps (ε δ : ℝ) : ℕ := Nat.floor ((1 + δ) / ε)

/-- Unfolding definition of `budgetedLowCostSteps`. -/
theorem budgetedLowCostSteps_def (ε δ : ℝ) :
    budgetedLowCostSteps ε δ = Nat.floor ((1 + δ) / ε) := by rfl

/-- Discrete finite optimization domain $\mathbb{X} = \{0, 1, \dots, K + 1\}$ represented as
`Fin (lowCostArmCount ε δ + 2)`. -/
abbrev CounterexampleArm (ε δ : ℝ) : Type := Fin (lowCostArmCount ε δ + 2)

/-- The initially measured baseline arm $x = 0 \in \mathbb{X}$. -/
noncomputable def baselineArm (ε δ : ℝ) : CounterexampleArm ε δ := 0

/-- Unfolding definition of `baselineArm`. -/
theorem baselineArm_def (ε δ : ℝ) : baselineArm ε δ = 0 := by rfl

/-- The high-variance, high-cost arm $x = K + 1 \in \mathbb{X}$. -/
noncomputable def highCostArm (ε δ : ℝ) : CounterexampleArm ε δ :=
  Fin.last (lowCostArmCount ε δ + 1)

/-- Unfolding definition of `highCostArm`. -/
theorem highCostArm_def (ε δ : ℝ) :
    highCostArm ε δ = Fin.last (lowCostArmCount ε δ + 1) := by rfl

/-- The $i$-th low-cost arm $x = i + 1 \in \{1, \dots, K\} \subset \mathbb{X}$ for
$i \in \mathrm{Fin}\, K$. -/
noncomputable def lowCostArm (ε δ : ℝ) (i : Fin (lowCostArmCount ε δ)) : CounterexampleArm ε δ :=
  ⟨i.1 + 1, by omega⟩

/-- Unfolding definition of `lowCostArm`. -/
theorem lowCostArm_def (ε δ : ℝ) (i : Fin (lowCostArmCount ε δ)) :
    lowCostArm ε δ i = ⟨i.1 + 1, by omega⟩ := by rfl

/-- Underlying index of `lowCostArm ε δ i` is `i.1 + 1`. -/
@[simp, grind =]
theorem lowCostArm_val (ε δ : ℝ) (i : Fin (lowCostArmCount ε δ)) :
    (lowCostArm ε δ i).1 = i.1 + 1 := by rfl

/-- The baseline arm $x = 0$ is distinct from the high-cost arm $x = K + 1$. -/
theorem baselineArm_ne_highCostArm (ε δ : ℝ) : baselineArm ε δ ≠ highCostArm ε δ := by
  intro h; have hval := congrArg Fin.val h; dsimp [baselineArm, highCostArm] at hval; omega

/-- Every low-cost arm $x \in \{1, \dots, K\}$ is distinct from the baseline arm $0$. -/
theorem lowCostArm_ne_baselineArm (ε δ : ℝ) (i : Fin (lowCostArmCount ε δ)) :
    lowCostArm ε δ i ≠ baselineArm ε δ := by
  intro h; have hval := congrArg Fin.val h; dsimp [lowCostArm, baselineArm] at hval; omega

/-- Every low-cost arm $x \in \{1, \dots, K\}$ is distinct from the high-cost arm $K + 1$. -/
theorem lowCostArm_ne_highCostArm (ε δ : ℝ) (i : Fin (lowCostArmCount ε δ)) :
    lowCostArm ε δ i ≠ highCostArm ε δ := by
  intro h; have hval := congrArg Fin.val h; dsimp [lowCostArm, highCostArm] at hval; omega

/-- Every arm $x \in \mathbb{X}$ that is neither $0$ nor $K + 1$ equals `lowCostArm ε δ i` for
some $i : \mathrm{Fin}\,K$. -/
theorem eq_lowCostArm_of_ne {ε δ : ℝ} {x : CounterexampleArm ε δ}
    (hx0 : x ≠ 0) (hxLast : x ≠ Fin.last (lowCostArmCount ε δ + 1)) :
    ∃ i : Fin (lowCostArmCount ε δ), x = lowCostArm ε δ i := by
  have hpos : 0 < x.1 := by
    by_contra h; push Not at h
    exact hx0 (Fin.ext (by simp only [Fin.val_zero]; omega))
  have hlt : x.1 < lowCostArmCount ε δ + 1 := by
    have hle := x.2
    by_contra h; push Not at h
    exact hxLast (Fin.ext (by simp only [Fin.val_last]; omega))
  refine ⟨⟨x.1 - 1, by omega⟩, Fin.ext ?_⟩
  dsimp [lowCostArm]; omega

/-- The number of feasible low-cost steps $N = \lfloor (1 + \delta)/\varepsilon \rfloor$ never
exceeds the total number of low-cost arms $K = \lceil (1 + \delta)/\varepsilon \rceil$. -/
theorem budgetedLowCostSteps_le_lowCostArmCount (ε δ : ℝ) :
    budgetedLowCostSteps ε δ ≤ lowCostArmCount ε δ := Nat.floor_le_ceil ((1 + δ) / ε)

/-- For $\varepsilon > 0$ and $\delta > 0$, $N \le (1 + \delta) / \varepsilon$. -/
theorem cast_budgetedLowCostSteps_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (budgetedLowCostSteps ε δ : ℝ) ≤ (1 + δ) / ε := Nat.floor_le (by positivity)

/-- For $\varepsilon > 0$ and $\delta > 0$, $N \varepsilon \le 1 + \delta$. -/
theorem cast_budgetedLowCostSteps_mul_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (budgetedLowCostSteps ε δ : ℝ) * ε ≤ 1 + δ :=
  (le_div_iff₀ hε).mp (cast_budgetedLowCostSteps_le hε hδ)

/-- For $\varepsilon > 0$, $1 + \delta < (N + 1)\varepsilon$. -/
theorem lt_cast_budgetedLowCostSteps_add_one_mul {ε δ : ℝ} (hε : 0 < ε) :
    1 + δ < ((budgetedLowCostSteps ε δ + 1 : ℕ) : ℝ) * ε := by
  rw [← div_lt_iff₀ hε]; exact_mod_cast Nat.lt_floor_add_one ((1 + δ) / ε)

/-- For $\varepsilon > 0$ and $\delta > 0$, $N + 1 \le (1 + \delta + \varepsilon) / \varepsilon$. -/
theorem cast_budgetedLowCostSteps_add_one_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ((budgetedLowCostSteps ε δ + 1 : ℕ) : ℝ) ≤ (1 + δ + ε) / ε := by
  rw [Nat.cast_add, Nat.cast_one, add_div, div_self hε.ne']
  linarith [cast_budgetedLowCostSteps_le hε hδ]

/-- For $\varepsilon > 0$ and $\delta > 0$,
$K + 1 \le (1 + \delta + 2\varepsilon) / \varepsilon$. -/
theorem cast_lowCostArmCount_add_one_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ((lowCostArmCount ε δ + 1 : ℕ) : ℝ) ≤ (1 + δ + 2 * ε) / ε := by
  have hceil : (lowCostArmCount ε δ : ℝ) < (1 + δ) / ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have heq : (1 + δ + 2 * ε) / ε = (1 + δ) / ε + 2 := by
    rw [add_div, mul_div_cancel_right₀ _ hε.ne']
  rw [Nat.cast_add, Nat.cast_one, heq]
  linarith

/-- When $0 < \varepsilon \le 1 + \delta$, at least one low-cost step fits within the budget
($1 \le N$). -/
theorem one_le_budgetedLowCostSteps {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ 1 + δ) :
    1 ≤ budgetedLowCostSteps ε δ := by
  rw [budgetedLowCostSteps_def]
  exact Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hε).mpr hεδ)

/-- When $0 < \varepsilon \le 1 + \delta$, there is at least one low-cost arm ($1 \le K$). -/
theorem one_le_lowCostArmCount {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ 1 + δ) :
    1 ≤ lowCostArmCount ε δ :=
  (one_le_budgetedLowCostSteps hε hεδ).trans (budgetedLowCostSteps_le_lowCostArmCount ε δ)

/-- Strict lower bound $(1 + \delta) / \varepsilon - 1 < N$ for $\varepsilon > 0$. -/
theorem div_sub_one_lt_cast_budgetedLowCostSteps {ε : ℝ} (_hε : 0 < ε) (δ : ℝ) :
    (1 + δ) / ε - 1 < (budgetedLowCostSteps ε δ : ℝ) := Nat.sub_one_lt_floor ((1 + δ) / ε)

/-! ### Section 2: Gaussian Maximum Inequalities -/

/-- Product Gaussian measure $\mathcal{N}(0, \sigma^2)^{\otimes N}$ on $\mathbb{R}^N$ (`Fin N → ℝ`)
for $N$ i.i.d. zero-mean normal random variables with variance $\sigma^2$. -/
noncomputable def iidGaussianMeasure (N : ℕ) (σ : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Unfolding definition of `iidGaussianMeasure`. -/
theorem iidGaussianMeasure_def (N : ℕ) (σ : ℝ) :
    iidGaussianMeasure N σ =
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- The product Gaussian measure `iidGaussianMeasure N σ` is a probability measure. -/
instance instIsProbabilityMeasureIidGaussianMeasure (N : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (iidGaussianMeasure N σ) := by
  unfold iidGaussianMeasure; infer_instance

/-- At $\sigma = 1$, `iidGaussianMeasure N 1` is the product of $N$ standard Gaussian measures. -/
theorem iidGaussianMeasure_one (N : ℕ) :
    iidGaussianMeasure N 1 = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := by
  unfold iidGaussianMeasure
  have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := Subtype.ext (by norm_num)
  rw [hv]; rfl

/-- Positive-part coordinate maximum $M(y) = \max\{0, y_1, \dots, y_N\}$ on `Fin N → ℝ`. -/
def maxZeroCoord (N : ℕ) (y : Fin N → ℝ) : ℝ := Finset.univ.fold max 0 y

/-- Unfolding definition of `maxZeroCoord`. -/
theorem maxZeroCoord_def (N : ℕ) (y : Fin N → ℝ) :
    maxZeroCoord N y = Finset.univ.fold max 0 y := by rfl

/-- On `Fin 0 → ℝ`, `maxZeroCoord 0 y` is `0`. -/
@[simp, grind =]
theorem maxZeroCoord_zero (y : Fin 0 → ℝ) : maxZeroCoord 0 y = 0 := by simp [maxZeroCoord]

/-- Characterizes `maxZeroCoord N y ≤ c` by `0 ≤ c` and coordinatewise bounds `y i ≤ c`. -/
theorem maxZeroCoord_le_iff {N : ℕ} (y : Fin N → ℝ) (c : ℝ) :
    maxZeroCoord N y ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin N, y i ≤ c := by
  rw [maxZeroCoord_def, Finset.fold_max_le]; simp

/-- The positive-part coordinate maximum $M(y) = \max\{0, y_1, \dots, y_N\}$ is nonnegative. -/
theorem zero_le_maxZeroCoord (N : ℕ) (y : Fin N → ℝ) : 0 ≤ maxZeroCoord N y :=
  ((maxZeroCoord_le_iff y (maxZeroCoord N y)).mp le_rfl).1

/-- Every coordinate $y_i$ is bounded above by $M(y) = \max\{0, y_1, \dots, y_N\}$. -/
theorem eval_le_maxZeroCoord {N : ℕ} (y : Fin N → ℝ) (i : Fin N) : y i ≤ maxZeroCoord N y :=
  ((maxZeroCoord_le_iff y (maxZeroCoord N y)).mp le_rfl).2 i

/-- For $N \ge 1$, the unthresholded coordinate maximum $\max_{i} y_i$ is at most $M(y)$. -/
theorem sup'_le_maxZeroCoord (N : ℕ) [NeZero N] (y : Fin N → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty y ≤ maxZeroCoord N y :=
  Finset.sup'_le Finset.univ_nonempty y fun i _ ↦ eval_le_maxZeroCoord y i

/-- Either `maxZeroCoord N y = 0` or `maxZeroCoord N y = y i` for some coordinate `i : Fin N`. -/
theorem maxZeroCoord_eq_zero_or_exists {N : ℕ} (y : Fin N → ℝ) :
    maxZeroCoord N y = 0 ∨ ∃ i : Fin N, maxZeroCoord N y = y i := by
  rw [maxZeroCoord_def]
  suffices ∀ s : Finset (Fin N), s.fold max 0 y = 0 ∨ ∃ i ∈ s, s.fold max 0 y = y i by
    rcases this Finset.univ with h0 | ⟨i, _, hi⟩
    · exact Or.inl h0
    · exact Or.inr ⟨i, hi⟩
  intro s
  induction s using Finset.cons_induction with
  | empty => exact Or.inl rfl
  | cons a s ha ih =>
      rw [Finset.fold_cons ha]
      rcases max_choice (y a) (s.fold max 0 y) with hmax | hmax
      · exact Or.inr ⟨a, Finset.mem_cons_self a s, hmax⟩
      · rcases ih with h0 | ⟨i, hi, heq⟩
        · exact Or.inl (hmax.trans h0)
        · exact Or.inr ⟨i, Finset.mem_cons_of_mem hi, hmax.trans heq⟩

/-- Positive homogeneity of `maxZeroCoord` for a nonnegative scalar $c \ge 0$. -/
theorem maxZeroCoord_const_mul (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (y : Fin N → ℝ) :
    maxZeroCoord N (fun i ↦ c * y i) = c * maxZeroCoord N y := by
  refine le_antisymm ?_ ?_
  · rw [maxZeroCoord_le_iff]
    exact ⟨mul_nonneg hc (zero_le_maxZeroCoord N y),
      fun i ↦ mul_le_mul_of_nonneg_left (eval_le_maxZeroCoord y i) hc⟩
  · rcases maxZeroCoord_eq_zero_or_exists y with h0 | ⟨i, hi⟩
    · rw [h0, mul_zero]; exact zero_le_maxZeroCoord N _
    · rw [hi]; exact eval_le_maxZeroCoord (fun j ↦ c * y j) i

/-- Continuity of `maxZeroCoord N : (Fin N → ℝ) → ℝ`. -/
@[fun_prop]
theorem continuous_maxZeroCoord (N : ℕ) : Continuous (maxZeroCoord N) := by
  unfold maxZeroCoord
  suffices ∀ s : Finset (Fin N), Continuous (fun y : Fin N → ℝ ↦ s.fold max 0 y) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih => simp only [Finset.fold_cons ha]; exact (continuous_apply a).max ih

/-- Pointwise $\ell^1$ upper bound `|maxZeroCoord N y| ≤ ∑ i, |y i|`. -/
private lemma abs_maxZeroCoord_le_sum_abs (N : ℕ) (y : Fin N → ℝ) :
    |maxZeroCoord N y| ≤ ∑ i : Fin N, |y i| := by
  rw [abs_of_nonneg (zero_le_maxZeroCoord N y), maxZeroCoord_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i), fun i ↦ ?_⟩
  exact (le_abs_self (y i)).trans
    (Finset.single_le_sum (f := fun j : Fin N ↦ |y j|) (fun j _ ↦ abs_nonneg (y j))
      (Finset.mem_univ i))

/-- Absolute coordinate evaluation `y ↦ |y i|` is integrable under `iidGaussianMeasure N σ`. -/
private lemma integrable_abs_eval_iidGaussianMeasure {N : ℕ} (i : Fin N) (σ : ℝ) :
    Integrable (fun y : Fin N → ℝ ↦ |y i|) (iidGaussianMeasure N σ) := by
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) i
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  exact (hmp.integrable_comp habs.aestronglyMeasurable).mpr habs

/-- The positive-part coordinate maximum `maxZeroCoord N` is integrable under
`iidGaussianMeasure N σ`. -/
theorem integrable_maxZeroCoord (N : ℕ) (σ : ℝ) :
    Integrable (maxZeroCoord N) (iidGaussianMeasure N σ) := by
  refine (integrable_finsetSum Finset.univ
    (fun i _ ↦ integrable_abs_eval_iidGaussianMeasure i σ)).mono'
    (continuous_maxZeroCoord N).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_maxZeroCoord_le_sum_abs N y

/-- The expected value of `maxZeroCoord N` under `iidGaussianMeasure N σ` is nonnegative. -/
theorem integral_maxZeroCoord_nonneg (N : ℕ) (σ : ℝ) :
    0 ≤ ∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ) :=
  integral_nonneg fun y ↦ zero_le_maxZeroCoord N y

/-- Pointwise exponential bound for the positive-part maximum ($t \ge 0$):
$\exp(t M(y)) \le 1 + \sum_{i=1}^N \exp(t y_i)$. -/
theorem exp_mul_maxZeroCoord_le_one_add_sum (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : Fin N → ℝ) :
    Real.exp (t * maxZeroCoord N y) ≤ 1 + ∑ i : Fin N, Real.exp (t * y i) := by
  rcases maxZeroCoord_eq_zero_or_exists y with h0 | ⟨i, hi⟩
  · have hle : t * maxZeroCoord N y ≤ 0 := by have := h0.le; nlinarith
    have hexp : Real.exp (t * maxZeroCoord N y) ≤ 1 := Real.exp_le_one_iff.mpr hle
    have hsum : 0 ≤ ∑ j : Fin N, Real.exp (t * y j) :=
      Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
    linarith
  · rw [hi]
    have hmem : Real.exp (t * y i) ≤ ∑ j : Fin N, Real.exp (t * y j) :=
      Finset.single_le_sum (f := fun j : Fin N ↦ Real.exp (t * y j))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    linarith

/-- Under `iidGaussianMeasure N σ`, `y ↦ exp (t * y i)` is integrable for every
$t \in \mathbb{R}$. -/
theorem integrable_exp_mul_eval_iidGaussianMeasure {N : ℕ} (i : Fin N) (σ t : ℝ) :
    Integrable (fun y : Fin N → ℝ ↦ Real.exp (t * y i)) (iidGaussianMeasure N σ) := by
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) i
  have hexp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    integrable_exp_mul_gaussianReal t
  exact (hmp.integrable_comp hexp.aestronglyMeasurable).mpr hexp

/-- Gaussian moment-generating function evaluation for a single coordinate under
`iidGaussianMeasure N σ`:
$\int \exp(t y_i)\,\mathrm{d}\mathcal{N}(0, \sigma^2)^{\otimes N}(y) = \exp(t^2 \sigma^2 / 2)$. -/
theorem integral_exp_mul_eval_iidGaussianMeasure {N : ℕ} (i : Fin N) (σ t : ℝ) :
    (∫ y : Fin N → ℝ, Real.exp (t * y i) ∂(iidGaussianMeasure N σ)) =
      Real.exp (t ^ 2 * σ ^ 2 / 2) := by
  have hmp : MeasurePreserving (Function.eval i) (iidGaussianMeasure N σ)
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) i
  have hmap : (∫ y : Fin N → ℝ, Real.exp (t * y i) ∂(iidGaussianMeasure N σ)) =
      ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [hmap]
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)) t
  dsimp [mgf] at hmgf; rw [hmgf]; congr 1
  change (0 : ℝ) * t + σ ^ 2 * t ^ 2 / 2 = t ^ 2 * σ ^ 2 / 2; ring

/-- Integrability of `y ↦ exp (t * maxZeroCoord N y)` under `iidGaussianMeasure N σ` ($t \ge 0$). -/
private lemma integrable_exp_mul_maxZeroCoord (N : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y : Fin N → ℝ ↦ Real.exp (t * maxZeroCoord N y)) (iidGaussianMeasure N σ) := by
  have hbound : Integrable (fun y : Fin N → ℝ ↦ 1 + ∑ i : Fin N, Real.exp (t * y i))
      (iidGaussianMeasure N σ) :=
    (integrable_const (1 : ℝ)).add
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_exp_mul_eval_iidGaussianMeasure i σ t)
  refine hbound.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_mul_maxZeroCoord_le_one_add_sum N ht y

/-- Exponential Jensen inequality for `maxZeroCoord N` under `iidGaussianMeasure N σ`:
$\exp(t \mathbb{E}[M]) \le \mathbb{E}[\exp(t M)]$. -/
private lemma exp_mul_integral_maxZeroCoord_le_integral_exp (N : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * ∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ)) ≤
      ∫ y, Real.exp (t * maxZeroCoord N y) ∂(iidGaussianMeasure N σ) := by
  set μ : Measure (Fin N → ℝ) := iidGaussianMeasure N σ
  set E : ℝ := ∫ y, maxZeroCoord N y ∂μ
  have hpt : ∀ y : Fin N → ℝ,
      1 + t * (maxZeroCoord N y - E) ≤ Real.exp (-(t * E)) * Real.exp (t * maxZeroCoord N y) := by
    intro y
    have h1 := Real.add_one_le_exp (t * (maxZeroCoord N y - E))
    have h2 : Real.exp (t * (maxZeroCoord N y - E)) =
        Real.exp (-(t * E)) * Real.exp (t * maxZeroCoord N y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hintSub : Integrable (fun y : Fin N → ℝ ↦ t * (maxZeroCoord N y - E)) μ :=
    ((integrable_maxZeroCoord N σ).sub (integrable_const E)).const_mul t
  have hintL : Integrable (fun y : Fin N → ℝ ↦ 1 + t * (maxZeroCoord N y - E)) μ :=
    (integrable_const (1 : ℝ)).add hintSub
  have hintR : Integrable
      (fun y : Fin N → ℝ ↦ Real.exp (-(t * E)) * Real.exp (t * maxZeroCoord N y)) μ :=
    (integrable_exp_mul_maxZeroCoord N σ ht).const_mul (Real.exp (-(t * E)))
  have hint_le := integral_mono hintL hintR hpt
  have hsub0 : (∫ y, t * (maxZeroCoord N y - E) ∂μ) = 0 := by
    rw [integral_const_mul, integral_sub (integrable_maxZeroCoord N σ) (integrable_const E),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hL : (∫ y, (1 + t * (maxZeroCoord N y - E)) ∂μ) = 1 := by
    change (∫ y, ((fun _ : Fin N → ℝ ↦ (1 : ℝ)) y +
      (fun y : Fin N → ℝ ↦ t * (maxZeroCoord N y - E)) y) ∂μ) = 1
    rw [integral_add (integrable_const (1 : ℝ)) hintSub, hsub0, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hL, integral_const_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (t * E)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Moment-generating function upper bound on $\exp(t \mathbb{E}[M])$ for $t \ge 0$:
$\exp(t \mathbb{E}[M]) \le (N + 1) \exp(t^2 \sigma^2 / 2)$. -/
theorem exp_mul_integral_maxZeroCoord_le (N : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * ∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ)) ≤
      (N + 1 : ℝ) * Real.exp (t ^ 2 * σ ^ 2 / 2) := by
  set μ : Measure (Fin N → ℝ) := iidGaussianMeasure N σ
  have h1 := exp_mul_integral_maxZeroCoord_le_integral_exp N σ ht
  have hintSum : Integrable (fun y : Fin N → ℝ ↦ ∑ i : Fin N, Real.exp (t * y i)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_exp_mul_eval_iidGaussianMeasure i σ t
  have h2 : (∫ y, Real.exp (t * maxZeroCoord N y) ∂μ) ≤
      ∫ y, (1 + ∑ i : Fin N, Real.exp (t * y i)) ∂μ :=
    integral_mono (integrable_exp_mul_maxZeroCoord N σ ht)
      ((integrable_const (1 : ℝ)).add hintSum) (exp_mul_maxZeroCoord_le_one_add_sum N ht)
  have hsum : (∫ y, (∑ i : Fin N, Real.exp (t * y i)) ∂μ) =
      (N : ℝ) * Real.exp (t ^ 2 * σ ^ 2 / 2) := by
    rw [integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_exp_mul_eval_iidGaussianMeasure i σ t)]
    simp_rw [integral_exp_mul_eval_iidGaussianMeasure _ σ t]; simp [Finset.sum_const]
  have h3 : (∫ y, (1 + ∑ i : Fin N, Real.exp (t * y i)) ∂μ) =
      1 + (N : ℝ) * Real.exp (t ^ 2 * σ ^ 2 / 2) := by
    change (∫ y, ((fun _ : Fin N → ℝ ↦ (1 : ℝ)) y +
      (fun y : Fin N → ℝ ↦ ∑ i : Fin N, Real.exp (t * y i)) y) ∂μ) = _
    rw [integral_add (integrable_const (1 : ℝ)) hintSum, hsum,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h4 : (1 : ℝ) ≤ Real.exp (t ^ 2 * σ ^ 2 / 2) := Real.one_le_exp (by positivity)
  linarith

/-- Logarithmic Chernoff bound on $\mathbb{E}[M]$ for all $t > 0$:
$\mathbb{E}[M] \le \ln(N + 1) / t + t \sigma^2 / 2$. -/
theorem integral_maxZeroCoord_le_log_div_add (N : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ)) ≤
      Real.log (N + 1 : ℝ) / t + t * σ ^ 2 / 2 := by
  have hlog := Real.log_le_log (Real.exp_pos _) (exp_mul_integral_maxZeroCoord_le N σ ht.le)
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  rw [Real.log_exp, Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp,
    mul_comm t, ← le_div_iff₀ ht] at hlog
  refine hlog.trans_eq ?_
  rw [add_div]; congr 1; have htne : t ≠ 0 := ht.ne'; field_simp

/-- Pushforward of `iidGaussianMeasure N 1` under coordinatewise scaling by $\sigma$ equals
`iidGaussianMeasure N σ`. -/
private lemma measurePreserving_scale_iidGaussianMeasure (N : ℕ) (σ : ℝ) :
    MeasurePreserving (fun (z : Fin N → ℝ) (i : Fin N) ↦ σ * z i)
      (iidGaussianMeasure N 1) (iidGaussianMeasure N σ) := by
  rw [iidGaussianMeasure_one, iidGaussianMeasure_def]
  refine measurePreserving_pi (fun _ : Fin N ↦ gaussianReal 0 1)
    (fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (fun _ ↦ ⟨by fun_prop, ?_⟩)
  rw [gaussianReal_map_const_mul]; congr 1; · ring
  · exact Subtype.ext (mul_one (σ ^ 2))

/-- Scaling identity for the expected positive-part Gaussian maximum for $\sigma \ge 0$:
$\mathbb{E}_{\mathcal{N}(0, \sigma^2)^{\otimes N}}[M] =
\sigma \mathbb{E}_{\mathcal{N}(0, 1)^{\otimes N}}[M]$. -/
theorem integral_maxZeroCoord_iidGaussianMeasure_eq_mul (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ)) =
      σ * ∫ z, maxZeroCoord N z ∂(iidGaussianMeasure N 1) := by
  have hmp := measurePreserving_scale_iidGaussianMeasure N σ
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (continuous_maxZeroCoord N).aestronglyMeasurable]
  simp_rw [maxZeroCoord_const_mul N hσ]; exact integral_const_mul σ _

/-- Expected positive-part Gaussian maximum upper bound for $N$ i.i.d. $\mathcal{N}(0, \sigma^2)$
variables ($\sigma \ge 0$): $\mathbb{E}[M] \le \sigma \sqrt{2 \ln(N + 1)}$. -/
theorem integral_maxZeroCoord_le_mul_sqrt_two_log (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ)) ≤
      σ * Real.sqrt (2 * Real.log (N + 1 : ℝ)) := by
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · rw [integral_maxZeroCoord_iidGaussianMeasure_eq_mul N le_rfl, zero_mul, zero_mul]
  · cases N with
    | zero => simp
    | succ m =>
        have h1lt : (1 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        have hlog_pos : 0 < Real.log ((m + 1 : ℕ) + 1 : ℝ) := Real.log_pos h1lt
        set s : ℝ := Real.sqrt (2 * Real.log ((m + 1 : ℕ) + 1 : ℝ))
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        refine (integral_maxZeroCoord_le_log_div_add (m + 1) σ (div_pos hs_pos hσpos)).trans_eq ?_
        have hsq : Real.log ((m + 1 : ℕ) + 1 : ℝ) = s ^ 2 / 2 := by
          dsimp [s]; rw [Real.sq_sqrt (by positivity)]; ring
        rw [hsq]; have hs_ne := hs_pos.ne'; have hσ_ne := hσpos.ne'; field_simp; ring

/-- Upper bound on the expected positive-part maximum of
$N = \lfloor (1 + \delta)/\varepsilon \rfloor$ i.i.d. $\mathcal{N}(0, \varepsilon^2)$ random
variables for $\varepsilon > 0$ and $\delta > 0$:
$\mathbb{E}[M] \le \varepsilon \sqrt{2 \ln((1 + \delta + \varepsilon) / \varepsilon)}$. -/
theorem integral_maxZeroCoord_budgetedLowCostSteps_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
        ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) ε)) ≤
      ε * Real.sqrt (2 * Real.log ((1 + δ + ε) / ε)) := by
  refine (integral_maxZeroCoord_le_mul_sqrt_two_log (budgetedLowCostSteps ε δ) hε.le).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε.le
  have hpos : (0 : ℝ) < ((budgetedLowCostSteps ε δ : ℝ) + 1) := by positivity
  have hle : ((budgetedLowCostSteps ε δ : ℝ) + 1) ≤ (1 + δ + ε) / ε := by
    simpa using cast_budgetedLowCostSteps_add_one_le hε hδ
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) zero_le_two

/-- Upper bound on the expected positive-part maximum of all
$K = \lceil (1 + \delta)/\varepsilon \rceil$ low-cost i.i.d. $\mathcal{N}(0, \varepsilon^2)$
arms for $\varepsilon > 0$ and $\delta > 0$:
$\mathbb{E}[M_K] \le \varepsilon \sqrt{2 \ln((1 + \delta + 2\varepsilon) / \varepsilon)}$. -/
theorem integral_maxZeroCoord_lowCostArmCount_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ y, maxZeroCoord (lowCostArmCount ε δ) y
        ∂(iidGaussianMeasure (lowCostArmCount ε δ) ε)) ≤
      ε * Real.sqrt (2 * Real.log ((1 + δ + 2 * ε) / ε)) := by
  refine (integral_maxZeroCoord_le_mul_sqrt_two_log (lowCostArmCount ε δ) hε.le).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε.le
  have hpos : (0 : ℝ) < ((lowCostArmCount ε δ : ℝ) + 1) := by positivity
  have hle : ((lowCostArmCount ε δ : ℝ) + 1) ≤ (1 + δ + 2 * ε) / ε := by
    simpa using cast_lowCostArmCount_add_one_le hε hδ
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) zero_le_two

/-- Pointwise elementary bound $\ln u \le 2 \sqrt{u}$ for all $u > 0$. -/
private lemma log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : u = Real.sqrt u ^ 2 := (Real.sq_sqrt hu.le).symm
  have hlog : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow, Nat.cast_ofNat]
  have hle : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  linarith

/-- For fixed $a > 0$ and $b \ge 0$, $\lim_{\varepsilon \to 0^+}
\varepsilon \sqrt{2 \ln((a + b \varepsilon) / \varepsilon)} = 0$. -/
private lemma tendsto_mul_sqrt_two_log_linear_atZero {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun ε : ℝ ↦ ε * Real.sqrt (2 * Real.log ((a + b * ε) / ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let g : ℝ → ℝ := fun ε ↦ Real.sqrt (4 * ε * Real.sqrt (ε * (a + b * ε)))
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg_tendsto : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg hε.le (Real.sqrt_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set u : ℝ := (a + b * ε) / ε
    have hlog_le : Real.log u ≤ 2 * Real.sqrt u := log_le_two_mul_sqrt (by positivity)
    conv_lhs => rw [← Real.sqrt_sq hε.le, ← Real.sqrt_mul (sq_nonneg ε)]
    refine Real.sqrt_le_sqrt ?_
    calc
      ε ^ 2 * (2 * Real.log u) ≤ ε ^ 2 * (2 * (2 * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)
      _ = 4 * ε * (Real.sqrt (ε ^ 2) * Real.sqrt u) := by rw [Real.sqrt_sq hε.le]; ring
      _ = 4 * ε * Real.sqrt (ε * (a + b * ε)) := by
        rw [← Real.sqrt_mul (sq_nonneg ε)]; congr 2; dsimp [u]
        have hε_ne : ε ≠ 0 := hε.ne'; field_simp

/-- For fixed $\delta > 0$, $\lim_{\varepsilon \to 0^+}
\varepsilon \sqrt{2 \ln((1 + \delta + \varepsilon) / \varepsilon)} = 0$. -/
theorem tendsto_mul_sqrt_two_log_atZero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ ε * Real.sqrt (2 * Real.log ((1 + δ + ε) / ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa [one_mul] using tendsto_mul_sqrt_two_log_linear_atZero (a := 1 + δ) (b := 1)
    (by linarith) zero_le_one

/-- For fixed $\delta > 0$, the expected positive-part maximum of
$N = \lfloor (1 + \delta)/\varepsilon \rfloor$ i.i.d. $\mathcal{N}(0, \varepsilon^2)$ random
variables converges to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_maxZeroCoord_budgetedLowCostSteps_atZero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
        ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) ε))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_sqrt_two_log_atZero δ hδ) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _ using integral_maxZeroCoord_nonneg _ _
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      integral_maxZeroCoord_budgetedLowCostSteps_le hε hδ

/-- For fixed $\delta > 0$, the expected positive-part maximum of all
$K = \lceil (1 + \delta)/\varepsilon \rceil$ low-cost i.i.d. $\mathcal{N}(0, \varepsilon^2)$
arms converges to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_maxZeroCoord_lowCostArmCount_atZero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y, maxZeroCoord (lowCostArmCount ε δ) y
        ∂(iidGaussianMeasure (lowCostArmCount ε δ) ε))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_sqrt_two_log_linear_atZero (a := 1 + δ) (b := 2) (by linarith) (by norm_num))
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _ using integral_maxZeroCoord_nonneg _ _
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      integral_maxZeroCoord_lowCostArmCount_le hε hδ

/-- Lower bound $\sigma (2\pi)^{-1/2} \le \mathbb{E}[M]$ for $N \ge 1$ (`[NeZero N]`) and
$\sigma \ge 0$, obtained by bounding $M(y) \ge \max(y_0, 0)$. -/
theorem mul_inv_sqrt_two_pi_le_integral_maxZeroCoord (N : ℕ) [NeZero N] {σ : ℝ} (hσ : 0 ≤ σ) :
    σ * (Real.sqrt (2 * Real.pi))⁻¹ ≤ ∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ) := by
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · rw [zero_mul]; exact integral_maxZeroCoord_nonneg N 0
  · let i₀ : Fin N := 0
    have hmp : MeasurePreserving (Function.eval i₀) (iidGaussianMeasure N σ)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
      measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) i₀
    have hint_pos : Integrable (fun x : ℝ ↦ max (x - 0) 0)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
      refine (TauCeti.Probability.integrable_abs_gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).mono'
        (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [sub_zero, Real.norm_of_nonneg (le_max_right x 0)]
      exact max_le (le_abs_self x) (abs_nonneg x)
    have hint_coord : Integrable (fun y : Fin N → ℝ ↦ max (y i₀ - 0) 0) (iidGaussianMeasure N σ) :=
      (hmp.integrable_comp hint_pos.aestronglyMeasurable).mpr hint_pos
    have hmono := integral_mono hint_coord (integrable_maxZeroCoord N σ) fun y ↦ by
      rw [sub_zero]; exact max_le (eval_le_maxZeroCoord y i₀) (zero_le_maxZeroCoord N y)
    have hval : (∫ y : Fin N → ℝ, max (y i₀ - 0) 0 ∂(iidGaussianMeasure N σ)) =
        σ * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hmap : (∫ y : Fin N → ℝ, max (y i₀ - 0) 0 ∂(iidGaussianMeasure N σ)) =
          ∫ x : ℝ, max (x - 0) 0 ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      rw [hmap, integral_max_sub_gaussianReal 0 0 hσ, maxExpectedImprovement_zero_zero hσpos]
    linarith

/-- Lower bound on the expected positive-part maximum of $N \ge 1$ i.i.d. $\mathcal{N}(0, \sigma^2)$
random variables via `ProbabilityTheory.integral_sup'_fin_pi_gaussianReal_ge`:
$\sigma c_{\mathrm{Sud}} \sqrt{\ln N} \le \mathbb{E}[M]$. -/
theorem integral_maxZeroCoord_ge_sudakovMaxConst (N : ℕ) [NeZero N] {σ : ℝ} (hσ : 0 ≤ σ) :
    σ * ProbabilityTheory.sudakovMaxConst * Real.sqrt (Real.log (N : ℝ)) ≤
      ∫ y, maxZeroCoord N y ∂(iidGaussianMeasure N σ) := by
  rw [integral_maxZeroCoord_iidGaussianMeasure_eq_mul N hσ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ProbabilityTheory.integral_sup'_fin_pi_gaussianReal_ge N).trans
    ?_) hσ
  rw [← iidGaussianMeasure_one]
  exact integral_mono
    (by rw [iidGaussianMeasure_one]; exact ProbabilityTheory.integrable_sup'_pi_gaussianReal)
    (integrable_maxZeroCoord N 1) (sup'_le_maxZeroCoord N)

/-- Lower bound on the expected positive-part maximum of
$N = \lfloor (1 + \delta)/\varepsilon \rfloor$ i.i.d. $\mathcal{N}(0, (1 - \varepsilon)^2)$ random
variables for $0 < \varepsilon < 1$ and $2\varepsilon \le 1 + \delta$:
$(1 - \varepsilon) c_{\mathrm{Sud}} \sqrt{\ln((1 + \delta)/\varepsilon - 1)} \le \mathbb{E}[M]$. -/
theorem integral_maxZeroCoord_budgetedLowCostSteps_ge {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h2ε : 2 * ε ≤ 1 + δ) :
    (1 - ε) * ProbabilityTheory.sudakovMaxConst * Real.sqrt (Real.log ((1 + δ) / ε - 1)) ≤
      ∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
        ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) (1 - ε)) := by
  have hεδ : ε ≤ 1 + δ := by linarith
  have h1le : 1 ≤ budgetedLowCostSteps ε δ := one_le_budgetedLowCostSteps hε hεδ
  have : NeZero (budgetedLowCostSteps ε δ) := ⟨by omega⟩
  have h1ε : 0 ≤ 1 - ε := by linarith
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg h1ε ProbabilityTheory.sudakovMaxConst_pos.le)).trans
    (integral_maxZeroCoord_ge_sudakovMaxConst (budgetedLowCostSteps ε δ) h1ε)
  have hpos : 0 < (1 + δ) / ε - 1 := by
    have h2le : (2 : ℝ) ≤ (1 + δ) / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith
  exact Real.log_le_log hpos (div_sub_one_lt_cast_budgetedLowCostSteps hε δ).le

end Papers.arxiv_2111_06537
