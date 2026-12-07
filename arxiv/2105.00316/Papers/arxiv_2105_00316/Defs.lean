module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Debolina Paul,
   Swagatam Das, "t-Entropy: A New Measure of Uncertainty with Some Applications",
   arXiv:2105.00316 (v2), https://arxiv.org/abs/2105.00316. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Core Definitions for $t$-Entropy, $t$-Divergence, and Applications

Core definitions for Saptarshi Chakraborty, Debolina Paul, and Swagatam Das,
*"t-Entropy: A New Measure of Uncertainty with Some Applications"* (`arXiv:2105.00316v2`).

## Main declarations

- `tEntropy`, `pmfTEntropy`, `tEntropyMeasure`, `tEntropyRV`, `jointTEntropyRV`: discrete
  $t$-entropy for probability vectors (`ProbabilityTheory.IsProbDist`), `PMF`, measures, and
  finite-valued random variables (``, ``, ``).
- `condTEntropy`, `condTEntropyAt`, `condTEntropyRV`, `condTEntropyRVAt`: conditional
  $t$-entropy and point-conditioned $t$-entropy (``, ``).
- `bernoulliTEntropy`, `tEntropyRV_bernoulli`, `bernoulliTEntropy_strictMono_param`,
  `tendsto_bernoulliTEntropy_atTop`, `example_bernoulli_missing_shift_counterexample`: Bernoulli
  $t$-entropy (`Example`, `main.tex:290-293`).
- `tDivKern`, `tDivDensity`, `tDivMeasure`: $t$-divergence integrand, density-level
  divergence, and measure-level divergence (`Section 5`, `main.tex:738-745`).
- `kapurPosteriorTEntropy`, `tEntropyWeightedKMeansObj`: Kapur multi-threshold posterior
  $t$-entropy objective (`Section 4`) and $t$-entropy-weighted $k$-means objective (`Section 6`).

## Source correspondence

- `main.tex:252-282` (``–``): `tEntropy`, `pmfTEntropy`,
  `tEntropyMeasure`, `tEntropyRV`, `jointTEntropyRV`, `condTEntropy`, `condTEntropyAt`,
  `condTEntropyRV`, `condTEntropyRVAt`.
- `main.tex:290-293` (`Example`): `bernoulliTEntropy`, `tEntropyRV_bernoulli`,
  `bernoulliTEntropy_zero`, `bernoulliTEntropy_one`, `bernoulliTEntropy_strictMono_param`,
  `tendsto_bernoulliTEntropy_atTop`.
- `main.tex:659-670`: `kapurPosteriorTEntropy`.
- `main.tex:738-745`: `tDivKern`, `tDivDensity`, `tDivMeasure`.
- `main.tex:926-929`: `tEntropyWeightedKMeansObj`.

## Formalization notes

- In `main.tex:292` (Bernoulli `Example`), the displayed expression
  $p \tan^{-1}(1/p^c) + (1-p)\tan^{-1}(1/(1-p)^c)$ omits the normalization shift $-\pi/4$;
  `example_bernoulli_missing_shift_counterexample` records that the unshifted formula evaluates to
  $\pi/4 \neq 0$ at $p = 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology unitInterval
open Filter Finset MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2105_00316

section DiscreteTEntropy

variable {X Ω α β : Type*}

/-- Discrete $t$-entropy $H_c(\mathbf{p}) = \sum_{x \in X} p(x) \tan^{-1}(p(x)^{-c}) - \pi/4$
of a real-valued vector `p : X → ℝ` on a finite type `X` (``). At `p x = 0`, the
summand evaluates to `0`, matching the convention $0 \cdot \tan^{-1}(\infty) = 0$. -/
def tEntropy [Fintype X] (c : ℝ) (p : X → ℝ) : ℝ :=
  (∑ x : X, p x * Real.arctan (1 / (p x) ^ c)) - Real.pi / 4

/-- Definitional unfolding of `tEntropy`. -/
theorem tEntropy_def [Fintype X] (c : ℝ) (p : X → ℝ) :
    tEntropy c p = (∑ x : X, p x * Real.arctan (1 / (p x) ^ c)) - Real.pi / 4 := by
  rfl

/-- Discrete $t$-entropy of a probability mass function `p : PMF X` on a finite type `X`. -/
def pmfTEntropy [Fintype X] (c : ℝ) (p : PMF X) : ℝ :=
  tEntropy c p.toProbDist

/-- Definitional unfolding of `pmfTEntropy`. -/
theorem pmfTEntropy_def [Fintype X] (c : ℝ) (p : PMF X) :
    pmfTEntropy c p = tEntropy c p.toProbDist := by
  rfl

/-- Pointwise sum formula for `pmfTEntropy`. -/
@[simp, grind =]
theorem pmfTEntropy_eq_sum [Fintype X] (c : ℝ) (p : PMF X) :
    pmfTEntropy c p =
      (∑ x : X, (p x).toReal * Real.arctan (1 / ((p x).toReal) ^ c)) - Real.pi / 4 := by
  rfl

/-- Discrete $t$-entropy of a measure `μ` on a finite measurable space `X`. -/
def tEntropyMeasure [Fintype X] [MeasurableSpace X] (c : ℝ) (μ : Measure X) : ℝ :=
  tEntropy c (fun x ↦ μ.real {x})

/-- Definitional unfolding of `tEntropyMeasure`. -/
theorem tEntropyMeasure_def [Fintype X] [MeasurableSpace X] (c : ℝ) (μ : Measure X) :
    tEntropyMeasure c μ = tEntropy c (fun x ↦ μ.real {x}) := by
  rfl

/-- For a `PMF X` on a finite measurable singleton space, `tEntropyMeasure` agrees with
`pmfTEntropy`. -/
@[simp, grind =]
theorem tEntropyMeasure_toMeasure [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : ℝ) (p : PMF X) :
    tEntropyMeasure c p.toMeasure = pmfTEntropy c p := by
  rw [tEntropyMeasure_def, pmfTEntropy_def, tEntropy_def, tEntropy_def]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.toProbDist_apply]

/-- Discrete $t$-entropy $H_c(X)$ of a random variable `X : Ω → α` into a finite measurable
space `α` under `P : Measure Ω` (``). -/
def tEntropyRV [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (c : ℝ) (X : Ω → α) (P : Measure Ω) : ℝ :=
  tEntropyMeasure c (P.map X)

/-- Definitional unfolding of `tEntropyRV`. -/
theorem tEntropyRV_def [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (c : ℝ) (X : Ω → α) (P : Measure Ω) :
    tEntropyRV c X P = tEntropyMeasure c (P.map X) := by
  rfl

/-- Joint $t$-entropy $H_c(X, Y)$ of two finite-valued random variables `X` and `Y`
(``). -/
def jointTEntropyRV [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] (c : ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  tEntropyRV c (fun ω ↦ (X ω, Y ω)) P

/-- Definitional unfolding of `jointTEntropyRV`. -/
theorem jointTEntropyRV_def [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] (c : ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    jointTEntropyRV c X Y P = tEntropyRV c (fun ω ↦ (X ω, Y ω)) P := by
  rfl

/-- Conditional $t$-entropy $H_c(\rho)$ of a joint measure `ρ` on `α × β`, conditioning the
first coordinate on the second (``). -/
def condTEntropy [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (ρ : Measure (α × β)) : ℝ :=
  (∑ y : β, ∑ x : α,
      ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c)) -
    Real.pi / 4

/-- Definitional unfolding of `condTEntropy`. -/
theorem condTEntropy_def [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (ρ : Measure (α × β)) :
    condTEntropy c ρ =
      (∑ y : β, ∑ x : α,
          ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c)) -
        Real.pi / 4 := by
  rfl

/-- Point-conditioned $t$-entropy $H_c(X \mid Y = y)$ of the conditional distribution of the
first coordinate given `y : β` (``). -/
def condTEntropyAt [Fintype α] [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (ρ : Measure (α × β)) (y : β) : ℝ :=
  tEntropy c (fun x ↦ ρ.real {(x, y)} / ρ.snd.real {y})

/-- Definitional unfolding of `condTEntropyAt`. -/
theorem condTEntropyAt_def [Fintype α] [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (ρ : Measure (α × β)) (y : β) :
    condTEntropyAt c ρ y = tEntropy c (fun x ↦ ρ.real {(x, y)} / ρ.snd.real {y}) := by
  rfl

/-- Conditional $t$-entropy $H_c(X \mid Y)$ of `X : Ω → α` given `Y : Ω → β` under `P`
(``). -/
def condTEntropyRV [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  condTEntropy c (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `condTEntropyRV`. -/
theorem condTEntropyRV_def [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    condTEntropyRV c X Y P = condTEntropy c (P.map fun ω ↦ (X ω, Y ω)) := by
  rfl

/-- Point-conditioned $t$-entropy $H_c(X \mid Y = y)$ for random variables `X` and `Y` under `P`
(``). -/
def condTEntropyRVAt [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (y : β) : ℝ :=
  condTEntropyAt c (P.map fun ω ↦ (X ω, Y ω)) y

/-- Definitional unfolding of `condTEntropyRVAt`. -/
theorem condTEntropyRVAt_def [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (y : β) :
    condTEntropyRVAt c X Y P y = condTEntropyAt c (P.map fun ω ↦ (X ω, Y ω)) y := by
  rfl

/-- The `tEntropy` of a Dirac point-mass vector vanishes. -/
@[simp, grind =]
theorem tEntropy_pi_single [Fintype X] [DecidableEq X] (c : ℝ) (a : X) :
    tEntropy c (Pi.single a (1 : ℝ)) = 0 := by
  rw [tEntropy_def, Finset.sum_eq_single a]
  · simp [Real.arctan_one]
  · intro x _ hx
    simp [hx]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- For any probability measure on a finite measurable singleton space, its singleton masses form
an `IsProbDist`. -/
theorem isProbDist_measureReal [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbDist (fun x ↦ μ.real {x}) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have hsum := sum_measureReal_singleton (μ := μ) Finset.univ
  simpa only [Finset.coe_univ, probReal_univ] using hsum

end DiscreteTEntropy

section BernoulliExample

/-- Binary (Bernoulli) $t$-entropy
$H_c(p) = p \tan^{-1}(p^{-c}) + (1 - p) \tan^{-1}((1 - p)^{-c}) - \pi/4$. -/
def bernoulliTEntropy (c p : ℝ) : ℝ :=
  p * Real.arctan (1 / p ^ c) + (1 - p) * Real.arctan (1 / (1 - p) ^ c) - Real.pi / 4

/-- Definitional unfolding of `bernoulliTEntropy`. -/
theorem bernoulliTEntropy_def (c p : ℝ) :
    bernoulliTEntropy c p =
      p * Real.arctan (1 / p ^ c) + (1 - p) * Real.arctan (1 / (1 - p) ^ c) - Real.pi / 4 := by
  rfl

/-- Boundary evaluation `bernoulliTEntropy c 0 = 0` for any `c : ℝ`. -/
@[simp, grind =]
theorem bernoulliTEntropy_zero (c : ℝ) : bernoulliTEntropy c 0 = 0 := by
  rw [bernoulliTEntropy_def]
  simp [Real.arctan_one]

/-- Boundary evaluation `bernoulliTEntropy c 1 = 0` for any `c : ℝ`. -/
@[simp, grind =]
theorem bernoulliTEntropy_one (c : ℝ) : bernoulliTEntropy c 1 = 0 := by
  rw [bernoulliTEntropy_def]
  simp [Real.arctan_one]

/-- Symmetry `bernoulliTEntropy c (1 - p) = bernoulliTEntropy c p`. -/
theorem bernoulliTEntropy_one_sub (c p : ℝ) :
    bernoulliTEntropy c (1 - p) = bernoulliTEntropy c p := by
  rw [bernoulliTEntropy_def, bernoulliTEntropy_def]
  ring_nf

/-- For a `Bool`-valued random variable `X` distributed as `ProbabilityTheory.bernoulliMeasure`,
`tEntropyRV` equals `bernoulliTEntropy`. -/
theorem tEntropyRV_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Bool} (c : ℝ) (p : I)
    (hX : P.map X = ProbabilityTheory.bernoulliMeasure true false p) :
    tEntropyRV c X P = bernoulliTEntropy c (p : ℝ) := by
  rw [tEntropyRV_def, hX, tEntropyMeasure_def, tEntropy_def, bernoulliTEntropy_def]
  simp only [Fintype.sum_bool, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem,
    MeasurableSet.singleton, Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true,
    Bool.false_eq_true]

/-- For fixed `p ∈ (0, 1)`, `c ↦ bernoulliTEntropy c p` is strictly increasing on `ℝ`. -/
theorem bernoulliTEntropy_strictMono_param {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMono (fun c ↦ bernoulliTEntropy c p) := by
  intro c₁ c₂ hc
  dsimp only
  rw [bernoulliTEntropy_def, bernoulliTEntropy_def]
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have hr1 : 1 / p ^ c₁ < 1 / p ^ c₂ := by
    rw [one_div, one_div]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hp0 c₂)
      (Real.rpow_lt_rpow_of_exponent_gt hp0 hp1 hc)
  have hr2 : 1 / (1 - p) ^ c₁ < 1 / (1 - p) ^ c₂ := by
    rw [one_div, one_div]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1p0 c₂)
      (Real.rpow_lt_rpow_of_exponent_gt h1p0 (sub_lt_self 1 hp0) hc)
  have ha1 : Real.arctan (1 / p ^ c₁) < Real.arctan (1 / p ^ c₂) := Real.arctan_strictMono hr1
  have ha2 : Real.arctan (1 / (1 - p) ^ c₁) < Real.arctan (1 / (1 - p) ^ c₂) :=
    Real.arctan_strictMono hr2
  linarith [mul_lt_mul_of_pos_left ha1 hp0, mul_lt_mul_of_pos_left ha2 h1p0]

/-- For fixed `p ∈ (0, 1)`, as `c → ∞`, `bernoulliTEntropy c p → π / 4`. -/
theorem tendsto_bernoulliTEntropy_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun c ↦ bernoulliTEntropy c p) atTop (𝓝 (Real.pi / 4)) := by
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have hinv_p : 1 < 1 / p := one_lt_one_div hp0 hp1
  have hinv_1p : 1 < 1 / (1 - p) := one_lt_one_div h1p0 (sub_lt_self 1 hp0)
  have hpow1 : Tendsto (fun c : ℝ ↦ 1 / p ^ c) atTop atTop := by
    simpa only [one_div, Real.inv_rpow hp0.le] using
      tendsto_rpow_atTop_of_base_gt_one (1 / p) hinv_p
  have hpow2 : Tendsto (fun c : ℝ ↦ 1 / (1 - p) ^ c) atTop atTop := by
    simpa only [one_div, Real.inv_rpow h1p0.le] using
      tendsto_rpow_atTop_of_base_gt_one (1 / (1 - p)) hinv_1p
  have ha1 : Tendsto (fun c : ℝ ↦ Real.arctan (1 / p ^ c)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hpow1
  have ha2 : Tendsto (fun c : ℝ ↦ Real.arctan (1 / (1 - p) ^ c)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hpow2
  have hcomb : Tendsto (fun c : ℝ ↦
      p * Real.arctan (1 / p ^ c) + (1 - p) * Real.arctan (1 / (1 - p) ^ c) - Real.pi / 4)
      atTop (𝓝 (p * (Real.pi / 2) + (1 - p) * (Real.pi / 2) - Real.pi / 4)) :=
    ((tendsto_const_nhds.mul ha1).add (tendsto_const_nhds.mul ha2)).sub tendsto_const_nhds
  simpa only [bernoulliTEntropy_def, show p * (Real.pi / 2) + (1 - p) * (Real.pi / 2) -
    Real.pi / 4 = Real.pi / 4 by ring] using hcomb

/-- Counterexample showing the source typo in `main.tex:292`: the unshifted formula
$p \tan^{-1}(1/p^c) + (1 - p)\tan^{-1}(1/(1-p)^c)$ evaluates to $\pi/4 \neq 0$ at $p = 0$. -/
theorem example_bernoulli_missing_shift_counterexample (c : ℝ) :
    (0 : ℝ) * Real.arctan (1 / (0 : ℝ) ^ c) +
      (1 - 0) * Real.arctan (1 / (1 - 0 : ℝ) ^ c) = Real.pi / 4 ∧
      (Real.pi / 4 : ℝ) ≠ 0 := by
  refine ⟨by simp [Real.arctan_one], div_ne_zero Real.pi_ne_zero (by norm_num)⟩

end BernoulliExample

section DivergenceAndApplications

variable {α : Type*}

/-- Continuous kernel $C(p, q) = p (\pi/2 - \tan^{-1}(q / p))$ extending
$p \tan^{-1}(p / q)$ continuously to $p = 0$ (returning `0`) and $q = 0, p > 0$
(returning `p * π / 2`). -/
def tDivKern (p q : ℝ) : ℝ :=
  p * (Real.pi / 2 - Real.arctan (q / p))

/-- Definitional unfolding of `tDivKern`. -/
theorem tDivKern_def (p q : ℝ) :
    tDivKern p q = p * (Real.pi / 2 - Real.arctan (q / p)) := by
  rfl

/-- At `p = 0`, `tDivKern 0 q = 0`. -/
@[simp, grind =]
lemma tDivKern_zero_left (q : ℝ) : tDivKern 0 q = 0 := by
  simp [tDivKern_def]

/-- At `q = 0`, `tDivKern p 0 = p * (Real.pi / 2)`. -/
@[simp, grind =]
lemma tDivKern_zero_right (p : ℝ) : tDivKern p 0 = p * (Real.pi / 2) := by
  simp [tDivKern_def]

/-- For `p > 0` and `q > 0`, `tDivKern p q = p * Real.arctan (p / q)`. -/
lemma tDivKern_eq_mul_arctan_div {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    tDivKern p q = p * Real.arctan (p / q) := by
  rw [tDivKern_def, ← Real.arctan_inv_of_pos (div_pos hq hp), inv_div]

/-- For `p ≥ 0` and `q > 0`, `tDivKern p q = q * ((p / q) * Real.arctan (p / q))`. -/
lemma tDivKern_eq_perspective {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    tDivKern p q = q * ((p / q) * Real.arctan (p / q)) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · rw [tDivKern_eq_mul_arctan_div hp_pos hq]
    have hq_ne : q ≠ 0 := hq.ne'
    field_simp

/-- At `p = q ≥ 0`, `tDivKern p p = p * (Real.pi / 4)`. -/
@[simp, grind =]
lemma tDivKern_self {p : ℝ} (hp : 0 ≤ p) : tDivKern p p = p * (Real.pi / 4) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · rw [tDivKern_def, div_self hp_pos.ne', Real.arctan_one]; ring

/-- Nonnegativity of `tDivKern p q` for `0 ≤ p`. -/
lemma tDivKern_nonneg {p q : ℝ} (hp : 0 ≤ p) : 0 ≤ tDivKern p q := by
  rw [tDivKern_def]
  exact mul_nonneg hp (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le)

/-- Upper bound `tDivKern p q ≤ p * (Real.pi / 2)` for `0 ≤ p` and `0 ≤ q`. -/
lemma tDivKern_le_pi_div_two_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    tDivKern p q ≤ p * (Real.pi / 2) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · rw [tDivKern_def]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    linarith [Real.arctan_nonneg.mpr (div_nonneg hq hp_pos.le)]

/-- Global upper bound `|tDivKern p q| ≤ Real.pi * |p|` for all `p, q : ℝ`. -/
lemma abs_tDivKern_le (p q : ℝ) : |tDivKern p q| ≤ Real.pi * |p| := by
  rw [tDivKern_def, abs_mul]
  have h1 : |Real.pi / 2 - Real.arctan (q / p)| ≤ Real.pi := by
    rw [abs_le]
    have ha := (Real.neg_pi_div_two_lt_arctan (q / p)).le
    have hb := (Real.arctan_lt_pi_div_two (q / p)).le
    constructor <;> linarith
  nlinarith [abs_nonneg p]

/-- Density-level $t$-divergence $D_t(p \Vert q) = \int C(p(x), q(x))\, d\mu(x) - \pi/4$
(`Section 5`, `main.tex:738-745`). -/
def tDivDensity [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) : ℝ :=
  (∫ x, tDivKern (p x) (q x) ∂μ) - Real.pi / 4

/-- Definitional unfolding of `tDivDensity`. -/
theorem tDivDensity_def [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    tDivDensity μ p q = (∫ x, tDivKern (p x) (q x) ∂μ) - Real.pi / 4 := by
  rfl

/-- Measure-level $t$-divergence $D_t(P \Vert Q)$ relative to a dominating measure `μ`
(`Section 5`, `main.tex:738-740`). -/
def tDivMeasure [MeasurableSpace α] (μ P Q : Measure α) : ℝ :=
  tDivDensity μ (fun x ↦ (P.rnDeriv μ x).toReal) (fun x ↦ (Q.rnDeriv μ x).toReal)

/-- Definitional unfolding of `tDivMeasure`. -/
theorem tDivMeasure_def [MeasurableSpace α] (μ P Q : Measure α) :
    tDivMeasure μ P Q =
      tDivDensity μ (fun x ↦ (P.rnDeriv μ x).toReal) (fun x ↦ (Q.rnDeriv μ x).toReal) := by
  rfl

/-- Kapur multi-level image thresholding posterior $t$-entropy objective (`Section 4`,
`main.tex:666`): sum of $t$-entropies of normalized histogram blocks partitioned by thresholds
`t 0 ≤ t 1 ≤ ... ≤ t k`. -/
def kapurPosteriorTEntropy (L k : ℕ) (c : ℝ) (p : Fin L → ℝ) (t : Fin (k + 1) → ℕ) : ℝ :=
  ∑ i : Fin k,
    let P_i : ℝ := ∑ j ∈ Finset.Ico (t i.castSucc) (t i.succ),
      if hj : j < L then p ⟨j, hj⟩ else 0
    tEntropy c (fun j : {j : ℕ // j ∈ Finset.Ico (t i.castSucc) (t i.succ)} ↦
      (if hj : j.1 < L then p ⟨j.1, hj⟩ else 0) / P_i)

/-- Definitional unfolding of `kapurPosteriorTEntropy`. -/
theorem kapurPosteriorTEntropy_def (L k : ℕ) (c : ℝ) (p : Fin L → ℝ) (t : Fin (k + 1) → ℕ) :
    kapurPosteriorTEntropy L k c p t =
      ∑ i : Fin k,
        let P_i : ℝ := ∑ j ∈ Finset.Ico (t i.castSucc) (t i.succ),
          if hj : j < L then p ⟨j, hj⟩ else 0
        tEntropy c (fun j : {j : ℕ // j ∈ Finset.Ico (t i.castSucc) (t i.succ)} ↦
          (if hj : j.1 < L then p ⟨j.1, hj⟩ else 0) / P_i) := by
  rfl

/-- Entropy-weighted $k$-means clustering objective using $t$-entropy regularization
(`Section 6`, `main.tex:927`). -/
def tEntropyWeightedKMeansObj (n k p : ℕ) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (Θ : Fin k → Fin p → ℝ) (W : Fin k → Fin p → ℝ) : ℝ :=
  (∑ i : Fin n, ⨅ j : Fin k, ∑ l : Fin p, W j l * (X i l - Θ j l) ^ 2) -
    lam * ∑ j : Fin k, ∑ l : Fin p, W j l * Real.arctan (1 / W j l)

/-- Definitional unfolding of `tEntropyWeightedKMeansObj`. -/
theorem tEntropyWeightedKMeansObj_def (n k p : ℕ) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (Θ : Fin k → Fin p → ℝ) (W : Fin k → Fin p → ℝ) :
    tEntropyWeightedKMeansObj n k p lam X Θ W =
      (∑ i : Fin n, ⨅ j : Fin k, ∑ l : Fin p, W j l * (X i l - Θ j l) ^ 2) -
        lam * ∑ j : Fin k, ∑ l : Fin p, W j l * Real.arctan (1 / W j l) := by
  rfl

/-- Reformulation of `tEntropyWeightedKMeansObj` matching `⨅` to `Finset.inf'` on `Finset.univ`
when `0 < k`, and expressing the regularizer in terms of `tEntropy 1 (W j)` (`main.tex:918,927`).
Note that the `c = 1` clustering objective in `main.tex:927` omits the constant `- k * π / 4`
shift relative to `-lam * ∑ j, tEntropy 1 (W j)`. -/
theorem tEntropyWeightedKMeansObj_eq_sub_tEntropy (n k p : ℕ) [NeZero k] (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (Θ : Fin k → Fin p → ℝ) (W : Fin k → Fin p → ℝ) :
    tEntropyWeightedKMeansObj n k p lam X Θ W =
      (∑ i : Fin n, Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin k ↦ ∑ l : Fin p, W j l * (X i l - Θ j l) ^ 2)) -
        lam * ∑ j : Fin k, (tEntropy 1 (W j) + Real.pi / 4) := by
  rw [tEntropyWeightedKMeansObj_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    let f : Fin k → ℝ := fun j ↦ ∑ l : Fin p, W j l * (X i l - Θ j l) ^ 2
    refine le_antisymm
      (Finset.le_inf' Finset.univ_nonempty f fun j _ ↦
        ciInf_le (Set.Finite.bddBelow (Set.toFinite _)) j)
      (le_ciInf fun j ↦ Finset.inf'_le f (Finset.mem_univ j))
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tEntropy_def]
    simp_rw [Real.rpow_one]
    ring

/-- When thresholds `t : Fin (k + 1) → ℕ` yield strictly positive block masses `P_i`, each block
vector inside `kapurPosteriorTEntropy` is an `IsProbDist`. -/
theorem kapurPosteriorTEntropy_isProbDist_blocks {L k : ℕ} {p : Fin L → ℝ}
    (hp : ∀ j : Fin L, 0 ≤ p j) {t : Fin (k + 1) → ℕ}
    (hpos : ∀ i : Fin k, 0 < ∑ j ∈ Finset.Ico (t i.castSucc) (t i.succ),
      if hj : j < L then p ⟨j, hj⟩ else 0) (i : Fin k) :
    IsProbDist (fun j : {j : ℕ // j ∈ Finset.Ico (t i.castSucc) (t i.succ)} ↦
      (if hj : j.1 < L then p ⟨j.1, hj⟩ else 0) /
        ∑ m ∈ Finset.Ico (t i.castSucc) (t i.succ),
          if hm : m < L then p ⟨m, hm⟩ else 0) := by
  set P_i : ℝ := ∑ m ∈ Finset.Ico (t i.castSucc) (t i.succ),
    if hm : m < L then p ⟨m, hm⟩ else 0
  have hPi_pos : 0 < P_i := hpos i
  refine isProbDist_iff.mpr ⟨fun j ↦ div_nonneg ?_ hPi_pos.le, ?_⟩
  · split_ifs with hj
    · exact hp ⟨j.1, hj⟩
    · exact le_rfl
  · rw [← Finset.sum_div]
    have hsum : (∑ j : {j : ℕ // j ∈ Finset.Ico (t i.castSucc) (t i.succ)},
        if hj : j.1 < L then p ⟨j.1, hj⟩ else 0) = P_i := by
      simpa only [Finset.univ_eq_attach] using
        Finset.sum_attach (Finset.Ico (t i.castSucc) (t i.succ))
          (fun m ↦ if hm : m < L then p ⟨m, hm⟩ else 0)
    rw [hsum, div_self hPi_pos.ne']

end DivergenceAndApplications

end Papers.arxiv_2105_00316
