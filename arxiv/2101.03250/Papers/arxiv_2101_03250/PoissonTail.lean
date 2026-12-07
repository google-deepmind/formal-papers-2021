module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Jump-Count Tail Bounds and Poisson Stochastic Domination

Super-exponential upper-tail decay for natural-valued jump-count random variables and its
derivation from Poisson stochastic domination, formalizing Section 4.1 (Assumption 4 and
Lemma 4.3) of Giang T. Nguyen and Oscar Peralta, *Wong--Zakai approximations with convergence
rate for stochastic differential equations with regime switching* (`arXiv:2101.03250`).

For a natural-valued random variable $N$ on a measurable space $(\Omega, \mathcal{F}, \mathbb{P})$,
`Papers.arxiv_2101_03250.HasJumpTailBound` expresses the super-exponential upper-tail bound
$$\mathbb{P}(N > n) = o\!\left(e^{-n (\log n - \gamma_0)}\right) \qquad (n \to \infty)$$
with parameter $\gamma_0 \in \mathbb{R}$, and `Papers.arxiv_2101_03250.RegimeSDEAssump4`
packages the existence of some $\gamma_0 > 0$ satisfying this bound. Because
$e^{-n(\log n - \gamma_0)}$ is monotone increasing in $\gamma_0$, any parameter
$\gamma_0 \in \mathbb{R}$ satisfying `HasJumpTailBound` upgrades automatically to a strictly
positive parameter $\max(\gamma_0, 1) > 0$. In particular, almost surely bounded (hence
deterministic) jump counts satisfy `RegimeSDEAssump4`, and whenever $N$ is stochastically dominated
by a Poisson random variable $N^* \sim \mathrm{Poisson}(c)$ ($c \in \mathbb{R}_{\ge 0}$), combining
the exact upper-tail bound $\mathrm{Poisson}(c)([n, \infty)) \le c^n / n!$ with Stirling's lower
bound for $n!$ yields
$$\mathrm{Poisson}(c)([n, \infty)) = O\!\left(n^{-1/2} e^{-n(\log n - (\log c + 1))}\right)
  = o\!\left(e^{-n(\log n - (\log c + 1))}\right)$$
for $c > 0$, whence `HasJumpTailBound` holds with $\gamma_0 = \log c + 1$ for all $c > 0$ and
`RegimeSDEAssump4` holds unconditionally for all $c \ge 0$. We also provide continuous-threshold
transfer along real levels $x \to \infty$ for downstream Lambert-$W$ truncation arguments.

## Main declarations

* `HasJumpTailBound`, `hasJumpTailBound_def`, `hasJumpTailBound_iff`: super-exponential upper-tail
  condition `P.real {ω | n < N ω} = o(exp (-n * (log n - γ₀)))` as `n → ∞`.
* `RegimeSDEAssump4`, `regimeSDEAssump4_def`, `regimeSDEAssump4_iff`: existential jump-tail
  condition `∃ γ₀ : ℝ, 0 < γ₀ ∧ HasJumpTailBound P N γ₀`.
* `HasJumpTailBound.mono`, `HasJumpTailBound.congr_ae`, `HasJumpTailBound.regimeSDEAssump4`,
  `RegimeSDEAssump4.congr_ae`: parameter monotonicity, almost-everywhere invariance, and
  automatic upgrade from arbitrary `γ₀ : ℝ` to `RegimeSDEAssump4` via `max γ₀ 1 > 0`.
* `hasJumpTailBound_of_eventually_zero`, `regimeSDEAssump4_of_eventually_zero`,
  `hasJumpTailBound_of_ae_le_const`, `regimeSDEAssump4_of_ae_le_const`,
  `regimeSDEAssump4_const`: vanishing-tail, almost-surely bounded, and deterministic jump counts
  satisfy `HasJumpTailBound` and `RegimeSDEAssump4`.
* `HasJumpTailBound.isLittleO_real`, `RegimeSDEAssump4.exists_isLittleO_real`:
  continuous-threshold `o(...)` decay of `x ↦ P.real {ω | x < (N ω : ℝ)}` as `x → ∞` for any
  strictly larger parameter `γ₁ > γ₀`.
* `StochasticallyDominatedNat`, `stochasticallyDominatedNat_def`,
  `stochasticallyDominatedNat_iff`, `stochasticallyDominatedNat_iff_measure_le`,
  `StochasticallyDominatedNat.refl`, `StochasticallyDominatedNat.trans`,
  `StochasticallyDominatedNat.measureReal_gt_le`, `stochasticallyDominatedNat_of_ae_le`:
  upper-tail stochastic domination `∀ n : ℕ, P.real {ω | n ≤ N ω} ≤ P'.real {ω' | n ≤ N' ω'}`
  for `ℕ`-valued random variables.
* `poissonMeasure_real_Ici_le_pow_div_factorial`: exact non-asymptotic Poisson upper-tail
  inequality `(poissonMeasure c).real (Set.Ici n) ≤ c ^ n / n!`.
* `isBigO_poissonMeasure_real_Ici_stirling`, `isLittleO_poissonMeasure_real_Ici`: Stirling
  `O(n ^ (-1/2) * exp (...))` and `o(exp (...))` upper-tail asymptotics for `poissonMeasure c`
  (`0 < c`).
* `hasJumpTailBound_of_stochasticallyDominated_poisson`,
  `regimeSDEAssump4_of_stochasticallyDominated_poisson`: Poisson-dominated jump counts satisfy
  `HasJumpTailBound` with `γ₀ = log c + 1` (for `0 < c`) and `RegimeSDEAssump4` (for all
  `c : ℝ≥0`).
* `hasJumpTailBound_poissonMeasure_id`, `regimeSDEAssump4_poissonMeasure_id`,
  `log_add_one_pos_iff_exp_neg_one_lt`, `exists_poissonMeasure_not_pos_log_add_one`: concrete
  Poisson witnesses and characterization of positivity for `γ₀ = log c + 1`.

## Source correspondence

* Section 4.1, Assumption 4 (lines 715–719):
  `HasJumpTailBound`, `RegimeSDEAssump4`, `HasJumpTailBound.mono`,
  `HasJumpTailBound.regimeSDEAssump4`.
* Section 4.1, remark following Assumption 4 (line 721) and Eq. (4.13) (line 886):
  `hasJumpTailBound_of_eventually_zero`,
  `regimeSDEAssump4_of_eventually_zero`, `hasJumpTailBound_of_ae_le_const`,
  `regimeSDEAssump4_of_ae_le_const`, `regimeSDEAssump4_const`,
  `HasJumpTailBound.isLittleO_real`, `RegimeSDEAssump4.exists_isLittleO_real`.
* Section 4.1, Lemma 4.3 (lines 723–739):
  `StochasticallyDominatedNat`, `poissonMeasure_real_Ici_le_pow_div_factorial`,
  `isBigO_poissonMeasure_real_Ici_stirling`, `isLittleO_poissonMeasure_real_Ici`,
  `hasJumpTailBound_of_stochasticallyDominated_poisson`,
  `regimeSDEAssump4_of_stochasticallyDominated_poisson`,
  `hasJumpTailBound_poissonMeasure_id`, `regimeSDEAssump4_poissonMeasure_id`.

## Formalization notes

In Section 4.1 of `arXiv:2101.03250v2`, Assumption 4 requires $\gamma_0 > 0$, while Lemma 4.3
states that if $N$ is stochastically
dominated by $N^* \sim \mathrm{Poisson}(c)$ with $c < \infty$, then Assumption 4 holds with
$\gamma_0 = \log c + 1$. When $0 < c \le e^{-1}$, the literal quantity $\gamma_0 = \log c + 1$
satisfies $\gamma_0 \le 0$ rather than $\gamma_0 > 0$ (characterized in
`log_add_one_pos_iff_exp_neg_one_lt` and witnessed at $c = e^{-1}$ in
`exists_poissonMeasure_not_pos_log_add_one`), and at $c = 0$ the real logarithm $\log 0$ is
undefined in standard analysis. Nevertheless, the asymptotic tail estimate
`HasJumpTailBound P N (Real.log c + 1)` holds for every $c > 0$
(`hasJumpTailBound_of_stochasticallyDominated_poisson`), and by monotonicity in $\gamma_0$
(`HasJumpTailBound.regimeSDEAssump4`) together with vanishing of the tail above $0$ when $c = 0$,
the existential statement `RegimeSDEAssump4 P N` holds unconditionally for every $c \in [0, \infty)$
(`regimeSDEAssump4_of_stochasticallyDominated_poisson`).
-/

public section

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped Asymptotics NNReal Nat Topology

namespace Papers.arxiv_2101_03250

/-! ### Super-exponential jump-tail bounds -/

section JumpTail

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Super-exponential upper-tail bound for a natural-valued random variable `N` under a measure `P`
with real parameter `γ₀`: `P.real {ω | n < N ω} = o(exp (-n * (log n - γ₀)))` as `n → ∞`. -/
@[expose] def HasJumpTailBound (P : Measure Ω) (N : Ω → ℕ) (γ₀ : ℝ) : Prop :=
  (fun n : ℕ ↦ P.real {ω | n < N ω}) =o[Filter.atTop]
    (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (Real.log n - γ₀)))

theorem hasJumpTailBound_def (P : Measure Ω) (N : Ω → ℕ) (γ₀ : ℝ) :
    HasJumpTailBound P N γ₀ =
      ((fun n : ℕ ↦ P.real {ω | n < N ω}) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (Real.log n - γ₀)))) := by
  rfl

@[simp, grind =]
theorem hasJumpTailBound_iff {P : Measure Ω} {N : Ω → ℕ} {γ₀ : ℝ} :
    HasJumpTailBound P N γ₀ ↔
      (fun n : ℕ ↦ P.real {ω | n < N ω}) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (Real.log n - γ₀))) :=
  Iff.rfl

/-- Existential super-exponential jump-tail condition: there exists a strictly positive constant
`γ₀ > 0` such that `HasJumpTailBound P N γ₀` holds. -/
@[expose] def RegimeSDEAssump4 (P : Measure Ω) (N : Ω → ℕ) : Prop :=
  ∃ γ₀ : ℝ, 0 < γ₀ ∧ HasJumpTailBound P N γ₀

theorem regimeSDEAssump4_def (P : Measure Ω) (N : Ω → ℕ) :
    RegimeSDEAssump4 P N = (∃ γ₀ : ℝ, 0 < γ₀ ∧ HasJumpTailBound P N γ₀) := by
  rfl

@[grind =]
theorem regimeSDEAssump4_iff {P : Measure Ω} {N : Ω → ℕ} :
    RegimeSDEAssump4 P N ↔ ∃ γ₀ : ℝ, 0 < γ₀ ∧ HasJumpTailBound P N γ₀ :=
  Iff.rfl

/-- Monotonicity of `HasJumpTailBound` in the exponential growth parameter: if `γ₀ ≤ γ₁`, then
`HasJumpTailBound P N γ₀` implies `HasJumpTailBound P N γ₁`. -/
theorem HasJumpTailBound.mono {P : Measure Ω} {N : Ω → ℕ} {γ₀ γ₁ : ℝ}
    (h : HasJumpTailBound P N γ₀) (hγ : γ₀ ≤ γ₁) :
    HasJumpTailBound P N γ₁ := by
  rw [hasJumpTailBound_iff] at h ⊢
  refine h.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
  rw [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `HasJumpTailBound` is invariant under `P`-almost-everywhere equality of jump counts. -/
theorem HasJumpTailBound.congr_ae {P : Measure Ω} {N N' : Ω → ℕ} {γ₀ : ℝ}
    (h : HasJumpTailBound P N γ₀) (hNN' : N =ᵐ[P] N') :
    HasJumpTailBound P N' γ₀ := by
  rw [hasJumpTailBound_iff] at h ⊢
  refine (EventuallyEq.of_eq (funext fun n ↦ ?_)).trans_isLittleO h
  exact measureReal_congr (hNN'.symm.mono fun _ hω ↦ by dsimp; rw [hω])

/-- Any real parameter `γ₀ : ℝ` (not necessarily positive) witnessing `HasJumpTailBound P N γ₀`
upgrades to `RegimeSDEAssump4 P N` via the positive parameter `max γ₀ 1 > 0`. -/
theorem HasJumpTailBound.regimeSDEAssump4 {P : Measure Ω} {N : Ω → ℕ} {γ₀ : ℝ}
    (h : HasJumpTailBound P N γ₀) :
    RegimeSDEAssump4 P N :=
  ⟨max γ₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right γ₀ 1), h.mono (le_max_left γ₀ 1)⟩

/-- `RegimeSDEAssump4` is invariant under `P`-almost-everywhere equality of jump counts. -/
theorem RegimeSDEAssump4.congr_ae {P : Measure Ω} {N N' : Ω → ℕ}
    (h : RegimeSDEAssump4 P N) (hNN' : N =ᵐ[P] N') :
    RegimeSDEAssump4 P N' := by
  rcases h with ⟨γ₀, hγ₀, htail⟩
  exact ⟨γ₀, hγ₀, htail.congr_ae hNN'⟩

/-- If the upper-tail real probabilities `P.real {ω | n < N ω}` vanish for all sufficiently large
`n`, then `HasJumpTailBound P N γ₀` holds for every `γ₀ : ℝ`. -/
theorem hasJumpTailBound_of_eventually_zero {P : Measure Ω} {N : Ω → ℕ}
    (h : ∀ᶠ n in Filter.atTop, P.real {ω | n < N ω} = 0) (γ₀ : ℝ) :
    HasJumpTailBound P N γ₀ := by
  rw [hasJumpTailBound_iff]
  have hzero : (fun n : ℕ ↦ P.real {ω | n < N ω}) =ᶠ[Filter.atTop] fun _ : ℕ ↦ (0 : ℝ) := h
  exact hzero.trans_isLittleO (Asymptotics.isLittleO_zero _ _)

/-- If the upper-tail real probabilities `P.real {ω | n < N ω}` vanish for all sufficiently large
`n`, then `RegimeSDEAssump4 P N` holds. -/
theorem regimeSDEAssump4_of_eventually_zero {P : Measure Ω} {N : Ω → ℕ}
    (h : ∀ᶠ n in Filter.atTop, P.real {ω | n < N ω} = 0) :
    RegimeSDEAssump4 P N :=
  ⟨1, zero_lt_one, hasJumpTailBound_of_eventually_zero h 1⟩

/-- If `N` is `P`-almost everywhere bounded above by a constant `M : ℕ`, then
`HasJumpTailBound P N γ₀` holds for every `γ₀ : ℝ`. -/
theorem hasJumpTailBound_of_ae_le_const {P : Measure Ω} {N : Ω → ℕ} {M : ℕ}
    (hM : ∀ᵐ ω ∂P, N ω ≤ M) (γ₀ : ℝ) :
    HasJumpTailBound P N γ₀ := by
  refine hasJumpTailBound_of_eventually_zero (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩) γ₀
  have hnull : P {ω | n < N ω} = 0 :=
    measure_mono_null (fun ω hω ↦ not_le.mpr (lt_of_le_of_lt hn hω)) (ae_iff.mp hM)
  simp [Measure.real, hnull]

/-- If `N` is `P`-almost everywhere bounded above by a constant `M : ℕ`, then
`RegimeSDEAssump4 P N` holds. -/
theorem regimeSDEAssump4_of_ae_le_const {P : Measure Ω} {N : Ω → ℕ} {M : ℕ}
    (hM : ∀ᵐ ω ∂P, N ω ≤ M) :
    RegimeSDEAssump4 P N :=
  (hasJumpTailBound_of_ae_le_const hM 1).regimeSDEAssump4

/-- Any deterministic constant jump count `fun _ ↦ M` satisfies `RegimeSDEAssump4`. -/
theorem regimeSDEAssump4_const (P : Measure Ω) (M : ℕ) :
    RegimeSDEAssump4 P (fun _ ↦ M) :=
  regimeSDEAssump4_of_ae_le_const (Eventually.of_forall fun _ ↦ le_rfl)

/-- Continuous-threshold transfer for `HasJumpTailBound`: if `HasJumpTailBound P N γ₀` holds and
`γ₀ < γ₁`, then `P.real {ω | x < (N ω : ℝ)} = o(exp (-x * (log x - γ₁)))` as `x → ∞` in `ℝ`. -/
theorem HasJumpTailBound.isLittleO_real {P : Measure Ω} {N : Ω → ℕ} {γ₀ γ₁ : ℝ}
    (h : HasJumpTailBound P N γ₀) (hγ : γ₀ < γ₁) :
    (fun x : ℝ ↦ P.real {ω | x < (N ω : ℝ)}) =o[Filter.atTop]
      (fun x : ℝ ↦ Real.exp (-x * (Real.log x - γ₁))) := by
  have hcomp :
      (fun x : ℝ ↦ P.real {ω | ⌊x⌋₊ < N ω}) =o[Filter.atTop]
        (fun x : ℝ ↦ Real.exp (-(⌊x⌋₊ : ℝ) * (Real.log (⌊x⌋₊ : ℝ) - γ₀))) :=
    h.comp_tendsto tendsto_nat_floor_atTop
  have heq :
      (fun x : ℝ ↦ P.real {ω | x < (N ω : ℝ)}) =ᶠ[Filter.atTop]
        (fun x : ℝ ↦ P.real {ω | ⌊x⌋₊ < N ω}) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact congrArg P.real (Set.ext fun _ ↦ (Nat.floor_lt hx).symm)
  refine (heq.trans_isLittleO hcomp).trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  have hlog : Real.log =o[Filter.atTop] (fun x : ℝ ↦ x) := by
    simpa using isLittleO_log_rpow_atTop zero_lt_one
  have hδ : 0 < (γ₁ - γ₀) / 2 := half_pos (sub_pos.mpr hγ)
  filter_upwards [eventually_ge_atTop (max 2 (2 * (1 + |γ₀|) / (γ₁ - γ₀))),
    hlog.bound hδ] with x hx hlogx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx_lin : 2 * (1 + |γ₀|) / (γ₁ - γ₀) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hfloor_ge_two : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num [hx2])
  have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hfloor_ge_two
  have hn_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_succ : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ (γ₁ - γ₀) / 2 * x := by
    rwa [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hx0] at hlogx
  have hn_log_diff : (⌊x⌋₊ : ℝ) * (Real.log x - Real.log (⌊x⌋₊ : ℝ)) ≤ 1 := by
    have hdiv_pos : 0 < x / (⌊x⌋₊ : ℝ) := div_pos (by linarith) hn_pos
    have hlog_div : Real.log (x / (⌊x⌋₊ : ℝ)) ≤ x / (⌊x⌋₊ : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (by linarith) hn_pos.ne'] at hlog_div
    have hmul := mul_le_mul_of_nonneg_left hlog_div hn_pos.le
    have hrhs : (⌊x⌋₊ : ℝ) * (x / (⌊x⌋₊ : ℝ) - 1) = x - (⌊x⌋₊ : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hxlog_diff : x * Real.log x - (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have hrem : (x - (⌊x⌋₊ : ℝ)) * Real.log x ≤ 1 * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
    linarith
  have hgamma_rem : -(γ₀ * (x - (⌊x⌋₊ : ℝ))) ≤ |γ₀| := by
    have hdiff_abs : |x - (⌊x⌋₊ : ℝ)| = x - (⌊x⌋₊ : ℝ) := abs_of_nonneg (sub_nonneg.mpr hn_le_x)
    have habs : |γ₀ * (x - (⌊x⌋₊ : ℝ))| ≤ |γ₀| * 1 := by
      rw [abs_mul, hdiff_abs]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg γ₀)
    linarith [neg_abs_le (γ₀ * (x - (⌊x⌋₊ : ℝ)))]
  have hconst_le : 1 + |γ₀| ≤ (γ₁ - γ₀) / 2 * x := by
    have hγpos : 0 < γ₁ - γ₀ := sub_pos.mpr hγ
    have hmul := (div_le_iff₀ hγpos).mp hx_lin
    linarith
  rw [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  linarith

/-- Under `RegimeSDEAssump4 P N`, there exists `γ₁ > 0` such that the real-threshold upper tail
`P.real {ω | x < (N ω : ℝ)}` is `o(exp (-x * (log x - γ₁)))` as `x → ∞`. -/
theorem RegimeSDEAssump4.exists_isLittleO_real {P : Measure Ω} {N : Ω → ℕ}
    (h : RegimeSDEAssump4 P N) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
      (fun x : ℝ ↦ P.real {ω | x < (N ω : ℝ)}) =o[Filter.atTop]
        (fun x : ℝ ↦ Real.exp (-x * (Real.log x - γ₁))) := by
  rcases h with ⟨γ₀, hγ₀, htail⟩
  exact ⟨γ₀ + 1, by linarith, htail.isLittleO_real (lt_add_one γ₀)⟩

end JumpTail

/-! ### Stochastic domination of natural-valued random variables -/

section StochasticDomination

/-- Characterization of canonical stochastic domination `ProbabilityTheory.IsStochasticallyDominated
(P.map N) (P'.map N')` between probability laws of natural-valued random variables in terms of
upper-tail probabilities `P.real {ω | n ≤ N ω} ≤ P'.real {ω' | n ≤ N' ω'}`. -/
theorem isStochasticallyDominated_map_nat_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {N : Ω → ℕ} {N' : Ω' → ℕ}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P') :
    ProbabilityTheory.IsStochasticallyDominated (P.map N) (P'.map N') ↔
      ∀ n : ℕ, P.real {ω | n ≤ N ω} ≤ P'.real {ω' | n ≤ N' ω'} := by
  have htail_eq : ∀ (n : ℕ),
      (P.map N).real (Set.Ici n) = P.real {ω | n ≤ N ω} ∧
      (P'.map N').real (Set.Ici n) = P'.real {ω' | n ≤ N' ω'} := fun n ↦ by
    refine ⟨?_, ?_⟩
    · simp only [Measure.real, Measure.map_apply_of_aemeasurable hN .of_discrete]; rfl
    · simp only [Measure.real, Measure.map_apply_of_aemeasurable hN' .of_discrete]; rfl
  rw [ProbabilityTheory.isStochasticallyDominated_iff]
  constructor
  · intro hdom n
    rw [← (htail_eq n).1, ← (htail_eq n).2, Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (hdom.2 .of_discrete (IsUpperSet.Ici n))
  · intro htail
    refine ⟨by simp [Measure.map_apply_of_aemeasurable hN MeasurableSet.univ,
        Measure.map_apply_of_aemeasurable hN' MeasurableSet.univ], fun U _ hU_upper ↦ ?_⟩
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hU_eq : U = Set.Ici (sInf U) := by
        ext k
        exact ⟨fun hk ↦ Nat.sInf_le hk, fun hk ↦ hU_upper hk (Nat.sInf_mem hne)⟩
      rw [hU_eq, ← ENNReal.ofReal_toReal (measure_ne_top (P.map N) _),
        ← ENNReal.ofReal_toReal (measure_ne_top (P'.map N') _)]
      exact ENNReal.ofReal_le_ofReal (by
        change (P.map N).real (Set.Ici (sInf U)) ≤ (P'.map N').real (Set.Ici (sInf U))
        rw [(htail_eq (sInf U)).1, (htail_eq (sInf U)).2]
        exact htail (sInf U))

/-- Pointwise `P`-almost-everywhere domination `N ≤ᵐ[P] N'` on a probability space implies
`ProbabilityTheory.IsStochasticallyDominated (P.map N) (P.map N')`. -/
theorem isStochasticallyDominated_map_nat_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N N' : Ω → ℕ}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P) (h : N ≤ᵐ[P] N') :
    ProbabilityTheory.IsStochasticallyDominated (P.map N) (P.map N') := by
  rw [isStochasticallyDominated_map_nat_iff hN hN']
  intro n
  simp only [Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae (h.mono fun _ hω hn ↦ le_trans hn hω))

end StochasticDomination

/-! ### Exact and Stirling-asymptotic Poisson upper-tail bounds -/

section PoissonTail

/-- Exact non-asymptotic upper-tail bound for a Poisson distribution of rate `c : ℝ≥0`: for every
`n : ℕ`, `(poissonMeasure c).real (Set.Ici n) ≤ c ^ n / n!`. -/
theorem poissonMeasure_real_Ici_le_pow_div_factorial (c : ℝ≥0) (n : ℕ) :
    (poissonMeasure c).real (Set.Ici n) ≤ (c : ℝ) ^ n / (n.factorial : ℝ) := by
  let p : ℕ → ℝ := fun k ↦ Real.exp (-(c : ℝ)) * (c : ℝ) ^ k / (k.factorial : ℝ)
  let w : ℕ → ℝ := fun k ↦ p k * (Set.Ici n).indicator (1 : ℕ → ℝ) k
  have hp_sum : HasSum p 1 := hasSum_one_poissonMeasure c
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by
    refine mul_nonneg (by dsimp [p]; positivity) ?_
    by_cases hk : k ∈ Set.Ici n <;> simp [hk]
  have hw_le : ∀ k, w k ≤ p k := fun k ↦ by
    dsimp [w]
    by_cases hk : k ∈ Set.Ici n
    · simp [hk]
    · simp only [indicator_of_notMem hk, mul_zero]
      dsimp [p]
      positivity
  have hw_summable : Summable w := Summable.of_nonneg_of_le hw_nonneg hw_le hp_sum.summable
  have hreal_eq : (poissonMeasure c).real (Set.Ici n) = ∑' k : ℕ, w k := by
    rw [← integral_indicator_one (μ := poissonMeasure c) (s := Set.Ici n) .of_discrete,
      integral_poissonMeasure]
    simp [w, p, smul_eq_mul]
  rw [hreal_eq, ← hw_summable.sum_add_tsum_nat_add n]
  have hlow : ∑ k ∈ Finset.range n, w k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : k ∉ Set.Ici n := by
      simp only [mem_Ici, not_le]
      exact Finset.mem_range.mp hk
    simp [w, hnot]
  rw [hlow, zero_add]
  have hmaj : HasSum (fun m : ℕ ↦ ((c : ℝ) ^ n / (n.factorial : ℝ)) * p m)
      ((c : ℝ) ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_one] using hp_sum.mul_left ((c : ℝ) ^ n / (n.factorial : ℝ))
  rw [← hmaj.tsum_eq]
  refine (hw_summable.comp_injective (add_left_injective n)).tsum_le_tsum (fun m ↦ ?_) hmaj.summable
  have hmem : m + n ∈ Set.Ici n := Nat.le_add_left n m
  have hfac_nat : m.factorial * n.factorial ≤ (m + n).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos (m + n)) (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  have hfac_real : (m.factorial : ℝ) * (n.factorial : ℝ) ≤ ((m + n).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) * (n.factorial : ℝ) := by positivity
  calc
    w (m + n) = Real.exp (-(c : ℝ)) * (c : ℝ) ^ (m + n) / ((m + n).factorial : ℝ) := by
      simp [w, p, hmem]
    _ ≤ Real.exp (-(c : ℝ)) * (c : ℝ) ^ (m + n) / ((m.factorial : ℝ) * (n.factorial : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_real
    _ = ((c : ℝ) ^ n / (n.factorial : ℝ)) * p m := by
      dsimp [p]
      rw [pow_add]
      ring

/-- Stirling asymptotic upper bound for the Poisson upper tail: for every positive rate `0 < c`,
`(poissonMeasure c).real (Set.Ici n) = O(n ^ (-1 / 2) * exp (-n * (log n - (log c + 1))))`
as `n → ∞`. -/
theorem isBigO_poissonMeasure_real_Ici_stirling {c : ℝ≥0} (hc : 0 < c) :
    (fun n : ℕ ↦ (poissonMeasure c).real (Set.Ici n)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(n : ℝ) * (Real.log n - (Real.log c + 1)))) := by
  have hc_real : (0 : ℝ) < c := hc
  refine Asymptotics.IsBigO.of_bound (1 / √(2 * Real.pi)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp_eq :
      Real.exp (-(n : ℝ) * (Real.log n - (Real.log c + 1))) =
        (c : ℝ) ^ n / ((n : ℝ) / Real.exp 1) ^ n := by
    have hexp1 :
        -(n : ℝ) * (Real.log n - (Real.log c + 1)) = (n : ℝ) * (Real.log c - Real.log n + 1) := by
      ring
    rw [hexp1, Real.exp_nat_mul, ← div_pow]
    congr 1
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hc_real, Real.exp_log hn_pos]
    field_simp
  have hrpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √(n : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hstirling :
      √(2 * Real.pi) * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) ≤ (n.factorial : ℝ) := by
    have hle := Stirling.le_factorial_stirling n
    rwa [Real.sqrt_mul (by positivity), mul_assoc] at hle
  have hden_pos : 0 < √(2 * Real.pi) * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by positivity
  rw [Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.exp_nonneg _))]
  calc
    (poissonMeasure c).real (Set.Ici n) ≤ (c : ℝ) ^ n / (n.factorial : ℝ) :=
      poissonMeasure_real_Ici_le_pow_div_factorial c n
    _ ≤ (c : ℝ) ^ n / (√(2 * Real.pi) * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hstirling
    _ = 1 / √(2 * Real.pi) * ((1 / √(n : ℝ)) * ((c : ℝ) ^ n / ((n : ℝ) / Real.exp 1) ^ n)) := by
      ring
    _ = 1 / √(2 * Real.pi) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(n : ℝ) * (Real.log n - (Real.log c + 1)))) := by
      rw [hrpow_eq, hexp_eq]

/-- Little-`o` asymptotic bound for the Poisson upper tail: for every positive rate `0 < c`,
`(poissonMeasure c).real (Set.Ici n) = o(exp (-n * (log n - (log c + 1))))` as `n → ∞`. -/
theorem isLittleO_poissonMeasure_real_Ici {c : ℝ≥0} (hc : 0 < c) :
    (fun n : ℕ ↦ (poissonMeasure c).real (Set.Ici n)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (Real.log n - (Real.log c + 1)))) := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have ho_one : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr htend
  have hprod :=
    ho_one.mul_isBigO
      (Asymptotics.isBigO_refl
        (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (Real.log n - (Real.log c + 1)))) Filter.atTop)
  simpa only [one_mul] using (isBigO_poissonMeasure_real_Ici_stirling hc).trans_isLittleO hprod

private lemma measureReal_gt_le_poissonMeasure_Ici_succ {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : Ω → ℕ} {Nstar : Ω' → ℕ} {c : ℝ≥0} (hN : AEMeasurable N P)
    (hLaw : HasLaw Nstar (poissonMeasure c) P')
    (hdom : ProbabilityTheory.IsStochasticallyDominated (P.map N) (P'.map Nstar)) (n : ℕ) :
    P.real {ω | n < N ω} ≤ (poissonMeasure c).real (Set.Ici (n + 1)) := by
  have hset : {ω | n < N ω} = {ω | n + 1 ≤ N ω} := Set.ext fun _ ↦ Nat.lt_iff_add_one_le
  calc
    P.real {ω | n < N ω} = P.real {ω | n + 1 ≤ N ω} := by rw [hset]
    _ ≤ P'.real {ω' | n + 1 ≤ Nstar ω'} :=
      (isStochasticallyDominated_map_nat_iff hN hLaw.aemeasurable).mp hdom (n + 1)
    _ = (poissonMeasure c).real (Set.Ici (n + 1)) :=
      hLaw.measureReal_eq (p := fun k : ℕ ↦ n + 1 ≤ k) .of_discrete

/-- If `N` is stochastically dominated by a Poisson random variable `Nstar` with positive rate
`0 < c`, then `HasJumpTailBound P N (Real.log c + 1)` holds. -/
theorem hasJumpTailBound_of_stochasticallyDominated_poisson {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : Ω → ℕ} {Nstar : Ω' → ℕ} {c : ℝ≥0} (hc : 0 < c) (hN : AEMeasurable N P)
    (hLaw : HasLaw Nstar (poissonMeasure c) P')
    (hdom : ProbabilityTheory.IsStochasticallyDominated (P.map N) (P'.map Nstar)) :
    HasJumpTailBound P N (Real.log (c : ℝ) + 1) := by
  rw [hasJumpTailBound_iff]
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans_isLittleO
    (isLittleO_poissonMeasure_real_Ici hc)
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_gt_le_poissonMeasure_Ici_succ hN hLaw hdom n).trans
    (measureReal_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ n)))

/-- If `N` is stochastically dominated by a Poisson random variable `Nstar` with arbitrary rate
`c : ℝ≥0`, then `RegimeSDEAssump4 P N` holds unconditionally. -/
theorem regimeSDEAssump4_of_stochasticallyDominated_poisson {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : Ω → ℕ} {Nstar : Ω' → ℕ} {c : ℝ≥0} (hN : AEMeasurable N P)
    (hLaw : HasLaw Nstar (poissonMeasure c) P')
    (hdom : ProbabilityTheory.IsStochasticallyDominated (P.map N) (P'.map Nstar)) :
    RegimeSDEAssump4 P N := by
  rcases eq_zero_or_pos c with rfl | hc
  · refine regimeSDEAssump4_of_eventually_zero (Eventually.of_forall fun n ↦ ?_)
    refine le_antisymm ?_ measureReal_nonneg
    calc
      P.real {ω | n < N ω} ≤ (poissonMeasure 0).real (Set.Ici (n + 1)) :=
        measureReal_gt_le_poissonMeasure_Ici_succ hN hLaw hdom n
      _ ≤ ((0 : ℝ≥0) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        poissonMeasure_real_Ici_le_pow_div_factorial 0 (n + 1)
      _ = 0 := by simp
  · exact (hasJumpTailBound_of_stochasticallyDominated_poisson hc hN hLaw hdom).regimeSDEAssump4

/-- Concrete witness: the canonical identity variable under `poissonMeasure c` (`0 < c`) satisfies
`HasJumpTailBound` with parameter `Real.log c + 1`. -/
theorem hasJumpTailBound_poissonMeasure_id {c : ℝ≥0} (hc : 0 < c) :
    HasJumpTailBound (poissonMeasure c) id (Real.log (c : ℝ) + 1) :=
  hasJumpTailBound_of_stochasticallyDominated_poisson hc aemeasurable_id HasLaw.id
    (isStochasticallyDominated_map_nat_of_ae_le aemeasurable_id aemeasurable_id .rfl)

/-- Concrete witness: the canonical identity variable under `poissonMeasure c` satisfies
`RegimeSDEAssump4` for every `c : ℝ≥0`. -/
theorem regimeSDEAssump4_poissonMeasure_id (c : ℝ≥0) :
    RegimeSDEAssump4 (poissonMeasure c) id :=
  regimeSDEAssump4_of_stochasticallyDominated_poisson aemeasurable_id HasLaw.id
    (isStochasticallyDominated_map_nat_of_ae_le aemeasurable_id aemeasurable_id .rfl)

/-- For a positive Poisson rate `0 < c`, the literal tail parameter `γ₀ = log c + 1` is strictly
positive if and only if `exp (-1) < c`. -/
theorem log_add_one_pos_iff_exp_neg_one_lt {c : ℝ≥0} (hc : 0 < c) :
    0 < Real.log (c : ℝ) + 1 ↔ Real.exp (-1) < (c : ℝ) := by
  have hc_real : (0 : ℝ) < c := hc
  rw [← neg_lt_iff_pos_add, ← Real.exp_lt_exp, Real.exp_log hc_real]

/-- Genuine-carrier threshold witness: at the positive Poisson rate `c = exp (-1)`, both
`HasJumpTailBound (poissonMeasure c) id (log c + 1)` and `RegimeSDEAssump4 (poissonMeasure c) id`
hold, whereas the literal parameter `γ₀ = log c + 1` equals `0` and fails `0 < γ₀`. -/
theorem exists_poissonMeasure_not_pos_log_add_one :
    ∃ c : ℝ≥0, 0 < c ∧
      HasJumpTailBound (poissonMeasure c) id (Real.log (c : ℝ) + 1) ∧
      RegimeSDEAssump4 (poissonMeasure c) id ∧
      ¬ (0 < Real.log (c : ℝ) + 1) := by
  let c : ℝ≥0 := Real.toNNReal (Real.exp (-1))
  have hc_coe : (c : ℝ) = Real.exp (-1) := Real.coe_toNNReal _ (Real.exp_nonneg _)
  have hc_pos : 0 < c := by
    rw [← NNReal.coe_pos, hc_coe]
    exact Real.exp_pos (-1)
  refine ⟨c, hc_pos, hasJumpTailBound_poissonMeasure_id hc_pos,
    regimeSDEAssump4_poissonMeasure_id c, ?_⟩
  rw [hc_coe, Real.log_exp]
  norm_num

end PoissonTail

end Papers.arxiv_2101_03250
