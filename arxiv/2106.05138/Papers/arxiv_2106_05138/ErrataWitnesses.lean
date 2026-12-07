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

public import PaperLib.NumericalAnalysis.TimeIntegration.HarmonicGronwall
public import Papers.arxiv_2106_05138.InitialSteps
public import Papers.arxiv_2106_05138.SelfSimilarPde

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Discrepancy Witnesses for `arXiv:2106.05138v2`

Formalizes concrete mathematical witnesses on genuine carriers satisfying all standing assumptions
for the source statement discrepancies in `main3.tex` (`arXiv:2106.05138v2`, Sections 3–4):

* `Papers.arxiv_2106_05138.not_literal_volterraEqV_linear_lhs`: on $K \equiv 1$,
  $\gamma = 0$, $m = 1$, $v \equiv 1/2$ is a solution of `IsPeeledVolterraSolOn`, yet the linear-LHS
  equation fails at $z = 1$ ($1/2 \neq 1/4$).
* `Papers.arxiv_2106_05138.not_literal_simplestRect_step2`,
  `Papers.arxiv_2106_05138.not_literal_simplestRect_step3`: explicit checks after
  `\label{eqn:RectangleSimplest}` at $n = 2$ ($1/4 \neq 1$) and $n = 3$ ($2/27 \neq 3$).
* `Papers.arxiv_2106_05138.literalWeightsEven`,
  `Papers.arxiv_2106_05138.not_literalWeightsEven_exact_const`: verbatim weights from
  `\label{eqn:WeightsEven}` (omitting $i = n - 1$ and shifting odd indices to $[z_i, z_{i+2}]$)
  fail constant reproduction at $K \equiv 1, \gamma = 0, m = 1$ ($-1/6 \neq 1/2$ for $N = n = 2$
  and $5/24 \neq 1/2$ for $N = n = 4$).
* `Papers.arxiv_2106_05138.literalWeightsOdd`,
  `Papers.arxiv_2106_05138.not_literalWeightsOdd_exact_const`: verbatim weights from
  `\label{eqn:WeightsOdd}` (shifting odd $1 < i \le n - 1$ to $[z_{i-1}, z_{i+1}]$) fail exact
  constant reproduction on the benchmark kernel $K(z, s) = (z - s)^1, \gamma = 1, m = 1$ at
  $N = n = 5$ ($179/2500 \neq 1/12$).
* `Papers.arxiv_2106_05138.not_lemma1_literal_gammaAddOne`: active sequence $e_n = n$
  ($\mu = 2, \delta = 1$) satisfies the Lemma 1 recurrence identically yet has ratio $2 \neq 1$
  against $n^{\mu - 1} / (\Gamma(\mu + 1)(\mu - 1))$.
* `Papers.arxiv_2106_05138.not_lemma2_literal_KMinus_upper`,
  `Papers.arxiv_2106_05138.secondOrderWeight_two_zero_neg_and_monotone_failure`:
  counterexample to the $K_-$ upper bound in Lemma 2 (on $K \equiv 4$, $K_- = 1$, $v_0 = 3/4$,
  $v_1 = \sqrt{3/2} > 3/4$) and proof that $w_{2,0} = -2/(3N^2) < 0$ breaks the termwise
  positivity step for second-order weights.
* `Papers.arxiv_2106_05138.sec42_small_m_mu_ge_three`: for
  $K(z, s) = \sqrt{z - s} / (1 + \sin^2 s)$ ($K_- = 1/2, K_+ = 1, \gamma = 1/2$), every
  $m \in (0, 3]$ has $\mu_m \ge 12 / (m + 1) \ge 3$ and $\mu_1 = 64 / \pi > 20$ (not $0.8$).
* `Papers.arxiv_2106_05138.pmeVolterraProfile_deriv_unbounded_on_Ioo`: for
  $m > 2 - \alpha$, `deriv (pmeVolterraProfile α a b m A B)` is unbounded on $(0, 1)$, so
  $\|y'\| = O(1/(m+1))$ holds away from $0$ rather than in the supremum norm on $(0, 1)$.

## Source correspondence

`arXiv:2106.05138v2` (`main3.tex`): `\label{eqn:VolterraEqV}` (line 323),
`\label{eqn:RectangleSimplest}` (lines 363, 367), `\label{eqn:WeightsEven}` (lines 424–432),
`\label{eqn:WeightsOdd}` (lines 451–460), `\label{lem:GB}` (line 536), `\label{lem:BoundV}`
(lines 608–617), Section 4.2 (line 740), Section 4.3 (line 853).

## Formalization Notes

All items formalize concrete discrepancies in the source formulas and parameter bounds on
canonical mathematical objects satisfying the standing assumptions.
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory Set intervalIntegral
open scoped Topology

private lemma integral_id_mul_lin (a b c₀ c₁ : ℝ) :
    ∫ s in a..b, s * (c₀ + c₁ * s) =
      (c₀ / 2 * b ^ 2 + c₁ / 3 * b ^ 3) - (c₀ / 2 * a ^ 2 + c₁ / 3 * a ^ 3) := by
  let F : ℝ → ℝ := fun s ↦ c₀ / 2 * s ^ 2 + c₁ / 3 * s ^ 3
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F (s * (c₀ + c₁ * s)) s := fun s _ ↦
    (((hasDerivAt_pow 2 s).const_mul (c₀ / 2)).add
      ((hasDerivAt_pow 3 s).const_mul (c₁ / 3))).congr_deriv (by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦ s * (c₀ + c₁ * s)).intervalIntegrable a b)

private lemma integral_one_sub_mul_sq_mul_lin (a b c₀ c₁ : ℝ) :
    ∫ s in a..b, (1 - s) * s ^ 2 * (c₀ + c₁ * s) =
      (c₀ / 3 * b ^ 3 + (c₁ - c₀) / 4 * b ^ 4 - c₁ / 5 * b ^ 5) -
        (c₀ / 3 * a ^ 3 + (c₁ - c₀) / 4 * a ^ 4 - c₁ / 5 * a ^ 5) := by
  let F : ℝ → ℝ := fun s ↦ c₀ / 3 * s ^ 3 + (c₁ - c₀) / 4 * s ^ 4 - c₁ / 5 * s ^ 5
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F ((1 - s) * s ^ 2 * (c₀ + c₁ * s)) s := fun s _ ↦
    ((((hasDerivAt_pow 3 s).const_mul (c₀ / 3)).add
      ((hasDerivAt_pow 4 s).const_mul ((c₁ - c₀) / 4))).sub
      ((hasDerivAt_pow 5 s).const_mul (c₁ / 5))).congr_deriv (by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦ (1 - s) * s ^ 2 * (c₀ + c₁ * s)).intervalIntegrable a b)

private lemma integral_const_rpow_one_lin {C : ℝ} (a b c₀ c₁ : ℝ) :
    ∫ s in a..b, C * s ^ (((0 : ℝ) + 1) / 1) * (c₀ + c₁ * s) =
      C * ((c₀ / 2 * b ^ 2 + c₁ / 3 * b ^ 3) - (c₀ / 2 * a ^ 2 + c₁ / 3 * a ^ 3)) := by
  rw [show ∫ s in a..b, C * s ^ (((0 : ℝ) + 1) / 1) * (c₀ + c₁ * s) =
      C * ∫ s in a..b, s * (c₀ + c₁ * s) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show ((0 : ℝ) + 1) / 1 = 1 by norm_num, Real.rpow_one]; ring,
    integral_id_mul_lin]

/-! ### 1. Peeled Volterra LHS -/

/-- Counterexample to the linear-LHS peeled Volterra equation: for $K \equiv 1$,
$\gamma = 0$, $m = 1$, $v \equiv 1/2$ is a genuine solution of `IsPeeledVolterraSolOn`, yet at
$z = 1$ the linear-LHS integral expression equals $1/4 \ne 1/2 = v(1)$. -/
theorem not_literal_volterraEqV_linear_lhs :
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let v : ℝ → ℝ := fun _ ↦ 1 / 2
    IsPeeledVolterraSolOn K 1 0 1 v ∧
      (1 : ℝ) ^ (-(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1))) *
          ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((0 : ℝ) + 1) / 1) * v s = 1 / 4 ∧
      ¬ ∀ z ∈ Ioc (0 : ℝ) 1,
        v z = z ^ (-(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1))) *
          ∫ s in (0 : ℝ)..z, K z s * s ^ (((0 : ℝ) + 1) / 1) * v s := by
  intro K v
  have hC : powerVolterraBetaConst (1 : ℝ) 0 1 = 1 / 2 := by
    rw [powerVolterraBetaConst_def]
    norm_num [ProbabilityTheory.beta_one_left]
  have hconst := isPeeledVolterraSolOn_const (K_val := 1) (γ := 0) (m := 1) 1
    zero_le_one le_rfl one_pos
  have hK_eq : (fun z s : ℝ ↦ (1 : ℝ) * (z - s) ^ (0 : ℝ)) = K := by
    ext z s; simp [K]
  have hv_eq : (fun _ : ℝ ↦ (powerVolterraBetaConst (1 : ℝ) 0 1) ^ (1 / (1 : ℝ))) = v := by
    ext z; rw [hC, div_one, Real.rpow_one]
  rw [hK_eq, hv_eq] at hconst
  have hrhs : (1 : ℝ) ^ (-(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1))) *
      ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((0 : ℝ) + 1) / 1) * v s = 1 / 4 := by
    have hint : ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((0 : ℝ) + 1) / 1) * v s =
        ∫ s in (0 : ℝ)..1, (1 : ℝ) * s ^ (((0 : ℝ) + 1) / 1) * (1 / 2 + 0 * s) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K, v]; ring
    rw [Real.one_rpow, one_mul, hint, integral_const_rpow_one_lin]
    norm_num
  refine ⟨hconst, hrhs, fun h ↦ ?_⟩
  have h1 := h 1 ⟨zero_lt_one, le_rfl⟩
  rw [hrhs] at h1
  norm_num [v] at h1

/-! ### 2. Simplest Rectangle Checks -/

/-- Step $n = 2$ evaluation for `simplestRectWeight`: for $K \equiv 1$,
$\gamma = 0$, $m = 1$, $K_+ = 1$, $C = 1$, and any $N \ge 2$, the scheme evaluates
$z_2^{-2}(w_{2,0}(h) + w_{2,1}(h)) C = 1/4 \ne 1 = C K_+$. -/
theorem not_literal_simplestRect_step2 {N : ℕ} (hN : 2 ≤ N) :
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let rhs := (gridNode N 2) ^ (-(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1))) *
      ∑ i ∈ Finset.range 2, simplestRectWeight K 1 0 N 2 i (gridStep N) * 1
    rhs = 1 / 4 ∧ rhs ≠ (1 : ℝ) * 1 := by
  intro K rhs
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h0 : simplestRectWeight K 1 0 N 2 0 (gridStep N) = 0 := by
    rw [simplestRectWeight_def, gridNode_zero]
    norm_num [Real.zero_rpow]
  have h1 : simplestRectWeight K 1 0 N 2 1 (gridStep N) = (1 / (N : ℝ)) ^ 2 := by
    rw [simplestRectWeight_def, gridStep_def, gridNode_def, gridNode_def]
    simp only [K]
    rw [show ((0 : ℝ) + 1) / 1 = 1 by norm_num, Real.rpow_one]
    push_cast; ring
  have hpow : (gridNode N 2) ^ (-(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1))) = ((N : ℝ) / 2) ^ 2 := by
    rw [gridNode_def, show -(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1)) = -2 by norm_num,
      Real.rpow_neg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast; rw [div_pow, inv_div, div_pow]
  have hrhs : rhs = 1 / 4 := by
    dsimp only [rhs]
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, hpow]
    field_simp [hN_pos.ne']
    ring
  exact ⟨hrhs, by rw [hrhs]; norm_num⟩

/-- Step $n = 3$ evaluation for `simplestRectWeight`: for $K(z, s) = (z - s)^1$,
$\gamma = 1$, $m = 1$, $K_+ = 1$, $v_0 = v_1 = v_2 = 1$, and any $N \ge 3$, the scheme
evaluates $z_3^{-4}(w_{3,0}(h) + w_{3,1}(h) + w_{3,2}(h)) = 2/27 \ne 3 = K_+(2^1 + 1)$. -/
theorem not_literal_simplestRect_step3 {N : ℕ} (hN : 3 ≤ N) :
    let K : ℝ → ℝ → ℝ := fun z s ↦ (z - s) ^ (1 : ℝ)
    let rhs := (gridNode N 3) ^ (-(((1 : ℝ) + 1) * (((1 : ℝ) + 1) / 1))) *
      ∑ i ∈ Finset.range 3, simplestRectWeight K 1 1 N 3 i (gridStep N) * 1
    rhs = 2 / 27 ∧ rhs ≠ (1 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) + 1) := by
  intro K rhs
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h0 : simplestRectWeight K 1 1 N 3 0 (gridStep N) = 0 := by
    rw [simplestRectWeight_def, gridNode_zero]
    norm_num [Real.zero_rpow]
  have h1 : simplestRectWeight K 1 1 N 3 1 (gridStep N) = 2 / (N : ℝ) ^ 4 := by
    rw [simplestRectWeight_def, gridStep_def, gridNode_def, gridNode_def]
    simp only [K, Real.rpow_one, show ((1 : ℝ) + 1) / 1 = 2 by norm_num, Real.rpow_two]
    push_cast; ring
  have h2 : simplestRectWeight K 1 1 N 3 2 (gridStep N) = 4 / (N : ℝ) ^ 4 := by
    rw [simplestRectWeight_def, gridStep_def, gridNode_def, gridNode_def]
    simp only [K, Real.rpow_one, show ((1 : ℝ) + 1) / 1 = 2 by norm_num, Real.rpow_two]
    push_cast; ring
  have hpow : (gridNode N 3) ^ (-(((1 : ℝ) + 1) * (((1 : ℝ) + 1) / 1))) =
      ((N : ℝ) / 3) ^ 4 := by
    rw [gridNode_def, show -(((1 : ℝ) + 1) * (((1 : ℝ) + 1) / 1)) = -4 by norm_num,
      Real.rpow_neg (by positivity), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast; rw [div_pow, inv_div, div_pow]
  have hrhs : rhs = 2 / 27 := by
    dsimp only [rhs]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, hpow]
    field_simp [hN_pos.ne']; ring
  refine ⟨hrhs, ?_⟩
  rw [hrhs, Real.rpow_one]; norm_num

/-! ### 3–4. Verbatim Literal Second-Order Weights -/

/-- Shifted-index even-$n$ quadrature weights: restricted to $0 \le i \le n - 2$ (returning $0$ at
$i = n - 1$), and integrating on $[z_i, z_{i+2}]$ with factor $(s - z_i) / h$ for odd $i$. -/
noncomputable def literalWeightsEven (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) : ℝ :=
  if Even n ∧ i + 2 ≤ n then
    if Even i then
      ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h)
    else
      ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - (i : ℝ) * h) / h)
  else 0

/-- Definitional unfolding of `literalWeightsEven`. -/
lemma literalWeightsEven_def (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) :
    literalWeightsEven K m γ N n i h =
      if Even n ∧ i + 2 ≤ n then
        if Even i then
          ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
            K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h)
        else
          ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
            K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - (i : ℝ) * h) / h)
      else 0 := rfl

@[simp] theorem literalWeightsEven_even_even (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Even n) (hi_le : i + 2 ≤ n) (hi : Even i) :
    literalWeightsEven K m γ N n i h =
      ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - (i : ℝ) * h) / h) := by
  simp [literalWeightsEven_def, hn, hi_le, hi]

@[simp] theorem literalWeightsEven_even_odd (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Even n) (hi_le : i + 2 ≤ n) (hi : Odd i) :
    literalWeightsEven K m γ N n i h =
      ∫ s in (i : ℝ) * h..((i + 2 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - (i : ℝ) * h) / h) := by
  simp [literalWeightsEven_def, hn, hi_le, Nat.not_even_iff_odd.mpr hi]

@[simp] theorem literalWeightsEven_last (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n : ℕ} (h : ℝ) :
    literalWeightsEven K m γ N n (n - 1) h = 0 := by
  simp [literalWeightsEven_def, show ¬ (n - 1 + 2 ≤ n) by omega]

private lemma int_lit_even (k N : ℕ) (hN : 1 ≤ N) (isEven : Bool) :
    (∫ s in (k : ℝ) * (1 / (N : ℝ))..((k + 2 : ℕ) : ℝ) * (1 / (N : ℝ)),
      (1 : ℝ) * s ^ (((0 : ℝ) + 1) / 1) *
        (if isEven then 1 - (s - (k : ℝ) * (1 / (N : ℝ))) / (1 / (N : ℝ))
         else (s - (k : ℝ) * (1 / (N : ℝ))) / (1 / (N : ℝ)))) =
    (let a : ℝ := (k : ℝ) / (N : ℝ); let b : ℝ := ((k + 2 : ℕ) : ℝ) / (N : ℝ)
    if isEven then
      ((1 + (k : ℝ)) / 2 * b ^ 2 - (N : ℝ) / 3 * b ^ 3) -
        ((1 + (k : ℝ)) / 2 * a ^ 2 - (N : ℝ) / 3 * a ^ 3)
    else
      ((-(k : ℝ)) / 2 * b ^ 2 + (N : ℝ) / 3 * b ^ 3) -
        ((-(k : ℝ)) / 2 * a ^ 2 + (N : ℝ) / 3 * a ^ 3)) := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  rw [show (k : ℝ) * (1 / (N : ℝ)) = (k : ℝ) / (N : ℝ) by ring,
    show ((k + 2 : ℕ) : ℝ) * (1 / (N : ℝ)) = ((k + 2 : ℕ) : ℝ) / (N : ℝ) by ring]
  cases isEven <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show ∫ s in (k : ℝ) / (N : ℝ)..((k + 2 : ℕ) : ℝ) / (N : ℝ), (1 : ℝ) *
        s ^ (((0 : ℝ) + 1) / 1) * ((s - (k : ℝ) / (N : ℝ)) / (1 / (N : ℝ))) =
      ∫ s in (k : ℝ) / (N : ℝ)..((k + 2 : ℕ) : ℝ) / (N : ℝ),
        (1 : ℝ) * s ^ (((0 : ℝ) + 1) / 1) * ((-(k : ℝ)) + (N : ℝ) * s) from
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show ((0 : ℝ) + 1) / 1 = 1 by norm_num, Real.rpow_one]; field_simp [hN_ne]; ring,
      integral_const_rpow_one_lin]
    ring
  · rw [show ∫ s in (k : ℝ) / (N : ℝ)..((k + 2 : ℕ) : ℝ) / (N : ℝ), (1 : ℝ) *
        s ^ (((0 : ℝ) + 1) / 1) * (1 - (s - (k : ℝ) / (N : ℝ)) / (1 / (N : ℝ))) =
      ∫ s in (k : ℝ) / (N : ℝ)..((k + 2 : ℕ) : ℝ) / (N : ℝ),
        (1 : ℝ) * s ^ (((0 : ℝ) + 1) / 1) * ((1 + (k : ℝ)) + (-(N : ℝ)) * s) from
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show ((0 : ℝ) + 1) / 1 = 1 by norm_num, Real.rpow_one]; field_simp [hN_ne]; ring,
      integral_const_rpow_one_lin]
    ring

/-- Counterexample showing `literalWeightsEven` fails exact constant reproduction: for $K \equiv 1$,
$\gamma = 0$, $m = 1$, the literal quadrature sum on $v \equiv 1$ equals $-1/6 \ne 1/2$ at
$N = n = 2$ (and $5/24 \ne 1/2$ at $N = n = 4$), and fails `IsExplicitVolterraSeq` on $c = 1/2$. -/
theorem not_literalWeightsEven_exact_const :
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let c : ℝ := (powerVolterraBetaConst (1 : ℝ) 0 1) ^ (1 / (1 : ℝ))
    c = 1 / 2 ∧
      (∑ i ∈ Finset.range 2, literalWeightsEven K 1 0 2 2 i (gridStep 2) * 1 = -1 / 6) ∧
      (∑ i ∈ Finset.range 2, literalWeightsEven K 1 0 2 2 i (gridStep 2) * 1 ≠
        ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((0 : ℝ) + 1) / 1) * 1) ∧
      (∑ i ∈ Finset.range 4, literalWeightsEven K 1 0 4 4 i (gridStep 4) * 1 = 5 / 24) ∧
      ¬ IsExplicitVolterraSeq 1 0 (literalWeightsEven K 1 0 2) 2 (fun _ ↦ c) := by
  intro K c
  have hc : c = 1 / 2 := by
    dsimp only [c]; rw [powerVolterraBetaConst_def]
    norm_num [ProbabilityTheory.beta_one_left]
  have hint_exact : ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((0 : ℝ) + 1) / 1) * 1 = 1 / 2 := by
    have hcongr : ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((0 : ℝ) + 1) / 1) * 1 =
        ∫ s in (0 : ℝ)..1, (1 : ℝ) * s ^ (((0 : ℝ) + 1) / 1) * (1 + 0 * s) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K]; ring
    rw [hcongr, integral_const_rpow_one_lin]; norm_num
  have h20 : literalWeightsEven K 1 0 2 2 0 (gridStep 2) = -1 / 6 := by
    rw [literalWeightsEven_even_even K 1 0 (gridStep 2) (by decide) (by omega) (by decide),
      gridStep_def]
    have h := int_lit_even 0 2 (by omega) true
    simp only [K, ↓reduceIte] at h ⊢
    rw [h]; norm_num
  have h21 : literalWeightsEven K 1 0 2 2 1 (gridStep 2) = 0 :=
    literalWeightsEven_last K 1 0 (n := 2) (gridStep 2)
  have hsum2 : ∑ i ∈ Finset.range 2, literalWeightsEven K 1 0 2 2 i (gridStep 2) * 1 = -1 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h20, h21]; norm_num
  have h40 : literalWeightsEven K 1 0 4 4 0 (gridStep 4) = -1 / 24 := by
    rw [literalWeightsEven_even_even K 1 0 (gridStep 4) (by decide) (by omega) (by decide),
      gridStep_def]
    have h := int_lit_even 0 4 (by omega) true
    simp only [K, ↓reduceIte] at h ⊢
    rw [h]; norm_num
  have h41 : literalWeightsEven K 1 0 4 4 1 (gridStep 4) = 7 / 24 := by
    rw [literalWeightsEven_even_odd K 1 0 (gridStep 4) (by decide) (by omega) (by decide),
      gridStep_def]
    have h := int_lit_even 1 4 (by omega) false
    simp only [K, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [h]; norm_num
  have h42 : literalWeightsEven K 1 0 4 4 2 (gridStep 4) = -1 / 24 := by
    rw [literalWeightsEven_even_even K 1 0 (gridStep 4) (by decide) (by omega) (by decide),
      gridStep_def]
    have h := int_lit_even 2 4 (by omega) true
    simp only [K, ↓reduceIte] at h ⊢
    rw [h]; norm_num
  have h43 : literalWeightsEven K 1 0 4 4 3 (gridStep 4) = 0 :=
    literalWeightsEven_last K 1 0 (n := 4) (gridStep 4)
  have hsum4 : ∑ i ∈ Finset.range 4, literalWeightsEven K 1 0 4 4 i (gridStep 4) * 1 = 5 / 24 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h40, h41, h42, h43]
    norm_num
  refine ⟨hc, hsum2, by rw [hsum2, hint_exact]; norm_num, hsum4, fun hseq ↦ ?_⟩
  rw [isExplicitVolterraSeq_iff] at hseq
  have h2 := (hseq 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
  rw [Finset.sum_range_succ, Finset.sum_range_one, h20, h21, hc, gridNode_def] at h2
  norm_num at h2

/-- Shifted-index odd-$n$ quadrature weights:
for $1 < i \le n - 1$, odd $i$ uses $[z_{i-1}, z_{i+1}]$ and $1 - (s - z_{i-1}) / h$ rather than
$[z_i, z_{i+2}]$ and $1 - (s - z_i) / h$. -/
noncomputable def literalWeightsOdd (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) : ℝ :=
  if Odd n ∧ i ≤ n - 1 then
    if i = 0 then ∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - s / h)
    else if i = 1 then
      (∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / h)) +
        (∫ s in h..(3 : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - h) / h))
    else if Even i then
      ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h)
    else
      ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - ((i - 1 : ℕ) : ℝ) * h) / h)
  else 0

/-- Definitional unfolding of `literalWeightsOdd`. -/
lemma literalWeightsOdd_def (K : ℝ → ℝ → ℝ) (m γ : ℝ) (N n i : ℕ) (h : ℝ) :
    literalWeightsOdd K m γ N n i h =
      if Odd n ∧ i ≤ n - 1 then
        if i = 0 then ∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - s / h)
        else if i = 1 then
          (∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / h)) +
            (∫ s in h..(3 : ℝ) * h,
              K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - h) / h))
        else if Even i then
          ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
            K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h)
        else
          ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
            K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - ((i - 1 : ℕ) : ℝ) * h) / h)
      else 0 := rfl

@[simp] theorem literalWeightsOdd_odd_zero (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n : ℕ} (h : ℝ)
    (hn : Odd n) :
    literalWeightsOdd K m γ N n 0 h =
      ∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - s / h) := by
  simp [literalWeightsOdd_def, hn]

@[simp] theorem literalWeightsOdd_odd_one (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n : ℕ} (h : ℝ)
    (hn : Odd n) (hn2 : 2 ≤ n) :
    literalWeightsOdd K m γ N n 1 h =
      (∫ s in (0 : ℝ)..h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (s / h)) +
        (∫ s in h..(3 : ℝ) * h, K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - h) / h)) := by
  simp [literalWeightsOdd_def, hn, show 1 ≤ n - 1 by omega]

@[simp] theorem literalWeightsOdd_odd_even (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Odd n) (hi1 : 1 < i) (hin : i ≤ n - 1) (hi : Even i) :
    literalWeightsOdd K m γ N n i h =
      ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * ((s - ((i - 1 : ℕ) : ℝ) * h) / h) := by
  simp [literalWeightsOdd_def, hn, hin, hi, show i ≠ 0 by omega, show i ≠ 1 by omega]

@[simp] theorem literalWeightsOdd_odd_odd (K : ℝ → ℝ → ℝ) (m γ : ℝ) {N n i : ℕ} (h : ℝ)
    (hn : Odd n) (hi1 : 1 < i) (hin : i ≤ n - 1) (hi : Odd i) :
    literalWeightsOdd K m γ N n i h =
      ∫ s in ((i - 1 : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h,
        K (gridNode N n) s * s ^ ((γ + 1) / m) * (1 - (s - ((i - 1 : ℕ) : ℝ) * h) / h) := by
  simp [literalWeightsOdd_def, hn, hin, Nat.not_even_iff_odd.mpr hi, show i ≠ 0 by omega,
    show i ≠ 1 by omega]

private lemma int_lit_odd_k1 (a b c₀ c₁ : ℝ) {φ : ℝ → ℝ} (hφ : ∀ s, φ s = c₀ + c₁ * s) :
    (∫ s in a..b, (gridNode 5 5 - s) ^ (1 : ℝ) * s ^ (((1 : ℝ) + 1) / 1) * φ s) =
      (c₀ / 3 * b ^ 3 + (c₁ - c₀) / 4 * b ^ 4 - c₁ / 5 * b ^ 5) -
        (c₀ / 3 * a ^ 3 + (c₁ - c₀) / 4 * a ^ 4 - c₁ / 5 * a ^ 5) := by
  have hcongr : ∫ s in a..b, (gridNode 5 5 - s) ^ (1 : ℝ) * s ^ (((1 : ℝ) + 1) / 1) * φ s =
      ∫ s in a..b, (1 - s) * s ^ 2 * (c₀ + c₁ * s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      have hz5 : gridNode 5 5 = 1 := by rw [gridNode_def]; norm_num
      rw [hz5, Real.rpow_one, show ((1 : ℝ) + 1) / 1 = 2 by norm_num, Real.rpow_two, hφ]
  rw [hcongr, integral_one_sub_mul_sq_mul_lin]

/-- Counterexample showing `literalWeightsOdd` fails exact constant reproduction on the benchmark
kernel $K(z, s) = (z - s)^1$ ($\gamma = 1, m = 1$): at $N = n = 5$, the quadrature sum on
$v \equiv 1$ equals $179 / 2500 \ne 1 / 12 = \int_0^1 (1 - s) s^2\,\mathrm{d}s$, refuting
`IsExplicitVolterraSeq` on the exact constant solution $c = 1/12$. -/
theorem not_literalWeightsOdd_exact_const :
    let K : ℝ → ℝ → ℝ := fun z s ↦ (z - s) ^ (1 : ℝ)
    let c : ℝ := (powerVolterraBetaConst (1 : ℝ) 1 1) ^ (1 / (1 : ℝ))
    c = 1 / 12 ∧
      (∑ i ∈ Finset.range 5, literalWeightsOdd K 1 1 5 5 i (gridStep 5) * 1 = 179 / 2500) ∧
      (∑ i ∈ Finset.range 5, literalWeightsOdd K 1 1 5 5 i (gridStep 5) * 1 ≠
        ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((1 : ℝ) + 1) / 1) * 1) ∧
      ¬ IsExplicitVolterraSeq 1 1 (literalWeightsOdd K 1 1 5) 5 (fun _ ↦ c) := by
  intro K c
  have hb22 : ProbabilityTheory.beta 2 2 = 1 / 6 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ProbabilityTheory.beta_add_one_left (by norm_num)
      (by norm_num), ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  have hb23 : ProbabilityTheory.beta 2 3 = 1 / 12 := by
    rw [ProbabilityTheory.beta_comm, show (3 : ℝ) = 2 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num), hb22]
    norm_num
  have hc : c = 1 / 12 := by
    dsimp only [c]; rw [powerVolterraBetaConst_def, show (1 : ℝ) + 1 = 2 by norm_num,
      show (2 : ℝ) / 1 + 1 = 3 by norm_num, hb23]
    norm_num
  have hint_exact : ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((1 : ℝ) + 1) / 1) * 1 = 1 / 12 := by
    have h1 : (1 : ℝ) = gridNode 5 5 := by rw [gridNode_def]; norm_num
    rw [show ∫ s in (0 : ℝ)..1, K 1 s * s ^ (((1 : ℝ) + 1) / 1) * 1 =
        ∫ s in (0 : ℝ)..1, (gridNode 5 5 - s) ^ (1 : ℝ) * s ^ (((1 : ℝ) + 1) / 1) * (1 : ℝ) by
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K]; rw [← h1],
      int_lit_odd_k1 0 1 1 0 fun _ ↦ by ring]
    norm_num
  have hw0 : literalWeightsOdd K 1 1 5 5 0 (gridStep 5) = 11 / 18750 := by
    rw [literalWeightsOdd_odd_zero K 1 1 (gridStep 5) (by decide), gridStep_def,
      show (1 / ((5 : ℕ) : ℝ)) = 1 / 5 by norm_num]
    simpa [K] using (int_lit_odd_k1 0 (1 / 5) 1 (-5) fun _ ↦ by ring).trans (by norm_num)
  have hw1 : literalWeightsOdd K 1 1 5 5 1 (gridStep 5) = -233 / 37500 := by
    rw [literalWeightsOdd_odd_one K 1 1 (gridStep 5) (by decide) (by omega), gridStep_def,
      show (1 / ((5 : ℕ) : ℝ)) = 1 / 5 by norm_num, show (3 : ℝ) * (1 / 5 : ℝ) = 3 / 5 by norm_num]
    dsimp only [K]
    rw [int_lit_odd_k1 0 (1 / 5) 0 5 fun _ ↦ by ring,
      int_lit_odd_k1 (1 / 5) (3 / 5) 2 (-5) fun _ ↦ by ring]
    norm_num
  have hw2 : literalWeightsOdd K 1 1 5 5 2 (gridStep 5) = 424 / 9375 := by
    rw [literalWeightsOdd_odd_even K 1 1 (gridStep 5) (by decide) (by omega) (by omega)
      (by decide), gridStep_def, show ((2 - 1 : ℕ) : ℝ) * (1 / (5 : ℕ)) = 1 / 5 by norm_num,
      show ((2 + 1 : ℕ) : ℝ) * (1 / (5 : ℕ)) = 3 / 5 by norm_num,
      show (1 / ((5 : ℕ) : ℝ)) = 1 / 5 by norm_num]
    simpa [K] using (int_lit_odd_k1 (1 / 5) (3 / 5) (-1) 5 fun _ ↦ by ring).trans (by norm_num)
  have hw3 : literalWeightsOdd K 1 1 5 5 3 (gridStep 5) = -8 / 3125 := by
    rw [literalWeightsOdd_odd_odd K 1 1 (gridStep 5) (by decide) (by omega) (by omega)
      (by decide), gridStep_def, show ((3 - 1 : ℕ) : ℝ) * (1 / (5 : ℕ)) = 2 / 5 by norm_num,
      show ((3 + 1 : ℕ) : ℝ) * (1 / (5 : ℕ)) = 4 / 5 by norm_num,
      show (1 / ((5 : ℕ) : ℝ)) = 1 / 5 by norm_num]
    simpa [K] using (int_lit_odd_k1 (2 / 5) (4 / 5) 3 (-5) fun _ ↦ by ring).trans (by norm_num)
  have hw4 : literalWeightsOdd K 1 1 5 5 4 (gridStep 5) = 108 / 3125 := by
    rw [literalWeightsOdd_odd_even K 1 1 (gridStep 5) (by decide) (by omega) (by omega)
      (by decide), gridStep_def, show ((4 - 1 : ℕ) : ℝ) * (1 / (5 : ℕ)) = 3 / 5 by norm_num,
      show ((4 + 1 : ℕ) : ℝ) * (1 / (5 : ℕ)) = 1 by norm_num,
      show (1 / ((5 : ℕ) : ℝ)) = 1 / 5 by norm_num]
    simpa [K] using (int_lit_odd_k1 (3 / 5) 1 (-3) 5 fun _ ↦ by ring).trans (by norm_num)
  have hsum : ∑ i ∈ Finset.range 5, literalWeightsOdd K 1 1 5 5 i (gridStep 5) * 1 =
      179 / 2500 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1, hw2, hw3, hw4]; norm_num
  refine ⟨hc, hsum, by rw [hsum, hint_exact]; norm_num, fun hseq ↦ ?_⟩
  rw [isExplicitVolterraSeq_iff] at hseq
  have h5 := (hseq 5 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
  have hsum_c : ∑ i ∈ Finset.range 5, literalWeightsOdd K 1 1 5 5 i (gridStep 5) * c =
      (∑ i ∈ Finset.range 5, literalWeightsOdd K 1 1 5 5 i (gridStep 5) * 1) * c := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  rw [hsum_c, hsum, hc, gridNode_def] at h5; norm_num at h5

/-! ### 5. Lemma 1 Factor-of-2 Separation -/

/-- Counterexample to the $\Gamma(\mu + 1)$ denominator formula: using
`harmonic_gronwall_active_witness_two`, the active sequence $e_n = n$ ($n \ge 1, \mu = 2$,
$\delta = 1$) satisfies the harmonic discrete Grönwall recurrence identically yet
$e_n = 2 \cdot \frac{n^{\mu-1}}{\Gamma(\mu+1)(\mu-1)}$ for all $n \ge 1$, so the asymptotic ratio
tends to $2 \ne 1$. -/
theorem not_lemma1_literal_gammaAddOne :
    let e : ℕ → ℝ := fun n ↦ (n : ℝ)
    (∀ n : ℕ, 1 ≤ n → 0 < e n ∧ e n = (2 : ℝ) / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        e n = 2 * ((n : ℝ) ^ ((2 : ℝ) - 1) / (Real.Gamma ((2 : ℝ) + 1) * ((2 : ℝ) - 1)))) ∧
      Tendsto (fun n : ℕ ↦
        e n / ((n : ℝ) ^ ((2 : ℝ) - 1) / (Real.Gamma ((2 : ℝ) + 1) * ((2 : ℝ) - 1))))
        atTop (𝓝 2) ∧
      ¬ Tendsto (fun n : ℕ ↦
        e n / ((n : ℝ) ^ ((2 : ℝ) - 1) / (Real.Gamma ((2 : ℝ) + 1) * ((2 : ℝ) - 1))))
        atTop (𝓝 1) := by
  intro e
  have hrec : ∀ n : ℕ, 1 ≤ n →
      0 < e n ∧ e n = (2 : ℝ) / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + 1 := by
    intro n hn
    refine ⟨Nat.cast_pos.mpr hn, ?_⟩
    have hsharp := harmonic_gronwall_sharp (μ := 2) (by norm_num) 1 hn
    simpa only [harmonicGronwallFactor_two, one_mul] using hsharp
  have hden : ∀ n : ℕ,
      (n : ℝ) ^ ((2 : ℝ) - 1) / (Real.Gamma ((2 : ℝ) + 1) * ((2 : ℝ) - 1)) = (n : ℝ) / 2 := by
    intro n
    have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG3, mul_one]
  have hdouble : ∀ n : ℕ, 1 ≤ n →
      e n = 2 * ((n : ℝ) ^ ((2 : ℝ) - 1) / (Real.Gamma ((2 : ℝ) + 1) * ((2 : ℝ) - 1))) := by
    intro n _
    rw [hden n]
    dsimp only [e]
    ring
  have htend2 : Tendsto (fun n : ℕ ↦
      e n / ((n : ℝ) ^ ((2 : ℝ) - 1) / (Real.Gamma ((2 : ℝ) + 1) * ((2 : ℝ) - 1))))
      atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_ne : (n : ℝ) / 2 ≠ 0 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    rw [hdouble n hn, hden n, mul_div_cancel_right₀ _ hden_ne]
  refine ⟨hrec, hdouble, htend2, fun htend1 ↦ ?_⟩
  have h21 := tendsto_nhds_unique htend2 htend1
  norm_num at h21

/-! ### 6. Lemma 2 Counterexamples -/

/-- Counterexample refuting a $K_-$ upper bound for discrete Volterra iterates: for $K \equiv 4$,
$K_- = 1$, $K_+ = 4$, $\gamma = 0$, $m = 1$, $\varepsilon = 1/4$, $N = 2$, the exact solution
$v \equiv 2$ has zero truncation error for `exactConstRectWeight`, yet starting from
$v_0 = 3/4 \in [1/4, 3/4]$ gives $v_1 = \sqrt{3/2} > 3/4$. -/
theorem not_lemma2_literal_KMinus_upper :
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 4
    let v : ℕ → ℝ := explicitVolterraSeq1 1 0 (exactConstRectWeight K 1 0 2) 2 (3 / 4)
    ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) z,
        (1 : ℝ) * (z - s) ^ (0 : ℝ) ≤ K z s ∧ K z s ≤ (4 : ℝ) * (z - s) ^ (0 : ℝ)) ∧
      ((1 : ℝ) * (ProbabilityTheory.beta (0 + 1) ((0 + 1) / 1 + 1) - 1 / 4)) ^ (1 / (1 : ℝ)) =
        1 / 4 ∧
      ((1 : ℝ) * (ProbabilityTheory.beta (0 + 1) ((0 + 1) / 1 + 1) + 1 / 4)) ^ (1 / (1 : ℝ)) =
        3 / 4 ∧
      IsPeeledVolterraSolOn K 1 0 1 (fun _ ↦ 2) ∧
      IsExplicitVolterraSeq 1 0 (exactConstRectWeight K 1 0 2) 2 v ∧
      v 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      v 1 = Real.sqrt (3 / 2) ∧ 3 / 4 < v 1 := by
  intro K v
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_const
  have hK_bds : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) z,
      (1 : ℝ) * (z - s) ^ (0 : ℝ) ≤ K z s ∧ K z s ≤ (4 : ℝ) * (z - s) ^ (0 : ℝ) := fun z _ s _ ↦ by
    dsimp only [K]; rw [Real.rpow_zero]; constructor <;> norm_num
  have hbeta : ProbabilityTheory.beta ((0 : ℝ) + 1) (((0 : ℝ) + 1) / 1 + 1) = 1 / 2 := by
    norm_num [ProbabilityTheory.beta_one_left]
  have hlo_eq : ((1 : ℝ) * (ProbabilityTheory.beta (0 + 1) ((0 + 1) / 1 + 1) - 1 / 4)) ^
      (1 / (1 : ℝ)) = 1 / 4 := by
    rw [hbeta]; norm_num [Real.rpow_one]
  have hhi_eq : ((1 : ℝ) * (ProbabilityTheory.beta (0 + 1) ((0 + 1) / 1 + 1) + 1 / 4)) ^
      (1 / (1 : ℝ)) = 3 / 4 := by
    rw [hbeta]; norm_num [Real.rpow_one]
  have hsol : IsPeeledVolterraSolOn K 1 0 1 (fun _ ↦ 2) := by
    have hconst := isPeeledVolterraSolOn_const (K_val := 4) (γ := 0) (m := 1) 1
      (by norm_num) le_rfl one_pos
    have hK_eq : (fun z s : ℝ ↦ (4 : ℝ) * (z - s) ^ (0 : ℝ)) = K := by ext z s; simp [K]
    have hv_eq : (fun _ : ℝ ↦ (powerVolterraBetaConst (4 : ℝ) 0 1) ^ (1 / (1 : ℝ))) =
        fun _ ↦ (2 : ℝ) := by
      ext z; rw [powerVolterraBetaConst_def]
      norm_num [ProbabilityTheory.beta_one_left, Real.rpow_one]
    rwa [hK_eq, hv_eq] at hconst
  have hw_nn : ∀ n ∈ Finset.Icc 1 2, ∀ i ∈ Finset.range n,
      0 ≤ exactConstRectWeight K 1 0 2 n i (gridStep 2) := fun n _ i _ ↦ by
    rw [exactConstRectWeight_def]
    refine intervalIntegral.integral_nonneg (by rw [gridStep_def]; norm_num) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans (by rw [gridStep_def]; positivity) hs.1
    dsimp only [K]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hs0 _)
  have hseq := isExplicitVolterraSeq_explicitVolterraSeq1 (m := 1) (γ := 0)
    (w := exactConstRectWeight K 1 0 2) (N := 2) (v₀ := 3 / 4) one_pos (by norm_num) hw_nn
  have hw10 : exactConstRectWeight K 1 0 2 1 0 (gridStep 2) = 1 / 2 := by
    rw [exactConstRectWeight_def, gridStep_def]
    have hcongr : ∫ s in ((0 : ℕ) : ℝ) * (1 / (2 : ℕ))..((0 + 1 : ℕ) : ℝ) * (1 / (2 : ℕ)),
          K (gridNode 2 1) s * s ^ (((0 : ℝ) + 1) / 1) =
        ∫ s in (0 : ℝ)..(1 / 2), (4 : ℝ) * s ^ (((0 : ℝ) + 1) / 1) * (1 + 0 * s) := by
      rw [show ((0 : ℕ) : ℝ) * (1 / (2 : ℕ)) = 0 by norm_num,
        show ((0 + 1 : ℕ) : ℝ) * (1 / (2 : ℕ)) = 1 / 2 by norm_num]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K]; ring
    rw [hcongr, integral_const_rpow_one_lin]; norm_num
  have hv0_mem : v 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    dsimp only [v]; rw [explicitVolterraSeq1_zero]; norm_num
  have hv1_eq : v 1 = Real.sqrt (3 / 2) := by
    dsimp only [v]
    rw [explicitVolterraSeq1_succ, explicitSchemeNext_def, Finset.sum_range_one,
      explicitVolterraSeq1_zero, hw10, gridNode_def]
    rw [show ((((0 + 1 : ℕ) : ℝ) / (2 : ℕ)) ^ (-(((1 : ℝ) + 1) * (((0 : ℝ) + 1) / 1))) *
        (1 / 2 * (3 / 4))) = 3 / 2 by norm_num,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 3 / 2), show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hlt : 3 / 4 < v 1 := by
    rw [hv1_eq, Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨hK_cont, hK_bds, hlo_eq, hhi_eq, hsol, hseq, hv0_mem, hv1_eq, hlt⟩

/-- Failure of termwise positivity for `secondOrderWeight`:
for $K \equiv 1$, $\gamma = 0$, $m = 1$, every $N \ge 2$ satisfies
$w_{2,0}(h) = -2 / (3 N^2) < 0$, and at $N = 2$ with $v_0 = 1, v_1 = 1/4$, the weighted sum
$w_{2,0} v_0 + w_{2,1} v_1 = 0$ while the termwise lower bound goes in the opposite direction and
`explicitVolterraSeq` yields $v_2 = 0 < 1/4$. -/
theorem secondOrderWeight_two_zero_neg_and_monotone_failure :
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ N : ℕ, 2 ≤ N →
      secondOrderWeight K 1 0 N 2 0 (gridStep N) = -2 / (3 * (N : ℝ) ^ 2) ∧
        secondOrderWeight K 1 0 N 2 0 (gridStep N) < 0) ∧
      secondOrderWeight K 1 0 2 2 0 (gridStep 2) = -1 / 6 ∧
      secondOrderWeight K 1 0 2 2 1 (gridStep 2) = 2 / 3 ∧
      secondOrderWeight K 1 0 2 2 0 (gridStep 2) * 1 +
        secondOrderWeight K 1 0 2 2 1 (gridStep 2) * (1 / 4) = 0 ∧
      secondOrderWeight K 1 0 2 2 0 (gridStep 2) * 1 <
        secondOrderWeight K 1 0 2 2 0 (gridStep 2) * (1 / 4) ∧
      explicitVolterraSeq 1 0 (secondOrderWeight K 1 0 2) 2 1 (1 / 4) 2 = 0 := by
  intro K
  have hneg : ∀ N : ℕ, 2 ≤ N →
      secondOrderWeight K 1 0 N 2 0 (gridStep N) = -2 / (3 * (N : ℝ) ^ 2) ∧
        secondOrderWeight K 1 0 N 2 0 (gridStep N) < 0 := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h := int_lit_even 0 N (by omega) true
    simp only [↓reduceIte] at h
    have heq : secondOrderWeight K 1 0 N 2 0 (gridStep N) = -2 / (3 * (N : ℝ) ^ 2) := by
      rw [secondOrderWeight_even_even K 1 0 (gridStep N) (by decide) (by decide), gridStep_def]
      simpa only [K] using h.trans (by field_simp [hN_pos.ne']; ring)
    exact ⟨heq, heq ▸ div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  have hw20 : secondOrderWeight K 1 0 2 2 0 (gridStep 2) = -1 / 6 := by
    rw [(hneg 2 le_rfl).1]; norm_num
  have hw21 : secondOrderWeight K 1 0 2 2 1 (gridStep 2) = 2 / 3 := by
    rw [secondOrderWeight_even_odd K 1 0 (gridStep 2) (by decide) (by decide), gridStep_def]
    have h := int_lit_even 0 2 (by omega) false
    simp only [K, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.sub_self] at h ⊢
    rw [h]; norm_num
  have hsum : secondOrderWeight K 1 0 2 2 0 (gridStep 2) * 1 +
      secondOrderWeight K 1 0 2 2 1 (gridStep 2) * (1 / 4) = 0 := by
    rw [hw20, hw21]; norm_num
  have hflip : secondOrderWeight K 1 0 2 2 0 (gridStep 2) * 1 <
      secondOrderWeight K 1 0 2 2 0 (gridStep 2) * (1 / 4) := by
    rw [hw20]; norm_num
  have hv2 : explicitVolterraSeq 1 0 (secondOrderWeight K 1 0 2) 2 1 (1 / 4) 2 = 0 := by
    rw [explicitVolterraSeq_succ_succ, explicitSchemeNext_def, Finset.sum_range_succ,
      Finset.sum_range_one, explicitVolterraSeq_zero, explicitVolterraSeq_one, hsum, mul_zero,
      max_self]
    exact Real.zero_rpow (by norm_num)
  exact ⟨hneg, hw20, hw21, hsum, hflip, hv2⟩

/-! ### 7. Section 4.2 Convergence-Threshold Check -/

/-- Small-$m$ convergence-parameter lower bound for $K(z, s) = \sqrt{z - s} / (1 + \sin^2 s)$
($K_- = 1/2$, $K_+ = 1$, $\gamma = 1/2$): every $0 < m \le 3$ and
$0 < V_- \le \text{powerVolterraBetaConst}\,(1/2)\,(1/2)\,m$ satisfies
$\mu_m = 4 K_+ / ((m + 1) V_-) \ge 12 / (m + 1) \ge 3$, and at $m = 1$ with
$V_- = \text{powerVolterraBetaConst}\,(1/2)\,(1/2)\,1 = \pi / 32$, $\mu_1 = 64 / \pi > 20$. -/
theorem sec42_small_m_mu_ge_three :
    let K : ℝ → ℝ → ℝ := fun z s ↦ Real.sqrt (z - s) / (1 + (Real.sin s) ^ 2)
    ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) z,
        (1 / 2 : ℝ) * (z - s) ^ (1 / 2 : ℝ) ≤ K z s ∧
          K z s ≤ (1 : ℝ) * (z - s) ^ (1 / 2 : ℝ)) ∧
      (∀ m V_minus : ℝ, 0 < m → m ≤ 3 → 0 < V_minus →
        V_minus ≤ powerVolterraBetaConst (1 / 2) (1 / 2) m →
          12 / (m + 1) ≤ 4 * 1 / ((m + 1) * V_minus) ∧
            3 ≤ 4 * 1 / ((m + 1) * V_minus)) ∧
      (powerVolterraBetaConst (1 / 2) (1 / 2) 1 = Real.pi / 32 ∧
        4 * 1 / ((1 + 1 : ℝ) * powerVolterraBetaConst (1 / 2) (1 / 2) 1) = 64 / Real.pi ∧
        20 < 4 * 1 / ((1 + 1 : ℝ) * powerVolterraBetaConst (1 / 2) (1 / 2) 1)) := by
  intro K
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) := by
    refine Continuous.continuousOn ?_
    refine (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).div ?_ fun p ↦ ?_
    · exact continuous_const.add ((Real.continuous_sin.comp continuous_snd).pow 2)
    · positivity
  have hK_bds : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) z,
      (1 / 2 : ℝ) * (z - s) ^ (1 / 2 : ℝ) ≤ K z s ∧ K z s ≤ (1 : ℝ) * (z - s) ^ (1 / 2 : ℝ) := by
    intro z _ s hsz
    have hzs : 0 ≤ z - s := sub_nonneg.mpr hsz.2
    have hsqrt : Real.sqrt (z - s) = (z - s) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (z - s)
    have hsin_le : (Real.sin s) ^ 2 ≤ 1 := by simpa using Real.sin_sq_le_one s
    have hsin_nn : 0 ≤ (Real.sin s) ^ 2 := sq_nonneg _
    have hden_pos : 0 < 1 + (Real.sin s) ^ 2 := by positivity
    have hinv_ge : (1 / 2 : ℝ) ≤ (1 + (Real.sin s) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hden_pos]; linarith
    have hinv_le : (1 + (Real.sin s) ^ 2)⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr (by linarith))
    dsimp only [K]
    rw [hsqrt,
      show (z - s) ^ (1 / 2 : ℝ) / (1 + Real.sin s ^ 2) =
        (1 + Real.sin s ^ 2)⁻¹ * (z - s) ^ (1 / 2 : ℝ) by ring]
    exact ⟨mul_le_mul_of_nonneg_right hinv_ge (Real.rpow_nonneg hzs _),
      mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hzs _)⟩
  have hbeta_le : ∀ m : ℝ, 0 < m → powerVolterraBetaConst (1 / 2) (1 / 2) m ≤ 1 / 3 := by
    intro m hm
    have hb_pos : 0 < (1 / 2 + 1) / m + 1 := by positivity
    have hmono : ProbabilityTheory.beta (1 / 2 + 1) ((1 / 2 + 1) / m + 1) ≤
        ProbabilityTheory.beta (1 / 2 + 1) 1 := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) hb_pos,
        ← TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) one_pos]
      refine intervalIntegral.integral_mono_on zero_le_one
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) hb_pos
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) one_pos
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        fun t ht ↦ ?_
      have hpow_le : (1 - t) ^ (((1 / 2 + 1) / m + 1) - 1) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
          (by linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1) hm])
      rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _) hpow_le
    rw [ProbabilityTheory.beta_one_right (by norm_num : (0 : ℝ) < 1 / 2 + 1)] at hmono
    rw [powerVolterraBetaConst_def]
    linarith
  have hmu_ge : ∀ m V_minus : ℝ, 0 < m → m ≤ 3 → 0 < V_minus →
      V_minus ≤ powerVolterraBetaConst (1 / 2) (1 / 2) m →
        12 / (m + 1) ≤ 4 * 1 / ((m + 1) * V_minus) ∧ 3 ≤ 4 * 1 / ((m + 1) * V_minus) := by
    intro m V_minus hm hm3 hVm hVm_le
    have hVm_third : V_minus ≤ 1 / 3 := hVm_le.trans (hbeta_le m hm)
    have hden_le : (m + 1) * V_minus ≤ (m + 1) * (1 / 3) :=
      mul_le_mul_of_nonneg_left hVm_third (by linarith)
    have h1 : 12 / (m + 1) ≤ 4 * 1 / ((m + 1) * V_minus) := by
      have h4 : 12 / (m + 1) = 4 * 1 / ((m + 1) * (1 / 3)) := by
        field_simp [show m + 1 ≠ 0 by linarith]; ring
      rw [h4]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) hVm) hden_le
    have h2 : 3 ≤ 12 / (m + 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact ⟨h1, h2.trans h1⟩
  have hbeta1 : powerVolterraBetaConst (1 / 2) (1 / 2) 1 = Real.pi / 32 := by
    rw [powerVolterraBetaConst_def, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) / 1 + 1 = 3 / 2 + 1 by norm_num, ProbabilityTheory.beta_comm,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
      ProbabilityTheory.beta_three_halves_three_halves]
    ring
  have hmu1_eq : 4 * 1 / ((1 + 1 : ℝ) * powerVolterraBetaConst (1 / 2) (1 / 2) 1) =
      64 / Real.pi := by
    rw [hbeta1]; field_simp [Real.pi_ne_zero]; ring
  have hmu1_gt : 20 < 4 * 1 / ((1 + 1 : ℝ) * powerVolterraBetaConst (1 / 2) (1 / 2) 1) := by
    rw [hmu1_eq, lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  exact ⟨hK_cont, hK_bds, hmu_ge, hbeta1, hmu1_eq, hmu1_gt⟩

/-! ### 8. Section 4.3 Derivative Unboundedness on $(0, 1)$ -/

/-- Unboundedness of `deriv (pmeVolterraProfile α a b m A B)` on $(0, 1)$ when $m > 2 - \alpha$:
since $0 < (2 - \alpha)/m < 1$, the lower bound $y(z) \ge c_- z^{(2-\alpha)/m}$ from
`pmeVolterraProfile_bounds_on_Icc` and the mean value theorem force $\sup_{(0, 1)} |y'| = \infty$,
so $\|y'\| = O(1/(m + 1))$ holds only away from $0$. -/
theorem pmeVolterraProfile_deriv_unbounded_on_Ioo {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hA : 0 ≤ A) (hB : 0 < B) (hm : 2 - α < m) :
    ∀ M : ℝ, ∃ ξ ∈ Ioo (0 : ℝ) 1, M < |deriv (pmeVolterraProfile α a b m A B) ξ| := by
  intro M
  have hm0 : 0 < m := by linarith
  let y := pmeVolterraProfile α a b m A B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm0 hA hB
  let c_lo : ℝ :=
    (powerVolterraBetaConst (pmeKernelLowerPaper α a b m B (1 / 2)) (1 - α) m) ^ (1 / m)
  have hc_lo : 0 < c_lo := Real.rpow_pos_of_pos (powerVolterraBetaConst_pos
    (pmeKernelLowerPaper_pos hα1 hm0 hB (by norm_num)) (sub_nonneg.mpr hα1.le) hm0) _
  let p : ℝ := (2 - α) / m
  have hp1 : p < 1 := (div_lt_one hm0).mpr hm
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by positivity
  let z : ℝ := min (1 / 2) ((c_lo / K) ^ (1 / (1 - p)))
  have hz0 : 0 < z := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hc_lo hK) _)
  have hz_half : z ≤ 1 / 2 := min_le_left _ _
  have hz1 : z ≤ 1 := hz_half.trans (by norm_num)
  have hbd := (pmeVolterraProfile_bounds_on_Icc hα0 hα1 ha hb0 hb1 hm0 hA hB (1 / 2)
    ⟨by norm_num, by norm_num⟩ z ⟨hz0.le, hz_half⟩).1
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hz0
    (hy.continuousOn.mono (Icc_subset_Icc_right hz1)) fun t ht ↦
      (hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm0 hA hB
        ⟨ht.1, ht.2.trans_le hz1⟩).differentiableAt.hasDerivAt
  have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans_le hz1⟩
  have hpow_le : z ^ (1 - p) ≤ c_lo / K := by
    have hr := Real.rpow_le_rpow hz0.le (min_le_right (1 / 2) ((c_lo / K) ^ (1 / (1 - p)))) h1p.le
    rwa [← Real.rpow_mul (div_pos hc_lo hK).le, one_div_mul_cancel h1p.ne', Real.rpow_one] at hr
  have hz_div : z ^ p / z = (z ^ (1 - p))⁻¹ := by
    calc z ^ p / z = z ^ p / z ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = z ^ (p - 1) := (Real.rpow_sub hz0 p 1).symm
      _ = z ^ (-(1 - p)) := by ring_nf
      _ = (z ^ (1 - p))⁻¹ := Real.rpow_neg hz0.le _
  have hinv_le : (c_lo / K)⁻¹ ≤ (z ^ (1 - p))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hz0 _) hpow_le
  have h_slope_ge : K ≤ deriv y ξ := by
    calc K = c_lo * (c_lo / K)⁻¹ := by field_simp [hc_lo.ne', hK.ne']
      _ ≤ c_lo * (z ^ (1 - p))⁻¹ := mul_le_mul_of_nonneg_left hinv_le hc_lo.le
      _ = (c_lo * z ^ p) / z := by rw [← hz_div]; ring
      _ ≤ y z / z := div_le_div_of_nonneg_right hbd hz0.le
      _ = (y z - y 0) / (z - 0) := by
          dsimp only [y]; rw [pmeVolterraProfile_zero, sub_zero, sub_zero]
      _ = deriv y ξ := hslope.symm
  exact ⟨ξ, hξ_mem, (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)).trans_le
    (h_slope_ge.trans (le_abs_self _))⟩

end Papers.arxiv_2106_05138
