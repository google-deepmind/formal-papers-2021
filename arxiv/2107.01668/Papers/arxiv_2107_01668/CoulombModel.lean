module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Ghosh,
"Position-dependent mass Dirac equation and local Fermi velocity",
arXiv:2107.01668 (v2), https://arxiv.org/abs/2107.01668,
DOI: https://doi.org/10.1088/1751-8121/ac3ce0.
Original paper copyright (c) 2021 Rahul Ghosh, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2107_01668.FreeAndOscillator

/-!
# Section 5.3: 1-Dimensional Coulomb Problem and Confluent Hypergeometric Solutions

This module formalizes Section 5.3 (Eqs. (5.9)–(5.19), lines 268–325) of `arXiv:2107.01668`:
1. **Confluent Hypergeometric Series ${}_1U_1$ and Whittaker Function $M$**:
   - Rising-factorial Kummer coefficients `kummerCoeff`, genuine infinite power series
     `confluentHypergeom` (${}_1U_1(a, b; z) = \sum_{k=0}^\infty \frac{(a)_k}{(b)_k k!} z^k$),
     global summability, polynomial termination at $a = -n$, term-by-term differentiation, and
     Kummer's differential equation $z u'' + (b - z) u' - a u = 0$.
   - General singular Coulomb differential equation
     $-\Lambda''(s) + (p^2 + q/s + r/s^2)\Lambda(s) = 0$ (Eqs. (5.12)–(5.13)) and Whittaker
     function $M(k, m; z)$ (`whittakerM`).
2. **Morse-to-Coulomb Reduction, Quantized Spectra, and PDM Dirac Eigenstates**:
   - Proportional pseudoscalar potential $W(x) = a e^{-\alpha x} - b$ with damped Fermi velocity
     $v_f(x) = v_0 e^{-\alpha x}$, yielding full-line Morse partner potentials $V_\pm(x)$
     (Eq. (5.10)) and half-line 1D Coulomb partner potentials
     $V_\pm(y) = (l^2 \mp l)/y^2 - 1/y + 1/(4l^2)$ under $y = \frac{1}{v_0 \alpha} e^{\alpha x}$,
     $l = \frac{a}{v_0 \alpha}$, and $2b = 1/l$ (Eq. (5.11)).
   - Upper and lower quantized energy-squared levels $E^2_{+n}$ and $E^2_{-n}$ (Eqs. (5.16) and
     (5.18)), positive-root quantization condition (Eqs. (5.14)–(5.15)) together with its
     $0 < l < 1/2$ root-branch subtlety witness, Loudon/SUSY two-fold partner degeneracy
     $E^2_{+, n+1} = E^2_{-, n}$, Whittaker $M$ and Kummer ${}_1U_1$ eigenstate ODE verification
     (Eqs. (5.17) and (5.19)), damping region $-\frac{1}{2\tau} < l < \frac{1}{2\tau}$, and
     exact full-line $x$-space PDM Dirac eigenstates.
-/

public section

namespace Papers.arxiv_2107_01668

noncomputable section

/-! ### Confluent Hypergeometric Series ${}_1U_1(a, b; z)$ and Kummer's Differential Equation -/

/-- Rising-factorial series coefficient $\frac{(a)_k}{(b)_k \, k!}$ of Kummer's confluent
hypergeometric function ${}_1U_1(a, b; z)$. -/
def kummerCoeff (a b : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval b * (k.factorial : ℝ))

@[simp]
theorem kummerCoeff_zero (a b : ℝ) : kummerCoeff a b 0 = 1 := by
  simp [kummerCoeff]

theorem kummerCoeff_one (a b : ℝ) : kummerCoeff a b 1 = a / b := by
  simp [kummerCoeff]

/-- Rising-factorial shift identity $(a)_{k+1} = a \, (a + 1)_k$. -/
theorem ascPochhammer_succ_eval_shift (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) :=
  (ascPochhammer_succ_eval k a).trans (ascPochhammer_eval_succ k a).symm

/-- Exact unconditional derivative-coefficient shift
$(k + 1) \frac{(a)_{k+1}}{(b)_{k+1} (k+1)!} = \frac{a}{b} \frac{(a+1)_k}{(b+1)_k k!}$. -/
theorem mul_kummerCoeff_succ (a b : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * kummerCoeff a b (k + 1) = (a / b) * kummerCoeff (a + 1) (b + 1) k := by
  rw [kummerCoeff, kummerCoeff, ascPochhammer_succ_eval_shift k a,
    ascPochhammer_succ_eval_shift k b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hden : (b * (ascPochhammer ℝ k).eval (b + 1)) * (((k : ℝ) + 1) * (k.factorial : ℝ)) =
      (b * ((ascPochhammer ℝ k).eval (b + 1) * (k.factorial : ℝ))) * ((k : ℝ) + 1) := by
    ring
  rw [hden]
  calc
    ((k : ℝ) + 1) * ((a * (ascPochhammer ℝ k).eval (a + 1)) /
        ((b * ((ascPochhammer ℝ k).eval (b + 1) * (k.factorial : ℝ))) * ((k : ℝ) + 1)))
      = ((a * (ascPochhammer ℝ k).eval (a + 1)) * ((k : ℝ) + 1)) /
          ((b * ((ascPochhammer ℝ k).eval (b + 1) * (k.factorial : ℝ))) * ((k : ℝ) + 1)) := by
          ring
    _ = (a * (ascPochhammer ℝ k).eval (a + 1)) /
          (b * ((ascPochhammer ℝ k).eval (b + 1) * (k.factorial : ℝ))) :=
          mul_div_mul_right _ _ hk
    _ = (a / b) * ((ascPochhammer ℝ k).eval (a + 1) /
          ((ascPochhammer ℝ k).eval (b + 1) * (k.factorial : ℝ))) :=
          mul_div_mul_comm a _ b _

/-- Exact unconditional ratio identity between consecutive Kummer series terms. -/
theorem kummerCoeff_succ_mul_pow (a b z : ℝ) (k : ℕ) :
    kummerCoeff a b (k + 1) * z ^ (k + 1) =
      (kummerCoeff a b k * z ^ k) * (((a + (k : ℝ)) * z) / ((b + (k : ℝ)) * ((k : ℝ) + 1))) := by
  rw [kummerCoeff, kummerCoeff, ascPochhammer_succ_eval k a, ascPochhammer_succ_eval k b,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  have hden : ((ascPochhammer ℝ k).eval b * (b + (k : ℝ))) * (((k : ℝ) + 1) * (k.factorial : ℝ)) =
      ((ascPochhammer ℝ k).eval b * (k.factorial : ℝ)) * ((b + (k : ℝ)) * ((k : ℝ) + 1)) := by
    ring
  rw [hden, mul_div_mul_comm ((ascPochhammer ℝ k).eval a) (a + (k : ℝ))
    ((ascPochhammer ℝ k).eval b * (k.factorial : ℝ)) ((b + (k : ℝ)) * ((k : ℝ) + 1))]
  ring

/-- Recurrence $(b + m)(m + 1) c_{m+1} = (a + m) c_m$ when $b + m \neq 0$. -/
theorem kummerCoeff_recurrence {a b : ℝ} {m : ℕ} (hbm : b + (m : ℝ) ≠ 0) :
    ((b + (m : ℝ)) * ((m : ℝ) + 1)) * kummerCoeff a b (m + 1) =
      (a + (m : ℝ)) * kummerCoeff a b m := by
  have h1 := kummerCoeff_succ_mul_pow a b 1 m
  simp only [one_pow, mul_one] at h1
  rw [h1]
  have hm_ne : (b + (m : ℝ)) * ((m : ℝ) + 1) ≠ 0 := mul_ne_zero hbm (by positivity)
  field_simp [hm_ne]

/-- Every Kummer power series $\sum_{k=0}^\infty \frac{(a)_k}{(b)_k k!} z^k$ converges absolutely
on all of $\mathbb{R}$. -/
theorem summable_kummerTerm (a b z : ℝ) :
    Summable (fun k : ℕ => kummerCoeff a b k * z ^ k) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |b| + 4 * (|a| + 1) * |z| + 1)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  rw [kummerCoeff_succ_mul_pow, norm_mul, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_gt : 2 * |b| + 4 * (|a| + 1) * |z| + 1 < (n : ℝ) := lt_of_lt_of_le hN hn_cast
  have hnonneg_az : 0 ≤ (|a| + 1) * |z| := by positivity
  have hn1 : 1 < (n : ℝ) := by linarith [abs_nonneg b]
  have hb_half : (n : ℝ) / 2 < b + (n : ℝ) := by linarith [neg_abs_le b]
  have hb_pos : 0 < b + (n : ℝ) := by linarith
  have hden_pos : 0 < (b + (n : ℝ)) * ((n : ℝ) + 1) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have h_tri : |a + (n : ℝ)| ≤ |a| + (n : ℝ) := by
    calc
      |a + (n : ℝ)| ≤ |a| + |(n : ℝ)| := abs_add_le a (n : ℝ)
      _ = |a| + (n : ℝ) := by rw [hn_abs]
  have hmul_tri : |a + (n : ℝ)| * |z| ≤ (|a| + (n : ℝ)) * |z| :=
    mul_le_mul_of_nonneg_right h_tri (abs_nonneg z)
  have h_lhs : (|a| + (n : ℝ)) * |z| ≤ ((|a| + 1) * |z|) * (n : ℝ) := by
    have haz : 0 ≤ |a| * |z| := mul_nonneg (abs_nonneg a) (abs_nonneg z)
    have hmul_az : |a| * |z| * 1 ≤ |a| * |z| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn1.le haz
    linarith
  have h_mid : ((|a| + 1) * |z|) * (n : ℝ) ≤ (1 / 4 * (n : ℝ)) * (n : ℝ) := by
    have h4 : (|a| + 1) * |z| ≤ 1 / 4 * (n : ℝ) := by linarith [abs_nonneg b]
    exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n)
  have h_rhs : (1 / 4 * (n : ℝ)) * (n : ℝ) ≤ 1 / 2 * ((b + (n : ℝ)) * ((n : ℝ) + 1)) := by
    have hp : (n : ℝ) / 2 * ((n : ℝ) + 1) ≤ (b + (n : ℝ)) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hb_half.le (by positivity)
    nlinarith
  exact hmul_tri.trans (h_lhs.trans (h_mid.trans h_rhs))

/-- Kummer's confluent hypergeometric function
${}_1U_1(a, b; z) = \sum_{k=0}^\infty \frac{(a)_k}{(b)_k k!} z^k$ defined as a genuine infinite
series (`main.tex`, Eqs. (5.13) and (5.19), lines 292, 321). -/
def confluentHypergeom (a b z : ℝ) : ℝ :=
  ∑' k : ℕ, kummerCoeff a b k * z ^ k

@[simp]
theorem confluentHypergeom_apply (a b z : ℝ) :
    confluentHypergeom a b z = ∑' k : ℕ, kummerCoeff a b k * z ^ k := by rfl

theorem confluentHypergeom_zero (a b : ℝ) : confluentHypergeom a b 0 = 1 := by
  rw [confluentHypergeom_apply, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, mul_zero]

/-- When $a = -n$ for $n \in \mathbb{N}$ (quantization condition Eq. (5.14)), the infinite series
`confluentHypergeom (-n) b z` terminates into a degree-$n$ polynomial. -/
theorem confluentHypergeom_neg_natCast (n : ℕ) (b z : ℝ) :
    confluentHypergeom (-(n : ℝ)) b z =
      ∑ k ∈ Finset.range (n + 1), kummerCoeff (-(n : ℝ)) b k * z ^ k := by
  rw [confluentHypergeom_apply, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hk
  rw [kummerCoeff, ascPochhammer_eval_neg_natCast_of_lt hk, zero_div, zero_mul]

/-- Exact term-by-term derivative $\frac{d}{dz} {}_1U_1(a, b; z) =
\frac{a}{b} {}_1U_1(a + 1, b + 1; z)$ on all of $\mathbb{R}$. -/
theorem hasDerivAt_confluentHypergeom (a b z : ℝ) :
    HasDerivAt (confluentHypergeom a b)
      ((a / b) * confluentHypergeom (a + 1) (b + 1) z) z := by
  let R : ℝ := |z| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let t : Set ℝ := Set.Ioo (-R) R
  let g : ℕ → ℝ → ℝ := fun k y => kummerCoeff a b k * y ^ k
  let g' : ℕ → ℝ → ℝ := fun k y =>
    match k with
    | 0 => 0
    | m + 1 => (a / b) * (kummerCoeff (a + 1) (b + 1) m * y ^ m)
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => |a / b| * ‖kummerCoeff (a + 1) (b + 1) m * R ^ m‖
  have hu_shift : Summable (fun m : ℕ => u (m + 1)) :=
    ((summable_kummerTerm (a + 1) (b + 1) R).norm).mul_left |a / b|
  have hu : Summable u := (summable_nat_add_iff 1).mp hu_shift
  have hg : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      have h0 : g 0 = fun _ => (1 : ℝ) := by ext w; simp [g]
      rw [h0]
      exact hasDerivAt_const y 1
    | succ m =>
      have hp : HasDerivAt (fun w : ℝ => w ^ (m + 1)) (((m : ℝ) + 1) * y ^ m) y := by
        simpa [Nat.cast_add_one] using hasDerivAt_pow (m + 1) y
      have hm := hp.const_mul (kummerCoeff a b (m + 1))
      convert hm using 1
      dsimp only [g']
      calc
        (a / b) * (kummerCoeff (a + 1) (b + 1) m * y ^ m)
          = ((a / b) * kummerCoeff (a + 1) (b + 1) m) * y ^ m := by ring
        _ = (((m : ℝ) + 1) * kummerCoeff a b (m + 1)) * y ^ m := by
            rw [mul_kummerCoeff_succ]
        _ = kummerCoeff a b (m + 1) * (((m : ℝ) + 1) * y ^ m) := by ring
  have hg' : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      have hy_abs : |y| ≤ R := (abs_lt.mpr hy).le
      have hpow : |y| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg y) hy_abs m
      dsimp only [g', u]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_pow, abs_of_pos hR_pos]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (abs_nonneg _)
  have hy₀ : (0 : ℝ) ∈ t := ⟨by linarith, hR_pos⟩
  have hy : z ∈ t := by
    dsimp [t, R]
    exact ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' hy₀ (summable_kummerTerm a b 0) hy
  have hg'z_summable : Summable (fun k => g' k z) :=
    Summable.of_norm_bounded hu (fun k => hg' k z hy)
  have hsum_eq : (∑' k, g' k z) = (a / b) * confluentHypergeom (a + 1) (b + 1) z := by
    rw [hg'z_summable.tsum_eq_zero_add]
    dsimp only [g']
    rw [zero_add, tsum_mul_left, confluentHypergeom_apply]
  rw [← hsum_eq]
  exact htsum

/-- First derivative formula for `confluentHypergeom`. -/
theorem deriv_confluentHypergeom (a b z : ℝ) :
    deriv (confluentHypergeom a b) z =
      (a / b) * confluentHypergeom (a + 1) (b + 1) z :=
  (hasDerivAt_confluentHypergeom a b z).deriv

/-- Second derivative formula for `confluentHypergeom`. -/
theorem deriv2_confluentHypergeom (a b z : ℝ) :
    deriv (deriv (confluentHypergeom a b)) z =
      (a / b) * ((a + 1) / (b + 1)) * confluentHypergeom (a + 2) (b + 2) z := by
  have hd1 : deriv (confluentHypergeom a b) =
      fun w => (a / b) * confluentHypergeom (a + 1) (b + 1) w :=
    funext (deriv_confluentHypergeom a b)
  rw [hd1]
  have hd2 := (hasDerivAt_confluentHypergeom (a + 1) (b + 1) z).const_mul (a / b)
  rw [hd2.deriv]
  ring_nf

/-- Kummer's confluent hypergeometric differential equation
$z u''(z) + (b - z) u'(z) - a u(z) = 0$ for $u(z) = {}_1U_1(a, b; z)$ whenever
$b \notin \{0, -1, -2, \ldots\}$. -/
theorem confluentHypergeom_ode {a b : ℝ} (hb : ∀ k : ℕ, b + (k : ℝ) ≠ 0) (z : ℝ) :
    z * deriv (deriv (confluentHypergeom a b)) z +
        (b - z) * deriv (confluentHypergeom a b) z -
        a * confluentHypergeom a b z = 0 := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hs0 : Summable (fun k : ℕ => kummerCoeff a b k * z ^ k) := summable_kummerTerm a b z
  have hs1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ k) := by
    have h := (summable_kummerTerm (a + 1) (b + 1) z).mul_left (a / b)
    refine h.congr (fun k => ?_)
    rw [← mul_assoc, ← mul_kummerCoeff_succ]
  have hs2 : Summable
      (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ k) := by
    have h := (summable_kummerTerm (a + 2) (b + 2) z).mul_left ((a / b) * ((a + 1) / (b + 1)))
    refine h.congr (fun k => ?_)
    have step1 := mul_kummerCoeff_succ a b (k + 1)
    have step2 := mul_kummerCoeff_succ (a + 1) (b + 1) k
    push_cast at step1
    have hcomb : ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) =
        (a / b) * ((a + 1) / (b + 1)) * kummerCoeff (a + 2) (b + 2) k := by
      calc
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2)
          = ((k : ℝ) + 1) * (((k : ℝ) + 1 + 1) * kummerCoeff a b (k + 2)) := by ring
        _ = ((k : ℝ) + 1) * ((a / b) * kummerCoeff (a + 1) (b + 1) (k + 1)) := by rw [step1]
        _ = (a / b) * (((k : ℝ) + 1) * kummerCoeff (a + 1) (b + 1) (k + 1)) := by ring
        _ = (a / b) * ((a + 1) / (b + 1) * kummerCoeff (a + 1 + 1) (b + 1 + 1) k) := by
            rw [step2]
        _ = (a / b) * ((a + 1) / (b + 1)) * kummerCoeff (a + 2) (b + 2) k := by
            rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]; ring
    rw [hcomb]; ring
  have hU_eq : confluentHypergeom a b z =
      1 + ∑' k : ℕ, kummerCoeff a b (k + 1) * z ^ (k + 1) := by
    rw [confluentHypergeom_apply, hs0.tsum_eq_zero_add]
    simp
  have hU1_series : deriv (confluentHypergeom a b) z =
      ∑' k : ℕ, ((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ k := by
    rw [deriv_confluentHypergeom, confluentHypergeom_apply, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    rw [← mul_assoc, mul_kummerCoeff_succ]
  have hU1_split : deriv (confluentHypergeom a b) z =
      a / b + ∑' k : ℕ, ((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1) := by
    rw [hU1_series, hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one, kummerCoeff_one]
    congr 1
    refine tsum_congr (fun k => ?_)
    push_cast; ring
  have hU2_series : deriv (deriv (confluentHypergeom a b)) z =
      ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ k := by
    rw [deriv2_confluentHypergeom, confluentHypergeom_apply, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    have step1 := mul_kummerCoeff_succ a b (k + 1)
    have step2 := mul_kummerCoeff_succ (a + 1) (b + 1) k
    push_cast at step1
    rw [← mul_assoc, show a + 2 = a + 1 + 1 by ring, show b + 2 = b + 1 + 1 by ring,
      mul_assoc (a / b), ← step2, ← mul_left_comm ((k : ℝ) + 1), ← step1]
    ring
  have hs0_tail : Summable (fun k : ℕ => kummerCoeff a b (k + 1) * z ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hs1_tail : Summable
      (fun k : ℕ => ((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1)) := by
    refine ((summable_nat_add_iff 1).mpr hs1).congr (fun k => ?_)
    push_cast; ring
  have hzU2 : z * deriv (deriv (confluentHypergeom a b)) z =
      ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ (k + 1) := by
    rw [hU2_series, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    rw [pow_succ]; ring
  have hbU1 : b * deriv (confluentHypergeom a b) z =
      a + ∑' k : ℕ, b * (((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1)) := by
    rw [hU1_split, mul_add, mul_div_cancel₀ a hb0, tsum_mul_left]
  have hzU1 : z * deriv (confluentHypergeom a b) z =
      ∑' k : ℕ, ((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ (k + 1) := by
    rw [hU1_series, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    rw [pow_succ]; ring
  have haU : a * confluentHypergeom a b z =
      a + ∑' k : ℕ, a * (kummerCoeff a b (k + 1) * z ^ (k + 1)) := by
    rw [hU_eq, mul_add, mul_one, tsum_mul_left]
  have hterm_zU2 : Summable
      (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ (k + 1)) := by
    refine (hs2.mul_left z).congr (fun k => ?_)
    rw [pow_succ]; ring
  have hterm_bU1 : Summable
      (fun k : ℕ => b * (((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1))) :=
    hs1_tail.mul_left b
  have hterm_zU1 : Summable
      (fun k : ℕ => ((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ (k + 1)) := by
    refine (hs1.mul_left z).congr (fun k => ?_)
    rw [pow_succ]; ring
  have hterm_aU : Summable (fun k : ℕ => a * (kummerCoeff a b (k + 1) * z ^ (k + 1))) :=
    hs0_tail.mul_left a
  have hexpand : z * deriv (deriv (confluentHypergeom a b)) z +
        (b - z) * deriv (confluentHypergeom a b) z - a * confluentHypergeom a b z =
      (z * deriv (deriv (confluentHypergeom a b)) z + b * deriv (confluentHypergeom a b) z) -
        (z * deriv (confluentHypergeom a b) z + a * confluentHypergeom a b z) := by
    ring
  rw [hexpand, hzU2, hbU1, hzU1, haU]
  have hcombine :
      ((∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ (k + 1)) +
          (a + ∑' k : ℕ, b * (((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1)))) -
        ((∑' k : ℕ, ((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ (k + 1)) +
          (a + ∑' k : ℕ, a * (kummerCoeff a b (k + 1) * z ^ (k + 1)))) =
      ((∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ (k + 1)) +
          ∑' k : ℕ, b * (((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1))) -
        ((∑' k : ℕ, ((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ (k + 1)) +
          ∑' k : ℕ, a * (kummerCoeff a b (k + 1) * z ^ (k + 1))) := by
    ring
  rw [hcombine, ← hterm_zU2.tsum_add hterm_bU1, ← hterm_zU1.tsum_add hterm_aU,
    ← (hterm_zU2.add hterm_bU1).tsum_sub (hterm_zU1.add hterm_aU)]
  have hzero : (fun k : ℕ =>
      (((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ (k + 1) +
          b * (((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1))) -
        (((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ (k + 1) +
          a * (kummerCoeff a b (k + 1) * z ^ (k + 1)))) = fun _ => 0 := by
    ext k
    have hrec := kummerCoeff_recurrence (a := a) (b := b) (m := k + 1) (hb (k + 1))
    push_cast at hrec
    calc
      (((k : ℝ) + 2) * ((k : ℝ) + 1) * kummerCoeff a b (k + 2) * z ^ (k + 1) +
          b * (((k : ℝ) + 2) * kummerCoeff a b (k + 2) * z ^ (k + 1))) -
        (((k : ℝ) + 1) * kummerCoeff a b (k + 1) * z ^ (k + 1) +
          a * (kummerCoeff a b (k + 1) * z ^ (k + 1)))
        = (((b + ((k : ℝ) + 1)) * ((k : ℝ) + 1 + 1)) * kummerCoeff a b (k + 2) -
            (a + ((k : ℝ) + 1)) * kummerCoeff a b (k + 1)) * z ^ (k + 1) := by ring
      _ = 0 := by rw [hrec]; ring
  rw [hzero, tsum_zero]

/-! ### General Singular Coulomb ODE (Eqs. (5.12)–(5.13)) and Whittaker Function $M(k, m; z)$ -/

/-- General confluent hypergeometric mode
$\Lambda(s) = s^\lambda e^{-ps} {}_1U_1(\frac{q}{2p} + \lambda, 2\lambda; 2ps)$ solving the
singular second-order equation $-\Lambda''(s) + (p^2 + q/s + r/s^2)\Lambda(s) = 0$ when
$\lambda(\lambda - 1) = r$ (`main.tex`, Eqs. (5.12)–(5.13), ``,
``). -/
def singularCoulombMode (p q lam s : ℝ) : ℝ :=
  s ^ lam * Real.exp (-p * s) * confluentHypergeom (q / (2 * p) + lam) (2 * lam) (2 * p * s)

@[simp]
theorem singularCoulombMode_apply (p q lam s : ℝ) :
    singularCoulombMode p q lam s =
      s ^ lam * Real.exp (-p * s) *
        confluentHypergeom (q / (2 * p) + lam) (2 * lam) (2 * p * s) := by rfl

/-- Both roots $\lambda_\pm = \frac{1 \pm \sqrt{1 + 4r}}{2}$ in Eq. (5.13) (`main.tex`, line 292)
satisfy the indicial equation $\lambda(\lambda - 1) = r$ whenever $1 + 4r \ge 0$. -/
theorem singularCoulomb_indicial_roots {r : ℝ} (hr : 0 ≤ 1 + 4 * r) :
    ((1 + Real.sqrt (1 + 4 * r)) / 2) * (((1 + Real.sqrt (1 + 4 * r)) / 2) - 1) = r ∧
      ((1 - Real.sqrt (1 + 4 * r)) / 2) * (((1 - Real.sqrt (1 + 4 * r)) / 2) - 1) = r := by
  have hsq : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r := Real.sq_sqrt hr
  constructor
  · linear_combination 1 / 4 * hsq
  · linear_combination 1 / 4 * hsq

private lemma smoothEnvelope_derivs (p a b : ℝ) :
    let G : ℝ → ℝ := fun t => Real.exp (-p * t) * confluentHypergeom a b (2 * p * t)
    (∀ t, HasDerivAt G
      (Real.exp (-p * t) *
        (-p * confluentHypergeom a b (2 * p * t) +
          2 * p * deriv (confluentHypergeom a b) (2 * p * t))) t) ∧
    (∀ t, HasDerivAt (deriv G)
      (Real.exp (-p * t) *
        (p ^ 2 * confluentHypergeom a b (2 * p * t) -
          4 * p ^ 2 * deriv (confluentHypergeom a b) (2 * p * t) +
          4 * p ^ 2 * deriv (deriv (confluentHypergeom a b)) (2 * p * t))) t) := by
  intro G
  have hexp : ∀ t, HasDerivAt (fun w => Real.exp (-p * w)) (-p * Real.exp (-p * t)) t := by
    intro t
    have hlin : HasDerivAt (fun w => -p * w) (-p) t := by
      simpa using (hasDerivAt_id t).const_mul (-p)
    convert hlin.exp using 1
    ring
  have hU : ∀ t, HasDerivAt (fun w => confluentHypergeom a b (2 * p * w))
      (2 * p * deriv (confluentHypergeom a b) (2 * p * t)) t := by
    intro t
    have hlin : HasDerivAt (fun w => 2 * p * w) (2 * p) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * p)
    have hc := (hasDerivAt_confluentHypergeom a b (2 * p * t)).comp t hlin
    rw [← deriv_confluentHypergeom] at hc
    convert hc using 1
    · ext w; rfl
    · ring
  have hU' : ∀ t, HasDerivAt (fun w => deriv (confluentHypergeom a b) (2 * p * w))
      (2 * p * deriv (deriv (confluentHypergeom a b)) (2 * p * t)) t := by
    intro t
    have hd1_eq : deriv (confluentHypergeom a b) =
        fun z => (a / b) * confluentHypergeom (a + 1) (b + 1) z :=
      funext (deriv_confluentHypergeom a b)
    have hlin : HasDerivAt (fun w => 2 * p * w) (2 * p) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * p)
    have hc : HasDerivAt (fun w => deriv (confluentHypergeom a b) (2 * p * w))
        ((a / b) * ((a + 1) / (b + 1) *
          confluentHypergeom (a + 1 + 1) (b + 1 + 1) (2 * p * t)) * (2 * p)) t := by
      rw [hd1_eq]
      exact ((hasDerivAt_confluentHypergeom (a + 1) (b + 1) (2 * p * t)).const_mul
        (a / b)).comp t hlin
    convert hc using 1
    rw [deriv2_confluentHypergeom, show a + 1 + 1 = a + 2 by ring,
      show b + 1 + 1 = b + 2 by ring]
    ring
  have hG1 : ∀ t, HasDerivAt G
      (Real.exp (-p * t) *
        (-p * confluentHypergeom a b (2 * p * t) +
          2 * p * deriv (confluentHypergeom a b) (2 * p * t))) t := by
    intro t
    convert (hexp t).mul (hU t) using 1
    ring
  refine ⟨hG1, fun t => ?_⟩
  have hG1_eq : deriv G = fun w =>
      Real.exp (-p * w) *
        (-p * confluentHypergeom a b (2 * p * w) +
          2 * p * deriv (confluentHypergeom a b) (2 * p * w)) :=
    funext fun w => (hG1 w).deriv
  rw [hG1_eq]
  have hinner : HasDerivAt
      (fun w => -p * confluentHypergeom a b (2 * p * w) +
        2 * p * deriv (confluentHypergeom a b) (2 * p * w))
      (-p * (2 * p * deriv (confluentHypergeom a b) (2 * p * t)) +
        2 * p * (2 * p * deriv (deriv (confluentHypergeom a b)) (2 * p * t))) t :=
    ((hU t).const_mul (-p)).add ((hU' t).const_mul (2 * p))
  convert (hexp t).mul hinner using 1
  ring

/-- Exact verification that `singularCoulombMode p q lam` satisfies the general singular
differential equation $-\Lambda''(s) + (p^2 + q/s + r/s^2)\Lambda(s) = 0$ on $(0, \infty)$ whenever
$\lambda(\lambda - 1) = r$, $p \neq 0$, and $2\lambda \notin \{0, -1, -2, \ldots\}$
(`main.tex`, Eqs. (5.12)–(5.13), lines 288–293). -/
theorem singularCoulombMode_ode {p q r lam s : ℝ} (hlam : lam * (lam - 1) = r)
    (hp : p ≠ 0) (hb : ∀ k : ℕ, 2 * lam + (k : ℝ) ≠ 0) (hs : 0 < s) :
    -deriv (deriv (singularCoulombMode p q lam)) s +
        (p ^ 2 + q / s + r / s ^ 2) * singularCoulombMode p q lam s = 0 := by
  let a : ℝ := q / (2 * p) + lam
  let b : ℝ := 2 * lam
  let G : ℝ → ℝ := fun t => Real.exp (-p * t) * confluentHypergeom a b (2 * p * t)
  rcases smoothEnvelope_derivs p a b with ⟨hG1, hG2⟩
  have hΛ_eq : singularCoulombMode p q lam = fun t => t ^ lam * G t := by
    ext t; simp [singularCoulombMode, G, a, b, mul_assoc]
  have hd1_on : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (singularCoulombMode p q lam)
      (lam * t ^ (lam - 1) * G t + t ^ lam * deriv G t) t := by
    intro t ht
    rw [hΛ_eq]
    have hrp := Real.hasDerivAt_rpow_const (p := lam) (Or.inl (Set.mem_Ioi.mp ht).ne')
    exact hrp.mul (hG1 t).differentiableAt.hasDerivAt
  have hd1_eqOn : (Set.Ioi (0 : ℝ)).EqOn (deriv (singularCoulombMode p q lam))
      (fun t => lam * t ^ (lam - 1) * G t + t ^ lam * deriv G t) :=
    fun t ht => (hd1_on t ht).deriv
  have hd2_at : HasDerivAt (fun t => lam * t ^ (lam - 1) * G t + t ^ lam * deriv G t)
      ((lam * ((lam - 1) * s ^ (lam - 1 - 1))) * G s +
        (lam * s ^ (lam - 1)) * deriv G s +
        ((lam * s ^ (lam - 1)) * deriv G s + s ^ lam * deriv (deriv G) s)) s := by
    have hrp1 := (Real.hasDerivAt_rpow_const (p := lam - 1) (Or.inl hs.ne')).const_mul lam
    have hrp0 := Real.hasDerivAt_rpow_const (p := lam) (Or.inl hs.ne')
    exact (hrp1.mul (hG1 s).differentiableAt.hasDerivAt).add
      (hrp0.mul (hG2 s).differentiableAt.hasDerivAt)
  have hddΛ : deriv (deriv (singularCoulombMode p q lam)) s =
      lam * (lam - 1) * s ^ (lam - 1 - 1) * G s +
        2 * lam * s ^ (lam - 1) * deriv G s + s ^ lam * deriv (deriv G) s := by
    rw [(hd1_eqOn.deriv isOpen_Ioi) hs, hd2_at.deriv]
    ring
  have hrpow1 : s ^ (lam - 1) = s ^ lam / s := Real.rpow_sub_one hs.ne' lam
  have hrpow2 : s ^ (lam - 1 - 1) = s ^ lam / s ^ 2 := by
    rw [Real.rpow_sub_one hs.ne' (lam - 1), hrpow1]
    field_simp [hs.ne']
  have hkummer := confluentHypergeom_ode (a := a) (b := b) hb (2 * p * s)
  rw [hddΛ, hlam, hrpow1, hrpow2, (hG1 s).deriv, (hG2 s).deriv,
    singularCoulombMode_apply]
  dsimp only [G, a, b] at hkummer ⊢
  set U := confluentHypergeom (q / (2 * p) + lam) (2 * lam) (2 * p * s)
  set U1 := deriv (confluentHypergeom (q / (2 * p) + lam) (2 * lam)) (2 * p * s)
  set U2 := deriv (deriv (confluentHypergeom (q / (2 * p) + lam) (2 * lam))) (2 * p * s)
  have hU2 : 4 * p ^ 2 * U2 =
      (4 * p ^ 2 - 4 * p * lam / s) * U1 + (q / s + 2 * p * lam / s) * U := by
    have hmul : s * (4 * p ^ 2 * U2 -
        ((4 * p ^ 2 - 4 * p * lam / s) * U1 + (q / s + 2 * p * lam / s) * U)) = 0 := by
      have hk2 : 2 * p * (2 * p * s * U2 + (2 * lam - 2 * p * s) * U1 -
          (q / (2 * p) + lam) * U) = 0 := by rw [hkummer, mul_zero]
      have hexp_k : 2 * p * (2 * p * s * U2 + (2 * lam - 2 * p * s) * U1 -
          (q / (2 * p) + lam) * U) =
          4 * p ^ 2 * s * U2 + (4 * p * lam - 4 * p ^ 2 * s) * U1 -
            (q + 2 * p * lam) * U := by
        field_simp [hp]; ring
      rw [hexp_k] at hk2
      have hexp_lhs : s * (4 * p ^ 2 * U2 -
          ((4 * p ^ 2 - 4 * p * lam / s) * U1 + (q / s + 2 * p * lam / s) * U)) =
          4 * p ^ 2 * s * U2 + (4 * p * lam - 4 * p ^ 2 * s) * U1 -
            (q + 2 * p * lam) * U := by
        field_simp [hs.ne']; ring
      rw [hexp_lhs]
      exact hk2
    have hzero := (mul_eq_zero.mp hmul).resolve_left hs.ne'
    linarith
  rw [show p ^ 2 * U - 4 * p ^ 2 * U1 + 4 * p ^ 2 * U2 =
      p ^ 2 * U - 4 * p ^ 2 * U1 +
        ((4 * p ^ 2 - 4 * p * lam / s) * U1 + (q / s + 2 * p * lam / s) * U) by rw [hU2]]
  field_simp [hs.ne']
  ring

/-- Whittaker's confluent hypergeometric function
$M(k, m; z) = z^{m + 1/2} e^{-z/2} {}_1U_1(m - k + \frac{1}{2}, 2m + 1; z)$
(`main.tex`, Eq. (5.17), ``, line 310). -/
def whittakerM (k m z : ℝ) : ℝ :=
  z ^ (m + 1 / 2) * Real.exp (-z / 2) * confluentHypergeom (m - k + 1 / 2) (2 * m + 1) z

@[simp]
theorem whittakerM_apply (k m z : ℝ) :
    whittakerM k m z =
      z ^ (m + 1 / 2) * Real.exp (-z / 2) *
        confluentHypergeom (m - k + 1 / 2) (2 * m + 1) z := by rfl

/-- Exact algebraic relation between `whittakerM` and `singularCoulombMode` on $(0, \infty)$ for
$p > 0$. -/
theorem whittakerM_eq_singularCoulombMode {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (q lam : ℝ) :
    whittakerM (-q / (2 * p)) (lam - 1 / 2) (2 * p * s) =
      (2 * p) ^ lam * singularCoulombMode p q lam s := by
  rw [whittakerM_apply, singularCoulombMode_apply,
    show lam - 1 / 2 + 1 / 2 = lam by ring,
    show 2 * (lam - 1 / 2) + 1 = 2 * lam by ring,
    show -(2 * p * s) / 2 = -p * s by ring,
    show lam - 1 / 2 - (-q / (2 * p)) + 1 / 2 = q / (2 * p) + lam by ring,
    Real.mul_rpow (by positivity) hs.le]
  ring

/-! ### Section 5.3: 1D Coulomb Potentials, Quantized Spectra, and PDM Dirac Eigenstates -/

/-- Pseudoscalar superpotential $W(x) = a e^{-\alpha x} - b$ proportional to the damped local
Fermi velocity $v_f(x) = v_0 e^{-\alpha x}$ (`main.tex`, line 271). -/
def coulombMorseSuperpotential (a α b x : ℝ) : ℝ :=
  a * Real.exp (-α * x) - b

@[simp]
theorem coulombMorseSuperpotential_apply (a α b x : ℝ) :
    coulombMorseSuperpotential a α b x = a * Real.exp (-α * x) - b := by rfl

/-- Full-line Morse-type extended SUSY partner potentials
$V_\pm(x) = (a^2 \mp v_0 a \alpha) e^{-2\alpha x} - 2ab e^{-\alpha x} + b^2$
(`main.tex`, Eq. (5.10), line 278). -/
theorem coulomb_morsePartnerPotentials (v₀ a α b x : ℝ) :
    extendedSusyPartnerPlus (dampedFermiVelocity v₀ α) (coulombMorseSuperpotential a α b) x =
        (a ^ 2 - v₀ * a * α) * Real.exp (-2 * α * x) - 2 * a * b * Real.exp (-α * x) + b ^ 2 ∧
      extendedSusyPartnerMinus (dampedFermiVelocity v₀ α) (coulombMorseSuperpotential a α b) x =
        (a ^ 2 + v₀ * a * α) * Real.exp (-2 * α * x) - 2 * a * b * Real.exp (-α * x) + b ^ 2 := by
  have hdW : deriv (coulombMorseSuperpotential a α b) x = -a * α * Real.exp (-α * x) := by
    have hlin : HasDerivAt (fun z => -α * z) (-α) x := by
      simpa using (hasDerivAt_id x).const_mul (-α)
    have hd : HasDerivAt (coulombMorseSuperpotential a α b)
        (a * (Real.exp (-α * x) * (-α))) x :=
      ((hlin.exp).const_mul a).sub_const b
    rw [hd.deriv]
    ring
  have hexp_sq : Real.exp (-α * x) ^ 2 = Real.exp (-2 * α * x) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp_mul : Real.exp (-α * x) * Real.exp (-α * x) = Real.exp (-2 * α * x) := by
    rw [← sq, hexp_sq]
  constructor
  · rw [extendedSusyPartnerPlus_apply, dampedFermiVelocity_apply,
      coulombMorseSuperpotential_apply, hdW]
    calc
      (a * Real.exp (-α * x) - b) ^ 2 +
          v₀ * Real.exp (-α * x) * (-a * α * Real.exp (-α * x))
        = a ^ 2 * Real.exp (-α * x) ^ 2 - 2 * a * b * Real.exp (-α * x) + b ^ 2 -
            v₀ * a * α * (Real.exp (-α * x) * Real.exp (-α * x)) := by ring
      _ = (a ^ 2 - v₀ * a * α) * Real.exp (-2 * α * x) -
            2 * a * b * Real.exp (-α * x) + b ^ 2 := by rw [hexp_sq, hexp_mul]; ring
  · rw [extendedSusyPartnerMinus_apply, dampedFermiVelocity_apply,
      coulombMorseSuperpotential_apply, hdW]
    calc
      (a * Real.exp (-α * x) - b) ^ 2 -
          v₀ * Real.exp (-α * x) * (-a * α * Real.exp (-α * x))
        = a ^ 2 * Real.exp (-α * x) ^ 2 - 2 * a * b * Real.exp (-α * x) + b ^ 2 +
            v₀ * a * α * (Real.exp (-α * x) * Real.exp (-α * x)) := by ring
      _ = (a ^ 2 + v₀ * a * α) * Real.exp (-2 * α * x) -
            2 * a * b * Real.exp (-α * x) + b ^ 2 := by rw [hexp_sq, hexp_mul]; ring

/-- Half-line upper 1D Coulomb potential $V_+(y) = \frac{l^2 - l}{y^2} - \frac{1}{y} +
\frac{1}{4l^2}$ on $y \in (0, \infty)$ (`main.tex`, Eq. (5.11), line 282). -/
def coulombHalfLinePlus (l y : ℝ) : ℝ :=
  (l ^ 2 - l) / y ^ 2 - 1 / y + 1 / (4 * l ^ 2)

/-- Half-line lower 1D Coulomb potential $V_-(y) = \frac{l^2 + l}{y^2} - \frac{1}{y} +
\frac{1}{4l^2}$ on $y \in (0, \infty)$ (`main.tex`, Eq. (5.11), line 282). -/
def coulombHalfLineMinus (l y : ℝ) : ℝ :=
  (l ^ 2 + l) / y ^ 2 - 1 / y + 1 / (4 * l ^ 2)

/-- Exact Morse-to-Coulomb coordinate reduction $V_\pm(y(x)) = V_\pm(x)$ under
$y = \frac{1}{v_0 \alpha} e^{\alpha x}$, $l = \frac{a}{v_0 \alpha}$, and $b = \frac{1}{2l}$
($2b = 1/l$, `main.tex`, Eqs. (5.10)–(5.11), lines 280–284). -/
theorem coulomb_potentials_match {v₀ α a : ℝ} (hv₀ : v₀ ≠ 0) (hα : α ≠ 0) (ha : a ≠ 0) (x : ℝ) :
    let l := a / (v₀ * α)
    let b := 1 / (2 * l)
    coulombHalfLinePlus l (halfLineExpCoord v₀ α x) =
        extendedSusyPartnerPlus (dampedFermiVelocity v₀ α)
          (coulombMorseSuperpotential a α b) x ∧
      coulombHalfLineMinus l (halfLineExpCoord v₀ α x) =
        extendedSusyPartnerMinus (dampedFermiVelocity v₀ α)
          (coulombMorseSuperpotential a α b) x := by
  intro l b
  rcases coulomb_morsePartnerPotentials v₀ a α b x with ⟨hp, hm⟩
  have hexp_ne : Real.exp (α * x) ≠ 0 := Real.exp_ne_zero (α * x)
  have hl_ne : l ≠ 0 := div_ne_zero ha (mul_ne_zero hv₀ hα)
  have hexp_neg1 : Real.exp (-α * x) = 1 / Real.exp (α * x) := by
    rw [show -α * x = -(α * x) by ring, Real.exp_neg, one_div]
  have hexp_neg2 : Real.exp (-2 * α * x) = 1 / Real.exp (α * x) ^ 2 := by
    rw [show -2 * α * x = -(2 * (α * x)) by ring, Real.exp_neg,
      show 2 * (α * x) = α * x + α * x by ring, Real.exp_add, sq, one_div]
  constructor
  · rw [hp, coulombHalfLinePlus, halfLineExpCoord_apply, hexp_neg1, hexp_neg2]
    dsimp only [b, l]
    field_simp [hv₀, hα, ha, hexp_ne]
    ring
  · rw [hm, coulombHalfLineMinus, halfLineExpCoord_apply, hexp_neg1, hexp_neg2]
    dsimp only [b, l]
    field_simp [hv₀, hα, ha, hexp_ne]
    ring

/-- Upper 1D Coulomb squared-energy spectrum
$E^2_{+n} = m_0^2 v_0^4 + \frac{1}{4l^2} - \frac{1}{4(n + l)^2}$ (`main.tex`, Eq. (5.16),
line 305). -/
def coulombEnergySqPlus (m₀ v₀ l : ℝ) (n : ℕ) : ℝ :=
  m₀ ^ 2 * v₀ ^ 4 + 1 / (4 * l ^ 2) - 1 / (4 * ((n : ℝ) + l) ^ 2)

/-- Lower 1D Coulomb squared-energy spectrum
$E^2_{-n} = m_0^2 v_0^4 + \frac{1}{4l^2} - \frac{1}{4(n + l + 1)^2}$ (`main.tex`, Eq. (5.18),
line 316). -/
def coulombEnergySqMinus (m₀ v₀ l : ℝ) (n : ℕ) : ℝ :=
  m₀ ^ 2 * v₀ ^ 4 + 1 / (4 * l ^ 2) - 1 / (4 * ((n : ℝ) + l + 1) ^ 2)

/-- Loudon/SUSY two-fold partner degeneracy $E^2_{+, n+1} = E^2_{-, n}$ for all $n \in \mathbb{N}$
and strict ground-state separation $E^2_{+0} < E^2_{-0}$ for $l > 0$ (`main.tex`, lines 269, 305,
316). -/
theorem coulomb_partner_degeneracy (m₀ v₀ : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    coulombEnergySqPlus m₀ v₀ l (n + 1) = coulombEnergySqMinus m₀ v₀ l n ∧
      coulombEnergySqPlus m₀ v₀ l 0 < coulombEnergySqMinus m₀ v₀ l 0 := by
  constructor
  · simp only [coulombEnergySqPlus, coulombEnergySqMinus, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [coulombEnergySqPlus, coulombEnergySqMinus, Nat.cast_zero, zero_add]
    have hlt : 4 * l ^ 2 < 4 * (l + 1) ^ 2 := by nlinarith
    have hdiv : 1 / (4 * (l + 1) ^ 2) < 1 / (4 * l ^ 2) :=
      div_lt_div_of_pos_left one_pos (by positivity) hlt
    linarith

/-- Positive-root quantization derivation (Eqs. (5.14)–(5.16), `main.tex`, lines 296–306): for
$l \ge 1/2$, $r = l(l - 1)$ has $\frac{1 + \sqrt{1 + 4r}}{2} = l$, so setting $q = -1$ and
$p = \frac{1}{2(n + l)}$ satisfies $\frac{q}{2p} + \frac{1 + \sqrt{1 + 4r}}{2} = -n$ and yields
$E^2_{+n}$ in Eq. (5.16). -/
theorem coulombUpper_positive_root_quantization (m₀ v₀ : ℝ) {l : ℝ} (hl : 1 / 2 ≤ l) (n : ℕ) :
    let r := l * (l - 1)
    let p := 1 / (2 * ((n : ℝ) + l))
    (1 + Real.sqrt (1 + 4 * r)) / 2 = l ∧
      (-1 : ℝ) / (2 * p) + (1 + Real.sqrt (1 + 4 * r)) / 2 = -(n : ℝ) ∧
      1 / (4 * l ^ 2) - p ^ 2 = coulombEnergySqPlus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4 := by
  intro r p
  have h2l : 0 ≤ 2 * l - 1 := by linarith
  have hrad : 1 + 4 * r = (2 * l - 1) ^ 2 := by dsimp [r]; ring
  have hsqrt : Real.sqrt (1 + 4 * r) = 2 * l - 1 := by
    rw [hrad, Real.sqrt_sq h2l]
  have hroot : (1 + Real.sqrt (1 + 4 * r)) / 2 = l := by
    rw [hsqrt]; ring
  have hnl_ne : (n : ℝ) + l ≠ 0 := by positivity
  refine ⟨hroot, ?_, ?_⟩
  · rw [hroot]
    dsimp [p]
    field_simp [hnl_ne]
    ring
  · dsimp [p, coulombEnergySqPlus]
    field_simp [hnl_ne]
    ring

/-- Compiled discrepancy witness for the positive-root branch in Eq. (5.14) when $0 < l < 1/2$
(`main.tex`, lines 296, 301): at $l = 1/4$, $r = l(l - 1) = -3/16$ gives
$\sqrt{1 + 4r} = |2l - 1| = 1/2$, so the positive root equals $\frac{3}{4} = 1 - l \neq l$, while
the negative root $\frac{1 - \sqrt{1 + 4r}}{2} = \frac{1}{4} = l$ recovers the Whittaker exponent
$l$ of Eq. (5.17). -/
theorem coulombUpper_positive_root_subhalf_discrepancy :
    let l : ℝ := 1 / 4
    let r : ℝ := l * (l - 1)
    (1 + Real.sqrt (1 + 4 * r)) / 2 ≠ l ∧
      (1 - Real.sqrt (1 + 4 * r)) / 2 = l := by
  dsimp only
  have hsqrt : Real.sqrt (1 + 4 * ((1 / 4 : ℝ) * (1 / 4 - 1))) = 1 / 2 := by
    rw [show (1 + 4 * ((1 / 4 : ℝ) * (1 / 4 - 1))) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Exponential damping parameter positivity in the convergence region $-\frac{1}{2\tau} < l <
\frac{1}{2\tau}$ (`main.tex`, line 323). -/
theorem coulomb_damping_region_pos {τ l : ℝ} (hτ : 0 < τ) (hl_bound : |l| < 1 / (2 * τ)) :
    0 < 1 - 4 * τ ^ 2 * l ^ 2 ∧
      (0 < l → 0 < Real.sqrt (1 - 4 * τ ^ 2 * l ^ 2) / (2 * l)) := by
  have hmul : 2 * τ * |l| < 1 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp hl_bound
    linarith
  have hsq : (2 * τ * |l|) ^ 2 < 1 ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_one]; exact hmul)
  have hsq_eq : (2 * τ * |l|) ^ 2 = 4 * τ ^ 2 * l ^ 2 := by
    calc
      (2 * τ * |l|) ^ 2 = 4 * τ ^ 2 * |l| ^ 2 := by ring
      _ = 4 * τ ^ 2 * l ^ 2 := by rw [sq_abs]
  have hrad_pos : 0 < 1 - 4 * τ ^ 2 * l ^ 2 := by linarith
  refine ⟨hrad_pos, fun hl_pos => ?_⟩
  have hnum : 0 < Real.sqrt (1 - 4 * τ ^ 2 * l ^ 2) := Real.sqrt_pos.mpr hrad_pos
  positivity

/-- Upper 1D Coulomb Whittaker eigenfunction formula
$\Phi_+(y) = M(\frac{l}{\sqrt{1 - 4\tau^2 l^2}}, l - \frac{1}{2};
\frac{\sqrt{1 - 4\tau^2 l^2}}{l} y)$ where $\tau^2 = E^2 - m_0^2 v_0^4$ (`main.tex`, Eq. (5.17),
``, line 310). -/
def coulombUpperWhittakerFormula (tauSq l y : ℝ) : ℝ :=
  whittakerM (l / Real.sqrt (1 - 4 * tauSq * l ^ 2)) (l - 1 / 2)
    (Real.sqrt (1 - 4 * tauSq * l ^ 2) / l * y)

/-- Lower 1D Coulomb Kummer eigenfunction formula
$\Phi_-(y) = y^{l+1} e^{-\frac{\sqrt{1 - 4\tau^2 l^2}}{2l} y}
{}_1U_1(1 + l - \frac{l}{\sqrt{1 - 4\tau^2 l^2}}, 2l + 2; \frac{\sqrt{1 - 4\tau^2 l^2}}{l} y)$
where $\tau^2 = E^2 - m_0^2 v_0^4$ (`main.tex`, Eq. (5.19), line 321). -/
def coulombLowerKummerFormula (tauSq l y : ℝ) : ℝ :=
  y ^ (l + 1) * Real.exp (-(Real.sqrt (1 - 4 * tauSq * l ^ 2) / (2 * l)) * y) *
    confluentHypergeom (1 + l - l / Real.sqrt (1 - 4 * tauSq * l ^ 2)) (2 * l + 2)
      (Real.sqrt (1 - 4 * tauSq * l ^ 2) / l * y)

/-- For all $l > 0$ and $n \in \mathbb{N}$ (including $0 < l < 1/2$), the Whittaker eigenfunction
`coulombUpperWhittakerFormula` at $\tau^2 = E^2_{+n} - m_0^2 v_0^4$ satisfies the half-line upper
Coulomb Schrödinger equation (Eqs. (5.9), (5.11), (5.16), (5.17)) on $y \in (0, \infty)$. -/
theorem coulombUpperWhittaker_schrodinger_eq (m₀ v₀ : ℝ) {l y : ℝ} (hl : 0 < l) (hy : 0 < y)
    (n : ℕ) :
    let tauSq := coulombEnergySqPlus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4;
    -deriv (deriv (coulombUpperWhittakerFormula tauSq l)) y +
        coulombHalfLinePlus l y * coulombUpperWhittakerFormula tauSq l y =
      tauSq * coulombUpperWhittakerFormula tauSq l y := by
  intro tauSq
  have hnl_pos : 0 < (n : ℝ) + l := by positivity
  let p : ℝ := 1 / (2 * ((n : ℝ) + l))
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hrad : 1 - 4 * tauSq * l ^ 2 = (l / ((n : ℝ) + l)) ^ 2 := by
    dsimp [tauSq, coulombEnergySqPlus]
    field_simp [hl.ne', hnl_pos.ne']
    ring
  have hsqrt : Real.sqrt (1 - 4 * tauSq * l ^ 2) = l / ((n : ℝ) + l) := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hk_param : l / Real.sqrt (1 - 4 * tauSq * l ^ 2) = -(-1 : ℝ) / (2 * p) := by
    rw [hsqrt]
    dsimp [p]
    field_simp [hl.ne', hnl_pos.ne']
  have hscale_param : Real.sqrt (1 - 4 * tauSq * l ^ 2) / l = 2 * p := by
    rw [hsqrt]
    dsimp [p]
    field_simp [hl.ne', hnl_pos.ne']
  have heqOn : (Set.Ioi (0 : ℝ)).EqOn (coulombUpperWhittakerFormula tauSq l)
      (fun s => (2 * p) ^ l * singularCoulombMode p (-1) l s) := by
    intro s hs
    rw [coulombUpperWhittakerFormula, hk_param, hscale_param]
    exact whittakerM_eq_singularCoulombMode hp_pos (Set.mem_Ioi.mp hs) (-1) l
  have hdd_eq : deriv (deriv (coulombUpperWhittakerFormula tauSq l)) y =
      (2 * p) ^ l * deriv (deriv (singularCoulombMode p (-1) l)) y := by
    rw [((heqOn.deriv isOpen_Ioi).deriv isOpen_Ioi) hy]
    have hd1 : deriv (fun s => (2 * p) ^ l * singularCoulombMode p (-1) l s) =
        fun s => (2 * p) ^ l * deriv (singularCoulombMode p (-1) l) s :=
      funext fun _ => deriv_const_mul_field ((2 * p) ^ l)
    rw [hd1]
    exact deriv_const_mul_field ((2 * p) ^ l)
  have hb : ∀ k : ℕ, 2 * l + (k : ℝ) ≠ 0 := fun k => by positivity
  have hode := singularCoulombMode_ode (p := p) (q := -1) (r := l * (l - 1)) (lam := l) (s := y)
    rfl hp_pos.ne' hb hy
  have hp_sq : p ^ 2 = 1 / (4 * l ^ 2) - tauSq := by
    dsimp [p, tauSq, coulombEnergySqPlus]
    field_simp [hl.ne', hnl_pos.ne']
    ring
  rw [hdd_eq, heqOn hy, coulombHalfLinePlus]
  have hpot : (l ^ 2 - l) / y ^ 2 - 1 / y + (1 / (4 * l ^ 2) - tauSq) =
      p ^ 2 + (-1 : ℝ) / y + l * (l - 1) / y ^ 2 := by
    rw [hp_sq]; ring
  calc
    -((2 * p) ^ l * deriv (deriv (singularCoulombMode p (-1) l)) y) +
        ((l ^ 2 - l) / y ^ 2 - 1 / y + 1 / (4 * l ^ 2)) *
          ((2 * p) ^ l * singularCoulombMode p (-1) l y)
      = (2 * p) ^ l * (-deriv (deriv (singularCoulombMode p (-1) l)) y +
          ((l ^ 2 - l) / y ^ 2 - 1 / y + (1 / (4 * l ^ 2) - tauSq)) *
            singularCoulombMode p (-1) l y) +
          tauSq * ((2 * p) ^ l * singularCoulombMode p (-1) l y) := by ring
    _ = tauSq * ((2 * p) ^ l * singularCoulombMode p (-1) l y) := by
        rw [hpot, hode]; ring

/-- For all $l > 0$ and $n \in \mathbb{N}$, the Kummer eigenfunction `coulombLowerKummerFormula` at
$\tau^2 = E^2_{-n} - m_0^2 v_0^4$ satisfies the half-line lower Coulomb Schrödinger equation
(Eqs. (5.9), (5.11), (5.18), (5.19)) on $y \in (0, \infty)$. -/
theorem coulombLowerKummer_schrodinger_eq (m₀ v₀ : ℝ) {l y : ℝ} (hl : 0 < l) (hy : 0 < y)
    (n : ℕ) :
    let tauSq := coulombEnergySqMinus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4;
    -deriv (deriv (coulombLowerKummerFormula tauSq l)) y +
        coulombHalfLineMinus l y * coulombLowerKummerFormula tauSq l y =
      tauSq * coulombLowerKummerFormula tauSq l y := by
  intro tauSq
  have hn1l_pos : 0 < (n : ℝ) + l + 1 := by positivity
  let p : ℝ := 1 / (2 * ((n : ℝ) + l + 1))
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hrad : 1 - 4 * tauSq * l ^ 2 = (l / ((n : ℝ) + l + 1)) ^ 2 := by
    dsimp [tauSq, coulombEnergySqMinus]
    field_simp [hl.ne', hn1l_pos.ne']
    ring
  have hsqrt : Real.sqrt (1 - 4 * tauSq * l ^ 2) = l / ((n : ℝ) + l + 1) := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hfun_eq : coulombLowerKummerFormula tauSq l = singularCoulombMode p (-1) (l + 1) := by
    ext s
    rw [coulombLowerKummerFormula, singularCoulombMode_apply, hsqrt]
    have ha_eq : 1 + l - l / (l / ((n : ℝ) + l + 1)) = (-1 : ℝ) / (2 * p) + (l + 1) := by
      dsimp [p]
      field_simp [hl.ne', hn1l_pos.ne']
      ring
    have hb_eq : 2 * l + 2 = 2 * (l + 1) := by ring
    have hexp_eq : -(l / ((n : ℝ) + l + 1) / (2 * l)) * s = -p * s := by
      dsimp [p]
      field_simp [hl.ne', hn1l_pos.ne']
    have hz_eq : l / ((n : ℝ) + l + 1) / l * s = 2 * p * s := by
      dsimp [p]
      field_simp [hl.ne', hn1l_pos.ne']
    rw [ha_eq, hb_eq, hexp_eq, hz_eq]
  have hb : ∀ k : ℕ, 2 * (l + 1) + (k : ℝ) ≠ 0 := fun k => by positivity
  have hlam : (l + 1) * ((l + 1) - 1) = l ^ 2 + l := by ring
  have hode := singularCoulombMode_ode (p := p) (q := -1) (r := l ^ 2 + l) (lam := l + 1) (s := y)
    hlam hp_pos.ne' hb hy
  have hp_sq : p ^ 2 = 1 / (4 * l ^ 2) - tauSq := by
    dsimp [p, tauSq, coulombEnergySqMinus]
    field_simp [hl.ne', hn1l_pos.ne']
    ring
  rw [hfun_eq, coulombHalfLineMinus]
  have hpot : (l ^ 2 + l) / y ^ 2 - 1 / y + (1 / (4 * l ^ 2) - tauSq) =
      p ^ 2 + (-1 : ℝ) / y + (l ^ 2 + l) / y ^ 2 := by
    rw [hp_sq]; ring
  calc
    -deriv (deriv (singularCoulombMode p (-1) (l + 1))) y +
        ((l ^ 2 + l) / y ^ 2 - 1 / y + 1 / (4 * l ^ 2)) *
          singularCoulombMode p (-1) (l + 1) y
      = (-deriv (deriv (singularCoulombMode p (-1) (l + 1))) y +
          ((l ^ 2 + l) / y ^ 2 - 1 / y + (1 / (4 * l ^ 2) - tauSq)) *
            singularCoulombMode p (-1) (l + 1) y) +
          tauSq * singularCoulombMode p (-1) (l + 1) y := by ring
    _ = tauSq * singularCoulombMode p (-1) (l + 1) y := by
        rw [hpot, hode]; ring

/-- Local-range point canonical operator identity: `pdmDiracUpperRealOp` transforms via
`pctWavefunction` whenever $\Phi$ is differentiable along the image $y(\mathbb{R})$ (such as
$(0, \infty)$ for singular half-line potentials). -/
theorem pdmDiracUpperRealOp_pctWavefunction_on_range (vf W y Φ : ℝ → ℝ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf)
    (hy_deriv : ∀ z, HasDerivAt y (1 / vf z) z)
    (hΦ1 : ∀ z, DifferentiableAt ℝ Φ (y z))
    (hΦ2 : DifferentiableAt ℝ (deriv Φ) (y x)) :
    pdmDiracUpperRealOp vf W (pctWavefunction vf y Φ) x =
      1 / Real.sqrt (vf x) *
        (-deriv (deriv Φ) (y x) + extendedSusyPartnerPlus vf W x * Φ (y x)) := by
  have hvf_d1 : Differentiable ℝ vf := hvf2.differentiable two_ne_zero
  have hvf'_d1 : Differentiable ℝ (deriv vf) := hvf2.differentiable_deriv_two
  have hinv_sqrt : ∀ z, HasDerivAt (fun t => 1 / Real.sqrt (vf t))
      (-deriv vf z / (2 * vf z * Real.sqrt (vf z))) z := by
    intro z
    have hsq_pos : 0 < Real.sqrt (vf z) := Real.sqrt_pos.mpr (hvf_pos z)
    have hs := (hvf_d1 z).hasDerivAt.sqrt (hvf_pos z).ne'
    have hi : HasDerivAt (fun t => 1 / Real.sqrt (vf t))
        ((0 * Real.sqrt (vf z) - 1 * (deriv vf z / (2 * Real.sqrt (vf z)))) /
          Real.sqrt (vf z) ^ 2) z :=
      (hasDerivAt_const z (1 : ℝ)).div hs hsq_pos.ne'
    convert hi using 1
    have hmul : Real.sqrt (vf z) ^ 2 = vf z := Real.sq_sqrt (hvf_pos z).le
    have hne : Real.sqrt (vf z) ≠ 0 := hsq_pos.ne'
    have hvf_ne : vf z ≠ 0 := (hvf_pos z).ne'
    rw [hmul]
    field_simp [hne, hvf_ne]
    ring
  have hΦy : ∀ z, HasDerivAt (fun t => Φ (y t)) (deriv Φ (y z) * (1 / vf z)) z :=
    fun z => (hΦ1 z).hasDerivAt.comp z (hy_deriv z)
  have hψ_deriv_all : ∀ z, HasDerivAt (pctWavefunction vf y Φ)
      ((-deriv vf z / (2 * vf z * Real.sqrt (vf z))) * Φ (y z) +
        (1 / Real.sqrt (vf z)) * (deriv Φ (y z) * (1 / vf z))) z := by
    intro z
    have h_eq : pctWavefunction vf y Φ =
        (fun t => 1 / Real.sqrt (vf t)) * (fun t => Φ (y t)) := by
      ext t; exact pctWavefunction_apply vf y Φ t
    rw [h_eq]
    exact (hinv_sqrt z).mul (hΦy z)
  have hψ'_eq : deriv (pctWavefunction vf y Φ) = fun z =>
      (-deriv vf z / (2 * vf z * Real.sqrt (vf z))) * Φ (y z) +
        (1 / (vf z * Real.sqrt (vf z))) * deriv Φ (y z) := by
    ext z
    rw [(hψ_deriv_all z).deriv]
    ring
  have hdenom_deriv : HasDerivAt (fun z => vf z * Real.sqrt (vf z))
      (3 / 2 * deriv vf x * Real.sqrt (vf x)) x := by
    have hs := (hvf_d1 x).hasDerivAt.sqrt (hvf_pos x).ne'
    have hm := (hvf_d1 x).hasDerivAt.mul hs
    convert hm using 1
    have hsq_pos : 0 < Real.sqrt (vf x) := Real.sqrt_pos.mpr (hvf_pos x)
    have hne : Real.sqrt (vf x) ≠ 0 := hsq_pos.ne'
    have hmul : Real.sqrt (vf x) ^ 2 = vf x := Real.sq_sqrt (hvf_pos x).le
    field_simp [hne]
    linear_combination deriv vf x * hmul
  have hdenom_ne : vf x * Real.sqrt (vf x) ≠ 0 :=
    mul_ne_zero (hvf_pos x).ne' (Real.sqrt_pos.mpr (hvf_pos x)).ne'
  have h2denom_ne : 2 * vf x * Real.sqrt (vf x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (hvf_pos x).ne') (Real.sqrt_pos.mpr (hvf_pos x)).ne'
  have hcoeff1 : HasDerivAt (fun z => -deriv vf z / (2 * vf z * Real.sqrt (vf z)))
      ((-deriv (deriv vf) x * (2 * vf x * Real.sqrt (vf x)) -
        (-deriv vf x) * (3 * deriv vf x * Real.sqrt (vf x))) /
        (2 * vf x * Real.sqrt (vf x)) ^ 2) x := by
    have h2d : HasDerivAt (fun z => 2 * (vf z * Real.sqrt (vf z)))
        (2 * (3 / 2 * deriv vf x * Real.sqrt (vf x))) x := hdenom_deriv.const_mul 2
    have h2d' : HasDerivAt (fun z => 2 * vf z * Real.sqrt (vf z))
        (3 * deriv vf x * Real.sqrt (vf x)) x := by
      convert h2d using 1
      · ext z; ring
      · ring
    exact (hvf'_d1 x).hasDerivAt.neg.div h2d' h2denom_ne
  have hcoeff2 : HasDerivAt (fun z => 1 / (vf z * Real.sqrt (vf z)))
      (-(3 / 2 * deriv vf x * Real.sqrt (vf x)) / (vf x * Real.sqrt (vf x)) ^ 2) x := by
    have hq := (hasDerivAt_const x (1 : ℝ)).div hdenom_deriv hdenom_ne
    convert hq using 1
    ring
  have hΦ'_comp : HasDerivAt (fun z => deriv Φ (y z))
      (deriv (deriv Φ) (y x) * (1 / vf x)) x :=
    hΦ2.hasDerivAt.comp x (hy_deriv x)
  have hψ'' : HasDerivAt (deriv (pctWavefunction vf y Φ))
      (((-deriv (deriv vf) x * (2 * vf x * Real.sqrt (vf x)) -
          (-deriv vf x) * (3 * deriv vf x * Real.sqrt (vf x))) /
          (2 * vf x * Real.sqrt (vf x)) ^ 2) * Φ (y x) +
        (-deriv vf x / (2 * vf x * Real.sqrt (vf x))) * (deriv Φ (y x) * (1 / vf x)) +
        ((-(3 / 2 * deriv vf x * Real.sqrt (vf x)) / (vf x * Real.sqrt (vf x)) ^ 2) *
            deriv Φ (y x) +
          (1 / (vf x * Real.sqrt (vf x))) * (deriv (deriv Φ) (y x) * (1 / vf x)))) x := by
    rw [hψ'_eq]
    exact (hcoeff1.mul (hΦy x)).add (hcoeff2.mul hΦ'_comp)
  have hvf2_deriv : deriv (fun z => vf z ^ 2) x = 2 * vf x * deriv vf x := by
    have hp2 : HasDerivAt (fun z => vf z ^ 2) (2 * vf x * deriv vf x) x := by
      have hm := (hvf_d1 x).hasDerivAt.mul (hvf_d1 x).hasDerivAt
      convert hm using 1
      · ext z; simp [sq]
      · ring
    exact hp2.deriv
  rw [pdmDiracUpperRealOp_apply, pctWavefunction_apply, hψ''.deriv, congr_fun hψ'_eq x,
    hvf2_deriv, extendedSusyPartnerPlus_apply]
  have hsq_pos : 0 < Real.sqrt (vf x) := Real.sqrt_pos.mpr (hvf_pos x)
  have hsq_ne : Real.sqrt (vf x) ≠ 0 := hsq_pos.ne'
  have hvf_ne : vf x ≠ 0 := (hvf_pos x).ne'
  field_simp [hsq_ne, hvf_ne]
  ring

/-- Local-range lower point canonical operator identity along $y(\mathbb{R})$. -/
theorem pdmDiracLowerRealOp_pctWavefunction_on_range (vf W y Φ : ℝ → ℝ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf)
    (hy_deriv : ∀ z, HasDerivAt y (1 / vf z) z)
    (hΦ1 : ∀ z, DifferentiableAt ℝ Φ (y z))
    (hΦ2 : DifferentiableAt ℝ (deriv Φ) (y x)) :
    pdmDiracLowerRealOp vf W (pctWavefunction vf y Φ) x =
      1 / Real.sqrt (vf x) *
        (-deriv (deriv Φ) (y x) + extendedSusyPartnerMinus vf W x * Φ (y x)) := by
  have h := pdmDiracUpperRealOp_pctWavefunction_on_range vf (fun t => -W t) y Φ x
    hvf_pos hvf2 hy_deriv hΦ1 hΦ2
  have hnegW : deriv (fun t => -W t) x = -deriv W x := by
    change deriv (-W) x = -deriv W x
    exact deriv.neg
  have hlhs : pdmDiracUpperRealOp vf (fun t => -W t) (pctWavefunction vf y Φ) x =
      pdmDiracLowerRealOp vf W (pctWavefunction vf y Φ) x := by
    simp only [pdmDiracUpperRealOp_apply, pdmDiracLowerRealOp_apply, hnegW]
    ring
  have hrhs : extendedSusyPartnerPlus vf (fun t => -W t) x = extendedSusyPartnerMinus vf W x := by
    simp only [extendedSusyPartnerPlus_apply, extendedSusyPartnerMinus_apply, hnegW]
    ring
  rw [hlhs, hrhs] at h
  exact h

private lemma singularCoulombMode_diff_on_pos (p q lam : ℝ) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (singularCoulombMode p q lam) s ∧
      DifferentiableAt ℝ (deriv (singularCoulombMode p q lam)) s := by
  let a : ℝ := q / (2 * p) + lam
  let b : ℝ := 2 * lam
  let G : ℝ → ℝ := fun t => Real.exp (-p * t) * confluentHypergeom a b (2 * p * t)
  rcases smoothEnvelope_derivs p a b with ⟨hG1, hG2⟩
  have hΛ_eq : singularCoulombMode p q lam = fun t => t ^ lam * G t := by
    ext t; simp [singularCoulombMode, G, a, b, mul_assoc]
  have hd1_on : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (singularCoulombMode p q lam)
      (lam * t ^ (lam - 1) * G t + t ^ lam * deriv G t) t := by
    intro t ht
    rw [hΛ_eq]
    have hrp := Real.hasDerivAt_rpow_const (p := lam) (Or.inl (Set.mem_Ioi.mp ht).ne')
    exact hrp.mul (hG1 t).differentiableAt.hasDerivAt
  have hd1_eqOn : (Set.Ioi (0 : ℝ)).EqOn (deriv (singularCoulombMode p q lam))
      (fun t => lam * t ^ (lam - 1) * G t + t ^ lam * deriv G t) :=
    fun t ht => (hd1_on t ht).deriv
  have hrp1 := (Real.hasDerivAt_rpow_const (p := lam - 1) (Or.inl hs.ne')).const_mul lam
  have hrp0 := Real.hasDerivAt_rpow_const (p := lam) (Or.inl hs.ne')
  have hd2_rhs := (hrp1.mul (hG1 s).differentiableAt.hasDerivAt).add
    (hrp0.mul (hG2 s).differentiableAt.hasDerivAt)
  have hev : deriv (singularCoulombMode p q lam) =ᶠ[nhds s]
      fun t => lam * t ^ (lam - 1) * G t + t ^ lam * deriv G t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) hd1_eqOn
  exact ⟨(hd1_on s hs).differentiableAt, (hd2_rhs.congr_of_eventuallyEq hev).differentiableAt⟩

/-- Full-line $x$-space PDM Dirac eigenstate synthesis for both 1D Coulomb partner potentials
(Section 5.3, Eqs. (3.8)–(3.9), (5.9)–(5.19)). -/
theorem coulomb_pdmDirac_eigenstates (m₀ : ℝ) {v₀ α a : ℝ}
    (hv₀ : 0 < v₀) (hα : 0 < α) (ha : 0 < a) (n : ℕ) (x : ℝ) :
    let l := a / (v₀ * α)
    let b := 1 / (2 * l)
    let tauSqPlus := coulombEnergySqPlus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4
    let tauSqMinus := coulombEnergySqMinus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4
    let ψPlus := pctWavefunction (dampedFermiVelocity v₀ α) (halfLineExpCoord v₀ α)
      (coulombUpperWhittakerFormula tauSqPlus l)
    let ψMinus := pctWavefunction (dampedFermiVelocity v₀ α) (halfLineExpCoord v₀ α)
      (coulombLowerKummerFormula tauSqMinus l)
    pdmDiracUpperRealOp (dampedFermiVelocity v₀ α) (coulombMorseSuperpotential a α b) ψPlus x =
        (coulombEnergySqPlus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4) * ψPlus x ∧
      pdmDiracLowerRealOp (dampedFermiVelocity v₀ α) (coulombMorseSuperpotential a α b) ψMinus x =
        (coulombEnergySqMinus m₀ v₀ l n - m₀ ^ 2 * v₀ ^ 4) * ψMinus x := by
  intro l b tauSqPlus tauSqMinus ψPlus ψMinus
  have hl_pos : 0 < l := by dsimp [l]; positivity
  have hvf_pos : ∀ z, 0 < dampedFermiVelocity v₀ α z := by
    intro z; rw [dampedFermiVelocity_apply]; positivity
  have hvf_c2 : ContDiff ℝ 2 (dampedFermiVelocity v₀ α) := by
    have h_eq : dampedFermiVelocity v₀ α = fun z => v₀ * Real.exp (-α * z) := by
      ext z; exact dampedFermiVelocity_apply v₀ α z
    rw [h_eq]
    exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  have hy_deriv : ∀ z, HasDerivAt (halfLineExpCoord v₀ α) (1 / dampedFermiVelocity v₀ α z) z :=
    hasDerivAt_halfLineExpCoord hv₀.ne' hα.ne'
  have hy_pos : ∀ z, 0 < halfLineExpCoord v₀ α z := by
    intro z
    rw [halfLineExpCoord_apply]
    have hexp : 0 < Real.exp (α * z) := Real.exp_pos (α * z)
    positivity
  rcases coulomb_potentials_match hv₀.ne' hα.ne' ha.ne' x with ⟨hpot_p, hpot_m⟩
  constructor
  · have hnl_pos : 0 < (n : ℝ) + l := by positivity
    let p : ℝ := 1 / (2 * ((n : ℝ) + l))
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hrad : 1 - 4 * tauSqPlus * l ^ 2 = (l / ((n : ℝ) + l)) ^ 2 := by
      dsimp [tauSqPlus, coulombEnergySqPlus]
      field_simp [hl_pos.ne', hnl_pos.ne']
      ring
    have hsqrt : Real.sqrt (1 - 4 * tauSqPlus * l ^ 2) = l / ((n : ℝ) + l) := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hk_param : l / Real.sqrt (1 - 4 * tauSqPlus * l ^ 2) = -(-1 : ℝ) / (2 * p) := by
      rw [hsqrt]; dsimp [p]; field_simp [hl_pos.ne', hnl_pos.ne']
    have hscale_param : Real.sqrt (1 - 4 * tauSqPlus * l ^ 2) / l = 2 * p := by
      rw [hsqrt]; dsimp [p]; field_simp [hl_pos.ne', hnl_pos.ne']
    have heqOn : (Set.Ioi (0 : ℝ)).EqOn (coulombUpperWhittakerFormula tauSqPlus l)
        (fun s => (2 * p) ^ l * singularCoulombMode p (-1) l s) := by
      intro s hs
      rw [coulombUpperWhittakerFormula, hk_param, hscale_param]
      exact whittakerM_eq_singularCoulombMode hp_pos (Set.mem_Ioi.mp hs) (-1) l
    have hΦ_diff : ∀ s > 0, DifferentiableAt ℝ (coulombUpperWhittakerFormula tauSqPlus l) s ∧
        DifferentiableAt ℝ (deriv (coulombUpperWhittakerFormula tauSqPlus l)) s := by
      intro s hs
      rcases singularCoulombMode_diff_on_pos p (-1) l hs with ⟨hd1, hd2⟩
      have hg1 : DifferentiableAt ℝ (fun t => (2 * p) ^ l * singularCoulombMode p (-1) l t) s :=
        hd1.const_mul ((2 * p) ^ l)
      have hg2 : DifferentiableAt ℝ
          (deriv (fun t => (2 * p) ^ l * singularCoulombMode p (-1) l t)) s := by
        have hd_eq : deriv (fun t => (2 * p) ^ l * singularCoulombMode p (-1) l t) =
            fun t => (2 * p) ^ l * deriv (singularCoulombMode p (-1) l) t :=
          funext fun _ => deriv_const_mul_field ((2 * p) ^ l)
        rw [hd_eq]
        exact hd2.const_mul ((2 * p) ^ l)
      have hev1 : coulombUpperWhittakerFormula tauSqPlus l =ᶠ[nhds s]
          fun t => (2 * p) ^ l * singularCoulombMode p (-1) l t :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs) heqOn
      have hev2 : deriv (coulombUpperWhittakerFormula tauSqPlus l) =ᶠ[nhds s]
          deriv (fun t => (2 * p) ^ l * singularCoulombMode p (-1) l t) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs) (heqOn.deriv isOpen_Ioi)
      exact ⟨(hg1.hasDerivAt.congr_of_eventuallyEq hev1).differentiableAt,
        (hg2.hasDerivAt.congr_of_eventuallyEq hev2).differentiableAt⟩
    have hpct := pdmDiracUpperRealOp_pctWavefunction_on_range
      (dampedFermiVelocity v₀ α) (coulombMorseSuperpotential a α b) (halfLineExpCoord v₀ α)
      (coulombUpperWhittakerFormula tauSqPlus l) x hvf_pos hvf_c2 hy_deriv
      (fun z => (hΦ_diff (halfLineExpCoord v₀ α z) (hy_pos z)).1)
      (hΦ_diff (halfLineExpCoord v₀ α x) (hy_pos x)).2
    have hsch : -deriv (deriv (coulombUpperWhittakerFormula tauSqPlus l))
          (halfLineExpCoord v₀ α x) +
        coulombHalfLinePlus l (halfLineExpCoord v₀ α x) *
          coulombUpperWhittakerFormula tauSqPlus l (halfLineExpCoord v₀ α x) =
        tauSqPlus * coulombUpperWhittakerFormula tauSqPlus l (halfLineExpCoord v₀ α x) :=
      coulombUpperWhittaker_schrodinger_eq m₀ v₀ hl_pos (hy_pos x) n
    dsimp only [ψPlus]
    rw [hpct, ← hpot_p, hsch, pctWavefunction_apply]
    dsimp only [tauSqPlus]
    ring
  · have hn1l_pos : 0 < (n : ℝ) + l + 1 := by positivity
    let p : ℝ := 1 / (2 * ((n : ℝ) + l + 1))
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hrad : 1 - 4 * tauSqMinus * l ^ 2 = (l / ((n : ℝ) + l + 1)) ^ 2 := by
      dsimp [tauSqMinus, coulombEnergySqMinus]
      field_simp [hl_pos.ne', hn1l_pos.ne']
      ring
    have hsqrt : Real.sqrt (1 - 4 * tauSqMinus * l ^ 2) = l / ((n : ℝ) + l + 1) := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hfun_eq : coulombLowerKummerFormula tauSqMinus l =
        singularCoulombMode p (-1) (l + 1) := by
      ext s
      rw [coulombLowerKummerFormula, singularCoulombMode_apply, hsqrt]
      have ha_eq : 1 + l - l / (l / ((n : ℝ) + l + 1)) = (-1 : ℝ) / (2 * p) + (l + 1) := by
        dsimp [p]; field_simp [hl_pos.ne', hn1l_pos.ne']; ring
      have hb_eq : 2 * l + 2 = 2 * (l + 1) := by ring
      have hexp_eq : -(l / ((n : ℝ) + l + 1) / (2 * l)) * s = -p * s := by
        dsimp [p]; field_simp [hl_pos.ne', hn1l_pos.ne']
      have hz_eq : l / ((n : ℝ) + l + 1) / l * s = 2 * p * s := by
        dsimp [p]; field_simp [hl_pos.ne', hn1l_pos.ne']
      rw [ha_eq, hb_eq, hexp_eq, hz_eq]
    have hΦ_diff : ∀ s > 0, DifferentiableAt ℝ (coulombLowerKummerFormula tauSqMinus l) s ∧
        DifferentiableAt ℝ (deriv (coulombLowerKummerFormula tauSqMinus l)) s := by
      intro s hs
      rw [hfun_eq]
      exact singularCoulombMode_diff_on_pos p (-1) (l + 1) hs
    have hpct := pdmDiracLowerRealOp_pctWavefunction_on_range
      (dampedFermiVelocity v₀ α) (coulombMorseSuperpotential a α b) (halfLineExpCoord v₀ α)
      (coulombLowerKummerFormula tauSqMinus l) x hvf_pos hvf_c2 hy_deriv
      (fun z => (hΦ_diff (halfLineExpCoord v₀ α z) (hy_pos z)).1)
      (hΦ_diff (halfLineExpCoord v₀ α x) (hy_pos x)).2
    have hsch : -deriv (deriv (coulombLowerKummerFormula tauSqMinus l))
          (halfLineExpCoord v₀ α x) +
        coulombHalfLineMinus l (halfLineExpCoord v₀ α x) *
          coulombLowerKummerFormula tauSqMinus l (halfLineExpCoord v₀ α x) =
        tauSqMinus * coulombLowerKummerFormula tauSqMinus l (halfLineExpCoord v₀ α x) :=
      coulombLowerKummer_schrodinger_eq m₀ v₀ hl_pos (hy_pos x) n
    dsimp only [ψMinus]
    rw [hpct, ← hpot_m, hsch, pctWavefunction_apply]
    dsimp only [tauSqMinus]
    ring

end

end Papers.arxiv_2107_01668

end
