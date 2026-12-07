module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2108_10158.AlternatingPartitions
public import Papers.arxiv_2108_10158.Dyson
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Beta Distribution Asymptotics and Volumes of Alternating Polytopes

This module formalizes Lemma 1 (`Eq. (18)`), Theorem 1 (`Eq. (2)`), and Theorem 2
(`main.tex:237–264`) from Sections 1 and 3 of Pavle Saksida's *Nonlinear Fourier transform and
probability distributions* (`arXiv:2108.10158v1`).

## Main declarations

* `Papers.arxiv_2108_10158.beta_nat_add_one`: factorial evaluation
  `B(a + 1, b + 1) = a! b! / (a + b + 1)!` of Euler's beta function at positive integers.
* `Papers.arxiv_2108_10158.tendsto_choose_div_pow`: asymptotic scaling
  `\binom{u_N}{k} / N^k \to \lambda^k / k!` when `u_N / N \to \lambda \ge 0`.
* `Papers.arxiv_2108_10158.tendsto_scaled_AQ`, `tendsto_scaled_AQ_Icc`: Lemma 1 (`Eq. (18)`),
  proving that `(d! / N^{d-1}) AQ_N(l_N, d)` converges to the Beta density
  `p_\beta(\lambda; d/2, d/2 + 1)` for even `d` and `p_\beta(\lambda; (d+1)/2, (d+1)/2)` for
  odd `d` (on `(0, 1)` via `ProbabilityTheory.betaPDFReal`, and on all of `[0, 1]` via the
  continuous density formula).
* `Papers.arxiv_2108_10158.discreteBetaUnnorm`, `discreteBetaNormFactor`, `discreteBetaPMF`:
  the discrete Beta probability distribution `\mathrm{Beta}_N(a, b)` from Theorem 2.
* `Papers.arxiv_2108_10158.tendsto_discreteBetaRiemannSum`,
  `discreteBetaNormFactor_isBigO`, `tendsto_discreteBetaPMF`: Theorem 2 (`main.tex:237–264`),
  establishing Riemann-sum convergence to `1`, the `c(N) = 1 + O(1/N)` normalization rate, and
  pointwise convergence of the discrete PMF to `p_\beta(\lambda; a + 1, b + 1)`.
* `Papers.arxiv_2108_10158.volume_polytopeProj_eq_betaPDFReal`,
  `volume_polytopeProj_eq_Icc`: Theorem 1 (`Eq. (2)`), computing `Vol(D_d(l))` via unimodular
  increment coordinates decomposing `D_d(l)` into the product of a `((d - 1)/2)`-simplex of
  side `l` and a `(d/2)`-simplex of side `1 - l` (for `d ≥ 2`, `l ∈ (0, 1)` via `betaPDFReal`,
  and for all `d ≥ 1`, `l ∈ [0, 1]` via the continuous Beta density formula).
-/

public section

namespace Papers.arxiv_2108_10158

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Interval Topology

/-! ### Euler Beta Function and Beta Density at Positive Integers -/

/-- Factorial evaluation of Euler's beta function at positive integer parameters:
`B(a + 1, b + 1) = a! * b! / (a + b + 1)!`. -/
theorem beta_nat_add_one (a b : ℕ) :
    ProbabilityTheory.beta (a + 1) (b + 1) =
      ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) := by
  have hsum : ((a : ℝ) + 1) + ((b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [ProbabilityTheory.beta, hsum, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]

private theorem beta_even_half {m : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.beta (m : ℝ) ((m : ℝ) + 1) =
      (((m - 1).factorial * m.factorial : ℝ) / ((m + m).factorial : ℝ)) := by
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hadd : (m - 1) + m + 1 = m + m := by omega
  nth_rw 1 [hm_eq]
  rw [beta_nat_add_one (m - 1) m, hadd]

private theorem beta_odd_half (m : ℕ) :
    ProbabilityTheory.beta ((m : ℝ) + 1) ((m : ℝ) + 1) =
      ((m.factorial * m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ)) := by
  have hadd : m + m + 1 = 2 * m + 1 := by omega
  rw [beta_nat_add_one m m, hadd]

private theorem beta_even_d {d : ℕ} (hd : 1 ≤ d) (heven : Even d) :
    ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2 + 1) =
      (((d / 2 - 1).factorial * (d / 2).factorial : ℝ) / (d.factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  have hcast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hcast, hhalf, beta_even_half hm]

private theorem beta_odd_d {d : ℕ} (hodd : Odd d) :
    ProbabilityTheory.beta (((d : ℝ) + 1) / 2) (((d : ℝ) + 1) / 2) =
      (((d / 2).factorial * (d / 2).factorial : ℝ) / (d.factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hhalf : (2 * m + 1) / 2 = m := by omega
  have hcast : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, hhalf, beta_odd_half m]

/-- Explicit polynomial form of `betaPDFReal (a + 1) (b + 1) x` for `x ∈ (0, 1)`. -/
theorem betaPDFReal_nat_add_one_of_mem_Ioo (a b : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x =
      (((a + b + 1).factorial : ℝ) / ((a.factorial * b.factorial : ℝ))) *
        x ^ a * (1 - x) ^ b := by
  rw [ProbabilityTheory.betaPDFReal,
    ite_eq_left_iff.mpr (fun h : ¬ (0 < x ∧ x < 1) ↦ absurd hx h),
    beta_nat_add_one, one_div_div]
  have ha : ((a : ℝ) + 1) - 1 = (a : ℝ) := by ring
  have hb : ((b : ℝ) + 1) - 1 = (b : ℝ) := by ring
  rw [ha, hb, Real.rpow_natCast, Real.rpow_natCast]

/-- Explicit form of `betaPDFReal (d / 2) (d / 2 + 1) x` for even `d ≥ 1` and `x ∈ (0, 1)`. -/
theorem betaPDFReal_even_half_of_mem_Ioo {d : ℕ} (hd : 1 ≤ d) (heven : Even d) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal (d / 2) (d / 2 + 1) x =
      ((d.factorial : ℝ) / (((d / 2 - 1).factorial * (d / 2).factorial : ℝ))) *
        x ^ (d / 2 - 1) * (1 - x) ^ (d / 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hhalf_nat : (m + m) / 2 = m := by omega
  have hcast1 : ((m + m : ℕ) : ℝ) / 2 = ((m - 1 : ℕ) : ℝ) + 1 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq]
    push_cast
    ring
  have hcast2 : ((m + m : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 := by
    push_cast
    ring
  have hpdf : ProbabilityTheory.betaPDFReal (((m + m : ℕ) : ℝ) / 2)
      (((m + m : ℕ) : ℝ) / 2 + 1) x =
      ProbabilityTheory.betaPDFReal (((m - 1 : ℕ) : ℝ) + 1) ((m : ℝ) + 1) x := by
    congr 1
  rw [hpdf, betaPDFReal_nat_add_one_of_mem_Ioo (m - 1) m hx, hhalf_nat]
  have hsum : (m - 1) + m + 1 = m + m := by omega
  rw [hsum]

/-- Explicit form of `betaPDFReal ((d + 1) / 2) ((d + 1) / 2) x` for odd `d` and `x ∈ (0, 1)`. -/
theorem betaPDFReal_odd_half_of_mem_Ioo {d : ℕ} (hodd : Odd d) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal ((d + 1) / 2) ((d + 1) / 2) x =
      ((d.factorial : ℝ) / (((d / 2).factorial * (d / 2).factorial : ℝ))) *
        x ^ (d / 2) * (1 - x) ^ (d / 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hhalf_nat : (2 * m + 1) / 2 = m := by omega
  have hcast : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast, betaPDFReal_nat_add_one_of_mem_Ioo m m hx, hhalf_nat]
  have hsum : m + m + 1 = 2 * m + 1 := by omega
  rw [hsum]

/-- The Beta density `betaPDFReal (a + 1) (b + 1)` integrates to `1` over `[0, 1]`. -/
theorem integral_betaPDFReal_nat_add_one (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x = 1 := by
  have hpos : ∀ x : ℝ, 0 ≤ ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (ProbabilityTheory.betaPDFReal_pos hx.1 hx.2 (by positivity) (by positivity)).le
    · rw [ProbabilityTheory.betaPDFReal,
        ite_eq_right_iff.mpr (fun h : 0 < x ∧ x < 1 ↦ absurd h hx)]
  have hsupp : ∀ x : ℝ, x ∉ Ioc (0 : ℝ) 1 →
      ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x = 0 := by
    intro x hx
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr]
    rintro ⟨h0, h1⟩
    rcases hx with hle | hgt <;> linarith
  have hint_Ioc :
      IntegrableOn (ProbabilityTheory.betaPDFReal (a + 1) (b + 1)) (Ioc 0 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcont : IntegrableOn (fun x : ℝ ↦
        (((a + b + 1).factorial : ℝ) / ((a.factorial * b.factorial : ℝ))) *
          x ^ a * (1 - x) ^ b) (Ioo 0 1) volume :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (((a + b + 1).factorial : ℝ) / ((a.factorial * b.factorial : ℝ))) *
          x ^ a * (1 - x) ^ b).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
    exact hcont.congr_fun (fun x hx ↦ (betaPDFReal_nat_add_one_of_mem_Ioo a b hx).symm)
      measurableSet_Ioo
  have hint_compl :
      IntegrableOn (ProbabilityTheory.betaPDFReal (a + 1) (b + 1)) (Ioc 0 1)ᶜ volume :=
    integrableOn_zero.congr_fun (fun x hx ↦ (hsupp x hx).symm) measurableSet_Ioc.compl
  have hint_all : Integrable (ProbabilityTheory.betaPDFReal (a + 1) (b + 1)) volume := by
    rw [← integrableOn_univ]
    simpa [union_compl_self] using hint_Ioc.union hint_compl
  have hlint := ProbabilityTheory.lintegral_betaPDF_eq_one (α := (a : ℝ) + 1) (β := (b : ℝ) + 1)
    (by positivity) (by positivity)
  have hEq : (∫⁻ x, ProbabilityTheory.betaPDF (a + 1) (b + 1) x) =
      ENNReal.ofReal (∫ x, ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ hpos)]
    rfl
  rw [hlint, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff zero_le_one (integral_nonneg hpos)] at hEq
  have hcompl_zero :
      ∫ x in (Ioc (0 : ℝ) 1)ᶜ, ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc.compl fun x hx ↦ hsupp x hx, integral_zero]
  rw [← integral_add_compl measurableSet_Ioc hint_all, hcompl_zero, add_zero,
    ← intervalIntegral.integral_of_le zero_le_one] at hEq
  exact hEq.symm

/-! ### Asymptotic Binomial Scaling and Lemma 1 (`Eq. (18)`) -/

private theorem tendsto_nat_sub_div_atTop (k : ℕ) {u : ℕ → ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hu : Tendsto (fun N : ℕ ↦ (u N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ ((u N - k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 lam) := by
  have hk0 : Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun N : ℕ ↦ max ((u N : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)) 0)
      atTop (𝓝 (max (lam - 0) 0)) :=
    (hu.sub hk0).max tendsto_const_nhds
  rw [sub_zero, max_eq_left hlam] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hcast : ((u N - k : ℕ) : ℝ) = max ((u N : ℝ) - (k : ℝ)) 0 := by
    by_cases hku : k ≤ u N
    · rw [Nat.cast_sub hku, max_eq_left]
      have : (k : ℝ) ≤ (u N : ℝ) := Nat.cast_le.mpr hku
      linarith
    · push Not at hku
      rw [Nat.sub_eq_zero_of_le hku.le, Nat.cast_zero, max_eq_right]
      have : (u N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hku
      linarith
  rw [hcast, ← sub_div, ← max_div_div_right hNpos, zero_div]

/-- Asymptotic scaling of binomial coefficients: for fixed `k : ℕ`,
`\binom{u_N}{k} / N^k \to \lambda^k / k!` whenever `u_N / N \to \lambda \ge 0`. -/
theorem tendsto_choose_div_pow (k : ℕ) {u : ℕ → ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hu : Tendsto (fun N : ℕ ↦ (u N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ ((Nat.choose (u N) k : ℝ) / (N : ℝ) ^ k))
      atTop (𝓝 (lam ^ k / (k.factorial : ℝ))) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep := (ih.mul (tendsto_nat_sub_div_atTop k hlam hu)).div_const ((k + 1 : ℕ) : ℝ)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hlim : (lam ^ k / (k.factorial : ℝ)) * lam / ((k + 1 : ℕ) : ℝ) =
        lam ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp [hk1, hfac]
    rw [hlim] at hstep
    refine hstep.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hchoose : (Nat.choose (u N) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose (u N) k : ℝ) * ((u N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (u N) k
    rw [pow_succ]
    calc ((Nat.choose (u N) k : ℝ) / (N : ℝ) ^ k) * (((u N - k : ℕ) : ℝ) / (N : ℝ)) /
            ((k + 1 : ℕ) : ℝ)
        = ((Nat.choose (u N) k : ℝ) * ((u N - k : ℕ) : ℝ)) /
            (((N : ℝ) ^ k * (N : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by ring
      _ = ((Nat.choose (u N) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) /
            (((N : ℝ) ^ k * (N : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by rw [hchoose]
      _ = (Nat.choose (u N) (k + 1) : ℝ) / ((N : ℝ) ^ k * (N : ℝ)) := by
            rw [mul_div_mul_right _ _ hk1]

private theorem tendsto_scaled_AQ_prod {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {l : ℕ → ℕ} (hl : ∀ᶠ N in atTop, 1 ≤ l N ∧ l N < N)
    (hlim : Tendsto (fun N : ℕ ↦ (l N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ ((d.factorial : ℝ) / (N : ℝ) ^ (d - 1)) * (AQ N (l N) d : ℝ))
      atTop (𝓝 ((d.factorial : ℝ) *
        ((lam ^ ((d - 1) / 2) / (((d - 1) / 2).factorial : ℝ)) *
          ((1 - lam) ^ (d / 2) / ((d / 2).factorial : ℝ))))) := by
  have hu1 : Tendsto (fun N : ℕ ↦ ((l N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 lam) :=
    tendsto_nat_sub_div_atTop 1 hlam.1 hlim
  have hu2 : Tendsto (fun N : ℕ ↦ ((N - l N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 - lam)) := by
    refine (tendsto_const_nhds.sub hlim).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hl] with N _ ⟨_, hNlt⟩
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hNlt.le, sub_div, div_self hN0]
  have h1 : Tendsto (fun N : ℕ ↦
      ((Nat.choose (l N - (if Even d then 1 else 0)) ((d - 1) / 2) : ℝ) /
        (N : ℝ) ^ ((d - 1) / 2)))
      atTop (𝓝 (lam ^ ((d - 1) / 2) / (((d - 1) / 2).factorial : ℝ))) := by
    by_cases heven : Even d
    · simp only [heven, ↓reduceIte]
      exact tendsto_choose_div_pow ((d - 1) / 2) hlam.1 hu1
    · simp only [heven, ↓reduceIte, Nat.sub_zero]
      exact tendsto_choose_div_pow ((d - 1) / 2) hlam.1 hlim
  have h2 : Tendsto (fun N : ℕ ↦
      ((Nat.choose (N - l N - (if Even d then 0 else 1)) (d / 2) : ℝ) / (N : ℝ) ^ (d / 2)))
      atTop (𝓝 ((1 - lam) ^ (d / 2) / ((d / 2).factorial : ℝ))) := by
    by_cases heven : Even d
    · simp only [heven, ↓reduceIte, Nat.sub_zero]
      exact tendsto_choose_div_pow (d / 2) (by linarith [hlam.2]) hu2
    · simp only [heven, ↓reduceIte]
      have hu3 : Tendsto (fun N : ℕ ↦ ((N - l N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 - lam)) :=
        tendsto_nat_sub_div_atTop 1 (by linarith [hlam.2]) hu2
      exact tendsto_choose_div_pow (d / 2) (by linarith [hlam.2]) hu3
  have hprod := tendsto_const_nhds (x := (d.factorial : ℝ)).mul (h1.mul h2)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop d, hl] with N hN ⟨hl1, hlt⟩
  have hpow : (N : ℝ) ^ (d - 1) = (N : ℝ) ^ ((d - 1) / 2) * (N : ℝ) ^ (d / 2) := by
    rw [← pow_add]
    congr 1
    omega
  by_cases heven : Even d
  · have hl0 : l N ≠ 0 := by omega
    simp only [heven, ↓reduceIte, Nat.sub_zero]
    rw [AQ_eq_choose_even hd hN hlt heven, ite_eq_right_iff.mpr (fun h ↦ absurd h hl0),
      Nat.cast_mul, hpow]
    ring
  · have hodd : Odd d := Nat.not_even_iff_odd.mp heven
    simp only [heven, ↓reduceIte, Nat.sub_zero]
    rw [AQ_eq_choose_odd hd hN hlt hodd, Nat.cast_mul, hpow]
    ring

private theorem prod_eq_beta_inv {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (d.factorial : ℝ) * ((x ^ ((d - 1) / 2) / (((d - 1) / 2).factorial : ℝ)) *
        ((1 - x) ^ (d / 2) / ((d / 2).factorial : ℝ))) =
      if Even d then
        (1 / ProbabilityTheory.beta (d / 2) (d / 2 + 1)) * x ^ (d / 2 - 1) * (1 - x) ^ (d / 2)
      else
        (1 / ProbabilityTheory.beta ((d + 1) / 2) ((d + 1) / 2)) *
          x ^ (d / 2) * (1 - x) ^ (d / 2) := by
  by_cases heven : Even d
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd heven hne)]
    have hsub : (d - 1) / 2 = d / 2 - 1 := by obtain ⟨m, rfl⟩ := heven; omega
    have hfac_ne : (((d / 2 - 1).factorial * (d / 2).factorial : ℝ)) ≠ 0 := by positivity
    rw [hsub, beta_even_d hd heven]; field_simp [hfac_ne]
  · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne heven)]
    have hodd : Odd d := Nat.not_even_iff_odd.mp heven
    have hsub : (d - 1) / 2 = d / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
    have hfac_ne : (((d / 2).factorial * (d / 2).factorial : ℝ)) ≠ 0 := by positivity
    rw [hsub, beta_odd_d hodd]; field_simp [hfac_ne]

private theorem prod_eq_betaPDFReal {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (d.factorial : ℝ) * ((x ^ ((d - 1) / 2) / (((d - 1) / 2).factorial : ℝ)) *
        ((1 - x) ^ (d / 2) / ((d / 2).factorial : ℝ))) =
      if Even d then ProbabilityTheory.betaPDFReal (d / 2) (d / 2 + 1) x
      else ProbabilityTheory.betaPDFReal ((d + 1) / 2) ((d + 1) / 2) x := by
  by_cases heven : Even d
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd heven hne),
      betaPDFReal_even_half_of_mem_Ioo hd heven hx]
    have hsub : (d - 1) / 2 = d / 2 - 1 := by obtain ⟨m, rfl⟩ := heven; omega
    have hfac_ne : (((d / 2 - 1).factorial * (d / 2).factorial : ℝ)) ≠ 0 := by positivity
    rw [hsub]; field_simp [hfac_ne]
  · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne heven)]
    have hodd : Odd d := Nat.not_even_iff_odd.mp heven
    rw [betaPDFReal_odd_half_of_mem_Ioo hodd hx]
    have hsub : (d - 1) / 2 = d / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
    have hfac_ne : (((d / 2).factorial * (d / 2).factorial : ℝ)) ≠ 0 := by positivity
    rw [hsub]; field_simp [hfac_ne]

/-- Lemma 1 (`Eq. (18)`, `main.tex:754–772`) on the full closed interval `\lambda \in [0, 1]`:
for `1 ≤ d`, `\lambda \in [0, 1]`, and eventually `1 ≤ l_N < N` with `l_N / N \to \lambda`,
`(d! / N^{d - 1}) AQ_N(l_N, d)` converges to
`(1 / B(d/2, d/2 + 1)) \lambda^{d/2 - 1} (1 - \lambda)^{d/2}` when `d` is even and
`(1 / B((d + 1)/2, (d + 1)/2)) \lambda^{(d - 1)/2} (1 - \lambda)^{(d - 1)/2}` when `d` is odd. -/
theorem tendsto_scaled_AQ_Icc {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {l : ℕ → ℕ} (hl : ∀ᶠ N in atTop, 1 ≤ l N ∧ l N < N)
    (hlim : Tendsto (fun N : ℕ ↦ (l N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ ((d.factorial : ℝ) / (N : ℝ) ^ (d - 1)) * (AQ N (l N) d : ℝ))
      atTop (𝓝 (if Even d then
        (1 / ProbabilityTheory.beta (d / 2) (d / 2 + 1)) * lam ^ (d / 2 - 1) * (1 - lam) ^ (d / 2)
      else
        (1 / ProbabilityTheory.beta ((d + 1) / 2) ((d + 1) / 2)) *
          lam ^ (d / 2) * (1 - lam) ^ (d / 2))) := by
  rw [← prod_eq_beta_inv hd lam]
  exact tendsto_scaled_AQ_prod hd hlam hl hlim

/-- Lemma 1 (`Eq. (18)`, `main.tex:754–772`): for `1 ≤ d`, `\lambda \in (0, 1)`, and eventually
`1 ≤ l_N < N` with `l_N / N \to \lambda`, the scaled count `(d! / N^{d - 1}) AQ_N(l_N, d)` converges
to the Beta probability density `p_\beta(\lambda; d/2, d/2 + 1)` if `d` is even and
`p_\beta(\lambda; (d + 1)/2, (d + 1)/2)` if `d` is odd. -/
theorem tendsto_scaled_AQ {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {l : ℕ → ℕ} (hl : ∀ᶠ N in atTop, 1 ≤ l N ∧ l N < N)
    (hlim : Tendsto (fun N : ℕ ↦ (l N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ ((d.factorial : ℝ) / (N : ℝ) ^ (d - 1)) * (AQ N (l N) d : ℝ))
      atTop (𝓝 (if Even d then ProbabilityTheory.betaPDFReal (d / 2) (d / 2 + 1) lam
        else ProbabilityTheory.betaPDFReal ((d + 1) / 2) ((d + 1) / 2) lam)) := by
  rw [← prod_eq_betaPDFReal hd hlam]
  exact tendsto_scaled_AQ_prod hd (Ioo_subset_Icc_self hlam) hl hlim

/-! ### Discrete Beta Distribution and Theorem 2 (`main.tex:237–264`) -/

/-- Unnormalized weight of the discrete Beta distribution `\mathrm{Beta}_N(a, b)` at `l/N`. -/
noncomputable def discreteBetaUnnorm (N a b l : ℕ) : ℝ :=
  (((a + b + 1).factorial : ℝ) / (N : ℝ) ^ (a + b)) *
    (if l = 0 then 0 else ((l - 1).choose a : ℝ)) * ((N - l).choose b : ℝ)

/-- Normalizing factor `c(N)` of `\mathrm{Beta}_N(a, b)` with respect to the step size `1/N`. -/
noncomputable def discreteBetaNormFactor (N a b : ℕ) : ℝ :=
  ((1 / (N : ℝ)) * ∑ l ∈ Finset.range N, discreteBetaUnnorm N a b l)⁻¹

/-- Probability mass function `P_N(l/N; a, b)` of the discrete Beta distribution
`\mathrm{Beta}_N(a, b)`. -/
noncomputable def discreteBetaPMF (N a b l : ℕ) : ℝ :=
  discreteBetaNormFactor N a b * discreteBetaUnnorm N a b l

@[simp]
theorem discreteBetaPMF_zero_index (N a b : ℕ) : discreteBetaPMF N a b 0 = 0 := by
  simp [discreteBetaPMF, discreteBetaUnnorm]

private theorem sum_Icc_choose_mul_choose (N a b : ℕ) :
    ∑ l ∈ Finset.Icc 1 N, (l - 1).choose a * (N - l).choose b = N.choose (a + b + 1) := by
  induction N generalizing b with
  | zero =>
    simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : N + 1 ∉ Finset.Icc 1 N := by
      simp
    rw [hIcc, Finset.sum_insert hnotMem, Nat.add_sub_cancel, Nat.sub_self]
    cases b with
    | zero =>
      have hih := ih 0
      simp only [Nat.choose_zero_right, mul_one] at hih ⊢
      rw [hih, add_zero, Nat.choose_succ_succ, add_comm]
    | succ b =>
      simp only [Nat.choose_zero_succ, mul_zero, zero_add]
      have hterm : ∀ l ∈ Finset.Icc 1 N,
          (l - 1).choose a * (N + 1 - l).choose (b + 1) =
            (l - 1).choose a * (N - l).choose (b + 1) +
              (l - 1).choose a * (N - l).choose b := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        have hnl : N + 1 - l = (N - l) + 1 := by omega
        rw [hnl, Nat.choose_succ_succ, mul_add, Nat.succ_eq_add_one]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih (b + 1), ih b]
      have hidx : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [hidx, Nat.choose_succ_succ, Nat.succ_eq_add_one, add_comm]

private theorem discreteBetaRiemannSum_eq {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    (1 / (N : ℝ)) * ∑ l ∈ Finset.range N, discreteBetaUnnorm N a b l =
      (((a + b + 1).factorial : ℝ) * (N.choose (a + b + 1) : ℝ)) / (N : ℝ) ^ (a + b + 1) -
        if b = 0 then (((a + 1).factorial : ℝ) * ((N - 1).choose a : ℝ)) / (N : ℝ) ^ (a + 1)
        else 0 := by
  have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (N - 1) := by simp
  have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hNnot : N ∉ Finset.Icc 1 (N - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum_nat : ∑ l ∈ Finset.Icc 1 (N - 1), (l - 1).choose a * (N - l).choose b =
      N.choose (a + b + 1) - (N - 1).choose a * (0 : ℕ).choose b := by
    have hfull := sum_Icc_choose_mul_choose N a b
    rw [hIcc, Finset.sum_insert hNnot, Nat.sub_self] at hfull
    omega
  have hcast_sum : ((∑ l ∈ Finset.Icc 1 (N - 1), (l - 1).choose a * (N - l).choose b : ℕ) : ℝ) =
      (N.choose (a + b + 1) : ℝ) - ((N - 1).choose a : ℝ) * ((0 : ℕ).choose b : ℝ) := by
    have hle : (N - 1).choose a * (0 : ℕ).choose b ≤ N.choose (a + b + 1) := by
      have hfull := sum_Icc_choose_mul_choose N a b
      rw [hIcc, Finset.sum_insert hNnot, Nat.sub_self] at hfull
      omega
    rw [hsum_nat, Nat.cast_sub hle, Nat.cast_mul]
  rw [hrange, Finset.sum_insert h0not]
  simp only [discreteBetaUnnorm, ↓reduceIte, mul_zero, zero_mul, zero_add]
  have hcongr : ∑ l ∈ Finset.Icc 1 (N - 1),
      (((a + b + 1).factorial : ℝ) / (N : ℝ) ^ (a + b)) *
        (if l = 0 then 0 else ((l - 1).choose a : ℝ)) * ((N - l).choose b : ℝ) =
      (((a + b + 1).factorial : ℝ) / (N : ℝ) ^ (a + b)) *
        ((∑ l ∈ Finset.Icc 1 (N - 1), (l - 1).choose a * (N - l).choose b : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_assoc]
  rw [hcongr, hcast_sum, pow_succ]
  cases b with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, ↓reduceIte]
    ring
  | succ b =>
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sub_zero, Nat.succ_ne_zero,
      ↓reduceIte]
    ring

private theorem factorial_mul_choose_div_pow_bounds {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 ≤ 1 - ((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k ∧
      1 - ((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k ≤ ((k ^ 2 : ℕ) : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hchoose : (N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have hrec : (((k + 1).factorial : ℝ) * (N.choose (k + 1) : ℝ)) / (N : ℝ) ^ (k + 1) =
        (((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) *
          (((N - k : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      calc ((k + 1 : ℝ) * (k.factorial : ℝ) * (N.choose (k + 1) : ℝ)) /
              ((N : ℝ) ^ k * (N : ℝ))
          = ((k.factorial : ℝ) * ((N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))) /
              ((N : ℝ) ^ k * (N : ℝ)) := by push_cast; ring
        _ = ((k.factorial : ℝ) * ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ))) /
              ((N : ℝ) ^ k * (N : ℝ)) := by rw [hchoose]
        _ = (((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) *
              (((N - k : ℕ) : ℝ) / (N : ℝ)) := by ring
    have hfac_nonneg : 0 ≤ ((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k := by positivity
    have hfac_le_one : ((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k ≤ 1 := by
      linarith [ih.1]
    have hsub_le_one : ((N - k : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact Nat.cast_le.mpr (Nat.sub_le N k)
    have hsub_nonneg : 0 ≤ ((N - k : ℕ) : ℝ) / (N : ℝ) := by positivity
    have hone_sub_le : 1 - ((N - k : ℕ) : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) := by
      by_cases hkN : k ≤ N
      · rw [Nat.cast_sub hkN, sub_div, div_self hNpos.ne']
        ring_nf
        exact le_rfl
      · push Not at hkN
        rw [Nat.sub_eq_zero_of_le hkN.le, Nat.cast_zero, zero_div, sub_zero, le_div_iff₀ hNpos,
          one_mul]
        exact (Nat.cast_lt.mpr hkN).le
    rw [hrec]
    refine ⟨?_, ?_⟩
    · nlinarith
    · have hsq : ((k ^ 2 : ℕ) : ℝ) + (k : ℝ) ≤ (((k + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdecomp : 1 - (((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) *
          (((N - k : ℕ) : ℝ) / (N : ℝ)) =
          (1 - ((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) +
            (((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) *
              (1 - ((N - k : ℕ) : ℝ) / (N : ℝ)) := by ring
      rw [hdecomp]
      have h2 : (((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) *
          (1 - ((N - k : ℕ) : ℝ) / (N : ℝ)) ≤ 1 * ((k : ℝ) / (N : ℝ)) := by
        refine mul_le_mul hfac_le_one hone_sub_le ?_ zero_le_one
        linarith
      calc (1 - ((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) +
              (((k.factorial : ℝ) * (N.choose k : ℝ)) / (N : ℝ) ^ k) *
                (1 - ((N - k : ℕ) : ℝ) / (N : ℝ))
          ≤ ((k ^ 2 : ℕ) : ℝ) / (N : ℝ) + (k : ℝ) / (N : ℝ) := by linarith [ih.2]
        _ = (((k ^ 2 : ℕ) : ℝ) + (k : ℝ)) / (N : ℝ) := by rw [add_div]
        _ ≤ (((k + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right hsq hNpos.le

private theorem discreteBetaRiemannSum_sub_one_abs_le {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    |(1 / (N : ℝ)) * ∑ l ∈ Finset.range N, discreteBetaUnnorm N a b l - 1| ≤
      ((((a + b + 1) ^ 2 + (a + 1) : ℕ) : ℝ)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [discreteBetaRiemannSum_eq hN a b]
  have h1 := factorial_mul_choose_div_pow_bounds hN (a + b + 1)
  have hbdry : 0 ≤ (if b = 0 then
      (((a + 1).factorial : ℝ) * ((N - 1).choose a : ℝ)) / (N : ℝ) ^ (a + 1) else 0) ∧
      (if b = 0 then
      (((a + 1).factorial : ℝ) * ((N - 1).choose a : ℝ)) / (N : ℝ) ^ (a + 1) else 0) ≤
      ((a + 1 : ℕ) : ℝ) / (N : ℝ) := by
    split_ifs with hb
    · refine ⟨by positivity, ?_⟩
      have h_prev : ((a.factorial : ℝ) * ((N - 1).choose a : ℝ)) / (N : ℝ) ^ a ≤ 1 := by
        have h_le : ((N - 1).choose a : ℝ) ≤ (N.choose a : ℝ) :=
          Nat.cast_le.mpr (Nat.choose_le_choose a (Nat.sub_le N 1))
        calc ((a.factorial : ℝ) * ((N - 1).choose a : ℝ)) / (N : ℝ) ^ a
            ≤ ((a.factorial : ℝ) * (N.choose a : ℝ)) / (N : ℝ) ^ a := by
              gcongr
          _ ≤ 1 := by linarith [(factorial_mul_choose_div_pow_bounds hN a).1]
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      calc ((a + 1 : ℝ) * (a.factorial : ℝ) * ((N - 1).choose a : ℝ)) /
              ((N : ℝ) ^ a * (N : ℝ))
          = (((a.factorial : ℝ) * ((N - 1).choose a : ℝ)) / (N : ℝ) ^ a) *
              ((a + 1 : ℝ) / (N : ℝ)) := by ring
        _ ≤ 1 * ((a + 1 : ℝ) / (N : ℝ)) := by gcongr
        _ = ((a + 1 : ℝ) / (N : ℝ)) := by ring
    · exact ⟨le_rfl, by positivity⟩
  rw [abs_le]
  have hsum_cast : ((((a + b + 1) ^ 2 + (a + 1) : ℕ) : ℝ)) / (N : ℝ) =
      (((a + b + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) + ((a + 1 : ℕ) : ℝ) / (N : ℝ) := by
    push_cast
    ring
  rw [hsum_cast]
  constructor <;> linarith [h1.1, h1.2, hbdry.1, hbdry.2]

/-- The Riemann sum `(1 / N) * ∑_{l=0}^{N-1} discreteBetaUnnorm N a b l` converges to
`∫ x in 0..1, betaPDFReal (a + 1) (b + 1) x = 1`. -/
theorem tendsto_discreteBetaRiemannSum (a b : ℕ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ l ∈ Finset.range N, discreteBetaUnnorm N a b l)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, ProbabilityTheory.betaPDFReal (a + 1) (b + 1) x)) := by
  rw [integral_betaPDFReal_nat_add_one a b, Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := (((a + b + 1) ^ 2 + (a + 1) : ℕ) : ℝ) + 1
  have hC : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_gt : C / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  rw [Real.dist_eq]
  have hb := discreteBetaRiemannSum_sub_one_abs_le hN1 a b
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlt : ((((a + b + 1) ^ 2 + (a + 1) : ℕ) : ℝ)) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    have h1 : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    dsimp only [C] at h1
    linarith
  exact lt_of_le_of_lt hb hlt

/-- Theorem 2 (`main.tex:259–262`, normalization rate): `c(N) - 1 = O(1 / N)` as `N → ∞`. -/
theorem discreteBetaNormFactor_isBigO (a b : ℕ) :
    (fun N : ℕ ↦ discreteBetaNormFactor N a b - 1) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  let K : ℝ := (((a + b + 1) ^ 2 + (a + 1) : ℕ) : ℝ)
  refine ⟨2 * K, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * K)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt : 2 * K < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  set S : ℝ := (1 / (N : ℝ)) * ∑ l ∈ Finset.range N, discreteBetaUnnorm N a b l
  have hS_abs : |S - 1| ≤ K / (N : ℝ) := discreteBetaRiemannSum_sub_one_abs_le hN1 a b
  have hK_div : K / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hS_ge : (1 / 2 : ℝ) ≤ S := by
    have := (abs_le.mp hS_abs).1
    linarith
  have hS_pos : 0 < S := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / (N : ℝ))]
  have hdiff : discreteBetaNormFactor N a b - 1 = (1 - S) / S := by
    rw [discreteBetaNormFactor]
    change S⁻¹ - 1 = (1 - S) / S
    field_simp [hS_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hS_pos, abs_sub_comm]
  calc |S - 1| / S ≤ (K / (N : ℝ)) / (1 / 2) :=
        div_le_div₀ (by positivity) hS_abs (by norm_num) hS_ge
    _ = 2 * K * ((1 : ℝ) / (N : ℝ)) := by ring

/-- The discrete Beta normalizing factor `c(N)` converges to `1` as `N → ∞`. -/
theorem tendsto_discreteBetaNormFactor (a b : ℕ) :
    Tendsto (fun N : ℕ ↦ discreteBetaNormFactor N a b) atTop (𝓝 1) := by
  have hsum := tendsto_discreteBetaRiemannSum a b
  rw [integral_betaPDFReal_nat_add_one a b] at hsum
  simpa [discreteBetaNormFactor] using hsum.inv₀ one_ne_zero

/-- Theorem 2 (`main.tex:253–258`, PMF limit on `[0, 1]`): for eventually `1 ≤ l_N < N` with
`l_N / N → \lambda \in [0, 1]`, `P_N(l_N / N; a, b)` converges to `p_\beta(\lambda; a + 1, b + 1)`
on `(0, 1)` and to its continuous boundary limits `(b + 1) \delta_{a, 0}` at `\lambda = 0` and
`(a + 1) \delta_{b, 0}` at `\lambda = 1`. -/
theorem tendsto_discreteBetaPMF (a b : ℕ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {l : ℕ → ℕ} (hl : ∀ᶠ N in atTop, 1 ≤ l N ∧ l N < N)
    (hlim : Tendsto (fun N : ℕ ↦ (l N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ discreteBetaPMF N a b (l N)) atTop
      (𝓝 (if lam = 0 then (if a = 0 then (b + 1 : ℝ) else 0)
        else if lam = 1 then (if b = 0 then (a + 1 : ℝ) else 0)
        else ProbabilityTheory.betaPDFReal (a + 1) (b + 1) lam)) := by
  have hu1 : Tendsto (fun N : ℕ ↦ ((l N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 lam) :=
    tendsto_nat_sub_div_atTop 1 hlam.1 hlim
  have hu2 : Tendsto (fun N : ℕ ↦ ((N - l N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 - lam)) := by
    refine (tendsto_const_nhds.sub hlim).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hl] with N hN ⟨_, hlt⟩
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hlt.le, sub_div, div_self hN0]
  have h1 := tendsto_choose_div_pow a hlam.1 hu1
  have h2 := tendsto_choose_div_pow b (by linarith [hlam.2]) hu2
  have hunnorm : Tendsto (fun N : ℕ ↦ discreteBetaUnnorm N a b (l N)) atTop
      (𝓝 (((a + b + 1).factorial : ℝ) *
        ((lam ^ a / (a.factorial : ℝ)) * ((1 - lam) ^ b / (b.factorial : ℝ))))) := by
    refine (tendsto_const_nhds (x := ((a + b + 1).factorial : ℝ)).mul (h1.mul h2)).congr' ?_
    filter_upwards [hl] with N ⟨h1, _⟩
    rw [discreteBetaUnnorm, ite_eq_right_iff.mpr (fun h ↦ by omega), pow_add]
    ring
  have hpmf := (tendsto_discreteBetaNormFactor a b).mul hunnorm
  rw [one_mul] at hpmf
  have htarget : ((a + b + 1).factorial : ℝ) *
      ((lam ^ a / (a.factorial : ℝ)) * ((1 - lam) ^ b / (b.factorial : ℝ))) =
      if lam = 0 then (if a = 0 then (b + 1 : ℝ) else 0)
      else if lam = 1 then (if b = 0 then (a + 1 : ℝ) else 0)
      else ProbabilityTheory.betaPDFReal (a + 1) (b + 1) lam := by
    by_cases h0 : lam = 0
    · subst h0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      cases a with
      | zero =>
        simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_zero,
          one_pow, one_mul, zero_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
        have hb0 : (b.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hb0]
      | succ a =>
        simp [zero_pow (Nat.succ_ne_zero a)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      by_cases h1eq : lam = 1
      · subst h1eq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        cases b with
        | zero =>
          simp only [↓reduceIte, one_pow, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
            pow_zero, mul_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
          have ha0 : (a.factorial : ℝ) ≠ 0 := by positivity
          field_simp [ha0]
        | succ b =>
          simp [zero_pow (Nat.succ_ne_zero b)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1eq)]
        have hIoo : lam ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hlam.1 (Ne.symm h0), lt_of_le_of_ne hlam.2 h1eq⟩
        rw [betaPDFReal_nat_add_one_of_mem_Ioo a b hIoo]
        ring
  rw [htarget] at hpmf
  exact hpmf

/-- Specialization of Theorem 2 to interior points `\lambda \in (0, 1)`. -/
theorem tendsto_discreteBetaPMF_Ioo (a b : ℕ) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {l : ℕ → ℕ} (hl : ∀ᶠ N in atTop, 1 ≤ l N ∧ l N < N)
    (hlim : Tendsto (fun N : ℕ ↦ (l N : ℝ) / (N : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ discreteBetaPMF N a b (l N)) atTop
      (𝓝 (ProbabilityTheory.betaPDFReal (a + 1) (b + 1) lam)) := by
  have h := tendsto_discreteBetaPMF a b (Ioo_subset_Icc_self hlam) hl hlim
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hlam.1.ne'),
    ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hlam.2.ne)] at h
  exact h

/-! ### Unimodular Increment Coordinates and Theorem 1 (`Eq. (2)`) -/

/-- The `p`-dimensional standard simplex `{w ∈ ℝ^p | ∀ i, 0 ≤ w_i ∧ ∑ i, w_i ≤ r}` of side `r`. -/
def standardSimplex (p : ℕ) (r : ℝ) : Set (Fin p → ℝ) :=
  {w | (∀ i : Fin p, 0 ≤ w i) ∧ ∑ i : Fin p, w i ≤ r}

theorem isClosed_standardSimplex (p : ℕ) (r : ℝ) : IsClosed (standardSimplex p r) := by
  have heq : standardSimplex p r =
      (⋂ i : Fin p, {w : Fin p → ℝ | 0 ≤ w i}) ∩ {w : Fin p → ℝ | ∑ i : Fin p, w i ≤ r} := by
    ext w
    simp [standardSimplex]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem measurableSet_standardSimplex (p : ℕ) (r : ℝ) : MeasurableSet (standardSimplex p r) :=
  (isClosed_standardSimplex p r).measurableSet

private theorem mem_standardSimplex_succ_iff {p : ℕ} {r : ℝ} {w : Fin (p + 1) → ℝ} :
    w ∈ standardSimplex (p + 1) r ↔
      w 0 ∈ Icc (0 : ℝ) r ∧ Fin.tail w ∈ standardSimplex p (r - w 0) := by
  simp only [standardSimplex, mem_ofPred_eq, mem_Icc, Fin.forall_fin_succ, Fin.sum_univ_succ,
    Fin.tail]
  constructor
  · rintro ⟨⟨h0, htail⟩, hsum⟩
    refine ⟨⟨h0, ?_⟩, htail, ?_⟩
    · have hsum_nonneg : 0 ≤ ∑ i : Fin p, w i.succ := Finset.sum_nonneg fun i _ ↦ htail i
      linarith
    · linarith
  · rintro ⟨⟨h0, h0r⟩, htail, hsum⟩
    exact ⟨⟨h0, htail⟩, by linarith⟩

/-- Lebesgue measure of the `p`-dimensional standard simplex of side `r ≥ 0`. -/
theorem volume_standardSimplex (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (standardSimplex p r) = ENNReal.ofReal (r ^ p / (p.factorial : ℝ)) := by
  induction p generalizing r with
  | zero =>
    have huniv : standardSimplex 0 r = univ := by
      ext w
      simp [standardSimplex, hr]
    have hvol : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
      have hpi : (univ : Set (Fin 0 → ℝ)) = univ.pi (fun _ ↦ univ) := by ext; simp
      rw [hpi]
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) (univ.pi fun _ ↦ univ) = 1
      rw [Measure.pi_pi]
      simp
    simp [huniv, hvol]
  | succ p ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin p → ℝ)) :=
      {q | q.1 ∈ Icc (0 : ℝ) r ∧ q.2 ∈ standardSimplex p (r - q.1)}
    have hS : MeasurableSet S := by
      have hsub : S = (Icc (0 : ℝ) r ×ˢ univ) ∩
          (⋂ i : Fin p, {q : ℝ × (Fin p → ℝ) | 0 ≤ q.2 i}) ∩
          {q : ℝ × (Fin p → ℝ) | ∑ i : Fin p, q.2 i ≤ r - q.1} := by
        ext q
        simp only [S, standardSimplex, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ,
          and_true, mem_iInter]
        tauto
      rw [hsub]
      refine ((measurableSet_Icc.prod MeasurableSet.univ).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
          (measurable_snd.eval))).inter ?_
      exact measurableSet_le
        (Finset.measurable_sum _ fun i _ ↦ measurable_snd.eval)
        (measurable_const.sub measurable_fst)
    have hpre : e ⁻¹' S = standardSimplex (p + 1) r := by
      ext w
      simp only [mem_preimage, e, MeasurableEquiv.piFinSuccAbove_apply, S, mem_ofPred_eq]
      exact mem_standardSimplex_succ_iff.symm
    rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply hS]
    have hsec : ∀ t₀ : ℝ, volume (Prod.mk t₀ ⁻¹' S) =
        (Icc (0 : ℝ) r).indicator
          (fun s ↦ ENNReal.ofReal ((r - s) ^ p / (p.factorial : ℝ))) t₀ := by
      intro t₀
      by_cases ht₀ : t₀ ∈ Icc (0 : ℝ) r
      · have hmk : Prod.mk t₀ ⁻¹' S = standardSimplex p (r - t₀) := by
          ext w
          simp only [mem_preimage, S, mem_ofPred_eq, ht₀, true_and]
        rw [hmk, indicator_of_mem ht₀, ih (sub_nonneg.mpr ht₀.2)]
      · have hmk : Prod.mk t₀ ⁻¹' S = ∅ := by
          ext w
          simp only [mem_preimage, S, mem_ofPred_eq, ht₀, false_and, mem_empty_iff_false]
        rw [hmk, indicator_of_notMem ht₀, measure_empty]
    simp_rw [hsec]
    have hIcc_eq : Icc (0 : ℝ) r = insert 0 (Ioc 0 r) := by
      ext a
      simp only [mem_Icc, mem_insert_iff, mem_Ioc]
      constructor
      · rintro ⟨ha0, har⟩
        rcases eq_or_lt_of_le ha0 with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨hpos, har⟩
      · rintro (rfl | ⟨hpos, har⟩)
        · exact ⟨le_rfl, hr⟩
        · exact ⟨hpos.le, har⟩
    rw [lintegral_indicator measurableSet_Icc, hIcc_eq, lintegral_insert (by simp)]
    have hint : ∫ t₀ in (0 : ℝ)..r, (r - t₀) ^ p / (p.factorial : ℝ) =
        r ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p / (p.factorial : ℝ)) r,
        sub_self, sub_zero, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero p), sub_zero, Nat.factorial_succ]
      push_cast
      field_simp
    have hnonneg : ∀ t₀ ∈ Ioc (0 : ℝ) r, 0 ≤ (r - t₀) ^ p / (p.factorial : ℝ) :=
      fun t₀ ht₀ ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr ht₀.2) p) (Nat.cast_nonneg _)
    have hint_on : IntegrableOn (fun t₀ : ℝ ↦ (r - t₀) ^ p / (p.factorial : ℝ)) (Ioc 0 r) volume :=
      (by fun_prop : Continuous fun t₀ : ℝ ↦ (r - t₀) ^ p / (p.factorial : ℝ)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg),
      ← intervalIntegral.integral_of_le hr, hint]
    simp

/-- Unimodular increment coordinates `z_0 = 1 - y_0`, `z_r = y_{r - 1} - y_r` (`r > 0`). -/
private def simplexDiffMap (m : ℕ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if h : i.1 = 0 then 1 - y i else y ⟨i.1 - 1, by omega⟩ - y i

private def subHead (m : ℕ) (c : ℝ) (z : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if i.1 = 0 then z i - c else z i

private theorem measurable_simplexDiffMap (m : ℕ) : Measurable (simplexDiffMap m) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [simplexDiffMap]
  split_ifs
  · exact measurable_const.sub (measurable_pi_apply i)
  · exact (measurable_pi_apply _).sub (measurable_pi_apply i)

private theorem simplexDiffMap_cons (m : ℕ) (y₀ : ℝ) (y' : Fin m → ℝ) :
    simplexDiffMap (m + 1) (Fin.cons y₀ y') =
      Fin.cons (1 - y₀) (subHead m (1 - y₀) (simplexDiffMap m y')) := by
  cases m with
  | zero =>
    ext i
    fin_cases i
    simp [simplexDiffMap]
  | succ m' =>
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [simplexDiffMap]
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [simplexDiffMap, subHead]
      · have hcs : Fin.cons (α := fun _ : Fin (m' + 2) ↦ ℝ) y₀ y' k.castSucc.succ = y' k.castSucc :=
          rfl
        simp only [simplexDiffMap, subHead, Fin.cons_succ, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, ↓reduceIte]
        exact congrArg (· - y' k.succ) hcs

private theorem measurePreserving_simplexDiffMap (m : ℕ) :
    MeasurePreserving (simplexDiffMap m) volume volume := by
  induction m with
  | zero =>
    have hid : simplexDiffMap 0 = id := by
      ext y i
      exact Fin.elim0 i
    rw [hid]
    exact MeasurePreserving.id volume
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let F : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) :=
      fun p ↦ (1 - p.1, subHead m (1 - p.1) (simplexDiffMap m p.2))
    have hF_meas : Measurable F :=
      (measurable_const.sub measurable_fst).prodMk
        (measurable_pi_iff.mpr fun i ↦ by
          dsimp only [subHead]
          split_ifs
          · exact ((measurable_simplexDiffMap m).comp measurable_snd).eval.sub
              (measurable_const.sub measurable_fst)
          · exact ((measurable_simplexDiffMap m).comp measurable_snd).eval)
    have hF_mp : MeasurePreserving F (volume.prod volume) (volume.prod volume) := by
      refine ⟨hF_meas, ?_⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hF_meas (hA.prod hB), Measure.prod_apply (hF_meas (hA.prod hB))]
      let preA : Set ℝ := (fun t : ℝ ↦ 1 - t) ⁻¹' A
      have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' (F ⁻¹' (A ×ˢ B))) =
          preA.indicator (fun _ ↦ volume B) x := by
        intro x
        by_cases hx : x ∈ preA
        · let v : Fin m → ℝ := fun i ↦ if i.1 = 0 then 1 - x else 0
          have hsub_eq : subHead m (1 - x) = fun z : Fin m → ℝ ↦ z - v := by
            ext z i
            simp only [subHead, Pi.sub_apply, v]
            split_ifs <;> ring
          have hpre : Prod.mk x ⁻¹' (F ⁻¹' (A ×ˢ B)) =
              ((fun z : Fin m → ℝ ↦ z - v) ∘ simplexDiffMap m) ⁻¹' B := by
            ext y'
            have hxA : 1 - x ∈ A := hx
            simp [F, hxA, hsub_eq]
          have htrans : MeasurePreserving (fun z : Fin m → ℝ ↦ z - v) volume volume :=
            measurePreserving_sub_right volume v
          rw [hpre, (htrans.comp ih).measure_preimage hB.nullMeasurableSet,
            indicator_of_mem hx]
        · have hpre : Prod.mk x ⁻¹' (F ⁻¹' (A ×ˢ B)) = ∅ := by
            ext y'
            have hxA : 1 - x ∉ A := hx
            simp [F, hxA]
          rw [hpre, measure_empty, indicator_of_notMem hx]
      simp_rw [hsec]
      have hpreA_meas : MeasurableSet preA := (measurable_const.sub measurable_id) hA
      have hsub1 : (fun t : ℝ ↦ 1 - t) = (fun t : ℝ ↦ (1 : ℝ) + t) ∘ Neg.neg := by
        ext t
        simp [sub_eq_add_neg]
      have hmp_sub1 : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
        rw [hsub1]
        exact (measurePreserving_add_left volume (1 : ℝ)).comp
          (Measure.measurePreserving_neg volume)
      have hpreA_vol : volume preA = volume A := hmp_sub1.measure_preimage hA.nullMeasurableSet
      rw [lintegral_indicator hpreA_meas, setLIntegral_const, hpreA_vol, mul_comm]
    have hcomp : simplexDiffMap (m + 1) = e.symm ∘ F ∘ e := by
      ext y j
      have hy : Fin.cons (e y).1 (e y).2 = y := by
        ext k
        by_cases hk : k.1 = 0
        · have hk0 : k = 0 := Fin.ext hk
          subst hk0
          simp [e]
        · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ hk (congrArg Fin.val h))
          rfl
      conv_lhs => rw [← hy]
      simp only [Function.comp_apply, simplexDiffMap_cons, F, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj
        subst hj0
        simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ hj (congrArg Fin.val h))
        simp
    rw [hcomp]
    exact he.symm.comp (hF_mp.comp he)

private theorem simplexDiffMap_sum_Iic {m : ℕ} (y : Fin m → ℝ) (r : Fin m) :
    ∑ i ∈ Finset.Iic r, simplexDiffMap m y i = 1 - y r := by
  obtain ⟨k, hk⟩ := r
  induction k with
  | zero =>
    have hIic : Finset.Iic (⟨0, hk⟩ : Fin m) = {⟨0, hk⟩} := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [hIic, Finset.sum_singleton]
    simp [simplexDiffMap]
  | succ k ih =>
    have hIic : Finset.Iic (⟨k + 1, hk⟩ : Fin m) =
        insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, by omega⟩) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hnot : (⟨k + 1, hk⟩ : Fin m) ∉ Finset.Iic ⟨k, by omega⟩ := by
      simp [Fin.le_def]
    rw [hIic, Finset.sum_insert hnot, ih (by omega)]
    simp only [simplexDiffMap, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    ring

private theorem simplexDiffMap_nonneg_iff {m : ℕ} (y : Fin m → ℝ) :
    (∀ i : Fin m, 0 ≤ simplexDiffMap m y i) ↔
      (∀ i : Fin m, y i ≤ 1) ∧ Antitone y := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsum : 0 ≤ ∑ r ∈ Finset.Iic i, simplexDiffMap m y r :=
        Finset.sum_nonneg fun r _ ↦ h r
      rw [simplexDiffMap_sum_Iic] at hsum
      linarith
    · have hsub : ∑ r ∈ Finset.Iic j, simplexDiffMap m y r -
          ∑ r ∈ Finset.Iic i, simplexDiffMap m y r = y i - y j := by
        rw [simplexDiffMap_sum_Iic, simplexDiffMap_sum_Iic]
        ring
      have hdiff_nonneg : 0 ≤ ∑ r ∈ Finset.Iic j, simplexDiffMap m y r -
          ∑ r ∈ Finset.Iic i, simplexDiffMap m y r := by
        rw [sub_nonneg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij)
          (fun r _ _ ↦ h r)
      linarith
  · rintro ⟨hle1, hant⟩ i
    have hi := i.isLt
    dsimp only [simplexDiffMap]
    split_ifs with h0
    · linarith [hle1 i]
    · have hij : (⟨i.1 - 1, by omega⟩ : Fin m) ≤ i := Fin.le_def.mpr (by dsimp; omega)
      linarith [hant hij]

private theorem altSumReal_sub_odd_diffSum :
    ∀ (m : ℕ) (y : Fin m → ℝ),
      altSumReal y - ∑ j : Fin (m / 2), simplexDiffMap m y ⟨2 * j.1 + 1, by omega⟩ =
        if h : Even m then 0
        else y ⟨m - 1, by
          have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h Even.zero)
          omega⟩
  | 0, y => by
    have h0 := altSumReal_nonneg_and_le le_rfl (by simp : y ∈ orderedSimplex 0 0)
    simp only [Even.zero, ↓reduceDIte]
    linarith
  | 1, y => by
    rw [altSumReal_succ]
    have h0 := altSumReal_nonneg_and_le le_rfl (by simp : Fin.tail y ∈ orderedSimplex 0 0)
    have hodd : ¬ Even (1 : ℕ) := by decide
    have hzero : (∑ j : Fin (1 / 2), simplexDiffMap 1 y ⟨2 * j.1 + 1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
    rw [hzero]
    simp only [hodd, ↓reduceDIte, Nat.sub_self, Fin.zero_eta]
    linarith
  | m + 2, y => by
    have ih := altSumReal_sub_odd_diffSum m (fun i : Fin m ↦ y ⟨i.1 + 2, by omega⟩)
    have hsplit : altSumReal y =
        y ⟨0, by omega⟩ - y ⟨1, by omega⟩ +
          altSumReal (fun i : Fin m ↦ y ⟨i.1 + 2, by omega⟩) := by
      rw [altSumReal_succ, altSumReal_succ]
      have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
      have h1 : (Fin.tail y) 0 = y ⟨1, by omega⟩ := rfl
      have htail : Fin.tail (Fin.tail y) = fun i : Fin m ↦ y ⟨i.1 + 2, by omega⟩ := by
        ext i
        exact congrArg y (Fin.ext (by simp))
      rw [h0, h1, htail]
      ring
    have hsum : (∑ j : Fin ((m + 2) / 2),
        simplexDiffMap (m + 2) y ⟨2 * j.1 + 1, by omega⟩) =
        (y ⟨0, by omega⟩ - y ⟨1, by omega⟩) +
          ∑ j : Fin (m / 2),
            simplexDiffMap m (fun i : Fin m ↦ y ⟨i.1 + 2, by omega⟩) ⟨2 * j.1 + 1, by omega⟩ := by
      have hcongr : ∑ j : Fin ((m + 2) / 2),
          simplexDiffMap (m + 2) y ⟨2 * j.1 + 1, by omega⟩ =
          ∑ j : Fin ((m / 2) + 1),
            simplexDiffMap (m + 2) y ⟨2 * j.1 + 1, by omega⟩ := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hcongr, Fin.sum_univ_succ]
      simp only [Fin.val_zero, mul_zero, zero_add, simplexDiffMap, ↓reduceDIte, Nat.sub_self,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      congr 1
    rw [hsplit, hsum]
    split_ifs at ih with h1
    · split_ifs with h2
      · linarith
      · exact absurd (h1.add (even_two_mul 1)) h2
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h1 Even.zero)
      split_ifs with h2
      · rcases h2 with ⟨k, hk⟩
        exact absurd ⟨k - 1, by omega⟩ h1
      · have hlast : (⟨m - 1 + 2, by omega⟩ : Fin (m + 2)) = ⟨m + 2 - 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hlast] at ih
        linarith

private theorem even_diffSum_add_odd_diffSum :
    ∀ (m : ℕ) (y : Fin m → ℝ),
      (∑ j : Fin ((m + 1) / 2), simplexDiffMap m y ⟨2 * j.1, by omega⟩) +
        (∑ j : Fin (m / 2), simplexDiffMap m y ⟨2 * j.1 + 1, by omega⟩) =
        ∑ i : Fin m, simplexDiffMap m y i
  | 0, y => by simp
  | 1, y => by simp
  | m + 2, y => by
    let y' : Fin m → ℝ := fun i ↦ y ⟨i.1 + 2, by omega⟩
    have ih := even_diffSum_add_odd_diffSum m y'
    have hcongr_e : ∑ j : Fin ((m + 2 + 1) / 2), simplexDiffMap (m + 2) y ⟨2 * j.1, by omega⟩ =
        ∑ j : Fin ((m + 1) / 2 + 1), simplexDiffMap (m + 2) y ⟨2 * j.1, by omega⟩ := by
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hcongr_o : ∑ j : Fin ((m + 2) / 2), simplexDiffMap (m + 2) y ⟨2 * j.1 + 1, by omega⟩ =
        ∑ j : Fin (m / 2 + 1), simplexDiffMap (m + 2) y ⟨2 * j.1 + 1, by omega⟩ := by
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcongr_e, hcongr_o, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hstep_o : ∀ j : Fin (m / 2),
        simplexDiffMap (m + 2) y ⟨2 * j.succ.1 + 1, by omega⟩ =
          simplexDiffMap m y' ⟨2 * j.1 + 1, by omega⟩ := by
      intro j
      have hj_lt := j.isLt
      have h1 : 2 * j.succ.1 + 1 ≠ 0 := by simp
      have h2 : 2 * j.1 + 1 ≠ 0 := by omega
      dsimp only [simplexDiffMap, y']
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        dite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hi1 : (⟨2 * j.succ.1 + 1 - 1, by omega⟩ : Fin (m + 2)) =
          ⟨(2 * j.1 + 1 - 1) + 2, by omega⟩ := by
        ext; simp; omega
      have hi2 : (⟨2 * j.succ.1 + 1, by omega⟩ : Fin (m + 2)) =
          ⟨2 * j.1 + 1 + 2, by omega⟩ := by
        ext; simp; omega
      rw [hi1, hi2]
    rw [Finset.sum_congr rfl fun j _ ↦ hstep_o j]
    have h0e : simplexDiffMap (m + 2) y ⟨2 * (0 : Fin ((m + 1) / 2 + 1)).1, by omega⟩ =
        1 - y ⟨0, by omega⟩ := by
      simp [simplexDiffMap]
    have h0o : simplexDiffMap (m + 2) y ⟨2 * (0 : Fin (m / 2 + 1)).1 + 1, by omega⟩ =
        y ⟨0, by omega⟩ - y ⟨1, by omega⟩ := by
      simp [simplexDiffMap]
    have h0r : simplexDiffMap (m + 2) y 0 = 1 - y ⟨0, by omega⟩ := by
      simp [simplexDiffMap]
    have h1r : simplexDiffMap (m + 2) y (Fin.succ 0) = y ⟨0, by omega⟩ - y ⟨1, by omega⟩ := by
      simp [simplexDiffMap]
    rw [h0e, h0o, h0r, h1r]
    cases m with
    | zero =>
      simp [y']
    | succ m' =>
      have hcongr_e' :
          ∑ j : Fin ((m' + 1 + 1) / 2), simplexDiffMap (m' + 1) y' ⟨2 * j.1, by omega⟩ =
          ∑ j : Fin (m' / 2 + 1), simplexDiffMap (m' + 1) y' ⟨2 * j.1, by omega⟩ := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have hcongr_el : ∑ j : Fin ((m' + 1 + 1) / 2),
          simplexDiffMap (m' + 1 + 2) y ⟨2 * j.succ.1, by omega⟩ =
          ∑ j : Fin (m' / 2 + 1),
          simplexDiffMap (m' + 1 + 2) y ⟨2 * j.succ.1, by omega⟩ := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hcongr_e', Fin.sum_univ_succ] at ih
      rw [hcongr_el, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hstep_e2 : ∀ j : Fin (m' / 2),
          simplexDiffMap (m' + 1 + 2) y ⟨2 * j.succ.succ.1, by omega⟩ =
            simplexDiffMap (m' + 1) y' ⟨2 * j.succ.1, by omega⟩ := by
        intro j
        have hj_lt := j.isLt
        have h1 : 2 * j.succ.succ.1 ≠ 0 := by simp
        have h2 : 2 * j.succ.1 ≠ 0 := by simp
        dsimp only [simplexDiffMap, y']
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          dite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        have hi1 : (⟨2 * j.succ.succ.1 - 1, by omega⟩ : Fin (m' + 1 + 2)) =
            ⟨(2 * j.succ.1 - 1) + 2, by omega⟩ := by
          ext; simp; omega
        have hi2 : (⟨2 * j.succ.succ.1, by omega⟩ : Fin (m' + 1 + 2)) =
            ⟨2 * j.succ.1 + 2, by omega⟩ := by
          ext; simp; omega
        rw [hi1, hi2]
      have hrest : ∀ k : Fin m',
          simplexDiffMap (m' + 1 + 2) y k.succ.succ.succ =
            simplexDiffMap (m' + 1) y' k.succ := by
        intro k
        have hk := k.isLt
        dsimp only [simplexDiffMap, y']
        have h1 : k.succ.succ.succ.1 ≠ 0 := by simp
        have h2 : k.succ.1 ≠ 0 := by simp
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          dite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        have hi1 : (⟨k.succ.succ.succ.1 - 1, by omega⟩ : Fin (m' + 1 + 2)) =
            ⟨(k.succ.1 - 1) + 2, by omega⟩ := by
          ext; simp
        have hi2 : k.succ.succ.succ = ⟨k.succ.1 + 2, by omega⟩ := Fin.ext rfl
        rw [hi1, hi2]
      simp_rw [hstep_e2, hrest]
      rw [Fin.sum_univ_succ] at ih
      have hz0_el : simplexDiffMap (m' + 1 + 2) y ⟨2 * (0 : Fin (m' / 2 + 1)).succ.1, by omega⟩ =
          y ⟨1, by omega⟩ - y ⟨2, by omega⟩ := by
        simp [simplexDiffMap]
      have hz0_er : simplexDiffMap (m' + 1) y' ⟨2 * (0 : Fin (m' / 2 + 1)).1, by omega⟩ =
          1 - y ⟨2, by omega⟩ := by
        simp [simplexDiffMap, y']
      have hz0_l : simplexDiffMap (m' + 1 + 2) y (0 : Fin (m' + 1)).succ.succ =
          y ⟨1, by omega⟩ - y ⟨2, by omega⟩ := by
        have h2eq : ((0 : Fin (m' + 1)).succ.succ : Fin (m' + 1 + 2)) = ⟨2, by omega⟩ :=
          Fin.ext rfl
        rw [h2eq]
        simp [simplexDiffMap]
      have hz0_r : simplexDiffMap (m' + 1) y' 0 = 1 - y ⟨2, by omega⟩ := by
        simp [simplexDiffMap, y']
      rw [hz0_el, hz0_l]
      rw [hz0_er, hz0_r] at ih
      linarith

private def splitParityEquiv (d : ℕ) :
    Fin ((d - 1) / 2) ⊕ Fin (d / 2) ≃ Fin (d - 1) where
  toFun
    | .inl j => ⟨2 * j.1 + 1, by have := j.isLt; omega⟩
    | .inr j => ⟨2 * j.1, by have := j.isLt; omega⟩
  invFun i :=
    if h : Even i.1 then
      .inr ⟨i.1 / 2, by have := i.isLt; rw [Nat.even_iff] at h; omega⟩
    else
      .inl ⟨i.1 / 2, by have := i.isLt; rw [Nat.not_even_iff] at h; omega⟩
  left_inv
    | .inl j => by
      have hne : ¬ Even (2 * j.1 + 1) := Nat.not_even_two_mul_add_one j.1
      simp only [hne, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
      omega
    | .inr j => by
      have hev : Even (2 * j.1) := even_two_mul j.1
      simp only [hev, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv i := by
    by_cases hev : Even i.1
    · simp only [hev, ↓reduceDIte, Fin.ext_iff]
      rw [Nat.even_iff] at hev
      omega
    · simp only [hev, ↓reduceDIte, Fin.ext_iff]
      rw [Nat.not_even_iff] at hev
      omega

private theorem mem_polytopeProj_iff_simplexDiffMap_succ {m : ℕ} (hm1 : 1 ≤ m) {l : ℝ}
    (y : Fin m → ℝ) :
    y ∈ polytopeProj (m + 1) l ↔
      (∀ i : Fin m, 0 ≤ simplexDiffMap m y i) ∧
        (∑ j : Fin (m / 2), simplexDiffMap m y ⟨2 * j.1 + 1, by omega⟩ ≤ l) ∧
        (∑ j : Fin ((m + 1) / 2), simplexDiffMap m y ⟨2 * j.1, by omega⟩ ≤ 1 - l) := by
  have hlast_Iic : Finset.Iic (⟨m - 1, by omega⟩ : Fin m) = Finset.univ := by
    ext i
    have hi := i.isLt
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
    omega
  have hlast_eq : y ⟨m - 1, by omega⟩ = 1 - ∑ i : Fin m, simplexDiffMap m y i := by
    have hs := simplexDiffMap_sum_Iic y ⟨m - 1, by omega⟩
    rw [hlast_Iic] at hs
    linarith
  let O : ℝ := ∑ j : Fin (m / 2), simplexDiffMap m y ⟨2 * j.1 + 1, by omega⟩
  let E : ℝ := ∑ j : Fin ((m + 1) / 2), simplexDiffMap m y ⟨2 * j.1, by omega⟩
  have hEO : E + O = 1 - y ⟨m - 1, by omega⟩ := by
    rw [hlast_eq]
    have := even_diffSum_add_odd_diffSum m y
    linarith
  have halt_rel := altSumReal_sub_odd_diffSum m y
  constructor
  · rw [mem_polytopeProj_iff]
    rintro ⟨t, ht, hty⟩
    rw [mem_polytopeHat_iff, mem_orderedSimplex_iff] at ht
    obtain ⟨ht_simp, ht_alt⟩ := ht
    have hy_eq : ∀ i : Fin m, t ⟨i.1, by omega⟩ = y i := hty
    have ht_last_le_last : t ⟨m, by omega⟩ ≤ y ⟨m - 1, by omega⟩ := by
      rw [← hy_eq ⟨m - 1, by omega⟩]
      exact ht_simp.2 (Fin.le_def.mpr (by dsimp; omega))
    have ht_last_nonneg : 0 ≤ t ⟨m, by omega⟩ := (ht_simp.1 ⟨m, by omega⟩).1
    have hy_le1 : ∀ i : Fin m, y i ≤ 1 := fun i ↦ by
      rw [← hy_eq i]
      exact (ht_simp.1 ⟨i.1, by omega⟩).2
    have hy_ant : Antitone y := fun i j hij ↦ by
      rw [← hy_eq i, ← hy_eq j]
      exact ht_simp.2 (Fin.le_def.mpr hij)
    have hnonneg : ∀ i : Fin m, 0 ≤ simplexDiffMap m y i :=
      (simplexDiffMap_nonneg_iff y).mpr ⟨hy_le1, hy_ant⟩
    have ht_alt_split : altSumReal y + (-1 : ℝ) ^ m * t ⟨m, by omega⟩ = l := by
      have hcongr : ∑ j : Fin m, (-1 : ℝ) ^ (j.castSucc : ℕ) * t j.castSucc =
          ∑ j : Fin m, (-1 : ℝ) ^ (j : ℕ) * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.val_castSucc]
        exact congrArg ((-1 : ℝ) ^ (j : ℕ) * ·) (hy_eq j)
      rw [altSumReal_apply, Fin.sum_univ_castSucc, hcongr, ← altSumReal_apply y] at ht_alt
      exact ht_alt
    split_ifs at halt_rel with hev
    · rw [hev.neg_one_pow, one_mul] at ht_alt_split
      refine ⟨hnonneg, ?_, ?_⟩
      · change O ≤ l; linarith
      · change E ≤ 1 - l; linarith
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
      rw [hodd.neg_one_pow, neg_one_mul] at ht_alt_split
      refine ⟨hnonneg, ?_, ?_⟩
      · change O ≤ l; linarith
      · change E ≤ 1 - l; linarith
  · rintro ⟨hnonneg, hO_le, hE_le⟩
    have hO_bound : O ≤ l := hO_le
    have hE_bound : E ≤ 1 - l := hE_le
    obtain ⟨hy_le1, hy_ant⟩ := (simplexDiffMap_nonneg_iff y).mp hnonneg
    let x : ℝ := (-1 : ℝ) ^ m * (l - altSumReal y)
    have hx_bounds : 0 ≤ x ∧ x ≤ y ⟨m - 1, by omega⟩ := by
      dsimp only [x]
      split_ifs at halt_rel with hev
      · rw [hev.neg_one_pow, one_mul]
        constructor <;> linarith
      · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
        rw [hodd.neg_one_pow, neg_one_mul]
        constructor <;> linarith
    let t : Fin (m + 1) → ℝ := fun i ↦ if h : i.1 < m then y ⟨i.1, h⟩ else x
    rw [mem_polytopeProj_iff]
    refine ⟨t, mem_polytopeHat_iff.mpr ⟨mem_orderedSimplex_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      ?_⟩, fun i ↦ ?_⟩
    · have hi_lt := i.isLt
      dsimp only [t]
      split_ifs with hi
      · refine ⟨le_trans hx_bounds.1 (hx_bounds.2.trans ?_), hy_le1 ⟨i.1, hi⟩⟩
        exact hy_ant (Fin.le_def.mpr (by dsimp; omega))
      · exact ⟨hx_bounds.1, hx_bounds.2.trans (hy_le1 ⟨m - 1, by omega⟩)⟩
    · have hij' : i.1 ≤ j.1 := hij
      dsimp only [t]
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [hi, hj, ↓reduceDIte]
        exact hy_ant (Fin.le_def.mpr hij)
      · simp only [hi, hj, ↓reduceDIte]
        have hi_le : (⟨i.1, hi⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ :=
          Fin.le_def.mpr (by dsimp; omega)
        exact hx_bounds.2.trans (hy_ant hi_le)
      · exact absurd hj (not_lt.mpr (le_trans (not_lt.mp hi) hij'))
      · simp only [hi, hj, ↓reduceDIte, le_rfl]
    · have hcongr : ∑ j : Fin m, (-1 : ℝ) ^ (j.castSucc : ℕ) * t j.castSucc =
          ∑ j : Fin m, (-1 : ℝ) ^ (j : ℕ) * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [t]
        rw [Fin.val_castSucc]
        split_ifs with h
        · rfl
        · exact absurd j.isLt h
      have hlast_t : t (Fin.last m) = x := by
        dsimp only [t]
        rw [Fin.val_last, dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m))]
      rw [altSumReal_apply, Fin.sum_univ_castSucc, hcongr, hlast_t, ← altSumReal_apply y]
      dsimp only [x]
      rw [Fin.val_last, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    · have hi := i.isLt
      dsimp only [t]
      split_ifs with h
      · rfl
      · omega

private theorem mem_polytopeProj_iff_simplexDiffMap {d : ℕ} (hd : 2 ≤ d) (l : ℝ)
    (y : Fin (d - 1) → ℝ) :
    y ∈ polytopeProj d l ↔
      (∀ i : Fin (d - 1), 0 ≤ simplexDiffMap (d - 1) y i) ∧
        (∑ j : Fin ((d - 1) / 2), simplexDiffMap (d - 1) y ⟨2 * j.1 + 1, by omega⟩ ≤ l) ∧
        (∑ j : Fin (d / 2), simplexDiffMap (d - 1) y ⟨2 * j.1, by omega⟩ ≤ 1 - l) := by
  have aux : ∀ (m : ℕ) (hm1 : 1 ≤ m) (z : Fin m → ℝ),
      z ∈ polytopeProj (m + 1) l ↔
        (∀ i : Fin m, 0 ≤ simplexDiffMap m z i) ∧
          (∑ j : Fin (m / 2), simplexDiffMap m z ⟨2 * j.1 + 1, by omega⟩ ≤ l) ∧
          (∑ j : Fin ((m + 1) / 2), simplexDiffMap m z ⟨2 * j.1, by omega⟩ ≤ 1 - l) :=
    fun m hm1 z ↦ mem_polytopeProj_iff_simplexDiffMap_succ hm1 z
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact aux m (by omega) y

private theorem volume_polytopeProj_eq_prod {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    MeasureTheory.volume.real (polytopeProj d l) =
      (l ^ ((d - 1) / 2) / (((d - 1) / 2).factorial : ℝ)) *
        ((1 - l) ^ (d / 2) / ((d / 2).factorial : ℝ)) := by
  let p := (d - 1) / 2
  let q := d / 2
  let eIdx := splitParityEquiv d
  let eProd : (Fin (d - 1) → ℝ) ≃ᵐ (Fin p → ℝ) × (Fin q → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d - 1) ↦ ℝ) eIdx).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin p ⊕ Fin q ↦ ℝ)
  have heProd : MeasurePreserving eProd volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q ↦ ℝ)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin (d - 1) ↦ (volume : Measure ℝ)) eIdx).symm
  let Φ : (Fin (d - 1) → ℝ) → (Fin p → ℝ) × (Fin q → ℝ) :=
    fun y ↦ eProd (simplexDiffMap (d - 1) y)
  have hΦ : MeasurePreserving Φ volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact heProd.comp (measurePreserving_simplexDiffMap (d - 1))
  let target : Set ((Fin p → ℝ) × (Fin q → ℝ)) :=
    standardSimplex p l ×ˢ standardSimplex q (1 - l)
  have htarget_meas : MeasurableSet target :=
    (measurableSet_standardSimplex p l).prod (measurableSet_standardSimplex q (1 - l))
  have hpre : Φ ⁻¹' target = polytopeProj d l := by
    ext y
    rw [mem_preimage, mem_polytopeProj_iff_simplexDiffMap hd l y]
    simp only [target, mem_prod, standardSimplex, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hu0, husum⟩, ⟨hv0, hvsum⟩⟩
      refine ⟨fun i ↦ ?_, husum, hvsum⟩
      by_cases hev : Even i.1
      · have hev' : i.1 % 2 = 0 := Nat.even_iff.mp hev
        have hi := i.isLt
        have hidx : (⟨2 * (i.1 / 2), by omega⟩ : Fin (d - 1)) = i := by
          ext; dsimp; omega
        have hval : (Φ y).2 ⟨i.1 / 2, by omega⟩ = simplexDiffMap (d - 1) y i := by
          change simplexDiffMap (d - 1) y ⟨2 * (i.1 / 2), by omega⟩ = simplexDiffMap (d - 1) y i
          rw [hidx]
        rw [← hval]
        exact hv0 ⟨i.1 / 2, by omega⟩
      · have hodd' : i.1 % 2 = 1 := Nat.not_even_iff.mp hev
        have hi := i.isLt
        have hidx : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (d - 1)) = i := by
          ext; dsimp; omega
        have hval : (Φ y).1 ⟨i.1 / 2, by omega⟩ = simplexDiffMap (d - 1) y i := by
          change simplexDiffMap (d - 1) y ⟨2 * (i.1 / 2) + 1, by omega⟩ =
            simplexDiffMap (d - 1) y i
          rw [hidx]
        rw [← hval]
        exact hu0 ⟨i.1 / 2, by omega⟩
    · rintro ⟨hz0, husum, hvsum⟩
      exact ⟨⟨fun j ↦ hz0 ⟨2 * j.1 + 1, by have := j.isLt; omega⟩, husum⟩,
        ⟨fun j ↦ hz0 ⟨2 * j.1, by have := j.isLt; omega⟩, hvsum⟩⟩
  have hvol : volume (polytopeProj d l) =
      ENNReal.ofReal (l ^ p / (p.factorial : ℝ)) *
        ENNReal.ofReal ((1 - l) ^ q / (q.factorial : ℝ)) := by
    rw [← hpre, hΦ.measure_preimage htarget_meas.nullMeasurableSet, Measure.prod_prod,
      volume_standardSimplex p hl.1, volume_standardSimplex q (by linarith [hl.2])]
  have hp_nonneg : 0 ≤ l ^ p / (p.factorial : ℝ) :=
    div_nonneg (pow_nonneg hl.1 p) (Nat.cast_nonneg _)
  have hq_nonneg : 0 ≤ (1 - l) ^ q / (q.factorial : ℝ) :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr hl.2) q) (Nat.cast_nonneg _)
  rw [Measure.real, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp_nonneg, ENNReal.toReal_ofReal hq_nonneg]

/-- Theorem 1 (`Eq. (2)`, `main.tex:197–218`) on the full domain `1 ≤ d` and `l ∈ [0, 1]`:
the `(d - 1)`-dimensional Lebesgue volume of the projected polytope `D_d(l)` equals `(1 / d!)`
times `(1 / B(d/2, d/2 + 1)) l^{d/2 - 1} (1 - l)^{d/2}` when `d` is even and
`(1 / B((d + 1)/2, (d + 1)/2)) l^{(d - 1)/2} (1 - l)^{(d - 1)/2}` when `d` is odd. -/
theorem volume_polytopeProj_eq_Icc {d : ℕ} (hd : 1 ≤ d) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    MeasureTheory.volume.real (polytopeProj d l) =
      (1 / (d.factorial : ℝ)) *
        (if Even d then
          (1 / ProbabilityTheory.beta (d / 2) (d / 2 + 1)) * l ^ (d / 2 - 1) * (1 - l) ^ (d / 2)
         else
          (1 / ProbabilityTheory.beta ((d + 1) / 2) ((d + 1) / 2)) *
            l ^ (d / 2) * (1 - l) ^ (d / 2)) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hproj : polytopeProj 1 l = (univ : Set (Fin (1 - 1) → ℝ)) := by
      refine eq_univ_iff_forall.mpr fun _ ↦ ?_
      rw [mem_polytopeProj_iff]
      refine ⟨fun _ ↦ l, mem_polytopeHat_iff.mpr ⟨mem_orderedSimplex_iff.mpr
        ⟨fun _ ↦ hl, fun _ _ _ ↦ le_rfl⟩, ?_⟩, fun i ↦ Fin.elim0 i⟩
      rw [altSumReal_succ]
      have h0 := altSumReal_nonneg_and_le le_rfl (x := (0 : ℝ))
        (t := Fin.tail (fun _ : Fin 1 ↦ l))
        (mem_orderedSimplex_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩)
      linarith
    have hstd0 : standardSimplex 0 0 = univ := by
      ext w
      simp [standardSimplex]
    have hvol0 : volume (univ : Set (Fin (1 - 1) → ℝ)) = 1 := by
      simpa [hstd0] using volume_standardSimplex 0 le_rfl
    have hreal1 : MeasureTheory.volume.real (polytopeProj 1 l) = 1 := by
      rw [hproj, Measure.real, hvol0, ENNReal.toReal_one]
    have hbeta11 : ProbabilityTheory.beta (1 : ℝ) 1 = 1 := by
      simpa using beta_nat_add_one 0 0
    have hodd1 : ¬ Even (1 : ℕ) := by decide
    rw [hreal1, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd1)]
    norm_num [hbeta11]
  · have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [volume_polytopeProj_eq_prod hd2 hl, ← prod_eq_beta_inv hd l]
    field_simp [hd_ne]

/-- Theorem 1 (`Eq. (2)`, `main.tex:197–218`): for `2 ≤ d` and `l \in (0, 1)`, the
`(d - 1)`-dimensional Lebesgue volume of the projected polytope `D_d(l)` equals `(1 / d!)` times
the Beta probability density `p_\beta(l; d/2, d/2 + 1)` when `d` is even and
`p_\beta(l; (d + 1)/2, (d + 1)/2)` when `d` is odd. -/
theorem volume_polytopeProj_eq_betaPDFReal {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    MeasureTheory.volume.real (polytopeProj d l) =
      (1 / (d.factorial : ℝ)) *
        (if Even d then ProbabilityTheory.betaPDFReal (d / 2) (d / 2 + 1) l
         else ProbabilityTheory.betaPDFReal ((d + 1) / 2) ((d + 1) / 2) l) := by
  have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [volume_polytopeProj_eq_prod hd (Ioo_subset_Icc_self hl), ← prod_eq_betaPDFReal (by omega) hl]
  field_simp [hd_ne]

end Papers.arxiv_2108_10158
