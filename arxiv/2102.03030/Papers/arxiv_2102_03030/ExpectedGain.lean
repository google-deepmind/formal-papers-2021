module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rudolf Frühwirth, Roman Malina, and Winfried Mitaroff, "A new discrete distribution arising from a
generalised random game and its asymptotic properties", arXiv:2102.03030 (v2),
https://arxiv.org/abs/2102.03030, DOI: 10.9734/AJPAS/2021/v11i330267. Original paper copyright (c)
2021 R. Frühwirth, R. Malina and W. Mitaroff, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, also carrying article notice CC BY 2.0
http://creativecommons.org/licenses/by/2.0), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.DiagonalIncompleteGamma
public import Papers.arxiv_2102_03030.HyperDieGame

/-!
# Expected Gain, Incomplete-Gamma Representation, and Asymptotics of the Mlynar Game

This module formalizes the expected gain `g(n) = 𝔼[G_n]`, the tail probabilities `P_{k,n}`, the
scaled gain `H_n = G_n / √n` and its expectation `h(n) = g(n) / √n`, the exact representation of
`g(n)` in terms of Ramanujan's `Q`-function and the diagonal upper incomplete Gamma function
`Γ(n + 1, n)`, and the large-`n` asymptotic expansions proving `h(n) → √(π / 2)` with rate
`√(π / 2) - h(n) ~ 1 / (3 * √n)`.

## Main declarations

* `Papers.arxiv_2102_03030.mlynarExpectation`: expected gain `g(n) = ∑_{k=1}^n k · p_{k,n}`,
  with factorial sum expansion (`Papers.arxiv_2102_03030.mlynarExpectation_eq_factorial_sum`),
  exact evaluation at `n = 6` (`Papers.arxiv_2102_03030.mlynarExpectation_six`), and Bochner
  integral identities (`Papers.arxiv_2102_03030.mlynarExpectation_eq_integral`,
  `Papers.arxiv_2102_03030.mlynarExpectation_eq_integral_hyperDieStopTime`).
* `Papers.arxiv_2102_03030.mlynarTailProb`: upper tail probability
  `P_{k,n} = ∑_{i=k}^n p_{i,n}`, Abel summation identity
  (`Papers.arxiv_2102_03030.sum_mul_mlynarPMFReal_eq_sum_tailProb`), and closed factorial formula
  (`Papers.arxiv_2102_03030.mlynarTailProb_eq_factorial`).
* `Papers.arxiv_2102_03030.mlynarExpectation_eq_ramanujanQ`,
  `Papers.arxiv_2102_03030.mlynarExpectation_eq_upperIncompleteGamma`,
  `Papers.arxiv_2102_03030.sum_mlynarTailProb_eq_upperIncompleteGamma`: exact identities
  `g(n) = ∑_{k=1}^n P_{k,n} = Q(n) = exp n · n ^ (-n) · Γ(n + 1, n) - 1`.
* `Papers.arxiv_2102_03030.mlynarScaledMeasure`,
  `Papers.arxiv_2102_03030.mlynarScaledExpectation`,
  `Papers.arxiv_2102_03030.mlynarScaledExpectation_eq_integral_canonical_hyperDieStopTime`,
  `Papers.arxiv_2102_03030.mlynarExpectationDiff`: pushforward law of `H_n = G_n / √n`, scaled
  expected gain `h(n) = g(n) / √n`, canonical stopping-time integral, and discrepancy
  `Δ(n) = √(π / 2) - h(n)`.
* `Papers.arxiv_2102_03030.isBigO_mlynarExpectation_sub`,
  `Papers.arxiv_2102_03030.isEquivalent_mlynarExpectation`,
  `Papers.arxiv_2102_03030.isBigO_mlynarScaledExpectation_sub`,
  `Papers.arxiv_2102_03030.isEquivalent_mlynarScaledExpectation`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledExpectation`,
  `Papers.arxiv_2102_03030.tendsto_sqrt_mul_mlynarExpectationDiff`,
  `Papers.arxiv_2102_03030.isEquivalent_mlynarScaledExpectation_sub_limit`,
  `Papers.arxiv_2102_03030.tendsto_integral_scaled_hyperDieStopTime`,
  `Papers.arxiv_2102_03030.tendsto_canonical_integral_scaled_hyperDieStopTime`: three-term
  expansion and leading equivalence of `g(n)`, two-term expansion and asymptotic equivalence of
  `h(n)`, limit `h(n) → √(π / 2)`, subleading rate `h(n) - √(π / 2) ~ -1 / (3 * √n)`, and
  stopping-time expectation convergence.

## Source correspondence

From `arXiv:2102.03030v2` (`FMM_AJPS_Final.tex`):
* Section 2 (``), Eq. `` and line 261: `mlynarExpectation`,
  `mlynarExpectation_def`, `mlynarExpectation_eq_factorial_sum`, `mlynarExpectation_eq_integral`,
  `mlynarExpectation_eq_integral_hyperDieStopTime`,
  `mlynarExpectation_eq_integral_canonical_hyperDieStopTime`, `isEquivalent_mlynarExpectation`.
* Section 2 (``), Eq. ``: `mlynarScaledMeasure`,
  `mlynarScaledExpectation`, `mlynarScaledExpectation_def`,
  `mlynarScaledExpectation_eq_integral`, `mlynarScaledExpectation_eq_integral_hyperDieStopTime`,
  `mlynarScaledExpectation_eq_integral_canonical_hyperDieStopTime`.
* Section 3 (``), Conjecture `\ref{conj:1}`, Eqs. `\ref{equ:conj1}` and
  `\ref{equ:deln}`: `mlynarExpectationDiff`, `mlynarExpectationDiff_def`,
  `tendsto_mlynarScaledExpectation`, `tendsto_sqrt_mul_mlynarExpectationDiff`,
  `isEquivalent_mlynarScaledExpectation_sub_limit`, `tendsto_integral_scaled_hyperDieStopTime`,
  `tendsto_canonical_integral_scaled_hyperDieStopTime`.
* Section 4 (``), Proposition 4.1, Eqs. `\ref{equ:thm1}`–`\ref{equ:thm1step2}`:
  `mlynarTailProb`, `sum_mul_mlynarPMFReal_eq_sum_tailProb`, `mlynarTailProb_eq_factorial`,
  `mlynarExpectation_eq_ramanujanQ`, `mlynarExpectation_eq_upperIncompleteGamma`,
  `sum_mlynarTailProb_eq_upperIncompleteGamma` (Eq. ``).
* Section 4 (``), Proposition 4.2, Eqs. `\ref{equ:thm2}` and `\ref{equ:fnasym}`:
  `isBigO_mlynarExpectation_sub`, `isBigO_mlynarScaledExpectation_sub`,
  `isEquivalent_mlynarScaledExpectation`, `tendsto_mlynarScaledExpectation`,
  `tendsto_sqrt_mul_mlynarExpectationDiff`, `isEquivalent_mlynarScaledExpectation_sub_limit`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03030

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Real Topology

/-! ### Part 1: Expected gain `g(n)` of the Mlynar distribution -/

/-- Expected gain `g(n) = ∑_{k=1}^n k · p_{k,n}` of the Mlynar distribution with parameter `n`. -/
def mlynarExpectation (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarPMFReal n k

/-- Unfolding identity for `mlynarExpectation`. -/
theorem mlynarExpectation_def (n : ℕ) :
    mlynarExpectation n = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarPMFReal n k := by
  rfl

/-- Exact evaluation `mlynarExpectation 0 = 0`. -/
@[simp, grind =]
theorem mlynarExpectation_zero : mlynarExpectation 0 = 0 := by
  simp [mlynarExpectation_def]

/-- Exact evaluation `mlynarExpectation 1 = 1`. -/
@[simp, grind =]
theorem mlynarExpectation_one : mlynarExpectation 1 = 1 := by
  simp [mlynarExpectation_def, mlynarPMFReal_one le_rfl]

/-- Nonnegativity of the expected Mlynar gain for every `n : ℕ`. -/
theorem mlynarExpectation_nonneg (n : ℕ) : 0 ≤ mlynarExpectation n := by
  rw [mlynarExpectation_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (mlynarPMFReal_nonneg n k)

/-- Exact rational expected gain `899 / 324` for the classical six-sided die game (`n = 6`). -/
theorem mlynarExpectation_six : mlynarExpectation 6 = 899 / 324 := by
  rw [mlynarExpectation_def, sum_mul_mlynarPMFReal_six]

/-- Explicit factorial sum expansion of the expected gain:
`g(n) = (n - 1)! * ∑_{k=1}^n k ^ 2 / (n ^ k * (n - k)!)`. -/
theorem mlynarExpectation_eq_factorial_sum (n : ℕ) :
    mlynarExpectation n =
      ((n - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 / ((n : ℝ) ^ k * ((n - k).factorial : ℝ)) := by
  rw [mlynarExpectation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [mlynarPMFReal_of_mem_Icc hk.1 hk.2]
  ring

/-- For `n ≥ 1`, `mlynarExpectation n` equals the Bochner expectation of the identity function
under `mlynarRealMeasure n`. -/
theorem mlynarExpectation_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    mlynarExpectation n = ∫ x, x ∂mlynarRealMeasure n := by
  rw [integral_mlynarRealMeasure hn (fun x ↦ x), mlynarExpectation_def]

/-- For `n ≥ 1`, `mlynarExpectation n` equals the expected stopping-time gain
`∫ ω, (hyperDieStopTime n X ω : ℝ) ∂P` for any sequence of independent uniform throws on
`{1, ..., n}`. -/
theorem mlynarExpectation_eq_integral_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    mlynarExpectation n = ∫ ω, (hyperDieStopTime n X ω : ℝ) ∂P := by
  rw [mlynarExpectation_eq_integral hn,
    (hasLaw_natCast_hyperDieStopTime hn hmeas hindep hunif).integral_eq]

/-- On the canonical sample space `ℕ → Fin n` (`n ≥ 1`), `mlynarExpectation n` equals the expected
stopping-time gain under `hyperDieSampleMeasure n`. -/
theorem mlynarExpectation_eq_integral_canonical_hyperDieStopTime {n : ℕ} (hn : 1 ≤ n) :
    mlynarExpectation n =
      ∫ ω, (hyperDieStopTime n (hyperDieThrow n) ω : ℝ) ∂hyperDieSampleMeasure n := by
  rw [mlynarExpectation_eq_integral hn,
    (hasLaw_canonical_natCast_hyperDieStopTime hn).integral_eq]

/-! ### Part 2: Tail probabilities, Abel summation, and incomplete-Gamma identity -/

/-- Upper tail probability `P_{k,n} = ∑_{i=k}^n p_{i,n}` of the Mlynar distribution with
parameter `n`. -/
def mlynarTailProb (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k n, mlynarPMFReal n i

/-- Unfolding identity for `mlynarTailProb`. -/
theorem mlynarTailProb_def (n k : ℕ) :
    mlynarTailProb n k = ∑ i ∈ Finset.Icc k n, mlynarPMFReal n i := by
  rfl

/-- At parameter `n = 0`, all Mlynar tail probabilities vanish. -/
@[simp]
theorem mlynarTailProb_zero_left (k : ℕ) : mlynarTailProb 0 k = 0 := by
  rw [mlynarTailProb_def]
  exact Finset.sum_eq_zero fun i _ ↦ mlynarPMFReal_zero_left i

/-- Above the support `n < k`, the Mlynar tail probability vanishes. -/
theorem mlynarTailProb_of_gt {n k : ℕ} (hk : n < k) : mlynarTailProb n k = 0 := by
  rw [mlynarTailProb_def, Finset.Icc_eq_empty_of_lt hk, Finset.sum_empty]

/-- Nonnegativity of `mlynarTailProb n k`. -/
theorem mlynarTailProb_nonneg (n k : ℕ) : 0 ≤ mlynarTailProb n k := by
  rw [mlynarTailProb_def]
  exact Finset.sum_nonneg fun i _ ↦ mlynarPMFReal_nonneg n i

/-- Total tail probability at `k = 1` equals `1` for every `n ≥ 1`. -/
theorem mlynarTailProb_one {n : ℕ} (hn : 1 ≤ n) : mlynarTailProb n 1 = 1 := by
  rw [mlynarTailProb_def, sum_mlynarPMFReal hn]

/-- Complement formula expressing the tail probability `P_{k,n}` for `1 ≤ k ≤ n` as `1` minus
the lower cumulative probability up to `k - 1`. -/
theorem mlynarTailProb_eq_one_sub_sum {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mlynarTailProb n k = 1 - ∑ i ∈ Finset.Icc 1 (k - 1), mlynarPMFReal n i := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun i ↦ i ≤ k - 1)
      (mlynarPMFReal n)).symm
  have hlo : (Finset.Icc 1 n).filter (fun i ↦ i ≤ k - 1) = Finset.Icc 1 (k - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hhi : (Finset.Icc 1 n).filter (fun i ↦ ¬i ≤ k - 1) = Finset.Icc k n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [sum_mlynarPMFReal (hk1.trans hkn), hlo, hhi, ← mlynarTailProb_def] at hsplit
  linarith

/-- Discrete Abel summation (layer-cake) identity rewriting `∑_{k=1}^n k · p_{k,n}` as the sum of
the upper tail probabilities `∑_{k=1}^n P_{k,n}`. -/
theorem sum_mul_mlynarPMFReal_eq_sum_tailProb (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarPMFReal n k =
      ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k := by
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k =
        ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
          (if k ≤ i then mlynarPMFReal n i else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [mlynarTailProb_def, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.Icc 1 n).filter (fun k ↦ k ≤ i) = Finset.Icc 1 i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

/-- Representation of `mlynarExpectation n` as the sum of tail probabilities
`∑_{k=1}^n P_{k,n}`. -/
theorem mlynarExpectation_eq_sum_tailProb (n : ℕ) :
    mlynarExpectation n = ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k := by
  rw [mlynarExpectation_def, sum_mul_mlynarPMFReal_eq_sum_tailProb]

/-- Closed factorial formula for the tail probability `P_{k,n}` for `1 ≤ k ≤ n`:
`P_{k,n} = (n - 1)! / (n ^ (k - 1) * (n - k)!)`. -/
theorem mlynarTailProb_eq_factorial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mlynarTailProb n k =
      ((n - 1).factorial : ℝ) / ((n : ℝ) ^ (k - 1) * ((n - k).factorial : ℝ)) := by
  rw [mlynarTailProb_eq_one_sub_sum hk1 hkn,
    sum_Icc_mlynarPMFReal_eq_one_sub (hk1.trans hkn) (by omega)]
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rw [hsub]
  ring

/-- Exact identification of the expected Mlynar gain `g(n)` with Ramanujan's `Q`-function
`Real.ramanujanQ n` for every `n : ℕ`. -/
theorem mlynarExpectation_eq_ramanujanQ (n : ℕ) :
    mlynarExpectation n = Real.ramanujanQ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mlynarExpectation_eq_sum_tailProb, Real.ramanujanQ_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [mlynarTailProb_eq_factorial hk.1 hk.2]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      conv_lhs => rw [hn_eq, Nat.factorial_succ, Nat.cast_mul, ← hn_eq]
    have hpow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ']
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hfac, hpow]
    field_simp

/-- Closed-form representation of the expected Mlynar gain `g(n)` in terms of the diagonal upper
incomplete Gamma function:
`g(n) = exp n * n ^ (-n) * upperIncompleteGamma (n + 1) n - 1`. -/
theorem mlynarExpectation_eq_upperIncompleteGamma (n : ℕ) :
    mlynarExpectation n =
      Real.exp (n : ℝ) * (n : ℝ) ^ (-(n : ℝ)) *
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (n : ℝ) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mlynarExpectation_eq_ramanujanQ, Real.ramanujanQ_eq_upperIncompleteGamma hn]

/-- Tail-probability sum representation of Eq. ``:
`∑_{k=1}^n P_{k,n} = exp n * n ^ (-n) * upperIncompleteGamma (n + 1) n - 1`. -/
theorem sum_mlynarTailProb_eq_upperIncompleteGamma (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k =
      Real.exp (n : ℝ) * (n : ℝ) ^ (-(n : ℝ)) *
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (n : ℝ) - 1 := by
  rw [← mlynarExpectation_eq_sum_tailProb, mlynarExpectation_eq_upperIncompleteGamma]

/-! ### Part 3: Scaled gain measure `H_n = G_n / √n`, scaled expectation `h(n)`, and `Δ(n)` -/

/-- Pushforward probability measure on `ℝ` of the scaled Mlynar gain `H_n = G_n / √n`. -/
def mlynarScaledMeasure (n : ℕ) : Measure ℝ :=
  (mlynarRealMeasure n).map (fun x : ℝ ↦ x / √(n : ℝ))

/-- Unfolding identity for `mlynarScaledMeasure`. -/
theorem mlynarScaledMeasure_def (n : ℕ) :
    mlynarScaledMeasure n = (mlynarRealMeasure n).map (fun x : ℝ ↦ x / √(n : ℝ)) := by
  rfl

/-- At `n = 0`, `mlynarScaledMeasure 0` is the zero measure. -/
@[simp]
theorem mlynarScaledMeasure_zero : mlynarScaledMeasure 0 = 0 := by
  simp [mlynarScaledMeasure_def]

/-- For `n ≥ 1`, `mlynarScaledMeasure n` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_mlynarScaledMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (mlynarScaledMeasure n) := by
  rw [mlynarScaledMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.div_const _).aemeasurable).mpr
    (isProbabilityMeasure_mlynarRealMeasure hn)

/-- For `n ≥ 1`, the Bochner integral against `mlynarScaledMeasure n` reduces to the finite
scaled expectation sum over `k ∈ {1, ..., n}`. -/
theorem integral_mlynarScaledMeasure {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂mlynarScaledMeasure n =
      ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / √(n : ℝ)) * mlynarPMFReal n k := by
  have hmeas : Measurable (fun x : ℝ ↦ x / √(n : ℝ)) := measurable_id.div_const _
  rw [mlynarScaledMeasure_def, integral_map hmeas.aemeasurable hf.aestronglyMeasurable,
    integral_mlynarRealMeasure hn]

/-- Scaled expected gain `h(n) = g(n) / √n = 𝔼[H_n]` of the `n`-sided hyper-die game. -/
def mlynarScaledExpectation (n : ℕ) : ℝ :=
  mlynarExpectation n / √(n : ℝ)

/-- Unfolding identity for `mlynarScaledExpectation`. -/
theorem mlynarScaledExpectation_def (n : ℕ) :
    mlynarScaledExpectation n = mlynarExpectation n / √(n : ℝ) := by
  rfl

/-- Exact evaluation `mlynarScaledExpectation 0 = 0`. -/
@[simp, grind =]
theorem mlynarScaledExpectation_zero : mlynarScaledExpectation 0 = 0 := by
  simp [mlynarScaledExpectation_def]

/-- Exact evaluation `mlynarScaledExpectation 1 = 1`. -/
@[simp, grind =]
theorem mlynarScaledExpectation_one : mlynarScaledExpectation 1 = 1 := by
  simp [mlynarScaledExpectation_def]

/-- Nonnegativity of the scaled expected Mlynar gain for every `n : ℕ`. -/
theorem mlynarScaledExpectation_nonneg (n : ℕ) : 0 ≤ mlynarScaledExpectation n := by
  rw [mlynarScaledExpectation_def]
  exact div_nonneg (mlynarExpectation_nonneg n) (Real.sqrt_nonneg _)

/-- For `n ≥ 1`, `mlynarScaledExpectation n` equals the Bochner expectation of the identity
function under `mlynarScaledMeasure n`. -/
theorem mlynarScaledExpectation_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    mlynarScaledExpectation n = ∫ x, x ∂mlynarScaledMeasure n := by
  change mlynarScaledExpectation n = ∫ x, id x ∂mlynarScaledMeasure n
  rw [integral_mlynarScaledMeasure hn stronglyMeasurable_id, mlynarScaledExpectation_def,
    mlynarExpectation_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [id_eq]
  ring

/-- For `n ≥ 1`, `mlynarScaledExpectation n` equals the expected scaled stopping-time gain
`∫ ω, (hyperDieStopTime n X ω : ℝ) / √n ∂P` for any independent uniform throw sequence on
`{1, ..., n}`. -/
theorem mlynarScaledExpectation_eq_integral_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    mlynarScaledExpectation n = ∫ ω, (hyperDieStopTime n X ω : ℝ) / √(n : ℝ) ∂P := by
  rw [mlynarScaledExpectation_def,
    mlynarExpectation_eq_integral_hyperDieStopTime hn hmeas hindep hunif, integral_div]

/-- On the canonical sample space `ℕ → Fin n` (`n ≥ 1`), `mlynarScaledExpectation n` equals the
expected scaled stopping-time gain under `hyperDieSampleMeasure n`. -/
theorem mlynarScaledExpectation_eq_integral_canonical_hyperDieStopTime {n : ℕ} (hn : 1 ≤ n) :
    mlynarScaledExpectation n =
      ∫ ω, (hyperDieStopTime n (hyperDieThrow n) ω : ℝ) / √(n : ℝ) ∂hyperDieSampleMeasure n := by
  rw [mlynarScaledExpectation_def,
    mlynarExpectation_eq_integral_canonical_hyperDieStopTime hn, integral_div]

/-- Discrepancy function `Δ(n) = √(π / 2) - h(n)` measuring the departure of the scaled expected
gain from its limiting value `√(π / 2)`. -/
def mlynarExpectationDiff (n : ℕ) : ℝ :=
  √(Real.pi / 2) - mlynarScaledExpectation n

/-- Unfolding identity for `mlynarExpectationDiff`. -/
theorem mlynarExpectationDiff_def (n : ℕ) :
    mlynarExpectationDiff n = √(Real.pi / 2) - mlynarScaledExpectation n := by
  rfl

/-! ### Part 4: Asymptotics of `g(n)`, `h(n)`, and `Δ(n)` as `n → ∞` -/

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
    fun x ↦ (Real.sqrt_eq_rpow x).symm).comp tendsto_natCast_atTop_atTop

/-- Three-term asymptotic expansion of the expected gain `g(n)` as `n → ∞`:
`g(n) - (√(π * n / 2) - 1 / 3 + √(2 * π) / (24 * √n)) = O(1 / n)`. -/
theorem isBigO_mlynarExpectation_sub :
    (fun n : ℕ ↦
      mlynarExpectation n -
        (√(Real.pi * (n : ℝ) / 2) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine Real.isBigO_ramanujanQ_sub.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [mlynarExpectation_eq_ramanujanQ]

/-- Two-term asymptotic expansion of the scaled expected gain `h(n) = g(n) / √n` as `n → ∞`:
`h(n) - (√(π / 2) - 1 / (3 * √n)) = O(1 / n)`. -/
theorem isBigO_mlynarScaledExpectation_sub :
    (fun n : ℕ ↦ mlynarScaledExpectation n - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨C, hC⟩ := isBigO_mlynarExpectation_sub.bound
  have h1 :
      (fun n : ℕ ↦
        (mlynarExpectation n -
          (√(Real.pi * (n : ℝ) / 2) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))) /
          √(n : ℝ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn_pos)] at hCn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hsn_pos,
      abs_of_pos (one_div_pos.2 hn_pos)]
    calc
      |mlynarExpectation n -
          (√(Real.pi * (n : ℝ) / 2) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))| / √(n : ℝ)
          ≤ (C * (1 / (n : ℝ))) / √(n : ℝ) := div_le_div_of_nonneg_right hCn hsn_pos.le
      _ ≤ (|C| * (1 / (n : ℝ))) / √(n : ℝ) := by gcongr; exact le_abs_self C
      _ ≤ (|C| * (1 / (n : ℝ))) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hsn_ge1
      _ = |C| * (1 / (n : ℝ)) := div_one _
  have h2 : (fun n : ℕ ↦ √(2 * Real.pi) / (24 * (n : ℝ))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine IsBigO.of_bound (√(2 * Real.pi) / 24) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos (one_div_pos.2 hn_pos)]
    exact le_of_eq (by ring)
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hlead : √(Real.pi * (n : ℝ) / 2) = √(Real.pi / 2) * √(n : ℝ) := by
    rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [mlynarScaledExpectation_def, hlead]
  calc
    (mlynarExpectation n -
        (√(Real.pi / 2) * √(n : ℝ) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))) / √(n : ℝ) +
      √(2 * Real.pi) / (24 * (n : ℝ))
        = mlynarExpectation n / √(n : ℝ) - √(Real.pi / 2) + 1 / (3 * √(n : ℝ)) -
            √(2 * Real.pi) / (24 * (√(n : ℝ) * √(n : ℝ))) +
            √(2 * Real.pi) / (24 * (n : ℝ)) := by
          field_simp [hsn_pos.ne']
          ring
    _ = mlynarExpectation n / √(n : ℝ) - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ))) := by
          rw [hsq]
          ring

/-- Convergence of the scaled expected gain `h(n) = g(n) / √n` to `√(π / 2)` as `n → ∞`. -/
theorem tendsto_mlynarScaledExpectation :
    Tendsto mlynarScaledExpectation atTop (𝓝 √(Real.pi / 2)) := by
  refine Real.tendsto_ramanujanQ_div_sqrt.congr fun n ↦ ?_
  rw [mlynarScaledExpectation_def, mlynarExpectation_eq_ramanujanQ]

/-- Leading asymptotic equivalence `g(n) ~ √(π * n / 2)` as `n → ∞` (Section 2, line 261). -/
theorem isEquivalent_mlynarExpectation :
    mlynarExpectation ~[atTop] fun n : ℕ ↦ √(Real.pi * (n : ℝ) / 2) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hrew : (fun n : ℕ ↦ mlynarExpectation n / √(Real.pi * (n : ℝ) / 2)) =ᶠ[atTop]
        fun n : ℕ ↦ mlynarScaledExpectation n / √(Real.pi / 2) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hlead : √(Real.pi * (n : ℝ) / 2) = √(Real.pi / 2) * √(n : ℝ) := by
        rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
          Real.sqrt_mul (by positivity)]
      rw [mlynarScaledExpectation_def, hlead, div_div, mul_comm √(n : ℝ)]
    have hlim : Tendsto (fun n : ℕ ↦ mlynarScaledExpectation n / √(Real.pi / 2)) atTop (𝓝 1) := by
      have hdiv := tendsto_mlynarScaledExpectation.div_const √(Real.pi / 2)
      rwa [div_self (by positivity : √(Real.pi / 2) ≠ 0)] at hdiv
    exact hlim.congr' hrew.symm
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    positivity

/-- Asymptotic equivalence of the scaled expected gain `h(n) = g(n) / √n` as `n → ∞`:
`h(n) ~ √(π / 2) - 1 / (3 * √n)`. -/
theorem isEquivalent_mlynarScaledExpectation :
    mlynarScaledExpectation ~[atTop] fun n : ℕ ↦ √(Real.pi / 2) - 1 / (3 * √(n : ℝ)) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ √(Real.pi / 2) - 1 / (3 * √(n : ℝ))) atTop (𝓝 √(Real.pi / 2)) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (3 * √(n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_natCast_atTop.const_mul_atTop (by norm_num))
    simpa using tendsto_const_nhds.sub hsub
  rw [isEquivalent_iff_tendsto_one]
  · have hdiv := Tendsto.div tendsto_mlynarScaledExpectation hlim (by positivity)
    rwa [div_self (by positivity : √(Real.pi / 2) ≠ 0)] at hdiv
  · exact hlim.eventually_ne (by positivity)

/-- Convergence of the discrepancy `Δ(n) = √(π / 2) - h(n)` to `0` as `n → ∞`. -/
theorem tendsto_mlynarExpectationDiff :
    Tendsto mlynarExpectationDiff atTop (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ √(Real.pi / 2) - mlynarScaledExpectation n) atTop
      (𝓝 (√(Real.pi / 2) - √(Real.pi / 2))) :=
    tendsto_const_nhds.sub tendsto_mlynarScaledExpectation
  rw [sub_self] at hsub
  exact hsub.congr fun n ↦ (mlynarExpectationDiff_def n).symm

/-- Subleading asymptotic rate `√n · Δ(n) → 1 / 3` as `n → ∞`. -/
theorem tendsto_sqrt_mul_mlynarExpectationDiff :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * mlynarExpectationDiff n) atTop (𝓝 (1 / 3)) := by
  obtain ⟨C, hC⟩ := isBigO_mlynarScaledExpectation_sub.bound
  have hzero : Tendsto (fun n : ℕ ↦ |C| / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hrew : √(n : ℝ) * mlynarExpectationDiff n - 1 / 3 =
      -(√(n : ℝ) * (mlynarScaledExpectation n - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ))))) := by
    rw [mlynarExpectationDiff_def]
    field_simp [hsn_pos.ne']
    ring
  rw [Real.norm_eq_abs, hrew, abs_neg, abs_mul, abs_of_pos hsn_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn_pos)] at hCn
  have h1 : √(n : ℝ) * |mlynarScaledExpectation n - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))| ≤
      √(n : ℝ) * (|C| * (1 / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left
      (hCn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) hsn_pos.le
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hrhs : √(n : ℝ) * (|C| * (1 / (n : ℝ))) = |C| / √(n : ℝ) := by
    rw [eq_div_iff hsn_pos.ne']
    calc
      √(n : ℝ) * (|C| * (1 / (n : ℝ))) * √(n : ℝ)
          = |C| * ((√(n : ℝ) * √(n : ℝ)) * (1 / (n : ℝ))) := by ring
      _ = |C| * ((n : ℝ) * (1 / (n : ℝ))) := by rw [hsq]
      _ = |C| := by field_simp [hn_pos.ne']
  rwa [hrhs] at h1

/-- Subleading asymptotic equivalence `h(n) - √(π / 2) ~ -1 / (3 * √n)` as `n → ∞`. -/
theorem isEquivalent_mlynarScaledExpectation_sub_limit :
    (fun n : ℕ ↦ mlynarScaledExpectation n - √(Real.pi / 2)) ~[atTop]
      fun n : ℕ ↦ -1 / (3 * √(n : ℝ)) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hmul : Tendsto (fun n : ℕ ↦ 3 * (√(n : ℝ) * mlynarExpectationDiff n)) atTop
        (𝓝 (3 * (1 / 3))) :=
      tendsto_sqrt_mul_mlynarExpectationDiff.const_mul 3
    rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    dsimp only [Pi.div_apply]
    rw [mlynarExpectationDiff_def]
    field_simp [hsn_pos.ne']
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    positivity

private lemma tendsto_pnat_coe_atTop : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 1, Nat.le_max_right b 1⟩, fun _ hn ↦ (le_max_left b 1).trans hn⟩

/-- Convergence of the scaled stopping-time expectation `𝔼[τ_n / √n]` to `√(π / 2)` as `n → ∞`
(`n : ℕ+`) for any sequence of independent uniform hyper-die games. -/
theorem tendsto_integral_scaled_hyperDieStopTime
    {Ω : ℕ+ → Type*} [∀ n : ℕ+, MeasurableSpace (Ω n)]
    (P : ∀ n : ℕ+, Measure (Ω n)) [∀ n : ℕ+, IsProbabilityMeasure (P n)]
    (X : ∀ n : ℕ+, ℕ → Ω n → ℕ)
    (hmeas : ∀ n : ℕ+, ∀ k, Measurable (X n k))
    (hindep : ∀ n : ℕ+, iIndepFun (X n) (P n))
    (hunif : ∀ n : ℕ+, ∀ k ∈ Finset.Icc 1 (n : ℕ), ∀ j ∈ Finset.Icc 1 (n : ℕ),
      (P n).real {ω | X n k ω = j} = 1 / ((n : ℕ) : ℝ)) :
    Tendsto
      (fun n : ℕ+ ↦ ∫ ω, (hyperDieStopTime (n : ℕ) (X n) ω : ℝ) / √((n : ℕ) : ℝ) ∂(P n))
      atTop (𝓝 √(Real.pi / 2)) :=
  (tendsto_mlynarScaledExpectation.comp tendsto_pnat_coe_atTop).congr fun n ↦
    mlynarScaledExpectation_eq_integral_hyperDieStopTime n.pos (hmeas n) (hindep n) (hunif n)

/-- Convergence of the scaled stopping-time expectation `𝔼[τ_n / √n]` to `√(π / 2)` on the
canonical product spaces `ℕ → Fin n` (`n : ℕ+`). -/
theorem tendsto_canonical_integral_scaled_hyperDieStopTime :
    Tendsto
      (fun n : ℕ+ ↦
        ∫ ω, (hyperDieStopTime (n : ℕ) (hyperDieThrow (n : ℕ)) ω : ℝ) / √((n : ℕ) : ℝ)
          ∂hyperDieSampleMeasure (n : ℕ))
      atTop (𝓝 √(Real.pi / 2)) :=
  (tendsto_mlynarScaledExpectation.comp tendsto_pnat_coe_atTop).congr fun n ↦
    mlynarScaledExpectation_eq_integral_canonical_hyperDieStopTime n.pos

end Papers.arxiv_2102_03030

end
