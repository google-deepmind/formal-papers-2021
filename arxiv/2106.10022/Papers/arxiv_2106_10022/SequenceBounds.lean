module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sequence Bounds and Schedule Helpers for LocalAdaSEG

This module formalizes elementary finite-sum inequalities, schedule sets, gradient-bound ratios,
and stopping-time indices used in the convergence analysis of the LocalAdaSEG algorithm from
Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, and Dacheng Tao, *"Local AdaGrad-Type Algorithm
for Stochastic Convex-Concave Optimization"* (`arXiv:2106.10022v2`), under standard Lean axioms.

## Main declarations

- `commTimes`: periodic communication timestamps `{0, K, 2K, ..., RK}` and membership lemmas.
- `guessRatio`: multiplicative mismatch ratio `max (G / G₀) (G₀ / G)` and basic bounds.
- `sum_div_add_lagged_partialSum_le_log` and `sum_div_add_lagged_partialSum_le_log_mul`:
  logarithmic AdaGrad-type finite-sum bounds.
- `sqrt_add_lagged_partialSum_sub_le` and `sum_div_sqrt_add_lagged_partialSum_le`:
  lower and repaired upper square-root AdaGrad-type finite-sum bounds.
- `not_sum_div_sqrt_add_lagged_partialSum_le_of_div_a0`: concrete counterexample to the
  un-repaired `2 * a / a₀` leading term in the square-root upper bound.
- `stopTime`: smooth-regime stopping time counting steps where the learning rate is at least
  `1 / (2 * L)`, with monotonicity characterizations.

## Source correspondence

Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):

- `commTimes`: periodic synchronization set $S = \{0, K, 2K, \dots, RK\}$ in Section 3.2,
  Algorithm 1.
- `guessRatio`: guess-mismatch ratio $\gamma = \max\{G / G_0, G_0 / G\}$ in Section 3.2,
  Equation `\eqref{eq:defgamma}`.
- `sum_div_add_lagged_partialSum_le_log`: Appendix D, Lemma 6.
- `sqrt_add_lagged_partialSum_sub_le` and `sum_div_sqrt_add_lagged_partialSum_le`: lower and
  repaired upper bounds of Appendix D, Lemma 7.
- `stopTime`: threshold index $\tau_m^*$ in Appendix C.2.

## Formalization Notes

In Appendix D, Lemma 7 of `arXiv:2106.10022v2`, the upper bound
displays a leading term `2 a / a₀` rather than `2 a / √a₀` (compare Lemma A.1 of Bach and Levy,
2019). For `n = 1`, `a₀ = 100`, `a = 10000`, and `f(0) = 10000`, the sum equals `1000` whereas
`2 a / a₀ + 3 √a + 3 √a₀ = 530`, as shown by `not_sum_div_sqrt_add_lagged_partialSum_le_of_div_a0`.
Replacing `2 a / a₀` with `2 a / √a₀` (`sum_div_sqrt_add_lagged_partialSum_le`) matches the
downstream smooth convergence proof where `a = G^2` and `a₀ = G_0^2` yield
`2 a / √a₀ + 3 √a ≤ 5 γ G`.
-/

public section

namespace Papers.arxiv_2106_10022

/-! ### Periodic Communication Schedule -/

/-- Periodic communication timestamps `{0, K, 2K, ..., R * K}` over `R` rounds of length `K`. -/
def commTimes (K R : ℕ) : Finset ℕ := (Finset.range (R + 1)).image (· * K)

/-- Definitional unfolding of `commTimes`. -/
theorem commTimes_def (K R : ℕ) :
    commTimes K R = (Finset.range (R + 1)).image (· * K) := by rfl

/-- Membership in `commTimes K R` characterizes multiples `r * K` with `r ≤ R`. -/
theorem mem_commTimes_iff (K R t : ℕ) :
    t ∈ commTimes K R ↔ ∃ r ≤ R, t = r * K := by
  simp [commTimes, eq_comm]

/-- Time `0` is always a communication timestamp. -/
@[simp]
theorem zero_mem_commTimes (K R : ℕ) : 0 ∈ commTimes K R := by
  rw [mem_commTimes_iff]
  exact ⟨0, Nat.zero_le R, (Nat.zero_mul K).symm⟩

/-- Membership in `commTimes K R` in terms of divisibility by `K` and upper bound `R * K`. -/
theorem mem_commTimes_iff_dvd (K R t : ℕ) :
    t ∈ commTimes K R ↔ K ∣ t ∧ t ≤ R * K := by
  rw [mem_commTimes_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨dvd_mul_left K r, Nat.mul_le_mul_right K hr⟩
  · rintro ⟨⟨r, rfl⟩, ht⟩
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [Nat.zero_mul] at ht
      exact ⟨0, Nat.zero_le R, by simp⟩
    · exact ⟨r, Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using ht) hK, mul_comm K r⟩

/-! ### Gradient-Bound Guess Ratio -/

/-- Multiplicative mismatch ratio `max (G / G₀) (G₀ / G)` between gradient bound `G` and guess
`G₀`. -/
noncomputable def guessRatio (G G₀ : ℝ) : ℝ := max (G / G₀) (G₀ / G)

/-- Definitional unfolding of `guessRatio`. -/
theorem guessRatio_def (G G₀ : ℝ) :
    guessRatio G G₀ = max (G / G₀) (G₀ / G) := by rfl

/-- When both `G` and `G₀` are positive, `guessRatio G G₀` is at least `1`. -/
theorem one_le_guessRatio {G G₀ : ℝ} (hG : 0 < G) (hG₀ : 0 < G₀) :
    1 ≤ guessRatio G G₀ := by
  rcases le_total G₀ G with h | h
  · exact le_trans ((one_le_div hG₀).mpr h) (le_max_left _ _)
  · exact le_trans ((one_le_div hG).mpr h) (le_max_right _ _)

/-- The ratio `G / G₀` is bounded above by `guessRatio G G₀`. -/
theorem div_le_guessRatio (G G₀ : ℝ) : G / G₀ ≤ guessRatio G G₀ :=
  le_max_left _ _

/-- The reciprocal ratio `G₀ / G` is bounded above by `guessRatio G G₀`. -/
theorem div_symm_le_guessRatio (G G₀ : ℝ) : G₀ / G ≤ guessRatio G G₀ :=
  le_max_right _ _

/-- Multiplicative upper bound `G ≤ guessRatio G G₀ * G₀` for positive `G₀`. -/
theorem le_guessRatio_mul {G G₀ : ℝ} (hG₀ : 0 < G₀) :
    G ≤ guessRatio G G₀ * G₀ :=
  (div_le_iff₀ hG₀).mp (div_le_guessRatio G G₀)

/-- Self-bounding inequality `G ≤ guessRatio G G₀ * G` for positive `G` and `G₀`. -/
theorem self_le_guessRatio_mul {G G₀ : ℝ} (hG : 0 < G) (hG₀ : 0 < G₀) :
    G ≤ guessRatio G G₀ * G :=
  le_mul_of_one_le_left hG.le (one_le_guessRatio hG hG₀)

/-- Symmetry of `guessRatio` in its two arguments. -/
theorem guessRatio_symm (G G₀ : ℝ) : guessRatio G G₀ = guessRatio G₀ G :=
  max_comm _ _

/-! ### Finite-Sum AdaGrad Inequalities -/

/-- Auxiliary geometric-series bound: if `g` is positive on `t`, bounded below by `u > 0`, and
at least doubles between any two ordered elements of `t`, then `∑ i ∈ t, c / g i ≤ 2 * c / u`
for any `c ≥ 0`. -/
private theorem sum_div_le_two_div_of_doubling {g : ℕ → ℝ} {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 < u) (t : Finset ℕ)
    (hg_pos : ∀ i ∈ t, 0 < g i)
    (hu_le : ∀ i ∈ t, u ≤ g i)
    (hdbl : ∀ i ∈ t, ∀ j ∈ t, i < j → 2 * g i ≤ g j) :
    ∑ i ∈ t, c / g i ≤ 2 * c / u := by
  induction t using Finset.strongInduction generalizing u with
  | H t ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp only [Finset.sum_empty]
      positivity
    · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := t.exists_min_image id ht
      have hi₀_pos : 0 < g i₀ := hg_pos i₀ hi₀_mem
      have hu_i₀ : u ≤ g i₀ := hu_le i₀ hi₀_mem
      let t' := t.erase i₀
      have ht'_ssub : t' ⊂ t := Finset.erase_ssubset hi₀_mem
      have ih_t' := ih t' ht'_ssub (by positivity : 0 < 2 * u)
        (fun j hj ↦ hg_pos j (Finset.mem_of_mem_erase hj))
        (fun j hj ↦ by
          have hj_mem : j ∈ t := Finset.mem_of_mem_erase hj
          have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          have hij : i₀ < j := lt_of_le_of_ne (hi₀_min j hj_mem) hj_ne.symm
          exact le_trans (by linarith) (hdbl i₀ hi₀_mem j hj_mem hij))
        (fun i hi j hj hij ↦
          hdbl i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
      rw [← Finset.add_sum_erase t (fun i ↦ c / g i) hi₀_mem]
      have hfirst : c / g i₀ ≤ c / u := div_le_div_of_nonneg_left hc hu hu_i₀
      have hrest : ∑ x ∈ t', c / g x ≤ c / u := by
        calc ∑ x ∈ t', c / g x ≤ 2 * c / (2 * u) := ih_t'
          _ = c / u := by ring
      have hsum_eq : c / u + c / u = 2 * c / u := by ring
      linarith

/-- Logarithmic AdaGrad-type finite-sum bound in terms of the partial sum up to `n - 1`:
for `a₀ > 0`, `a ≥ 0`, and `0 ≤ f i ≤ a` for `i < n`,
`∑ i < n, f i / (a₀ + ∑ j < i, f j) ≤ 2 + 4 * a / a₀ + 2 * log (1 + (∑ i < n - 1, f i) / a₀)`.
-/
theorem sum_div_add_lagged_partialSum_le_log (n : ℕ) (a₀ a : ℝ)
    (ha₀ : 0 < a₀) (ha : 0 ≤ a) (f : ℕ → ℝ)
    (hf_nonneg : ∀ i < n, 0 ≤ f i) (hf_le : ∀ i < n, f i ≤ a) :
    ∑ i ∈ Finset.range n, f i / (a₀ + ∑ j ∈ Finset.range i, f j) ≤
      2 + 4 * a / a₀ + 2 * Real.log (1 + (∑ i ∈ Finset.range (n - 1), f i) / a₀) := by
  rcases n with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, zero_tsub, zero_div, add_zero, Real.log_one,
      mul_zero]
    positivity
  · simp only [Nat.add_sub_cancel]
    let g : ℕ → ℝ := fun k ↦ a₀ + ∑ j ∈ Finset.range k, f j
    change ∑ i ∈ Finset.range (m + 1), f i / g i ≤
      2 + 4 * a / a₀ + 2 * Real.log (1 + (∑ i ∈ Finset.range m, f i) / a₀)
    have hg_pos : ∀ k ≤ m + 1, 0 < g k := by
      intro k hk
      have hsum : 0 ≤ ∑ j ∈ Finset.range k, f j :=
        Finset.sum_nonneg fun j hj ↦ hf_nonneg j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
      dsimp [g]
      linarith
    have hg_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m + 1 → g i ≤ g j := by
      intro i j hij hj
      dsimp [g]
      have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
        hf_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
      linarith
    rw [Finset.sum_range_succ]
    have hm_nonneg : 0 ≤ f m := hf_nonneg m (Nat.lt_succ_self m)
    have hm_le : f m ≤ a := hf_le m (Nat.lt_succ_self m)
    have hgm_ge : a₀ ≤ g m := by simpa [g] using hg_mono (Nat.zero_le m) (Nat.le_succ m)
    have hlast : f m / g m ≤ a / a₀ :=
      div_le_div₀ ha hm_le ha₀ hgm_ge
    let s₁ := (Finset.range m).filter (fun i ↦ f i ≤ g i)
    let s₂ := (Finset.range m).filter (fun i ↦ ¬ (f i ≤ g i))
    have hsplit : ∑ i ∈ Finset.range m, f i / g i =
        (∑ i ∈ s₁, f i / g i) + ∑ i ∈ s₂, f i / g i :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun i ↦ f i ≤ g i)
        (fun i ↦ f i / g i)).symm
    have hs₁ : ∑ i ∈ s₁, f i / g i ≤
        2 * Real.log (1 + (∑ i ∈ Finset.range m, f i) / a₀) := by
      have hterm : ∀ i ∈ s₁, f i / g i ≤ 2 * (Real.log (g (i + 1)) - Real.log (g i)) := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        have hi_lt : i < m + 1 := Nat.lt_succ_of_lt hi.1
        have hfi_nonneg : 0 ≤ f i := hf_nonneg i hi_lt
        have hgi_pos : 0 < g i := hg_pos i hi_lt.le
        have hgi1_pos : 0 < g (i + 1) := hg_pos (i + 1) hi_lt
        let x : ℝ := f i / g i
        have hx_nonneg : 0 ≤ x := div_nonneg hfi_nonneg hgi_pos.le
        have hx_le_one : x ≤ 1 := (div_le_one hgi_pos).mpr hi.2
        have h1x_pos : 0 < 1 + x := by linarith
        have hlog1 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) :=
          Real.one_sub_inv_le_log_of_pos h1x_pos
        have hlog2 : x ≤ 2 * Real.log (1 + x) := by
          have h1x_le : 1 + x ≤ 2 := by linarith
          have hdiv : x / 2 ≤ x / (1 + x) :=
            div_le_div_of_nonneg_left hx_nonneg h1x_pos h1x_le
          have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by
            field_simp
            ring
          linarith
        have h1x_eq : 1 + x = g (i + 1) / g i := by
          have hsucc : g (i + 1) = g i + f i := by
            dsimp [g]
            rw [Finset.sum_range_succ]
            ring
          dsimp [x]
          field_simp
          linarith
        rw [h1x_eq, Real.log_div hgi1_pos.ne' hgi_pos.ne'] at hlog2
        exact hlog2
      have hdiff_nonneg : ∀ i ∈ Finset.range m,
          0 ≤ 2 * (Real.log (g (i + 1)) - Real.log (g i)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hgi_pos : 0 < g i := hg_pos i (by omega)
        have hle : g i ≤ g (i + 1) := hg_mono (Nat.le_succ i) (by omega)
        linarith [Real.log_le_log hgi_pos hle]
      calc ∑ i ∈ s₁, f i / g i
          ≤ ∑ i ∈ s₁, 2 * (Real.log (g (i + 1)) - Real.log (g i)) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.range m, 2 * (Real.log (g (i + 1)) - Real.log (g i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i hi _ ↦ hdiff_nonneg i hi
        _ = 2 * ∑ i ∈ Finset.range m, (Real.log (g (i + 1)) - Real.log (g i)) := by
            rw [Finset.mul_sum]
        _ = 2 * (Real.log (g m) - Real.log (g 0)) := by
            rw [Finset.sum_range_sub (fun k ↦ Real.log (g k)) m]
        _ = 2 * Real.log (1 + (∑ i ∈ Finset.range m, f i) / a₀) := by
            have hg0 : g 0 = a₀ := by simp [g]
            have hgm_pos : 0 < g m := hg_pos m (Nat.le_succ m)
            have hdiv : g m / a₀ = 1 + (∑ i ∈ Finset.range m, f i) / a₀ := by
              dsimp [g]
              field_simp
            rw [hg0, ← Real.log_div hgm_pos.ne' ha₀.ne', hdiv]
    have hs₂ : ∑ i ∈ s₂, f i / g i ≤ 2 * a / a₀ := by
      have hnum : ∑ i ∈ s₂, f i / g i ≤ ∑ i ∈ s₂, a / g i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        have hgi_pos : 0 < g i := hg_pos i (by omega)
        exact div_le_div_of_nonneg_right (hf_le i (by omega)) hgi_pos.le
      have hgeom : ∑ i ∈ s₂, a / g i ≤ 2 * a / a₀ := by
        refine sum_div_le_two_div_of_doubling ha ha₀ s₂
          (fun i hi ↦ hg_pos i (by
            have := (Finset.mem_filter.mp hi).1
            rw [Finset.mem_range] at this
            omega))
          (fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).1
            rw [Finset.mem_range] at this
            simpa [g] using hg_mono (Nat.zero_le i) (by omega))
          (fun i hi j hj hij ↦ ?_)
        rw [Finset.mem_filter, Finset.mem_range] at hi hj
        have hlt : g i < f i := lt_of_not_ge hi.2
        have hsucc : g (i + 1) = g i + f i := by
          dsimp [g]
          rw [Finset.sum_range_succ]
          ring
        have hle_gj : g (i + 1) ≤ g j := hg_mono hij (by omega)
        linarith
      exact hnum.trans hgeom
    have ha_nonneg : 0 ≤ a / a₀ := div_nonneg ha ha₀.le
    have hsum_a : 2 * a / a₀ + a / a₀ ≤ 4 * a / a₀ := by
      rw [show 2 * a / a₀ + a / a₀ = 3 * (a / a₀) by ring,
        show 4 * a / a₀ = 4 * (a / a₀) by ring]
      linarith
    linarith

/-- Logarithmic AdaGrad-type finite-sum bound in terms of `n * a / a₀`:
for `a₀ > 0`, `a ≥ 0`, and `0 ≤ f i ≤ a` for `i < n`,
`∑ i < n, f i / (a₀ + ∑ j < i, f j) ≤ 2 + 4 * a / a₀ + 2 * log (1 + n * a / a₀)`. -/
theorem sum_div_add_lagged_partialSum_le_log_mul (n : ℕ) (a₀ a : ℝ)
    (ha₀ : 0 < a₀) (ha : 0 ≤ a) (f : ℕ → ℝ)
    (hf_nonneg : ∀ i < n, 0 ≤ f i) (hf_le : ∀ i < n, f i ≤ a) :
    ∑ i ∈ Finset.range n, f i / (a₀ + ∑ j ∈ Finset.range i, f j) ≤
      2 + 4 * a / a₀ + 2 * Real.log (1 + (n : ℝ) * a / a₀) := by
  have hbase := sum_div_add_lagged_partialSum_le_log n a₀ a ha₀ ha f hf_nonneg hf_le
  have hsum_le : ∑ i ∈ Finset.range (n - 1), f i ≤ (n : ℝ) * a := by
    calc ∑ i ∈ Finset.range (n - 1), f i
        ≤ ∑ _i ∈ Finset.range (n - 1), a :=
          Finset.sum_le_sum fun i hi ↦
            hf_le i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le n 1))
      _ = ((n - 1 : ℕ) : ℝ) * a := by simp
      _ ≤ (n : ℝ) * a := by
          gcongr
          exact Nat.cast_le.mpr (Nat.sub_le n 1)
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1), f i :=
    Finset.sum_nonneg fun i hi ↦
      hf_nonneg i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le n 1))
  have hpos : 0 < 1 + (∑ i ∈ Finset.range (n - 1), f i) / a₀ := by positivity
  have harg : 1 + (∑ i ∈ Finset.range (n - 1), f i) / a₀ ≤ 1 + (n : ℝ) * a / a₀ := by
    gcongr
  have hlog : Real.log (1 + (∑ i ∈ Finset.range (n - 1), f i) / a₀) ≤
      Real.log (1 + (n : ℝ) * a / a₀) :=
    Real.log_le_log hpos harg
  linarith

/-- Lower square-root AdaGrad-type finite-sum bound:
for `a₀ > 0` and `0 ≤ f i` for `i < n`,
`√(a₀ + ∑ i < n - 1, f i) - √a₀ ≤ ∑ i < n, f i / √(a₀ + ∑ j < i, f j)`. -/
theorem sqrt_add_lagged_partialSum_sub_le (n : ℕ) (a₀ : ℝ)
    (ha₀ : 0 < a₀) (f : ℕ → ℝ) (hf : ∀ i < n, 0 ≤ f i) :
    Real.sqrt (a₀ + ∑ i ∈ Finset.range (n - 1), f i) - Real.sqrt a₀ ≤
      ∑ i ∈ Finset.range n, f i / Real.sqrt (a₀ + ∑ j ∈ Finset.range i, f j) := by
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    let g : ℕ → ℝ := fun k ↦ a₀ + ∑ j ∈ Finset.range k, f j
    change Real.sqrt (g m) - Real.sqrt a₀ ≤
      ∑ i ∈ Finset.range (m + 1), f i / Real.sqrt (g i)
    have hg_pos : ∀ k ≤ m + 1, 0 < g k := by
      intro k hk
      have hsum : 0 ≤ ∑ j ∈ Finset.range k, f j :=
        Finset.sum_nonneg fun j hj ↦ hf j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
      dsimp [g]
      linarith
    have htele : Real.sqrt (g m) - Real.sqrt a₀ =
        ∑ i ∈ Finset.range m, (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) := by
      have hg0 : g 0 = a₀ := by simp [g]
      rw [← hg0, ← Finset.sum_range_sub (fun k ↦ Real.sqrt (g k)) m]
    have hprefix : ∑ i ∈ Finset.range m, (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) ≤
        ∑ i ∈ Finset.range m, f i / Real.sqrt (g i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hgi_pos : 0 < g i := hg_pos i (by omega)
      have hsqrt_pos : 0 < Real.sqrt (g i) := Real.sqrt_pos.mpr hgi_pos
      have hfi_nonneg : 0 ≤ f i := hf i (by omega)
      have hsucc : g (i + 1) = g i + f i := by
        dsimp [g]
        rw [Finset.sum_range_succ]
        ring
      rw [le_div_iff₀ hsqrt_pos, hsucc]
      have hmul : (Real.sqrt (g i + f i) - Real.sqrt (g i)) * Real.sqrt (g i) =
          Real.sqrt (g i * (g i + f i)) - g i := by
        rw [sub_mul, Real.mul_self_sqrt hgi_pos.le, Real.sqrt_mul hgi_pos.le, mul_comm]
      have hsq : Real.sqrt (g i * (g i + f i)) ≤ g i + f i := by
        calc Real.sqrt (g i * (g i + f i))
            ≤ Real.sqrt ((g i + f i) * (g i + f i)) := by
              apply Real.sqrt_le_sqrt
              nlinarith
          _ = g i + f i := Real.sqrt_mul_self (by linarith)
      linarith
    rw [htele, Finset.sum_range_succ]
    have hlast_nonneg : 0 ≤ f m / Real.sqrt (g m) :=
      div_nonneg (hf m (Nat.lt_succ_self m)) (Real.sqrt_nonneg _)
    linarith

/-- Repaired upper square-root AdaGrad-type finite-sum bound:
for `a₀ > 0`, `a ≥ 0`, and `0 ≤ f i ≤ a` for `i < n`,
`∑ i < n, f i / √(a₀ + ∑ j < i, f j) ≤ 2 * a / √a₀ + 3 * √a + 3 * √(a₀ + ∑ i < n - 1, f i)`. -/
theorem sum_div_sqrt_add_lagged_partialSum_le (n : ℕ) (a₀ a : ℝ)
    (ha₀ : 0 < a₀) (ha : 0 ≤ a) (f : ℕ → ℝ)
    (hf_nonneg : ∀ i < n, 0 ≤ f i) (hf_le : ∀ i < n, f i ≤ a) :
    ∑ i ∈ Finset.range n, f i / Real.sqrt (a₀ + ∑ j ∈ Finset.range i, f j) ≤
      2 * a / Real.sqrt a₀ + 3 * Real.sqrt a +
        3 * Real.sqrt (a₀ + ∑ i ∈ Finset.range (n - 1), f i) := by
  rcases n with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, zero_tsub, add_zero]
    positivity
  · simp only [Nat.add_sub_cancel]
    let g : ℕ → ℝ := fun k ↦ a₀ + ∑ j ∈ Finset.range k, f j
    change ∑ i ∈ Finset.range (m + 1), f i / Real.sqrt (g i) ≤
      2 * a / Real.sqrt a₀ + 3 * Real.sqrt a + 3 * Real.sqrt (g m)
    have hg_pos : ∀ k ≤ m + 1, 0 < g k := by
      intro k hk
      have hsum : 0 ≤ ∑ j ∈ Finset.range k, f j :=
        Finset.sum_nonneg fun j hj ↦ hf_nonneg j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
      dsimp [g]
      linarith
    have hg_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m + 1 → g i ≤ g j := by
      intro i j hij hj
      dsimp [g]
      have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
        hf_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
      linarith
    let s₁ := (Finset.range (m + 1)).filter (fun i ↦ f i ≤ 3 * g i)
    let s₂ := (Finset.range (m + 1)).filter (fun i ↦ ¬ (f i ≤ 3 * g i))
    have hsplit : ∑ i ∈ Finset.range (m + 1), f i / Real.sqrt (g i) =
        (∑ i ∈ s₁, f i / Real.sqrt (g i)) + ∑ i ∈ s₂, f i / Real.sqrt (g i) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun i ↦ f i ≤ 3 * g i)
        (fun i ↦ f i / Real.sqrt (g i))).symm
    have hs₂ : ∑ i ∈ s₂, f i / Real.sqrt (g i) ≤ 2 * a / Real.sqrt a₀ := by
      have hnum : ∑ i ∈ s₂, f i / Real.sqrt (g i) ≤ ∑ i ∈ s₂, a / Real.sqrt (g i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact div_le_div_of_nonneg_right (hf_le i hi.1) (Real.sqrt_nonneg _)
      have hgeom : ∑ i ∈ s₂, a / Real.sqrt (g i) ≤ 2 * a / Real.sqrt a₀ := by
        refine sum_div_le_two_div_of_doubling ha (Real.sqrt_pos.mpr ha₀) s₂
          (fun i hi ↦ Real.sqrt_pos.mpr (hg_pos i
            (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le))
          (fun i hi ↦ by
            have hi_lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            exact Real.sqrt_le_sqrt (by simpa [g] using hg_mono (Nat.zero_le i) hi_lt.le))
          (fun i hi j hj hij ↦ ?_)
        rw [Finset.mem_filter, Finset.mem_range] at hi hj
        have hlt : 3 * g i < f i := lt_of_not_ge hi.2
        have hsucc : g (i + 1) = g i + f i := by
          dsimp [g]
          rw [Finset.sum_range_succ]
          ring
        have hle_gj : g (i + 1) ≤ g j := hg_mono hij hj.1.le
        have h4 : 4 * g i ≤ g j := by linarith
        have hgi_nonneg : 0 ≤ g i := (hg_pos i hi.1.le).le
        calc 2 * Real.sqrt (g i)
            = Real.sqrt 4 * Real.sqrt (g i) := by
              rw [show (4 : ℝ) = 2 * 2 by ring, Real.sqrt_mul_self (by positivity)]
          _ = Real.sqrt (4 * g i) := (Real.sqrt_mul (by positivity) (g i)).symm
          _ ≤ Real.sqrt (g j) := Real.sqrt_le_sqrt h4
      exact hnum.trans hgeom
    let s₁_head := s₁.filter (fun i ↦ i < m)
    let s₁_tail := s₁.filter (fun i ↦ ¬ (i < m))
    have hs₁_split : ∑ i ∈ s₁, f i / Real.sqrt (g i) =
        (∑ i ∈ s₁_head, f i / Real.sqrt (g i)) + ∑ i ∈ s₁_tail, f i / Real.sqrt (g i) :=
      (Finset.sum_filter_add_sum_filter_not s₁ (fun i ↦ i < m)
        (fun i ↦ f i / Real.sqrt (g i))).symm
    have hs₁_head : ∑ i ∈ s₁_head, f i / Real.sqrt (g i) ≤ 3 * Real.sqrt (g m) := by
      have hterm : ∀ i ∈ s₁_head,
          f i / Real.sqrt (g i) ≤ 3 * (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
        have him : i < m := hi.2
        have hfi_le : f i ≤ 3 * g i := hi.1.2
        have hgi_pos : 0 < g i := hg_pos i (by omega)
        have hsqrt_pos : 0 < Real.sqrt (g i) := Real.sqrt_pos.mpr hgi_pos
        have hsucc : g (i + 1) = g i + f i := by
          dsimp [g]
          rw [Finset.sum_range_succ]
          ring
        have hgi1_le : g (i + 1) ≤ 4 * g i := by linarith
        have hsqrt_gi1_le : Real.sqrt (g (i + 1)) ≤ 2 * Real.sqrt (g i) := by
          calc Real.sqrt (g (i + 1))
              ≤ Real.sqrt (4 * g i) := Real.sqrt_le_sqrt hgi1_le
            _ = Real.sqrt 4 * Real.sqrt (g i) := Real.sqrt_mul (by positivity) (g i)
            _ = 2 * Real.sqrt (g i) := by
              rw [show (4 : ℝ) = 2 * 2 by ring, Real.sqrt_mul_self (by positivity)]
        rw [div_le_iff₀ hsqrt_pos]
        have hdiff_sq : (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) *
            (Real.sqrt (g (i + 1)) + Real.sqrt (g i)) = f i := by
          have hgi1_nonneg : 0 ≤ g (i + 1) := (hg_pos (i + 1) (by omega)).le
          calc (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) *
                (Real.sqrt (g (i + 1)) + Real.sqrt (g i))
              = Real.sqrt (g (i + 1)) * Real.sqrt (g (i + 1)) -
                  Real.sqrt (g i) * Real.sqrt (g i) := by ring
            _ = g (i + 1) - g i := by
              rw [Real.mul_self_sqrt hgi1_nonneg, Real.mul_self_sqrt hgi_pos.le]
            _ = f i := by linarith
        have hdiff_nonneg : 0 ≤ Real.sqrt (g (i + 1)) - Real.sqrt (g i) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (hg_mono (Nat.le_succ i) (by omega)))
        calc f i
            = (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) *
                (Real.sqrt (g (i + 1)) + Real.sqrt (g i)) := hdiff_sq.symm
          _ ≤ (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) * (3 * Real.sqrt (g i)) := by
              gcongr
              linarith
          _ = 3 * (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) * Real.sqrt (g i) := by ring
      have hdiff_nonneg : ∀ i ∈ Finset.range m,
          0 ≤ 3 * (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hle := Real.sqrt_le_sqrt (hg_mono (Nat.le_succ i) (by omega))
        linarith
      have hsub : s₁_head ⊆ Finset.range m := by
        intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_range.mpr hi.2
      calc ∑ i ∈ s₁_head, f i / Real.sqrt (g i)
          ≤ ∑ i ∈ s₁_head, 3 * (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.range m, 3 * (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hdiff_nonneg i hi
        _ = 3 * ∑ i ∈ Finset.range m, (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) := by
            rw [Finset.mul_sum]
        _ = 3 * (Real.sqrt (g m) - Real.sqrt (g 0)) := by
            rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (g k)) m]
        _ ≤ 3 * Real.sqrt (g m) := by
            have h0 : 0 ≤ Real.sqrt (g 0) := Real.sqrt_nonneg _
            linarith
    have hs₁_tail : ∑ i ∈ s₁_tail, f i / Real.sqrt (g i) ≤ 3 * Real.sqrt a := by
      have hsub : s₁_tail ⊆ {m} := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_singleton]
        omega
      rcases le_or_gt (f m) (3 * g m) with hfm | hfm
      · have hnonneg : ∀ i ∈ ({m} : Finset ℕ), i ∉ s₁_tail → 0 ≤ f i / Real.sqrt (g i) := by
          intro i hi _
          rw [Finset.mem_singleton.mp hi]
          exact div_nonneg (hf_nonneg m (Nat.lt_succ_self m)) (Real.sqrt_nonneg _)
        have hm_le_bound : f m / Real.sqrt (g m) ≤ 3 * Real.sqrt a := by
          have hgm_pos : 0 < g m := hg_pos m (Nat.le_succ m)
          have hsqrt_pos : 0 < Real.sqrt (g m) := Real.sqrt_pos.mpr hgm_pos
          have hfm_nonneg : 0 ≤ f m := hf_nonneg m (Nat.lt_succ_self m)
          have hfm_le_a : f m ≤ a := hf_le m (Nat.lt_succ_self m)
          rw [div_le_iff₀ hsqrt_pos]
          have hsq : f m * f m ≤ (3 * Real.sqrt a * Real.sqrt (g m)) *
              (3 * Real.sqrt a * Real.sqrt (g m)) := by
            calc f m * f m
                ≤ a * (3 * g m) := mul_le_mul hfm_le_a hfm (by linarith) ha
              _ ≤ 9 * a * g m := by
                  have : 0 ≤ a * g m := mul_nonneg ha hgm_pos.le
                  linarith
              _ = (3 * Real.sqrt a * Real.sqrt (g m)) *
                    (3 * Real.sqrt a * Real.sqrt (g m)) := by
                  calc 9 * a * g m
                      = 9 * (Real.sqrt a * Real.sqrt a) *
                          (Real.sqrt (g m) * Real.sqrt (g m)) := by
                        rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt hgm_pos.le]
                    _ = (3 * Real.sqrt a * Real.sqrt (g m)) *
                          (3 * Real.sqrt a * Real.sqrt (g m)) := by ring
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt a) hsqrt_pos.le]
        calc ∑ i ∈ s₁_tail, f i / Real.sqrt (g i)
            ≤ ∑ i ∈ ({m} : Finset ℕ), f i / Real.sqrt (g i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
          _ = f m / Real.sqrt (g m) := Finset.sum_singleton _ m
          _ ≤ 3 * Real.sqrt a := hm_le_bound
      · have hm_not_mem : m ∉ s₁ := by
          rw [Finset.mem_filter]
          exact fun h ↦ absurd h.2 (not_le_of_gt hfm)
        have hm_not_tail : m ∉ s₁_tail := fun h ↦ hm_not_mem (Finset.mem_filter.mp h).1
        have hempty : s₁_tail = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have him : i = m := Finset.mem_singleton.mp (hsub hi)
          exact hm_not_tail (him ▸ hi)
        rw [hempty, Finset.sum_empty]
        positivity
    linarith

/-- Concrete counterexample to the literal un-repaired `2 * a / a₀` upper bound:
for `n = 1`, `a₀ = 100`, `a = 10000`, and `f = fun _ ↦ 10000`, the left-hand side is `1000`
while `2 * a / a₀ + 3 * √a + 3 * √a₀ = 530`. -/
theorem not_sum_div_sqrt_add_lagged_partialSum_le_of_div_a0 :
    let a₀ : ℝ := 100
    let a : ℝ := 10000
    let f : ℕ → ℝ := fun _ ↦ 10000
    ¬ (∑ i ∈ Finset.range 1, f i / Real.sqrt (a₀ + ∑ j ∈ Finset.range i, f j) ≤
      2 * a / a₀ + 3 * Real.sqrt a + 3 * Real.sqrt (a₀ + ∑ i ∈ Finset.range (1 - 1), f i)) := by
  intro a₀ a f h
  have h100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 * 10 by ring, Real.sqrt_mul_self (by positivity)]
  have h10000 : Real.sqrt 10000 = 100 := by
    rw [show (10000 : ℝ) = 100 * 100 by ring, Real.sqrt_mul_self (by positivity)]
  dsimp [a₀, a, f] at h
  simp [h100, h10000] at h
  linarith

/-! ### Smooth-Regime Stopping Time -/

/-- Stopping time counting steps `t < T` at which the learning rate `η t` is at least
`1 / (2 * L)`. -/
noncomputable def stopTime (η : ℕ → ℝ) (L : ℝ) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t ↦ 1 / (2 * L) ≤ η t)).card

/-- Definitional unfolding of `stopTime`. -/
theorem stopTime_def (η : ℕ → ℝ) (L : ℝ) (T : ℕ) :
    stopTime η L T = ((Finset.range T).filter (fun t ↦ 1 / (2 * L) ≤ η t)).card := by rfl

/-- The stopping time `stopTime η L T` never exceeds the horizon `T`. -/
theorem stopTime_le (η : ℕ → ℝ) (L : ℝ) (T : ℕ) :
    stopTime η L T ≤ T :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)

/-- For an antitone learning-rate schedule `η`, every step `t < stopTime η L T` satisfies
`1 / (2 * L) ≤ η t`. -/
theorem le_apply_of_lt_stopTime {η : ℕ → ℝ} (hη : Antitone η) (L : ℝ) {T t : ℕ}
    (ht : t < stopTime η L T) : 1 / (2 * L) ≤ η t := by
  by_contra h
  push Not at h
  have hsub : (Finset.range T).filter (fun k ↦ 1 / (2 * L) ≤ η k) ⊆ Finset.range t := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_range]
    by_contra htk
    push Not at htk
    exact absurd (hk.2.trans (hη htk)) (not_le_of_gt h)
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range t)
  exact absurd hcard (not_le_of_gt ht)

/-- For an antitone learning-rate schedule `η`, every step `t < T` with `stopTime η L T ≤ t`
satisfies `η t < 1 / (2 * L)`. -/
theorem apply_lt_of_stopTime_le {η : ℕ → ℝ} (hη : Antitone η) (L : ℝ) {T t : ℕ}
    (ht : stopTime η L T ≤ t) (htT : t < T) : η t < 1 / (2 * L) := by
  by_contra h
  push Not at h
  have hsub : Finset.range (t + 1) ⊆
      (Finset.range T).filter (fun k ↦ 1 / (2 * L) ≤ η k) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt hk htT, h.trans (hη hk)⟩
  have hcard := (Finset.card_range (t + 1)).symm.trans_le (Finset.card_le_card hsub)
  rw [stopTime_def] at ht
  omega

end Papers.arxiv_2106_10022
