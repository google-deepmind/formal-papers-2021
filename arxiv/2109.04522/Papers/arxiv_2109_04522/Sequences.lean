module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Results for Delayed Asynchronous Sequences

This module formalizes the sequence convergence lemmas for delayed scalar recursions used in the
analysis of asynchronous optimization algorithms.

## Main declarations

- `Papers.arxiv_2109_04522.delayedMax`: maximum of a real sequence over `[k - d, k]` (truncated
  at `0`), together with order and monotonicity lemmas.
- `Papers.arxiv_2109_04522.seq_le_rpow_mul_of_delayed_max`,
  `Papers.arxiv_2109_04522.rpow_inv_one_add_mono`,
  `Papers.arxiv_2109_04522.tendsto_rpow_inv_one_add_atTop`: linear convergence rate under bounded
  delays for delayed-maximum contractions and monotonicity/limit properties of the rate factor.
- `Papers.arxiv_2109_04522.tendsto_zero_of_delayed_max` and
  `Papers.arxiv_2109_04522.tendsto_zero_of_delayed_max_real`: asymptotic convergence to zero when
  `k - τ k → +∞`.
- `Papers.arxiv_2109_04522.seq_le_rate_mul_of_delayed_max` and
  `Papers.arxiv_2109_04522.tendsto_zero_of_rate_delayed_max`: rate bounds via antitone comparison
  functions `Λ : ℝ → ℝ`.
- `Papers.arxiv_2109_04522.seq_le_poly_mul_of_linear_delay`,
  `Papers.arxiv_2109_04522.polyRateExp_antitoneOn`,
  `Papers.arxiv_2109_04522.tendsto_polyRateExp_nhdsLT_one`: polynomial convergence rate under
  linearly growing delays `τ k ≤ α * k + β` and monotonicity/limit properties of the decay
  exponent.
- `Papers.arxiv_2109_04522.cumProd`: cumulative product `Q_k = ∏ l ∈ Finset.range k, q l` and
  its algebraic properties.
- `Papers.arxiv_2109_04522.sum_add_le_of_delayed_sum_one`,
  `Papers.arxiv_2109_04522.sum_le_of_delayed_sum_one`,
  `Papers.arxiv_2109_04522.le_of_delayed_sum_one`: telescoping bounds for delayed-sum recursions
  with unit contraction factor.
- `Papers.arxiv_2109_04522.sum_div_add_le_of_delayed_sum_nonneg`,
  `Papers.arxiv_2109_04522.le_of_delayed_sum_nonneg`,
  `Papers.arxiv_2109_04522.le_and_sum_div_le_of_delayed_sum`: weighted telescoping bounds for
  delayed-sum recursions with contractive factors bounded below by `qMin ∈ (0, 1)`.
- `Papers.arxiv_2109_04522.nonvacuity_delayed_sequences`: concrete instantiation of the sequence
  bounds on strictly positive geometric sequences.

## Source correspondence

Formalizes Section 3 (``) and Appendix B
(``, ``,
``) of arXiv:2109.04522v2:

- Lemma 3.1 (`` and rate-parameter remark):
  `seq_le_rpow_mul_of_delayed_max`, `rpow_inv_one_add_mono`, `tendsto_rpow_inv_one_add_atTop`.
- Lemma 3.2 (``): `tendsto_zero_of_delayed_max`,
  `tendsto_zero_of_delayed_max_real`.
- Lemma 3.3 (``): `seq_le_rate_mul_of_delayed_max`,
  `tendsto_zero_of_rate_delayed_max` (stated without the superfluous `q + p < 1` hypothesis).
- Corollary 3.4 (`` and rate-parameter remark):
  `seq_le_poly_mul_of_linear_delay` (with explicit `0 < q + p` guarding `Real.log (q + p)`),
  `polyRateExp_antitoneOn`, `tendsto_polyRateExp_nhdsLT_one`.
- Lemma 3.5 (``): `cumProd`, `sum_add_le_of_delayed_sum_one`,
  `sum_le_of_delayed_sum_one`, `le_of_delayed_sum_one`, `sum_div_add_le_of_delayed_sum_nonneg`,
  `le_of_delayed_sum_nonneg`, `le_and_sum_div_le_of_delayed_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

/-! ### Delayed maximum -/

/-- The maximum of a real sequence `V` over the delayed index window `[(k - d)_+, k]`. -/
def delayedMax (V : ℕ → ℝ) (k d : ℕ) : ℝ :=
  (Finset.Icc (k - d) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k d)) V

/-- Definitional unfolding of `delayedMax`. -/
theorem delayedMax_def (V : ℕ → ℝ) (k d : ℕ) :
    delayedMax V k d = (Finset.Icc (k - d) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k d)) V :=
  rfl

/-- Every term `V l` with `k - d ≤ l ≤ k` is bounded above by `delayedMax V k d`. -/
theorem le_delayedMax (V : ℕ → ℝ) {k d l : ℕ} (hl₁ : k - d ≤ l) (hl₂ : l ≤ k) :
    V l ≤ delayedMax V k d :=
  Finset.le_sup' V (Finset.mem_Icc.mpr ⟨hl₁, hl₂⟩)

/-- Characterization of an upper bound on `delayedMax V k d`. -/
theorem delayedMax_le_iff {V : ℕ → ℝ} {k d : ℕ} {c : ℝ} :
    delayedMax V k d ≤ c ↔ ∀ l, k - d ≤ l → l ≤ k → V l ≤ c := by
  rw [delayedMax_def, Finset.sup'_le_iff]
  simp only [Finset.mem_Icc, and_imp]

/-- The current term `V k` is bounded above by `delayedMax V k d`. -/
theorem self_le_delayedMax (V : ℕ → ℝ) (k d : ℕ) : V k ≤ delayedMax V k d :=
  le_delayedMax V (Nat.sub_le k d) le_rfl

/-- If `V` is non-negative, then `delayedMax V k d` is non-negative. -/
theorem delayedMax_nonneg {V : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) (k d : ℕ) :
    0 ≤ delayedMax V k d :=
  le_trans (hV k) (self_le_delayedMax V k d)

/-- `delayedMax V k d` is monotone in the delay bound `d`. -/
theorem delayedMax_mono_delay (V : ℕ → ℝ) {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    delayedMax V k d₁ ≤ delayedMax V k d₂ :=
  delayedMax_le_iff.mpr fun _ hl₁ hl₂ ↦
    le_delayedMax V (le_trans (Nat.sub_le_sub_left hd k) hl₁) hl₂

@[simp]
theorem delayedMax_zero (V : ℕ → ℝ) (k : ℕ) : delayedMax V k 0 = V k := by
  apply le_antisymm
  · exact delayedMax_le_iff.mpr fun l hl₁ hl₂ ↦ by
      have hl : l = k := by omega
      rw [hl]
  · exact self_le_delayedMax V k 0

@[simp]
theorem delayedMax_zero_index (V : ℕ → ℝ) (d : ℕ) : delayedMax V 0 d = V 0 := by
  apply le_antisymm
  · exact delayedMax_le_iff.mpr fun l _ hl₂ ↦ by
      have hl : l = 0 := Nat.eq_zero_of_le_zero hl₂
      rw [hl]
  · exact self_le_delayedMax V 0 d

/-! ### Delayed-maximum contractions with bounded delays -/

/-- A non-negative sequence satisfying the delayed-maximum contraction
`V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)` with `q, p ≥ 0`, `q + p < 1`, and bounded delays
`τ k ≤ τMax` decays geometrically at rate `(q + p) ^ (1 / (1 + τMax))`. -/
theorem seq_le_rpow_mul_of_delayed_max {V : ℕ → ℝ} {q p : ℝ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hV : ∀ k, 0 ≤ V k) (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp : q + p < 1)
    (hτ : ∀ k, τ k ≤ τMax)
    (hrec : ∀ k, V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)) :
    ∀ k : ℕ, V k ≤ ((q + p) ^ (1 / ((1 + τMax : ℕ) : ℝ))) ^ k * V 0 := by
  have hqp_nonneg : 0 ≤ q + p := add_nonneg hq hp
  rcases eq_or_lt_of_le hqp_nonneg with hzero | hpos
  · have hq0 : q = 0 := by linarith
    have hp0 : p = 0 := by linarith
    have hexp_ne : (1 / ((1 + τMax : ℕ) : ℝ)) ≠ 0 := by positivity
    intro k
    cases k with
    | zero => simp
    | succ n =>
      rw [← hzero, Real.zero_rpow hexp_ne, zero_pow (Nat.succ_ne_zero n), zero_mul]
      have hstep := hrec n
      rw [hq0, hp0, zero_mul, zero_mul, add_zero] at hstep
      exact hstep
  · set ρ : ℝ := (q + p) ^ (1 / ((1 + τMax : ℕ) : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hpos _
    have hρ_le_one : ρ ≤ 1 := Real.rpow_le_one hqp_nonneg (le_of_lt hqp) (by positivity)
    have hρ_pow : ρ ^ (1 + τMax) = q + p := by
      have hcast : ((1 + τMax : ℕ) : ℝ) ≠ 0 := by positivity
      calc ρ ^ (1 + τMax)
          = ρ ^ ((1 + τMax : ℕ) : ℝ) := (Real.rpow_natCast ρ (1 + τMax)).symm
        _ = (q + p) ^ ((1 / ((1 + τMax : ℕ) : ℝ)) * ((1 + τMax : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul hqp_nonneg]
        _ = (q + p) ^ (1 : ℝ) := by rw [one_div_mul_cancel hcast]
        _ = q + p := Real.rpow_one (q + p)
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp
      | succ n =>
        have hVn : V n ≤ ρ ^ (n - τMax) * V 0 :=
          le_trans (ih n (Nat.lt_succ_self n))
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le_one (Nat.sub_le n τMax)) (hV 0))
        have hmax : delayedMax V n (τ n) ≤ ρ ^ (n - τMax) * V 0 :=
          delayedMax_le_iff.mpr fun l hl₁ hl₂ ↦
            le_trans (ih l (Nat.lt_succ_of_le hl₂))
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le_one
                  (le_trans (Nat.sub_le_sub_left (hτ n) n) hl₁))
                (hV 0))
        have hstep : V (n + 1) ≤ (q + p) * (ρ ^ (n - τMax) * V 0) := by
          calc V (n + 1)
              ≤ q * V n + p * delayedMax V n (τ n) := hrec n
            _ ≤ q * (ρ ^ (n - τMax) * V 0) + p * (ρ ^ (n - τMax) * V 0) :=
                add_le_add (mul_le_mul_of_nonneg_left hVn hq) (mul_le_mul_of_nonneg_left hmax hp)
            _ = (q + p) * (ρ ^ (n - τMax) * V 0) := by ring
        have hpow_le : (q + p) * ρ ^ (n - τMax) ≤ ρ ^ (n + 1) := by
          rw [← hρ_pow, ← pow_add]
          exact pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le_one (by omega)
        calc V (n + 1)
            ≤ (q + p) * (ρ ^ (n - τMax) * V 0) := hstep
          _ = ((q + p) * ρ ^ (n - τMax)) * V 0 := by ring
          _ ≤ ρ ^ (n + 1) * V 0 := mul_le_mul_of_nonneg_right hpow_le (hV 0)

/-- For `ρ₀ ∈ (0, 1]`, the bounded-delay geometric rate factor `τ ↦ ρ₀ ^ (1 / (1 + τ))` is
monotone non-decreasing in the delay bound `τ : ℕ`. -/
theorem rpow_inv_one_add_mono {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    Monotone (fun τ : ℕ ↦ ρ₀ ^ (1 / (1 + (τ : ℝ)))) := by
  intro τ₁ τ₂ hτ
  have hcast : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := Nat.cast_le.mpr hτ
  have hpos₁ : (0 : ℝ) < 1 + (τ₁ : ℝ) := by positivity
  have hexp : 1 / (1 + (τ₂ : ℝ)) ≤ 1 / (1 + (τ₁ : ℝ)) :=
    one_div_le_one_div_of_le hpos₁ (by linarith)
  exact Real.rpow_le_rpow_of_exponent_ge hρ₀_pos hρ₀_le hexp

/-- For any positive base `ρ₀ > 0`, the bounded-delay geometric rate factor
`τ ↦ ρ₀ ^ (1 / (1 + τ))` tends to `1` as the delay bound `τ → +∞`. -/
theorem tendsto_rpow_inv_one_add_atTop {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) :
    Filter.Tendsto (fun τ : ℕ ↦ ρ₀ ^ (1 / (1 + (τ : ℝ)))) Filter.atTop (nhds 1) := by
  have heq : (fun τ : ℕ ↦ ρ₀ ^ (1 / (1 + (τ : ℝ)))) =
      fun τ : ℕ ↦ Real.exp (Real.log ρ₀ * (1 / (1 + (τ : ℝ)))) := by
    ext τ
    exact Real.rpow_def_of_pos hρ₀_pos _
  rw [heq]
  have hexp : Filter.Tendsto (fun τ : ℕ ↦ 1 / (1 + (τ : ℝ))) Filter.atTop (nhds 0) := by
    simpa [add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmul :
      Filter.Tendsto (fun τ : ℕ ↦ Real.log ρ₀ * (1 / (1 + (τ : ℝ)))) Filter.atTop (nhds 0) := by
    simpa using hexp.const_mul (Real.log ρ₀)
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hmul

/-! ### Asymptotic convergence under unbounded delays -/

/-- If `V ≥ 0` satisfies `V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)` with `q, p ≥ 0`,
`q + p < 1`, and `k - τ k → +∞` in `ℕ`, then `V k → 0` as `k → +∞`. -/
theorem tendsto_zero_of_delayed_max {V : ℕ → ℝ} {q p : ℝ} {τ : ℕ → ℕ}
    (hV : ∀ k, 0 ≤ V k) (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp : q + p < 1)
    (hrec : ∀ k, V (k + 1) ≤ q * V k + p * delayedMax V k (τ k))
    (hτ : Filter.Tendsto (fun k ↦ k - τ k) Filter.atTop Filter.atTop) :
    Filter.Tendsto V Filter.atTop (nhds 0) := by
  have hbound : ∀ k, V k ≤ V 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact le_rfl
      | succ n =>
        have hVn : V n ≤ V 0 := ih n (Nat.lt_succ_self n)
        have hmax : delayedMax V n (τ n) ≤ V 0 :=
          delayedMax_le_iff.mpr fun l _ hl₂ ↦ ih l (Nat.lt_succ_of_le hl₂)
        calc V (n + 1)
            ≤ q * V n + p * delayedMax V n (τ n) := hrec n
          _ ≤ q * V 0 + p * V 0 :=
              add_le_add (mul_le_mul_of_nonneg_left hVn hq) (mul_le_mul_of_nonneg_left hmax hp)
          _ = (q + p) * V 0 := by ring
          _ ≤ 1 * V 0 := mul_le_mul_of_nonneg_right (le_of_lt hqp) (hV 0)
          _ = V 0 := one_mul (V 0)
  have hstage : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, V k ≤ (q + p) ^ m * V 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun k _ ↦ ?_⟩
      simpa using hbound k
    | succ m ih =>
      rcases ih with ⟨K, hK⟩
      rcases (Filter.tendsto_atTop_atTop.mp hτ) K with ⟨K₁, hK₁⟩
      refine ⟨max K K₁ + 1, fun k hk ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hnK : K ≤ n := le_trans (le_max_left K K₁) (Nat.le_of_succ_le_succ hk)
      have hnK₁ : K₁ ≤ n := le_trans (le_max_right K K₁) (Nat.le_of_succ_le_succ hk)
      have hVn : V n ≤ (q + p) ^ m * V 0 := hK n hnK
      have hmax : delayedMax V n (τ n) ≤ (q + p) ^ m * V 0 :=
        delayedMax_le_iff.mpr fun l hl₁ _ ↦ hK l (le_trans (hK₁ n hnK₁) hl₁)
      calc V (n + 1)
          ≤ q * V n + p * delayedMax V n (τ n) := hrec n
        _ ≤ q * ((q + p) ^ m * V 0) + p * ((q + p) ^ m * V 0) :=
            add_le_add (mul_le_mul_of_nonneg_left hVn hq) (mul_le_mul_of_nonneg_left hmax hp)
        _ = (q + p) ^ (m + 1) * V 0 := by rw [pow_succ']; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (q + p) ^ m * V 0) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (add_nonneg hq hp) hqp).mul_const (V 0)
    simpa using h0
  rcases Filter.eventually_atTop.mp (hpow.eventually (Iio_mem_nhds hε)) with ⟨m, hm⟩
  rcases hstage m with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV k)]
  exact lt_of_le_of_lt (hK k hk) (hm m le_rfl)

/-- Version of `tendsto_zero_of_delayed_max` assuming `(k : ℝ) - (τ k : ℝ) → +∞` in `ℝ`. -/
theorem tendsto_zero_of_delayed_max_real {V : ℕ → ℝ} {q p : ℝ} {τ : ℕ → ℕ}
    (hV : ∀ k, 0 ≤ V k) (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp : q + p < 1)
    (hrec : ∀ k, V (k + 1) ≤ q * V k + p * delayedMax V k (τ k))
    (hτ : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) - (τ k : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto V Filter.atTop (nhds 0) := by
  refine tendsto_zero_of_delayed_max hV hq hp hqp hrec ?_
  rw [Filter.tendsto_atTop_atTop]
  intro N
  rcases (Filter.tendsto_atTop_atTop.mp hτ) (N : ℝ) with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  have hreal : (N : ℝ) + (τ k : ℝ) ≤ (k : ℝ) := by linarith [hK k hk]
  have hnat : N + τ k ≤ k := by exact_mod_cast hreal
  exact Nat.le_sub_of_add_le hnat

/-! ### Comparison-function rate bounds and polynomial rates under linear delays -/

/-- Comparison-function bound for delayed-maximum recursions: if `V ≥ 0` satisfies
`V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)` with `q, p ≥ 0`, and `Λ : ℝ → ℝ` is antitone
with `Λ 0 = 1` and `(q + p) * Λ (k - τ k) ≤ Λ (k + 1)` for all `k`, then `V k ≤ Λ k * V 0` for
all `k`. -/
theorem seq_le_rate_mul_of_delayed_max {V : ℕ → ℝ} {q p : ℝ} {τ : ℕ → ℕ} {Λ : ℝ → ℝ}
    (hV : ∀ k, 0 ≤ V k) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hΛ₀ : Λ 0 = 1) (hΛ_anti : Antitone Λ)
    (hΛ_rec : ∀ k : ℕ, (q + p) * Λ ((k : ℝ) - (τ k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ))
    (hrec : ∀ k, V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)) :
    ∀ k : ℕ, V k ≤ Λ (k : ℝ) * V 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp [hΛ₀]
    | succ n =>
      have hsub_le : (n : ℝ) - (τ n : ℝ) ≤ ((n - τ n : ℕ) : ℝ) := by
        by_cases hle : τ n ≤ n
        · rw [Nat.cast_sub hle]
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
          have hlt : (n : ℝ) < (τ n : ℝ) := by exact_mod_cast lt_of_not_ge hle
          linarith
      have hVn : V n ≤ Λ ((n : ℝ) - (τ n : ℝ)) * V 0 :=
        le_trans (ih n (Nat.lt_succ_self n))
          (mul_le_mul_of_nonneg_right
            (hΛ_anti (by linarith [Nat.cast_nonneg (α := ℝ) (τ n)])) (hV 0))
      have hmax : delayedMax V n (τ n) ≤ Λ ((n : ℝ) - (τ n : ℝ)) * V 0 :=
        delayedMax_le_iff.mpr fun l hl₁ hl₂ ↦
          le_trans (ih l (Nat.lt_succ_of_le hl₂))
            (mul_le_mul_of_nonneg_right
              (hΛ_anti (le_trans hsub_le (by exact_mod_cast hl₁))) (hV 0))
      calc V (n + 1)
          ≤ q * V n + p * delayedMax V n (τ n) := hrec n
        _ ≤ q * (Λ ((n : ℝ) - (τ n : ℝ)) * V 0) + p * (Λ ((n : ℝ) - (τ n : ℝ)) * V 0) :=
            add_le_add (mul_le_mul_of_nonneg_left hVn hq) (mul_le_mul_of_nonneg_left hmax hp)
        _ = ((q + p) * Λ ((n : ℝ) - (τ n : ℝ))) * V 0 := by ring
        _ ≤ Λ ((n + 1 : ℕ) : ℝ) * V 0 := mul_le_mul_of_nonneg_right (hΛ_rec n) (hV 0)

/-- If, in addition to the hypotheses of `seq_le_rate_mul_of_delayed_max`, the comparison function
satisfies `Λ k → 0` as `k → +∞`, then `V k → 0`. -/
theorem tendsto_zero_of_rate_delayed_max {V : ℕ → ℝ} {q p : ℝ} {τ : ℕ → ℕ} {Λ : ℝ → ℝ}
    (hV : ∀ k, 0 ≤ V k) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hΛ₀ : Λ 0 = 1) (hΛ_anti : Antitone Λ)
    (hΛ_rec : ∀ k : ℕ, (q + p) * Λ ((k : ℝ) - (τ k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ))
    (hΛ_lim : Filter.Tendsto (fun k : ℕ ↦ Λ (k : ℝ)) Filter.atTop (nhds 0))
    (hrec : ∀ k, V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)) :
    Filter.Tendsto V Filter.atTop (nhds 0) := by
  have hle := seq_le_rate_mul_of_delayed_max hV hq hp hΛ₀ hΛ_anti hΛ_rec hrec
  have htop : Filter.Tendsto (fun k : ℕ ↦ Λ (k : ℝ) * V 0) Filter.atTop (nhds 0) := by
    simpa using hΛ_lim.mul_const (V 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hV hle

/-- Polynomial convergence bound under linearly growing delays: if `V ≥ 0` satisfies
`V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)` with `q, p ≥ 0`, `0 < q + p < 1`, and
`τ k ≤ α * k + β` for `α ∈ (0, 1)` and `β ≥ 0`, then
`V k ≤ (α * k / (1 - α + β) + 1) ^ (-log (q + p) / log (1 - α)) * V 0` for all `k`. -/
theorem seq_le_poly_mul_of_linear_delay {V : ℕ → ℝ} {q p α β : ℝ} {τ : ℕ → ℕ}
    (hV : ∀ k, 0 ≤ V k) (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp_pos : 0 < q + p) (hqp : q + p < 1)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 ≤ β)
    (hτ : ∀ k : ℕ, (τ k : ℝ) ≤ α * k + β)
    (hrec : ∀ k, V (k + 1) ≤ q * V k + p * delayedMax V k (τ k)) :
    ∀ k : ℕ,
      V k ≤ (α * (k : ℝ) / (1 - α + β) + 1) ^ (-(Real.log (q + p) / Real.log (1 - α))) * V 0 := by
  have hqp_nonneg : 0 ≤ q + p := le_of_lt hqp_pos
  set η : ℝ := Real.log (q + p) / Real.log (1 - α)
  have h1α_pos : 0 < 1 - α := by linarith
  have h1α_lt : 1 - α < 1 := by linarith
  have hdenom_pos : 0 < 1 - α + β := by linarith
  have hlog_qp_neg : Real.log (q + p) < 0 := Real.log_neg hqp_pos hqp
  have hlog_1α_neg : Real.log (1 - α) < 0 := Real.log_neg h1α_pos h1α_lt
  have hη_pos : 0 < η := div_pos_of_neg_of_neg hlog_qp_neg hlog_1α_neg
  let Λ : ℝ → ℝ := fun t ↦ (α * max t (-β) / (1 - α + β) + 1) ^ (-η)
  have hbase_pos : ∀ t : ℝ, 0 < α * max t (-β) / (1 - α + β) + 1 := by
    intro t
    have hmax : -β ≤ max t (-β) := le_max_right t (-β)
    have hnum : 0 < α * max t (-β) + (1 - α + β) := by nlinarith
    have heq : α * max t (-β) / (1 - α + β) + 1 =
        (α * max t (-β) + (1 - α + β)) / (1 - α + β) := by
      field_simp [ne_of_gt hdenom_pos]
    rw [heq]
    exact div_pos hnum hdenom_pos
  have hΛ₀ : Λ 0 = 1 := by
    change (α * max (0 : ℝ) (-β) / (1 - α + β) + 1) ^ (-η) = 1
    rw [max_eq_left (by linarith : -β ≤ 0), mul_zero, zero_div, zero_add, Real.one_rpow]
  have hΛ_anti : Antitone Λ := by
    intro s t hst
    change (α * max t (-β) / (1 - α + β) + 1) ^ (-η) ≤
      (α * max s (-β) / (1 - α + β) + 1) ^ (-η)
    have hle_base : α * max s (-β) / (1 - α + β) + 1 ≤ α * max t (-β) / (1 - α + β) + 1 := by
      have hm : max s (-β) ≤ max t (-β) := max_le_max_right (-β) hst
      have hmul : α * max s (-β) ≤ α * max t (-β) := mul_le_mul_of_nonneg_left hm (le_of_lt hα₀)
      linarith [div_le_div_of_nonneg_right hmul (le_of_lt hdenom_pos)]
    exact Real.rpow_le_rpow_of_nonpos (hbase_pos s) hle_base (by linarith)
  have hfactor : (q + p) * (1 - α) ^ (-η) = 1 := by
    rw [Real.rpow_def_of_pos h1α_pos]
    have hmul : Real.log (1 - α) * -η = -Real.log (q + p) := by
      simp only [η]
      have hne : Real.log (1 - α) ≠ 0 := ne_of_lt hlog_1α_neg
      field_simp [hne]
    rw [hmul, Real.exp_neg, Real.exp_log hqp_pos]
    field_simp [ne_of_gt hqp_pos]
  have hΛ_rec : ∀ k : ℕ, (q + p) * Λ ((k : ℝ) - (τ k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlower : (1 - α) * (k : ℝ) - β ≤ (k : ℝ) - (τ k : ℝ) := by linarith [hτ k]
    have h1 : Λ ((k : ℝ) - (τ k : ℝ)) ≤ Λ ((1 - α) * (k : ℝ) - β) := hΛ_anti hlower
    have hge_negβ₁ : -β ≤ (1 - α) * (k : ℝ) - β := by nlinarith
    have hge_negβ₂ : -β ≤ ((k + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
      linarith
    have hbase_rel : α * ((1 - α) * (k : ℝ) - β) / (1 - α + β) + 1 =
        (1 - α) * (α * ((k + 1 : ℕ) : ℝ) / (1 - α + β) + 1) := by
      push_cast
      field_simp [ne_of_gt hdenom_pos]
      ring
    have hbase2_nonneg : 0 ≤ α * ((k + 1 : ℕ) : ℝ) / (1 - α + β) + 1 := by
      have hpos2 := hbase_pos ((k + 1 : ℕ) : ℝ)
      rw [max_eq_left hge_negβ₂] at hpos2
      exact le_of_lt hpos2
    have heq_step : (q + p) * Λ ((1 - α) * (k : ℝ) - β) = Λ ((k + 1 : ℕ) : ℝ) := by
      change (q + p) * (α * max ((1 - α) * (k : ℝ) - β) (-β) / (1 - α + β) + 1) ^ (-η) =
        (α * max ((k + 1 : ℕ) : ℝ) (-β) / (1 - α + β) + 1) ^ (-η)
      rw [max_eq_left hge_negβ₁, max_eq_left hge_negβ₂, hbase_rel,
        Real.mul_rpow (le_of_lt h1α_pos) hbase2_nonneg, ← mul_assoc, hfactor, one_mul]
    calc (q + p) * Λ ((k : ℝ) - (τ k : ℝ))
        ≤ (q + p) * Λ ((1 - α) * (k : ℝ) - β) :=
          mul_le_mul_of_nonneg_left h1 hqp_nonneg
      _ = Λ ((k + 1 : ℕ) : ℝ) := heq_step
  have hmain := seq_le_rate_mul_of_delayed_max hV hq hp hΛ₀ hΛ_anti hΛ_rec hrec
  intro k
  have hk_bound := hmain k
  have hge_negβ : -β ≤ (k : ℝ) := le_trans (by linarith) (Nat.cast_nonneg k)
  simpa [Λ, max_eq_left hge_negβ] using hk_bound

/-- For `qp ∈ (0, 1)`, the polynomial decay exponent `α ↦ -log qp / log (1 / (1 - α))` under
linearly growing delays is antitone on `Set.Ioo 0 1`. -/
theorem polyRateExp_antitoneOn {qp : ℝ} (hqp_pos : 0 < qp) (hqp_lt : qp < 1) :
    AntitoneOn (fun α : ℝ ↦ -Real.log qp / Real.log (1 / (1 - α))) (Set.Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  have hnum : 0 ≤ -Real.log qp := (neg_pos.mpr (Real.log_neg hqp_pos hqp_lt)).le
  have hsub₂ : 0 < 1 - α₂ := sub_pos.mpr hα₂.2
  have hsub_le : 1 - α₂ ≤ 1 - α₁ := sub_le_sub_left hle 1
  have hdiv₁_gt : 1 < 1 / (1 - α₁) :=
    (one_lt_div (sub_pos.mpr hα₁.2)).mpr (sub_lt_self 1 hα₁.1)
  have hdiv_le : 1 / (1 - α₁) ≤ 1 / (1 - α₂) :=
    one_div_le_one_div_of_le hsub₂ hsub_le
  have hlog₁_pos : 0 < Real.log (1 / (1 - α₁)) := Real.log_pos hdiv₁_gt
  have hlog_le : Real.log (1 / (1 - α₁)) ≤ Real.log (1 / (1 - α₂)) :=
    Real.log_le_log (lt_trans zero_lt_one hdiv₁_gt) hdiv_le
  exact div_le_div_of_nonneg_left hnum hlog₁_pos hlog_le

/-- For `qp ∈ (0, 1)`, the polynomial decay exponent `α ↦ -log qp / log (1 / (1 - α))` tends to `0`
as the delay growth rate `α → 1` within `Set.Iio 1`. -/
theorem tendsto_polyRateExp_nhdsLT_one {qp : ℝ} (hqp_pos : 0 < qp) (hqp_lt : qp < 1) :
    Filter.Tendsto (fun α : ℝ ↦ -Real.log qp / Real.log (1 / (1 - α)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnum : 0 < -Real.log qp := neg_pos.mpr (Real.log_neg hqp_pos hqp_lt)
  let B : ℝ := -Real.log qp / ε + 1
  have hB_pos : 0 < B := add_pos (div_pos hnum hε) zero_lt_one
  have hmem : Set.Ioi (1 - Real.exp (-B)) ∩ Set.Iio 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self 1 (Real.exp_pos (-B)))))
      self_mem_nhdsWithin
  refine Filter.mem_of_superset hmem fun α hα ↦ ?_
  have hsub_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hsub_lt : 1 - α < Real.exp (-B) := by
    have hgt : 1 - Real.exp (-B) < α := hα.1
    linarith
  have hexp_le : Real.exp B ≤ 1 / (1 - α) := by
    rw [le_div_iff₀ hsub_pos]
    calc Real.exp B * (1 - α)
        ≤ Real.exp B * Real.exp (-B) :=
          mul_le_mul_of_nonneg_left hsub_lt.le (Real.exp_pos B).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog_ge : B ≤ Real.log (1 / (1 - α)) := by
    have hle := Real.log_le_log (Real.exp_pos B) hexp_le
    rwa [Real.log_exp] at hle
  have hlog_pos : 0 < Real.log (1 / (1 - α)) := lt_of_lt_of_le hB_pos hlog_ge
  have hval_nonneg : 0 ≤ -Real.log qp / Real.log (1 / (1 - α)) :=
    div_nonneg hnum.le hlog_pos.le
  have hdiv_le : -Real.log qp / Real.log (1 / (1 - α)) ≤ -Real.log qp / B :=
    div_le_div_of_nonneg_left hnum.le hB_pos hlog_ge
  have hB_lt : -Real.log qp / B < ε := by
    rw [div_lt_iff₀ hB_pos]
    have hmul : ε * B = -Real.log qp + ε := by
      dsimp only [B]
      field_simp [hε.ne']
    linarith
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hval_nonneg]
  exact lt_of_le_of_lt hdiv_le hB_lt

/-! ### Cumulative products and delayed-sum recursions -/

/-- Cumulative product `Q_k = ∏ l ∈ Finset.range k, q l` (with `Q_0 = 1`). -/
def cumProd (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ l ∈ Finset.range k, q l

/-- Definitional unfolding of `cumProd`. -/
theorem cumProd_def (q : ℕ → ℝ) (k : ℕ) :
    cumProd q k = ∏ l ∈ Finset.range k, q l :=
  rfl

@[simp]
theorem cumProd_zero (q : ℕ → ℝ) : cumProd q 0 = 1 := by
  simp [cumProd_def]

@[simp]
theorem cumProd_succ (q : ℕ → ℝ) (k : ℕ) : cumProd q (k + 1) = cumProd q k * q k := by
  simp [cumProd_def, Finset.prod_range_succ]

/-- If every factor `q l` is strictly positive, then `cumProd q k` is strictly positive. -/
theorem cumProd_pos {q : ℕ → ℝ} (hq : ∀ l, 0 < q l) (k : ℕ) : 0 < cumProd q k := by
  rw [cumProd_def]
  exact Finset.prod_pos fun l _ ↦ hq l

/-- If `0 ≤ q l ≤ 1` for all `l`, then `cumProd q k ≤ 1` for all `k`. -/
theorem cumProd_le_one {q : ℕ → ℝ} (hq₀ : ∀ l, 0 ≤ q l) (hq₁ : ∀ l, q l ≤ 1) (k : ℕ) :
    cumProd q k ≤ 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [cumProd_succ]
    calc cumProd q n * q n
        ≤ 1 * q n := mul_le_mul_of_nonneg_right ih (hq₀ n)
      _ = q n := one_mul (q n)
      _ ≤ 1 := hq₁ n

@[simp]
theorem cumProd_const (c : ℝ) (k : ℕ) : cumProd (fun _ ↦ c) k = c ^ k := by
  simp [cumProd_def]

/-- Splitting `cumProd q (m + n)` into `cumProd q m` times the tail product of length `n`. -/
theorem cumProd_add (q : ℕ → ℝ) (m n : ℕ) :
    cumProd q (m + n) = cumProd q m * ∏ l ∈ Finset.range n, q (m + l) := by
  rw [cumProd_def, cumProd_def, Finset.prod_range_add]

/-- Double-sum rearrangement bounding a weighted delayed sum by a forward-shifted sum over the
bounded delay window `0 ≤ d ≤ τMax`. -/
private lemma sum_delayed_sum_le {W a : ℕ → ℝ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hW : ∀ k, 0 ≤ W k) (ha : ∀ k, 0 ≤ a k) (hτ : ∀ k, τ k ≤ τMax) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), a k * ∑ l ∈ Finset.Icc (k - τ k) k, W l ≤
      ∑ l ∈ Finset.range (K + 1), (∑ d ∈ Finset.range (τMax + 1), a (l + d)) * W l := by
  classical
  let s : Finset ((_ : ℕ) × ℕ) := (Finset.range (K + 1)).sigma fun k ↦ Finset.Icc (k - τ k) k
  let t : Finset (ℕ × ℕ) := (Finset.range (K + 1)) ×ˢ (Finset.range (τMax + 1))
  let f : ((_ : ℕ) × ℕ) → ℕ × ℕ := fun x ↦ (x.2, x.1 - x.2)
  have hsub : s.image f ⊆ t := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨k, l⟩, hkl, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hkl
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [f] at hkl ⊢
    have hτk := hτ k
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn f s := by
    intro ⟨k₁, l₁⟩ h₁ ⟨k₂, l₂⟩ h₂ hfeq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
    dsimp only [f] at h₁ h₂ hfeq
    have hfst : l₁ = l₂ := congrArg Prod.fst hfeq
    have hsnd : k₁ - l₁ = k₂ - l₂ := congrArg Prod.snd hfeq
    have hk : k₁ = k₂ := by omega
    subst hk
    subst hfst
    rfl
  have hlhs :
      ∑ k ∈ Finset.range (K + 1), a k * ∑ l ∈ Finset.Icc (k - τ k) k, W l =
        ∑ x ∈ s, a x.1 * W x.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have himg :
      ∑ x ∈ s, a x.1 * W x.2 = ∑ y ∈ s.image f, a (y.1 + y.2) * W y.1 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
    rw [Finset.mem_sigma, Finset.mem_Icc] at hkl
    have hadd : l + (k - l) = k := Nat.add_sub_of_le hkl.2.2
    simp only [f, hadd]
  have hrhs :
      ∑ y ∈ t, a (y.1 + y.2) * W y.1 =
        ∑ l ∈ Finset.range (K + 1), (∑ d ∈ Finset.range (τMax + 1), a (l + d)) * W l := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
  calc ∑ k ∈ Finset.range (K + 1), a k * ∑ l ∈ Finset.Icc (k - τ k) k, W l
      = ∑ x ∈ s, a x.1 * W x.2 := hlhs
    _ = ∑ y ∈ s.image f, a (y.1 + y.2) * W y.1 := himg
    _ ≤ ∑ y ∈ t, a (y.1 + y.2) * W y.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ mul_nonneg (ha _) (hW _)
    _ = ∑ l ∈ Finset.range (K + 1), (∑ d ∈ Finset.range (τMax + 1), a (l + d)) * W l := hrhs

/-- Core telescoping bound for weighted delayed-sum recursions. -/
private lemma sum_div_add_le_core {V W X q p r e : ℕ → ℝ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hW : ∀ k, 0 ≤ W k) (hq : ∀ k, 0 < q k) (hp : ∀ k, 0 ≤ p k)
    (hτ : ∀ k, τ k ≤ τMax)
    (hcond : ∀ k,
      ∑ d ∈ Finset.range (τMax + 1), p (k + d) / cumProd q (k + d + 1) ≤
        r k / cumProd q (k + 1))
    (hrec : ∀ k,
      X k + V (k + 1) ≤
        q k * V k + p k * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r k * W k + e k)
    (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), X k / cumProd q (k + 1)) +
        V (K + 1) / cumProd q (K + 1) ≤
      V 0 + ∑ k ∈ Finset.range (K + 1), e k / cumProd q (k + 1) := by
  have hstep : ∀ k,
      X k / cumProd q (k + 1) + (V (k + 1) / cumProd q (k + 1) - V k / cumProd q k) ≤
        (p k / cumProd q (k + 1)) * (∑ l ∈ Finset.Icc (k - τ k) k, W l) -
          (r k / cumProd q (k + 1)) * W k + e k / cumProd q (k + 1) := by
    intro k
    have hQpos : 0 < cumProd q (k + 1) := cumProd_pos hq (k + 1)
    have hdiv := div_le_div_of_nonneg_right (hrec k) (le_of_lt hQpos)
    have hcancel : q k * V k / cumProd q (k + 1) = V k / cumProd q k := by
      rw [cumProd_succ]
      have hqk_ne : q k ≠ 0 := ne_of_gt (hq k)
      have hQk_ne : cumProd q k ≠ 0 := ne_of_gt (cumProd_pos hq k)
      field_simp [hqk_ne, hQk_ne]
    have hlin :
        X k / cumProd q (k + 1) + V (k + 1) / cumProd q (k + 1) ≤
          V k / cumProd q k +
            (p k / cumProd q (k + 1)) * (∑ l ∈ Finset.Icc (k - τ k) k, W l) -
            (r k / cumProd q (k + 1)) * W k + e k / cumProd q (k + 1) := by
      have hdiv' :
          X k / cumProd q (k + 1) + V (k + 1) / cumProd q (k + 1) ≤
            q k * V k / cumProd q (k + 1) +
              (p k / cumProd q (k + 1)) * (∑ l ∈ Finset.Icc (k - τ k) k, W l) -
              (r k / cumProd q (k + 1)) * W k + e k / cumProd q (k + 1) := by
        simpa [add_div, sub_div, mul_div_right_comm] using hdiv
      rwa [hcancel] at hdiv'
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ ↦ hstep k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k ↦ V k / cumProd q k) (K + 1),
    cumProd_zero, div_one, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have ha : ∀ k, 0 ≤ p k / cumProd q (k + 1) := fun k ↦
    div_nonneg (hp k) (le_of_lt (cumProd_pos hq (k + 1)))
  have hdouble := sum_delayed_sum_le hW ha hτ K
  have hW_le :
      ∑ l ∈ Finset.range (K + 1),
          (∑ d ∈ Finset.range (τMax + 1), p (l + d) / cumProd q (l + d + 1)) * W l ≤
        ∑ l ∈ Finset.range (K + 1), (r l / cumProd q (l + 1)) * W l :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hcond l) (hW l)
  linarith

/-- Combined telescoping bound for a delayed-sum recursion with unit contraction factor (`q_k = 1`):
if `W_k, p_k ≥ 0`, `τ_k ≤ τMax`, and `∑_{d=0}^{τMax} p_{k + d} ≤ r_k`, then
`(∑_{k=0}^K X_k) + V_{K + 1} ≤ V_0 + ∑_{k=0}^K e_k`. -/
theorem sum_add_le_of_delayed_sum_one {V W X p r e : ℕ → ℝ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hW : ∀ k, 0 ≤ W k) (hp : ∀ k, 0 ≤ p k) (hτ : ∀ k, τ k ≤ τMax)
    (hpr : ∀ k, ∑ l ∈ Finset.range (τMax + 1), p (k + l) ≤ r k)
    (hrec : ∀ k,
      X k + V (k + 1) ≤ V k + p k * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r k * W k + e k)
    (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), X k) + V (K + 1) ≤
      V 0 + ∑ k ∈ Finset.range (K + 1), e k := by
  have hcore := sum_div_add_le_core (q := fun _ ↦ 1) hW (fun _ ↦ zero_lt_one) hp hτ
    (fun k ↦ by simpa using hpr k) (fun k ↦ by simpa using hrec k) K
  simpa using hcore

/-- Sum bound for a delayed-sum recursion with unit contraction factor (`q_k = 1`). -/
theorem sum_le_of_delayed_sum_one {V W X p r e : ℕ → ℝ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hV : ∀ k, 0 ≤ V k) (hW : ∀ k, 0 ≤ W k) (hp : ∀ k, 0 ≤ p k) (hτ : ∀ k, τ k ≤ τMax)
    (hpr : ∀ k, ∑ l ∈ Finset.range (τMax + 1), p (k + l) ≤ r k)
    (hrec : ∀ k,
      X k + V (k + 1) ≤ V k + p k * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r k * W k + e k)
    (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), X k ≤ V 0 + ∑ k ∈ Finset.range (K + 1), e k := by
  linarith [sum_add_le_of_delayed_sum_one hW hp hτ hpr hrec K, hV (K + 1)]

/-- Terminal iterate bound for a delayed-sum recursion with unit contraction factor (`q_k = 1`). -/
theorem le_of_delayed_sum_one {V W X p r e : ℕ → ℝ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hW : ∀ k, 0 ≤ W k) (hX : ∀ k, 0 ≤ X k) (hp : ∀ k, 0 ≤ p k) (hτ : ∀ k, τ k ≤ τMax)
    (hpr : ∀ k, ∑ l ∈ Finset.range (τMax + 1), p (k + l) ≤ r k)
    (hrec : ∀ k,
      X k + V (k + 1) ≤ V k + p k * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r k * W k + e k)
    (K : ℕ) :
    V (K + 1) ≤ V 0 + ∑ k ∈ Finset.range (K + 1), e k := by
  have hXsum : 0 ≤ ∑ k ∈ Finset.range (K + 1), X k := Finset.sum_nonneg fun k _ ↦ hX k
  linarith [sum_add_le_of_delayed_sum_one hW hp hτ hpr hrec K]

/-- Bernoulli-based lower bound `(τMax + 1) / (2 * τMax + 1) ≤ qMin ^ τMax` under
`2 * τMax + 1 ≤ 1 / (1 - qMin)`. -/
private lemma div_le_pow_of_le_inv_one_sub {qMin : ℝ} {τMax : ℕ}
    (hqMin_pos : 0 < qMin) (hqMin_lt : qMin < 1)
    (hτq : (2 * τMax + 1 : ℝ) ≤ 1 / (1 - qMin)) :
    ((τMax : ℝ) + 1) / (2 * (τMax : ℝ) + 1) ≤ qMin ^ τMax := by
  have h1q_pos : 0 < 1 - qMin := by linarith
  have h2τ_pos : (0 : ℝ) < 2 * (τMax : ℝ) + 1 := by positivity
  have hbern : 1 + (τMax : ℝ) * (-(1 - qMin)) ≤ (1 + -(1 - qMin)) ^ τMax :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 - qMin)) τMax
  have hqpow : 1 - (τMax : ℝ) * (1 - qMin) ≤ qMin ^ τMax := by
    have h1 : 1 + -(1 - qMin) = qMin := by ring
    rw [h1] at hbern
    linarith
  have hmul_le : (2 * (τMax : ℝ) + 1) * (1 - qMin) ≤ 1 := by
    have := (le_div_iff₀ h1q_pos).mp hτq
    linarith
  have h1q_le : 1 - qMin ≤ 1 / (2 * (τMax : ℝ) + 1) := (le_div_iff₀ h2τ_pos).mpr (by linarith)
  have hτ_nonneg : (0 : ℝ) ≤ (τMax : ℝ) := Nat.cast_nonneg τMax
  have hfrac : ((τMax : ℝ) + 1) / (2 * (τMax : ℝ) + 1) =
      1 - (τMax : ℝ) * (1 / (2 * (τMax : ℝ) + 1)) := by
    field_simp [ne_of_gt h2τ_pos]
    ring
  calc ((τMax : ℝ) + 1) / (2 * (τMax : ℝ) + 1)
      = 1 - (τMax : ℝ) * (1 / (2 * (τMax : ℝ) + 1)) := hfrac
    _ ≤ 1 - (τMax : ℝ) * (1 - qMin) := by
        linarith [mul_le_mul_of_nonneg_left h1q_le hτ_nonneg]
    _ ≤ qMin ^ τMax := hqpow

/-- Combined weighted telescoping bound for a delayed-sum recursion with contraction factors
bounded below by `qMin ∈ (0, 1)` and non-negative constant `p`. -/
theorem sum_div_add_le_of_delayed_sum_nonneg {V W X q e : ℕ → ℝ} {p r qMin : ℝ}
    {τ : ℕ → ℕ} {τMax : ℕ}
    (hW : ∀ k, 0 ≤ W k) (hp : 0 ≤ p)
    (hqMin_pos : 0 < qMin) (hqMin_lt : qMin < 1) (hq_ge : ∀ k, qMin ≤ q k)
    (hτ : ∀ k, τ k ≤ τMax)
    (hτq : (2 * τMax + 1 : ℝ) ≤ 1 / (1 - qMin))
    (hτp : (2 * τMax + 1 : ℝ) * p ≤ r)
    (hrec : ∀ k,
      X k + V (k + 1) ≤
        q k * V k + p * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r * W k + e k)
    (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), X k / cumProd q (k + 1)) +
        V (K + 1) / cumProd q (K + 1) ≤
      V 0 + ∑ k ∈ Finset.range (K + 1), e k / cumProd q (k + 1) := by
  have hq_pos : ∀ k, 0 < q k := fun k ↦ lt_of_lt_of_le hqMin_pos (hq_ge k)
  have hqMin_pow_pos : 0 < qMin ^ τMax := pow_pos hqMin_pos τMax
  have hbern := div_le_pow_of_le_inv_one_sub hqMin_pos hqMin_lt hτq
  have h2τ_pos : (0 : ℝ) < 2 * (τMax : ℝ) + 1 := by positivity
  have hratio_le : ((τMax : ℝ) + 1) / qMin ^ τMax ≤ 2 * (τMax : ℝ) + 1 := by
    rw [div_le_iff₀ hqMin_pow_pos]
    have hmul := (div_le_iff₀ h2τ_pos).mp hbern
    linarith
  refine sum_div_add_le_core hW hq_pos (fun _ ↦ hp) hτ (fun k ↦ ?_) hrec K
  have hQk1_pos : 0 < cumProd q (k + 1) := cumProd_pos hq_pos (k + 1)
  have hterm : ∀ d ∈ Finset.range (τMax + 1),
      p / cumProd q (k + d + 1) ≤ p / (cumProd q (k + 1) * qMin ^ τMax) := by
    intro d hd
    have hd_le : d ≤ τMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hQ_ge : cumProd q (k + 1) * qMin ^ τMax ≤ cumProd q (k + d + 1) := by
      have hsplit : cumProd q (k + d + 1) =
          cumProd q (k + 1) * ∏ s ∈ Finset.range d, q (k + 1 + s) := by
        have hidx : k + d + 1 = (k + 1) + d := by omega
        rw [hidx, cumProd_add]
      rw [hsplit]
      have hprod_ge : ∀ m, qMin ^ m ≤ ∏ s ∈ Finset.range m, q (k + 1 + s) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, Finset.prod_range_succ]
          exact mul_le_mul ihm (hq_ge (k + 1 + m)) (le_of_lt hqMin_pos)
            (Finset.prod_nonneg fun s _ ↦ le_of_lt (hq_pos (k + 1 + s)))
      have hpow_ge : qMin ^ τMax ≤ qMin ^ d :=
        pow_le_pow_of_le_one (le_of_lt hqMin_pos) (le_of_lt hqMin_lt) hd_le
      exact mul_le_mul_of_nonneg_left (le_trans hpow_ge (hprod_ge d)) (le_of_lt hQk1_pos)
    exact div_le_div_of_nonneg_left hp (mul_pos hQk1_pos hqMin_pow_pos) hQ_ge
  have hsum_le :
      ∑ d ∈ Finset.range (τMax + 1), p / cumProd q (k + d + 1) ≤
        ((τMax : ℝ) + 1) * (p / (cumProd q (k + 1) * qMin ^ τMax)) := by
    calc ∑ d ∈ Finset.range (τMax + 1), p / cumProd q (k + d + 1)
        ≤ ∑ _d ∈ Finset.range (τMax + 1), p / (cumProd q (k + 1) * qMin ^ τMax) :=
          Finset.sum_le_sum hterm
      _ = ((τMax + 1 : ℕ) : ℝ) * (p / (cumProd q (k + 1) * qMin ^ τMax)) := by simp
      _ = ((τMax : ℝ) + 1) * (p / (cumProd q (k + 1) * qMin ^ τMax)) := by push_cast; rfl
  have hrew :
      ((τMax : ℝ) + 1) * (p / (cumProd q (k + 1) * qMin ^ τMax)) =
        (((τMax : ℝ) + 1) / qMin ^ τMax * p) / cumProd q (k + 1) := by
    field_simp [ne_of_gt hQk1_pos, ne_of_gt hqMin_pow_pos]
  have hnum_le : ((τMax : ℝ) + 1) / qMin ^ τMax * p ≤ r :=
    le_trans (mul_le_mul_of_nonneg_right hratio_le hp) hτp
  calc ∑ d ∈ Finset.range (τMax + 1), p / cumProd q (k + d + 1)
      ≤ (((τMax : ℝ) + 1) / qMin ^ τMax * p) / cumProd q (k + 1) := by rwa [← hrew]
    _ ≤ r / cumProd q (k + 1) := div_le_div_of_nonneg_right hnum_le (le_of_lt hQk1_pos)

/-- Terminal iterate bound `V (K + 1) ≤ cumProd q (K + 1) * (V 0 + ∑ e k / cumProd q (k + 1))`
for a delayed-sum recursion with non-negative `p`, `W`, and `X`. -/
theorem le_of_delayed_sum_nonneg {V W X q e : ℕ → ℝ} {p r qMin : ℝ}
    {τ : ℕ → ℕ} {τMax : ℕ}
    (hW : ∀ k, 0 ≤ W k) (hX : ∀ k, 0 ≤ X k) (hp : 0 ≤ p)
    (hqMin_pos : 0 < qMin) (hqMin_lt : qMin < 1) (hq_ge : ∀ k, qMin ≤ q k)
    (hτ : ∀ k, τ k ≤ τMax)
    (hτq : (2 * τMax + 1 : ℝ) ≤ 1 / (1 - qMin))
    (hτp : (2 * τMax + 1 : ℝ) * p ≤ r)
    (hrec : ∀ k,
      X k + V (k + 1) ≤
        q k * V k + p * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r * W k + e k)
    (K : ℕ) :
    V (K + 1) ≤
      cumProd q (K + 1) * (V 0 + ∑ k ∈ Finset.range (K + 1), e k / cumProd q (k + 1)) := by
  have hq_pos : ∀ k, 0 < q k := fun k ↦ lt_of_lt_of_le hqMin_pos (hq_ge k)
  have hcomb := sum_div_add_le_of_delayed_sum_nonneg hW hp hqMin_pos hqMin_lt hq_ge hτ hτq hτp
    hrec K
  have hXsum : 0 ≤ ∑ k ∈ Finset.range (K + 1), X k / cumProd q (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (hX k) (le_of_lt (cumProd_pos hq_pos (k + 1)))
  have hdiv_le :
      V (K + 1) / cumProd q (K + 1) ≤
        V 0 + ∑ k ∈ Finset.range (K + 1), e k / cumProd q (k + 1) := by
    linarith
  have hQ_pos : 0 < cumProd q (K + 1) := cumProd_pos hq_pos (K + 1)
  have hmul := (div_le_iff₀ hQ_pos).mp hdiv_le
  linarith

/-- Joint iterate and weighted-sum bounds for a delayed-sum recursion with `p > 0`,
`q_k ≥ qMin ∈ (0, 1)`, and `2 * τMax + 1 ≤ min (1 / (1 - qMin)) (r / p)`. -/
theorem le_and_sum_div_le_of_delayed_sum {V W X q e : ℕ → ℝ} {p r qMin : ℝ}
    {τ : ℕ → ℕ} {τMax : ℕ}
    (hV : ∀ k, 0 ≤ V k) (hW : ∀ k, 0 ≤ W k) (hX : ∀ k, 0 ≤ X k)
    (hp : 0 < p) (hqMin_pos : 0 < qMin) (hqMin_lt : qMin < 1) (hq_ge : ∀ k, qMin ≤ q k)
    (hτ : ∀ k, τ k ≤ τMax)
    (hτ_le : (2 * τMax + 1 : ℝ) ≤ min (1 / (1 - qMin)) (r / p))
    (hrec : ∀ k,
      X k + V (k + 1) ≤
        q k * V k + p * (∑ l ∈ Finset.Icc (k - τ k) k, W l) - r * W k + e k)
    (K : ℕ) :
    V (K + 1) ≤
        cumProd q (K + 1) * (V 0 + ∑ k ∈ Finset.range (K + 1), e k / cumProd q (k + 1)) ∧
      ∑ k ∈ Finset.range (K + 1), X k / cumProd q (k + 1) ≤
        V 0 + ∑ k ∈ Finset.range (K + 1), e k / cumProd q (k + 1) := by
  have hτq : (2 * τMax + 1 : ℝ) ≤ 1 / (1 - qMin) := le_trans hτ_le (min_le_left _ _)
  have hτp : (2 * τMax + 1 : ℝ) * p ≤ r :=
    (le_div_iff₀ hp).mp (le_trans hτ_le (min_le_right _ _))
  have hq_pos : ∀ k, 0 < q k := fun k ↦ lt_of_lt_of_le hqMin_pos (hq_ge k)
  have hcomb := sum_div_add_le_of_delayed_sum_nonneg hW (le_of_lt hp) hqMin_pos hqMin_lt hq_ge
    hτ hτq hτp hrec K
  have hVdiv : 0 ≤ V (K + 1) / cumProd q (K + 1) :=
    div_nonneg (hV (K + 1)) (le_of_lt (cumProd_pos hq_pos (K + 1)))
  refine ⟨le_of_delayed_sum_nonneg hW hX (le_of_lt hp) hqMin_pos hqMin_lt hq_ge hτ hτq hτp hrec K,
    ?_⟩
  linarith

/-! ### Non-vacuity sanity check -/

/-- Concrete instantiation of the bounded-delay, asymptotic, linear-delay, and delayed-sum bounds
on strictly positive geometric sequences with unit delay `τ k = 1`. -/
theorem nonvacuity_delayed_sequences :
    let V : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    (∀ k : ℕ, V k ≤ (((1 / 4 : ℝ) + 1 / 4) ^ (1 / ((1 + 1 : ℕ) : ℝ))) ^ k * V 0) ∧
    Filter.Tendsto V Filter.atTop (nhds 0) ∧
    (∀ k : ℕ,
      V k ≤ ((1 / 2 : ℝ) * (k : ℝ) / (1 - 1 / 2 + 1) + 1) ^
        (-(Real.log ((1 / 4 : ℝ) + 1 / 4) / Real.log (1 - 1 / 2))) * V 0) ∧
    (∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1), ((1 / 4 : ℝ) * V k) ≤ V 0 ∧
      V (K + 1) ≤ V 0) ∧
    (∀ K : ℕ,
      V (K + 1) ≤ cumProd (fun _ ↦ (3 / 4 : ℝ)) (K + 1) * V 0 ∧
      ∑ k ∈ Finset.range (K + 1),
        ((1 / 16 : ℝ) * V k) / cumProd (fun _ ↦ (3 / 4 : ℝ)) (k + 1) ≤ V 0) := by
  intro V
  have hV_nonneg : ∀ k, 0 ≤ V k := fun k ↦ by positivity
  have hrec_max : ∀ k, V (k + 1) ≤ (1 / 4 : ℝ) * V k + (1 / 4 : ℝ) * delayedMax V k 1 := by
    intro k
    have hself : V k ≤ delayedMax V k 1 := self_le_delayedMax V k 1
    have hsucc : V (k + 1) = (1 / 2 : ℝ) * V k := pow_succ' (1 / 2 : ℝ) k
    linarith
  have h1 := seq_le_rpow_mul_of_delayed_max (τ := fun _ ↦ 1) (τMax := 1)
    hV_nonneg (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_rfl) hrec_max
  have hτ_tendsto : Filter.Tendsto (fun k : ℕ ↦ k - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have h2 := tendsto_zero_of_delayed_max hV_nonneg (by norm_num) (by norm_num) (by norm_num)
    hrec_max hτ_tendsto
  have h3 := seq_le_poly_mul_of_linear_delay (α := 1 / 2) (β := 1) (τ := fun _ ↦ 1)
    hV_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun k ↦ by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith)
    hrec_max
  have hsum_V : ∀ k, V k ≤ ∑ l ∈ Finset.Icc (k - 1) k, V l := fun k ↦
    Finset.single_le_sum (f := V) (fun l _ ↦ hV_nonneg l)
      (Finset.mem_Icc.mpr ⟨Nat.sub_le k 1, le_rfl⟩)
  have hrec_sum1 : ∀ k,
      (1 / 4 : ℝ) * V k + V (k + 1) ≤
        V k + (1 / 8 : ℝ) * (∑ l ∈ Finset.Icc (k - 1) k, V l) - (1 / 4 : ℝ) * V k + 0 := by
    intro k
    have hsucc : V (k + 1) = (1 / 2 : ℝ) * V k := pow_succ' (1 / 2 : ℝ) k
    linarith [hsum_V k, hV_nonneg k]
  have hrec_sum2 : ∀ k,
      (1 / 16 : ℝ) * V k + V (k + 1) ≤
        (3 / 4 : ℝ) * V k + (1 / 16 : ℝ) * (∑ l ∈ Finset.Icc (k - 1) k, V l) -
          (3 / 16 : ℝ) * V k + 0 := by
    intro k
    have hsucc : V (k + 1) = (1 / 2 : ℝ) * V k := pow_succ' (1 / 2 : ℝ) k
    linarith [hsum_V k, hV_nonneg k]
  refine ⟨h1, h2, h3, fun K ↦ ?_, fun K ↦ ?_⟩
  · have hpr : ∀ _k : ℕ, ∑ _l ∈ Finset.range (1 + 1), (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) :=
      fun _ ↦ by norm_num
    have ha := sum_le_of_delayed_sum_one (p := fun _ ↦ 1 / 8) (r := fun _ ↦ 1 / 4)
      (e := fun _ ↦ 0) (τ := fun _ ↦ 1) (τMax := 1)
      hV_nonneg hV_nonneg (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) hpr hrec_sum1 K
    have hb := le_of_delayed_sum_one (p := fun _ ↦ 1 / 8) (r := fun _ ↦ 1 / 4)
      (e := fun _ ↦ 0) (τ := fun _ ↦ 1) (τMax := 1)
      hV_nonneg (fun k ↦ by positivity) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) hpr hrec_sum1 K
    exact ⟨by simpa using ha, by simpa using hb⟩
  · have h4 := le_and_sum_div_le_of_delayed_sum (q := fun _ ↦ 3 / 4) (e := fun _ ↦ 0)
      (p := 1 / 16) (r := 3 / 16) (qMin := 2 / 3) (τ := fun _ ↦ 1) (τMax := 1)
      hV_nonneg hV_nonneg (fun k ↦ by positivity) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num) hrec_sum2 K
    simpa using h4

end Papers.arxiv_2109_04522
