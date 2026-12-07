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

public import Papers.arxiv_2109_04522.PIAGRecurrence

import Papers.arxiv_2109_04522.Sequences

/-!
# Proximal Incremental Aggregated Gradient (PIAG) Method: Convergence Guarantees

Convergence rates and iteration complexity bounds for the proximal incremental aggregated gradient
(PIAG) method on real Hilbert spaces for composite finite-sum problems
`minimize P(x) := (1 / n) ∑ i, f_i(x) + R(x)` in the convex `L_i`-smooth and quadratic-growth
settings.

## Main declarations

* `Papers.arxiv_2109_04522.piag_lyapunov_convex_recurrence`: delayed Lyapunov recurrence in the
  convex `L_i`-smooth setting.
* `Papers.arxiv_2109_04522.piag_convex_rate`, `Papers.arxiv_2109_04522.piag_convex_rate_eq`,
  `Papers.arxiv_2109_04522.piag_convex_complexity`: `O(1 / k)` convergence rate and
  `O(L (τ + 1) / ε)` iteration complexity in the convex `L_i`-smooth setting.
* `Papers.arxiv_2109_04522.piag_lyapunov_qg_recurrence`: contractive delayed Lyapunov recurrence
  under quadratic functional growth via `Optimization.metricProj`.
* `Papers.arxiv_2109_04522.piag_qg_linear_rate`,
  `Papers.arxiv_2109_04522.piag_qg_complexity`: linear convergence in distance to the optimal set
  and objective value gap, together with `O(Q (τ + 1) log (1 / ε))` iteration complexity under
  quadratic functional growth.
* `Papers.arxiv_2109_04522.piag_nonvacuity_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with `n = 2` distinct quadratics, a nonzero regularizer, and
  deterministic cyclic schedule `cyclicDelaySchedule 2` (`τ = 1`).

## Source correspondence

Formalizes the Lyapunov recurrences, convergence rates, and complexity bounds of Section 4.1
(``) and Appendices C.1–C.4
(``–``) of
`PIAG1.tex` (`arXiv:2109.04522v2`) under Assumptions 4.1, 4.2, and
4.6 (``, ``,
``), combining Lemmas C.1 and C.2 (``,
``) with the delayed-sum sequence results:

* Lemma 4.3 (``, Appendix C.1): `piag_lyapunov_convex_recurrence`.
* Theorem 4.4 (``, ``, ``,
  Appendix C.2): `piag_convex_rate`, `piag_convex_rate_eq`, `piag_convex_complexity`.
* Lemma 4.7 (``, Appendix C.3): `piag_lyapunov_qg_recurrence`.
* Theorem 4.8 (``, Appendix C.4): `piag_qg_linear_rate`,
  `piag_qg_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_04522

/-! ### Private algebraic and projection helpers -/

private lemma sum_range_cast_eq (τ : ℕ) :
    ∑ l ∈ Finset.range (τ + 1), (l : ℝ) = (τ : ℝ) * ((τ : ℝ) + 1) / 2 := by
  induction τ with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma norm_sub_metricProj_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) (y : H) {u : H} (hu : u ∈ Ω) :
    ‖y - Optimization.metricProj Ω y‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y hu
  set p := Optimization.metricProj Ω y
  rw [show y - u = (y - p) + (p - u) by abel, norm_add_sq_real,
    show p - u = -(u - p) by abel, inner_neg_right, norm_neg]
  linarith [sq_nonneg ‖u - p‖]

/-! ### Convex PIAG convergence -/

section ConvexPIAG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n τ : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} {R : H → EReal}
  {s : Fin n → ℕ → ℕ} {γ : ℝ≥0} {x : ℕ → H} {xStar : H}

/-- **Convex PIAG Lyapunov recurrence:** for convex `L i`-smooth components `(f i, g i)`, proper
lower semicontinuous convex `R`, `0 < γ`, bounded delays `IsBoundedDelaySchedule τ s`, PIAG
iterates `x` with `R (x 0) ≠ ⊤`, `xStar ∈ compositeOptSet (avgObj f) R`, and `0 ≤ α₀`, the
Lyapunov sequence `V k = 2 γ ((k : ℝ) + α₀) (P(x_k) - P(xStar)) + ‖x_k - xStar‖ ^ 2` satisfies
`V (k + 1) ≤ V k + γ L (k + α₀ + τ + 1) ∑_{l = (k - τ)_+}^k W_l -
  (2 (k + α₀) + 1 - γ L τ (k + α₀)) W_k` where `W_l = ‖x_{l+1} - x_l‖ ^ 2`. -/
theorem piag_lyapunov_convex_recurrence
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ : 0 < γ)
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (k : ℕ) :
    2 * (γ : ℝ) * (((k + 1 : ℕ) : ℝ) + α₀) *
          (TauCeti.compositeObj (avgObj f) R (x (k + 1)) -
            TauCeti.compositeObj (avgObj f) R xStar) +
        ‖x (k + 1) - xStar‖ ^ 2 ≤
      2 * (γ : ℝ) * ((k : ℝ) + α₀) *
          (TauCeti.compositeObj (avgObj f) R (x k) -
            TauCeti.compositeObj (avgObj f) R xStar) +
        ‖x k - xStar‖ ^ 2 +
        (γ : ℝ) * avgLip L * (((k : ℝ) + α₀) + (τ : ℝ) + 1) *
          (∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) -
        (2 * ((k : ℝ) + α₀) + 1 - (γ : ℝ) * avgLip L * (τ : ℝ) * ((k : ℝ) + α₀)) *
          ‖x (k + 1) - x k‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have h3 := piag_three_point_le hf_conv hsmooth hR_proper hR_lsc hR_conv hγ hs hx hxStar k
  have h2 := piag_descent_le hsmooth hR_proper hR_lsc hR_conv hγ hs hx hx0
    (TauCeti.compositeObj (avgObj f) R xStar) (α := fun j ↦ (j : ℝ) + α₀)
    (fun j ↦ by positivity) k
  have hsum : (1 + ((k : ℝ) + α₀)) * (TauCeti.compositeObj (avgObj f) R (x (k + 1)) -
        TauCeti.compositeObj (avgObj f) R xStar) +
      (1 / (2 * (γ : ℝ))) * ‖x (k + 1) - xStar‖ ^ 2 ≤
      ((k : ℝ) + α₀) * (TauCeti.compositeObj (avgObj f) R (x k) -
        TauCeti.compositeObj (avgObj f) R xStar) +
      (1 / (2 * (γ : ℝ))) * ‖x k - xStar‖ ^ 2 +
      (avgLip L * (((k : ℝ) + α₀) + (τ : ℝ) + 1) / 2) *
        (∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) -
      (1 / (2 * (γ : ℝ)) + ((k : ℝ) + α₀) * (1 / (γ : ℝ) - avgLip L * (τ : ℝ) / 2)) *
        ‖x (k + 1) - x k‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (γ : ℝ))
  exact (hmul.trans_eq' (by push_cast; field_simp [hγ'.ne']; ring)).trans
    (le_of_eq (by field_simp [hγ'.ne']; ring))

/-- **Convex PIAG `O(1 / k)` convergence rate:** for convex `L i`-smooth `(f i, g i)` with
`0 < avgLip L`, proper lower semicontinuous convex `R`, bounded delays `IsBoundedDelaySchedule τ s`,
step size `0 < γ ≤ 1 / (avgLip L * (2 τ + 1))`, PIAG iterates `x` with `R (x 0) ≠ ⊤`, and
`xStar ∈ compositeOptSet (avgObj f) R`, every `k ≥ 1` satisfies
`P(x_k) - P(xStar) ≤ ((1 / (2 γ)) ‖x_0 - xStar‖ ^ 2 + τ (P(x_0) - P(xStar))) / (k + τ)`. -/
theorem piag_convex_rate (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < avgLip L) (hγ : 0 < γ)
    (hγ_le : (γ : ℝ) ≤ 1 / (avgLip L * (2 * (τ : ℝ) + 1)))
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj (avgObj f) R (x k) - TauCeti.compositeObj (avgObj f) R xStar ≤
      ((1 / (2 * (γ : ℝ))) * ‖x 0 - xStar‖ ^ 2 +
        (τ : ℝ) * (TauCeti.compositeObj (avgObj f) R (x 0) -
          TauCeti.compositeObj (avgObj f) R xStar)) / ((k : ℝ) + (τ : ℝ)) := by
  have hn : NeZero n := ⟨fun h0 ↦ by subst h0; simp [avgLip_def] at hL⟩
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  let V : ℕ → ℝ := fun j ↦ 2 * (γ : ℝ) * ((j : ℝ) + (τ : ℝ)) *
    (TauCeti.compositeObj (avgObj f) R (x j) - TauCeti.compositeObj (avgObj f) R xStar) +
    ‖x j - xStar‖ ^ 2
  let W : ℕ → ℝ := fun j ↦ ‖x (j + 1) - x j‖ ^ 2
  let p : ℕ → ℝ := fun j ↦ (γ : ℝ) * avgLip L * (((j : ℝ) + (τ : ℝ)) + (τ : ℝ) + 1)
  let r : ℕ → ℝ := fun j ↦
    2 * ((j : ℝ) + (τ : ℝ)) + 1 - (γ : ℝ) * avgLip L * (τ : ℝ) * ((j : ℝ) + (τ : ℝ))
  have hγL : (γ : ℝ) * avgLip L * (2 * (τ : ℝ) + 1) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < avgLip L * (2 * (τ : ℝ) + 1))).mp hγ_le
    linarith
  have hpr : ∀ j : ℕ, ∑ l ∈ Finset.range (τ + 1), p (j + l) ≤ r j := fun j ↦ by
    have hsum_p : ∑ l ∈ Finset.range (τ + 1), p (j + l) = (γ : ℝ) * avgLip L *
        (((τ : ℝ) + 1) * ((j : ℝ) + 2 * (τ : ℝ) + 1) + (τ : ℝ) * ((τ : ℝ) + 1) / 2) := by
      simp only [p]; rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_congr rfl fun l _ ↦ (by push_cast; ring :
            (((j + l : ℕ) : ℝ) + (τ : ℝ)) + (τ : ℝ) + 1 = ((j : ℝ) + 2 * (τ : ℝ) + 1) + (l : ℝ)),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sum_range_cast_eq]
      push_cast; ring
    have halg : (τ : ℝ) * ((j : ℝ) + (τ : ℝ)) + (((τ : ℝ) + 1) * ((j : ℝ) + 2 * (τ : ℝ) + 1) +
        (τ : ℝ) * ((τ : ℝ) + 1) / 2) ≤ (2 * (τ : ℝ) + 1) * (2 * ((j : ℝ) + (τ : ℝ)) + 1) := by
      have hnn : 0 ≤ (2 * (τ : ℝ) + 1) * (j : ℝ) + (τ : ℝ) * ((τ : ℝ) + 1) / 2 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left halg (mul_nonneg hγ'.le hL.le)
    have htop := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ 2 * ((j : ℝ) + (τ : ℝ)) + 1)
    rw [one_mul] at htop; rw [hsum_p]; dsimp only [r]; linarith
  have hrec : ∀ j : ℕ, (0 : ℝ) + V (j + 1) ≤
      V j + p j * (∑ l ∈ Finset.Icc (j - τ) j, W l) - r j * W j + 0 := fun j ↦ by
    simpa only [zero_add, add_zero, V, W, p, r] using piag_lyapunov_convex_recurrence hf_conv
      hsmooth hR_proper hR_lsc hR_conv hγ hs hx hx0 hxStar (Nat.cast_nonneg τ) j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbound := le_of_delayed_sum_one (V := V) (W := W) (X := fun _ ↦ 0) (p := p) (r := r)
    (e := fun _ ↦ 0) (τ := fun _ ↦ τ) (τMax := τ) (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    (fun _ ↦ by dsimp only [p]; positivity) (fun _ ↦ le_rfl) hpr hrec m
  simp only [Finset.sum_const_zero, add_zero] at hbound
  have hV_le : 2 * (γ : ℝ) * (((m + 1 : ℕ) : ℝ) + (τ : ℝ)) *
      (TauCeti.compositeObj (avgObj f) R (x (m + 1)) -
        TauCeti.compositeObj (avgObj f) R xStar) ≤ V 0 :=
    (by dsimp only [V]; linarith [sq_nonneg ‖x (m + 1) - xStar‖] : _ ≤ V (m + 1)).trans hbound
  have hV0_eq : V 0 = 2 * (γ : ℝ) * ((1 / (2 * (γ : ℝ))) * ‖x 0 - xStar‖ ^ 2 +
      (τ : ℝ) * (TauCeti.compositeObj (avgObj f) R (x 0) -
        TauCeti.compositeObj (avgObj f) R xStar)) := by
    dsimp only [V]; rw [Nat.cast_zero, zero_add]; field_simp [hγ'.ne']; ring
  exact (le_div_iff₀ (by positivity : 0 < ((m + 1 : ℕ) : ℝ) + (τ : ℝ))).mpr
    (le_of_mul_le_mul_left (by linarith [hV_le, hV0_eq]) (by positivity : 0 < 2 * (γ : ℝ)))

/-- **Convex PIAG rate at the maximum step size `γ = 1 / (avgLip L * (2 τ + 1))`:** for `k ≥ 1`,
`P(x_k) - P(xStar) ≤ (L ‖x_0 - xStar‖ ^ 2 + 2 τ (L ‖x_0 - xStar‖ ^ 2 + P(x_0) - P(xStar))) /
  (2 (k + τ))`. -/
theorem piag_convex_rate_eq (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < avgLip L)
    (hγ_eq : (γ : ℝ) = 1 / (avgLip L * (2 * (τ : ℝ) + 1)))
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj (avgObj f) R (x k) - TauCeti.compositeObj (avgObj f) R xStar ≤
      (avgLip L * ‖x 0 - xStar‖ ^ 2 +
        2 * (τ : ℝ) * (avgLip L * ‖x 0 - xStar‖ ^ 2 +
          (TauCeti.compositeObj (avgObj f) R (x 0) -
            TauCeti.compositeObj (avgObj f) R xStar))) / (2 * ((k : ℝ) + (τ : ℝ))) := by
  have hγ : 0 < γ := by rw [← NNReal.coe_pos, hγ_eq]; positivity
  refine (piag_convex_rate hf_conv hsmooth hR_proper hR_lsc hR_conv hL hγ hγ_eq.le
    hs hx hx0 hxStar hk).trans_eq ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + (τ : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  rw [hγ_eq]; field_simp [hL.ne', hk_pos.ne']; ring

/-- **Convex PIAG iteration complexity:** with `γ = 1 / (avgLip L * (2 τ + 1))` and `ε > 0`, any
`k ≥ 1` satisfying
`k ≥ (L ‖x_0 - xStar‖ ^ 2 + 2 τ (L ‖x_0 - xStar‖ ^ 2 + P(x_0) - P(xStar))) / (2 ε) - τ`
attains `P(x_k) - P(xStar) ≤ ε`. -/
theorem piag_convex_complexity (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < avgLip L)
    (hγ_eq : (γ : ℝ) = 1 / (avgLip L * (2 * (τ : ℝ) + 1)))
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hk_ge : (avgLip L * ‖x 0 - xStar‖ ^ 2 + 2 * (τ : ℝ) * (avgLip L * ‖x 0 - xStar‖ ^ 2 +
      (TauCeti.compositeObj (avgObj f) R (x 0) - TauCeti.compositeObj (avgObj f) R xStar))) /
        (2 * ε) - (τ : ℝ) ≤ (k : ℝ)) :
    TauCeti.compositeObj (avgObj f) R (x k) - TauCeti.compositeObj (avgObj f) R xStar ≤ ε := by
  have hrate := piag_convex_rate_eq hf_conv hsmooth hR_proper hR_lsc hR_conv hL hγ_eq
    hs hx hx0 hxStar hk
  set N : ℝ := avgLip L * ‖x 0 - xStar‖ ^ 2 + 2 * (τ : ℝ) * (avgLip L * ‖x 0 - xStar‖ ^ 2 +
    (TauCeti.compositeObj (avgObj f) R (x 0) - TauCeti.compositeObj (avgObj f) R xStar))
  have hk_pos : (0 : ℝ) < (k : ℝ) + (τ : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp
    (by dsimp only [N]; linarith : N / (2 * ε) ≤ (k : ℝ) + (τ : ℝ))
  exact hrate.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + (τ : ℝ)))).mpr
    (by linarith))

end ConvexPIAG

/-! ### Quadratic-growth PIAG convergence -/

section QuadraticGrowthPIAG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n τ : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} {R : H → EReal}
  {s : Fin n → ℕ → ℕ} {γ : ℝ≥0} {x : ℕ → H} {xStar : H} {μ : ℝ}

/-- **Quadratic-growth PIAG Lyapunov recurrence:** under convex `L i`-smooth `(f i, g i)` with
`0 < avgLip L`, proper lower semicontinuous convex `R`, `0 < γ`, bounded delays
`IsBoundedDelaySchedule τ s`, PIAG iterates `x` with `R (x 0) ≠ ⊤`,
`xStar ∈ compositeOptSet (avgObj f) R`, and quadratic functional growth
`HasQuadraticGrowth (avgObj f) R μ (P(xStar))`, setting `Q = L / μ`, `θ = Q / (Q + 1)`,
`proj = Optimization.metricProj (compositeOptSet (avgObj f) R)`,
`V_k = (2 / L) (P(x_k) - P(xStar)) + ‖x_k - proj (x_k)‖ ^ 2`, and
`W_k = ‖x_{k+1} - x_k‖ ^ 2`, we have
`V_{k+1} ≤ (1 / (1 + γ μ θ)) V_k + ((1 + γ L (τ + 1)) / (1 + γ μ θ)) ∑_{l=(k-τ)_+}^k W_l -
  ((2 / (γ L) + 1 - τ) / (1 + γ μ θ)) W_k`. -/
theorem piag_lyapunov_qg_recurrence (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < avgLip L) (hγ : 0 < γ)
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R)
    (hqg : HasQuadraticGrowth (avgObj f) R μ (TauCeti.compositeObj (avgObj f) R xStar))
    (k : ℕ) :
    let Q := avgLip L / μ
    let θ := Q / (Q + 1)
    let proj := Optimization.metricProj (compositeOptSet (avgObj f) R)
    let PStar := TauCeti.compositeObj (avgObj f) R xStar
    let V : ℕ → ℝ := fun j ↦
      (2 / avgLip L) * (TauCeti.compositeObj (avgObj f) R (x j) - PStar) + ‖x j - proj (x j)‖ ^ 2
    let W : ℕ → ℝ := fun j ↦ ‖x (j + 1) - x j‖ ^ 2
    V (k + 1) ≤
      (1 / (1 + (γ : ℝ) * μ * θ)) * V k +
        ((1 + (γ : ℝ) * avgLip L * ((τ : ℝ) + 1)) / (1 + (γ : ℝ) * μ * θ)) *
          (∑ l ∈ Finset.Icc (k - τ) k, W l) -
        ((2 / ((γ : ℝ) * avgLip L) + 1 - (τ : ℝ)) / (1 + (γ : ℝ) * μ * θ)) * W k := by
  have hn : NeZero n := ⟨fun h0 ↦ by subst h0; simp [avgLip_def] at hL⟩
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hμ : 0 < μ := (hasQuadraticGrowth_iff.mp hqg).1
  intro Q θ proj PStar V W
  have hne : (compositeOptSet (avgObj f) R).Nonempty := ⟨xStar, hxStar⟩
  have hclosed := isClosed_compositeOptSet (hasLipschitzGrad_avgObj hsmooth).continuous hR_lsc
  have hconv := convex_compositeOptSet (convexOn_avgObj hf_conv) hR_proper hR_conv
  have hproj_mem : proj (x k) ∈ compositeOptSet (avgObj f) R :=
    Optimization.metricProj_mem hne hclosed hconv (x k)
  have h3 := piag_three_point_le hf_conv hsmooth hR_proper hR_lsc hR_conv hγ hs hx hproj_mem k
  rw [compositeObj_eq_of_mem_compositeOptSet hR_proper hproj_mem hxStar] at h3
  have hproj_le : ‖x (k + 1) - proj (x (k + 1))‖ ^ 2 ≤ ‖x (k + 1) - proj (x k)‖ ^ 2 :=
    norm_sub_metricProj_sq_le hne hclosed hconv (x (k + 1)) hproj_mem
  have h3' : TauCeti.compositeObj (avgObj f) R (x (k + 1)) - PStar +
      (1 / (2 * (γ : ℝ))) * ‖x (k + 1) - proj (x (k + 1))‖ ^ 2 ≤
      (1 / (2 * (γ : ℝ))) * ‖x k - proj (x k)‖ ^ 2 +
      (avgLip L * ((τ : ℝ) + 1) / 2) * (∑ l ∈ Finset.Icc (k - τ) k, W l) -
      (1 / (2 * (γ : ℝ))) * W k := by
    nlinarith [show (0 : ℝ) ≤ 1 / (2 * (γ : ℝ)) by positivity]
  set α : ℝ := 1 / ((γ : ℝ) * avgLip L)
  have h2 := piag_descent_le hsmooth hR_proper hR_lsc hR_conv hγ hs hx hx0 PStar
    (α := fun _ ↦ α) (fun _ ↦ by positivity) k
  have hqg_next := ((hasQuadraticGrowth_iff_proj hne hclosed hconv).mp hqg).2 (x (k + 1))
    (apply_isPIAGIter_succ_ne_top hR_proper hR_lsc hR_conv hγ hx k)
  have hθ_pos : 0 < θ := by dsimp only [θ, Q]; positivity
  have hsplit_qg : (μ * θ / 2) * ‖x (k + 1) - proj (x (k + 1))‖ ^ 2 ≤
      θ * (TauCeti.compositeObj (avgObj f) R (x (k + 1)) - PStar) := by
    linarith [mul_le_mul_of_nonneg_left hqg_next hθ_pos.le,
      show (μ * θ / 2) * ‖x (k + 1) - proj (x (k + 1))‖ ^ 2 =
        θ * (μ / 2 * ‖x (k + 1) - proj (x (k + 1))‖ ^ 2) by ring]
  have hcomb : (1 - θ + α) * (TauCeti.compositeObj (avgObj f) R (x (k + 1)) - PStar) +
      (1 / (2 * (γ : ℝ)) + μ * θ / 2) * ‖x (k + 1) - proj (x (k + 1))‖ ^ 2 ≤
      α * (TauCeti.compositeObj (avgObj f) R (x k) - PStar) +
      (1 / (2 * (γ : ℝ))) * ‖x k - proj (x k)‖ ^ 2 +
      (avgLip L * (α + (τ : ℝ) + 1) / 2) * (∑ l ∈ Finset.Icc (k - τ) k, W l) -
      ((2 * α + 1) / (2 * (γ : ℝ)) - α * avgLip L * (τ : ℝ) / 2) * W k := by
    rw [show avgLip L * (α + (τ : ℝ) + 1) / 2 = avgLip L * ((τ : ℝ) + 1) / 2 + avgLip L * α / 2
        by ring,
      show (2 * α + 1) / (2 * (γ : ℝ)) - α * avgLip L * (τ : ℝ) / 2 =
        1 / (2 * (γ : ℝ)) + α * (1 / (γ : ℝ) - avgLip L * (τ : ℝ) / 2) by ring]
    linarith
  have hmul2γ := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * (γ : ℝ))
  have hden_pos : 0 < 1 + (γ : ℝ) * μ * θ := by positivity
  have hQ1_ne : Q + 1 ≠ 0 := by dsimp only [Q]; positivity
  rw [show 2 * (γ : ℝ) * ((1 - θ + α) * (TauCeti.compositeObj (avgObj f) R (x (k + 1)) - PStar) +
        (1 / (2 * (γ : ℝ)) + μ * θ / 2) * ‖x (k + 1) - proj (x (k + 1))‖ ^ 2) =
        (1 + (γ : ℝ) * μ * θ) * V (k + 1) by
        dsimp only [V, θ, Q, α]; field_simp [hγ'.ne', hL.ne', hμ.ne', hQ1_ne]; ring,
    show 2 * (γ : ℝ) * (α * (TauCeti.compositeObj (avgObj f) R (x k) - PStar) +
        (1 / (2 * (γ : ℝ))) * ‖x k - proj (x k)‖ ^ 2 +
        (avgLip L * (α + (τ : ℝ) + 1) / 2) * (∑ l ∈ Finset.Icc (k - τ) k, W l) -
        ((2 * α + 1) / (2 * (γ : ℝ)) - α * avgLip L * (τ : ℝ) / 2) * W k) =
        V k + (1 + (γ : ℝ) * avgLip L * ((τ : ℝ) + 1)) * (∑ l ∈ Finset.Icc (k - τ) k, W l) -
          (2 / ((γ : ℝ) * avgLip L) + 1 - (τ : ℝ)) * W k by
        dsimp only [V, α]; field_simp [hγ'.ne', hL.ne']; ring] at hmul2γ
  exact ((div_le_div_of_nonneg_right hmul2γ hden_pos.le).trans_eq'
    (by field_simp [hden_pos.ne'])).trans (le_of_eq (by ring))

/-- **Quadratic-growth PIAG linear convergence rate:** with `h ∈ (0, 1]`,
`γ = h / (avgLip L * (2 τ + 1))`, `Q = avgLip L / μ`,
`proj = Optimization.metricProj (compositeOptSet (avgObj f) R)`, and `V_0`, every `k : ℕ` satisfies
both `‖x_k - proj (x_k)‖ ^ 2 ≤ (1 - 1 / (1 + (Q + 1) (2 τ + 1) / h)) ^ k * V_0` and
`P(x_k) - P(xStar) ≤ (1 - 1 / (1 + (Q + 1) (2 τ + 1) / h)) ^ k * ((L / 2) * V_0)`. -/
theorem piag_qg_linear_rate {h : ℝ} (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < avgLip L)
    (hh₀ : 0 < h) (hh₁ : h ≤ 1)
    (hγ_eq : (γ : ℝ) = h / (avgLip L * (2 * (τ : ℝ) + 1)))
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R)
    (hqg : HasQuadraticGrowth (avgObj f) R μ (TauCeti.compositeObj (avgObj f) R xStar))
    (k : ℕ) :
    let Q := avgLip L / μ
    let proj := Optimization.metricProj (compositeOptSet (avgObj f) R)
    let PStar := TauCeti.compositeObj (avgObj f) R xStar
    ‖x k - proj (x k)‖ ^ 2 ≤
      (1 - 1 / (1 + (Q + 1) * (2 * (τ : ℝ) + 1) / h)) ^ k *
        ((2 / avgLip L) * (TauCeti.compositeObj (avgObj f) R (x 0) - PStar) +
          ‖x 0 - proj (x 0)‖ ^ 2) ∧
      TauCeti.compositeObj (avgObj f) R (x k) - PStar ≤
        (1 - 1 / (1 + (Q + 1) * (2 * (τ : ℝ) + 1) / h)) ^ k *
          ((TauCeti.compositeObj (avgObj f) R (x 0) - PStar) +
            (avgLip L / 2) * ‖x 0 - proj (x 0)‖ ^ 2) := by
  have hμ : 0 < μ := (hasQuadraticGrowth_iff.mp hqg).1
  have hγ : 0 < γ := by rw [← NNReal.coe_pos, hγ_eq]; positivity
  intro Q proj PStar
  let θ : ℝ := Q / (Q + 1)
  let q₀ : ℝ := 1 / (1 + (γ : ℝ) * μ * θ)
  let p : ℝ := (1 + (γ : ℝ) * avgLip L * ((τ : ℝ) + 1)) / (1 + (γ : ℝ) * μ * θ)
  let r : ℝ := (2 / ((γ : ℝ) * avgLip L) + 1 - (τ : ℝ)) / (1 + (γ : ℝ) * μ * θ)
  let V : ℕ → ℝ := fun j ↦
    (2 / avgLip L) * (TauCeti.compositeObj (avgObj f) R (x j) - PStar) + ‖x j - proj (x j)‖ ^ 2
  let W : ℕ → ℝ := fun j ↦ ‖x (j + 1) - x j‖ ^ 2
  have hQ_pos : 0 < Q := div_pos hL hμ
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hden_pos : 0 < 1 + (γ : ℝ) * μ * θ := by positivity
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; positivity
  have hq₀_lt : q₀ < 1 := (div_lt_one hden_pos).mpr
    (by linarith [mul_pos (mul_pos (NNReal.coe_pos.mpr hγ) hμ) hθ_pos])
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hγμθ : (γ : ℝ) * μ * θ = h / ((Q + 1) * (2 * (τ : ℝ) + 1)) := by
    rw [hγ_eq]; dsimp only [θ, Q]; field_simp [hL.ne', hμ.ne', hQ1_pos.ne']
  have hq₀_eq : q₀ = 1 - 1 / (1 + (Q + 1) * (2 * (τ : ℝ) + 1) / h) := by
    dsimp only [q₀]; rw [hγμθ]
    have hM_pos : 0 < 1 + (Q + 1) * (2 * (τ : ℝ) + 1) / h := by positivity
    field_simp [hM_pos.ne', hh₀.ne', hQ1_pos.ne']; ring
  have hV_nonneg : ∀ j : ℕ, 0 ≤ V j := fun j ↦ by
    have hopt := compositeObj_le_of_mem_compositeOptSet hR_proper hxStar
      (apply_isPIAGIter_ne_top hR_proper hR_lsc hR_conv hγ hx hx0 j)
    dsimp only [V, PStar]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 / avgLip L) (sub_nonneg.mpr hopt),
      sq_nonneg ‖x j - proj (x j)‖]
  have hV_bound : V k ≤ q₀ ^ k * V 0 := by
    cases k with
    | zero => simp
    | succ m =>
      have hτq : (2 * (τ : ℝ) + 1) ≤ 1 / (1 - q₀) := by
        rw [show 1 - q₀ = 1 / (1 + (Q + 1) * (2 * (τ : ℝ) + 1) / h) by rw [hq₀_eq]; ring,
          one_div_one_div]
        linarith [mul_le_mul_of_nonneg_right ((one_le_div hh₀).mpr (by linarith : h ≤ Q + 1))
            (by positivity : 0 ≤ 2 * (τ : ℝ) + 1),
          show ((Q + 1) / h) * (2 * (τ : ℝ) + 1) = (Q + 1) * (2 * (τ : ℝ) + 1) / h by ring]
      have hτp : (2 * (τ : ℝ) + 1) ≤ r / p := by
        have hγL : (γ : ℝ) * avgLip L = h / (2 * (τ : ℝ) + 1) := by
          rw [hγ_eq]; field_simp [hL.ne']
        have h2τ_pos : 0 < 2 * (τ : ℝ) + 1 := by positivity
        have halg : h ^ 2 * ((τ : ℝ) + 1) + 3 * h * (τ : ℝ) ≤ 2 * (2 * (τ : ℝ) + 1) := by
          nlinarith [show h ^ 2 ≤ 1 by nlinarith]
        have hdiv : (2 * (τ : ℝ) + 1) * (1 + (γ : ℝ) * avgLip L * ((τ : ℝ) + 1)) ≤
            2 / ((γ : ℝ) * avgLip L) + 1 - (τ : ℝ) := by
          rw [hγL, ← sub_nonneg, show 2 / (h / (2 * (τ : ℝ) + 1)) + 1 - (τ : ℝ) -
              (2 * (τ : ℝ) + 1) * (1 + h / (2 * (τ : ℝ) + 1) * ((τ : ℝ) + 1)) =
              (2 * (2 * (τ : ℝ) + 1) - (h ^ 2 * ((τ : ℝ) + 1) + 3 * h * (τ : ℝ))) / h by
            field_simp [h2τ_pos.ne', hh₀.ne']; ring]
          exact div_nonneg (sub_nonneg.mpr halg) hh₀.le
        exact (le_div_iff₀ hp_pos).mpr (by
          dsimp only [p, r]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hdiv hden_pos.le)
      have hrec : ∀ j : ℕ, (0 : ℝ) + V (j + 1) ≤
          q₀ * V j + p * (∑ l ∈ Finset.Icc (j - τ) j, W l) - r * W j + 0 := fun j ↦ by
        simpa only [zero_add, add_zero, V, W, q₀, p, r, θ, Q, proj, PStar] using
          piag_lyapunov_qg_recurrence hf_conv hsmooth hR_proper hR_lsc hR_conv hL hγ hs hx hx0
            hxStar hqg j
      have hres := (le_and_sum_div_le_of_delayed_sum (V := V) (W := W) (X := fun _ ↦ 0)
        (q := fun _ ↦ q₀) (e := fun _ ↦ 0) (p := p) (r := r) (qMin := q₀)
        (τ := fun _ ↦ τ) (τMax := τ) hV_nonneg (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hp_pos
        hq₀_pos hq₀_lt (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (le_min hτq hτp) hrec m).1
      simpa only [zero_div, Finset.sum_const_zero, add_zero, cumProd_const] using hres
  rw [hq₀_eq] at hV_bound
  have hk_opt := sub_nonneg.mpr (compositeObj_le_of_mem_compositeOptSet hR_proper hxStar
    (apply_isPIAGIter_ne_top hR_proper hR_lsc hR_conv hγ hx hx0 k))
  refine ⟨(by dsimp only [V]; linarith [mul_nonneg (by positivity : 0 ≤ 2 / avgLip L) hk_opt] :
      ‖x k - proj (x k)‖ ^ 2 ≤ V k).trans hV_bound, ?_⟩
  have h2 : (2 / avgLip L) * (TauCeti.compositeObj (avgObj f) R (x k) - PStar) ≤ V k := by
    dsimp only [V]; linarith [sq_nonneg ‖x k - proj (x k)‖]
  have hmul := mul_le_mul_of_nonneg_left (h2.trans hV_bound) (by positivity : 0 ≤ avgLip L / 2)
  exact (hmul.trans_eq' (by field_simp [hL.ne'])).trans
    (le_of_eq (by dsimp only [V]; field_simp [hL.ne']))

/-- **Quadratic-growth PIAG iteration complexity:** with `γ = 1 / (avgLip L * (2 τ + 1))` and
`ε > 0`, any `k : ℕ` satisfying `k ≥ (1 + (Q + 1) (2 τ + 1)) * log (ε₀ / ε)` achieves
`P(x_k) - P(xStar) ≤ ε`, where
`ε₀ = P(x_0) - P(xStar) + (L / 2) ‖x_0 - proj (x_0)‖ ^ 2` and
`proj = Optimization.metricProj (compositeOptSet (avgObj f) R)`. -/
theorem piag_qg_complexity {ε : ℝ} (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < avgLip L)
    (hγ_eq : (γ : ℝ) = 1 / (avgLip L * (2 * (τ : ℝ) + 1)))
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R)
    (hqg : HasQuadraticGrowth (avgObj f) R μ (TauCeti.compositeObj (avgObj f) R xStar))
    (hε : 0 < ε) (k : ℕ)
    (hk_ge : (1 + (avgLip L / μ + 1) * (2 * (τ : ℝ) + 1)) *
      Real.log (((TauCeti.compositeObj (avgObj f) R (x 0) -
        TauCeti.compositeObj (avgObj f) R xStar) +
        (avgLip L / 2) *
          ‖x 0 - Optimization.metricProj (compositeOptSet (avgObj f) R) (x 0)‖ ^ 2) / ε) ≤
        (k : ℝ)) :
    TauCeti.compositeObj (avgObj f) R (x k) - TauCeti.compositeObj (avgObj f) R xStar ≤ ε := by
  have hμ : 0 < μ := (hasQuadraticGrowth_iff.mp hqg).1
  have hrate := (piag_qg_linear_rate hf_conv hsmooth hR_proper hR_lsc hR_conv hL zero_lt_one
    le_rfl hγ_eq hs hx hx0 hxStar hqg k).2
  set proj := Optimization.metricProj (compositeOptSet (avgObj f) R)
  set ε₀ : ℝ := (TauCeti.compositeObj (avgObj f) R (x 0) -
    TauCeti.compositeObj (avgObj f) R xStar) + (avgLip L / 2) * ‖x 0 - proj (x 0)‖ ^ 2
  set M : ℝ := 1 + (avgLip L / μ + 1) * (2 * (τ : ℝ) + 1)
  set q₀ : ℝ := 1 - 1 / M
  have hM_gt : 1 < M := by
    have hpos : 0 < (avgLip L / μ + 1) * (2 * (τ : ℝ) + 1) := by positivity
    dsimp only [M]; linarith
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; rw [sub_pos, div_lt_one (by linarith)]; exact hM_gt
  rw [show 1 - 1 / (1 + (avgLip L / μ + 1) * (2 * (τ : ℝ) + 1) / 1) = q₀ by simp [q₀, M]] at hrate
  have hε₀_nn : 0 ≤ ε₀ := by
    have h0 := sub_nonneg.mpr (compositeObj_le_of_mem_compositeOptSet hR_proper hxStar hx0)
    dsimp only [ε₀]; positivity
  rcases hε₀_nn.eq_or_lt with hε₀_zero | hε₀_pos
  · exact hrate.trans (by rw [← hε₀_zero, mul_zero]; exact hε.le)
  · have hlog_pow : Real.log (q₀ ^ k * ε₀) ≤ Real.log ε := by
      rw [Real.log_mul (pow_pos hq₀_pos k).ne' hε₀_pos.ne', Real.log_pow]
      have hM_pos : 0 < M := by linarith
      have hk_mul := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos hq₀_pos] : Real.log q₀ ≤ -(1 / M))
        (Nat.cast_nonneg k)
      have h1 : Real.log (ε₀ / ε) ≤ (k : ℝ) / M := by
        have := div_le_div_of_nonneg_right hk_ge hM_pos.le
        rwa [mul_div_cancel_left₀ _ hM_pos.ne'] at this
      rw [Real.log_div hε₀_pos.ne' hε.ne'] at h1
      linarith [show (k : ℝ) * (-(1 / M)) = -((k : ℝ) / M) by ring]
    have hexp := Real.exp_le_exp.mpr hlog_pow
    rw [Real.exp_log (mul_pos (pow_pos hq₀_pos k) hε₀_pos), Real.exp_log hε] at hexp
    exact hrate.trans hexp

end QuadraticGrowthPIAG

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private lemma hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [show (x - c) - (y - c) = x - y by abel]⟩
  simpa [Function.comp_def] using (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)).comp x
    ((hasFDerivAt_id x).sub_const c)

private lemma convexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x - c‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := TauCeti.convex_epigraph_half_norm_sq
    (x := (x - c, ‖x - c‖ ^ 2 / 2)) (y := (y - c, ‖y - c‖ ^ 2 / 2)) (by simp) (by simp) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hconv
  have hcomb : a • (x - c) + b • (y - c) = (a • x + b • y) - c := by
    calc a • (x - c) + b • (y - c)
        = (a • x + b • y) - (a + b) • c := by rw [add_smul, smul_sub, smul_sub]; abel
      _ = (a • x + b • y) - c := by rw [hab, one_smul]
  rw [hcomb] at hconv; simpa only [smul_eq_mul] using hconv

/-- **Concrete intended-domain non-vacuity witness:** on `EuclideanSpace ℝ (Fin 2)` with `n = 2`
distinct convex `1`-smooth quadratics `f 0 x = ‖x - e₀‖ ^ 2 / 2` and `f 1 x = ‖x + e₀‖ ^ 2 / 2`,
nontrivial regularizer `R x = (‖x‖ ^ 2 / 2 : EReal)`, deterministic cyclic schedule
`cyclicDelaySchedule 2` (`τ = 1`), nonzero initial iterate `x₀ = e₀ ≠ 0 = xStar`, and step size
`γ = 1 / 3`, all hypotheses and conclusions of the convex `O(1 / k)` convergence rate and
quadratic-growth linear convergence rate hold jointly. -/
theorem piag_nonvacuity_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ ‖x - e₀‖ ^ 2 / 2, fun x ↦ ‖x - (-e₀)‖ ^ 2 / 2]
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun x ↦ x - e₀, fun x ↦ x - (-e₀)]
    let L : Fin 2 → ℝ := ![1, 1]
    let R : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
    let s : Fin 2 → ℕ → ℕ := cyclicDelaySchedule 2
    let γ : ℝ≥0 := ⟨1 / 3, by norm_num⟩
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := piagIter g R s γ e₀
    f 0 ≠ f 1 ∧ IsBoundedDelaySchedule 1 s ∧ IsPIAGIter g R s γ x ∧ x 0 ≠ 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ compositeOptSet (avgObj f) R ∧ avgLip L = 1 ∧
      HasQuadraticGrowth (avgObj f) R 2 (1 / 2) ∧
      (∀ k : ℕ, 1 ≤ k →
        TauCeti.compositeObj (avgObj f) R (x k) - (1 / 2 : ℝ) ≤
          ((1 / (2 * (γ : ℝ))) * ‖x 0 - 0‖ ^ 2 +
            (TauCeti.compositeObj (avgObj f) R (x 0) - (1 / 2 : ℝ))) / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ,
        ‖x k - 0‖ ^ 2 ≤ (1 - 1 / (1 + ((1 : ℝ) / 2 + 1) * 3)) ^ k *
            (2 * (TauCeti.compositeObj (avgObj f) R (x 0) - (1 / 2 : ℝ)) + ‖x 0 - 0‖ ^ 2) ∧
        TauCeti.compositeObj (avgObj f) R (x k) - (1 / 2 : ℝ) ≤
          (1 - 1 / (1 + ((1 : ℝ) / 2 + 1) * 3)) ^ k *
            ((TauCeti.compositeObj (avgObj f) R (x 0) - (1 / 2 : ℝ)) +
              (1 / 2 : ℝ) * ‖x 0 - 0‖ ^ 2)) := by
  intro e₀ f g L R s γ x
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by linarith [show ‖e₀‖ = 0 by rw [h, norm_zero]]
  have hf_ne : f 0 ≠ f 1 := fun h ↦ by
    have hv := congrFun h e₀
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hv
    have h2e : ‖e₀ - -e₀‖ = 2 := by
      rw [sub_neg_eq_add, show e₀ + e₀ = (2 : ℝ) • e₀ by module, norm_smul,
        Real.norm_of_nonneg (by norm_num), he₀_norm]; norm_num
    rw [h2e] at hv; norm_num at hv
  have hs : IsBoundedDelaySchedule 1 s := isBoundedDelaySchedule_cyclicDelaySchedule 2
  have hiter : IsPIAGIter g R s γ x :=
    isPIAGIter_piagIter g R s γ e₀ fun i k ↦ (isBoundedDelaySchedule_iff.mp hs i k).2
  have havg_eq : ∀ y : EuclideanSpace ℝ (Fin 2), avgObj f y = ‖y‖ ^ 2 / 2 + 1 / 2 := fun y ↦ by
    rw [avgObj_def, Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
    have hpar := parallelogram_law_with_norm ℝ y e₀
    rw [he₀_norm, one_pow] at hpar; norm_num; linarith
  have hP_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.compositeObj (avgObj f) R y = ‖y‖ ^ 2 + 1 / 2 := fun y ↦ by
    rw [TauCeti.compositeObj_def, havg_eq y]; simp only [R, EReal.toReal_coe]; ring
  have hE_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.erealCompositeObj (avgObj f) R y = ((‖y‖ ^ 2 + 1 / 2 : ℝ) : EReal) := fun y ↦ by
    rw [TauCeti.erealCompositeObj_coe (avgObj f) (fun z ↦ ‖z‖ ^ 2 / 2) y, havg_eq y]; congr 1; ring
  have hopt_iff : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ compositeOptSet (avgObj f) R ↔ y = 0 :=
    fun y ↦ ⟨fun hy ↦ by
      have hle := mem_compositeOptSet_iff.mp hy 0
      rw [hE_eq y, hE_eq 0, EReal.coe_le_coe_iff, norm_zero, zero_pow two_ne_zero, zero_add] at hle
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg y]) (norm_nonneg y)),
    fun hy z ↦ by
      subst hy; rw [hE_eq 0, hE_eq z, EReal.coe_le_coe_iff, norm_zero, zero_pow two_ne_zero,
        zero_add]; linarith [sq_nonneg ‖z‖]⟩
  have hxStar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ compositeOptSet (avgObj f) R :=
    (hopt_iff 0).mpr rfl
  have hL_eq : avgLip L = 1 := by rw [avgLip_def, Fin.sum_univ_two]; simp [L]; norm_num
  have hPStar_eq : TauCeti.compositeObj (avgObj f) R 0 = 1 / 2 := by rw [hP_eq 0]; simp
  have hqg : HasQuadraticGrowth (avgObj f) R 2 (1 / 2) := by
    rw [hasQuadraticGrowth_iff]; refine ⟨by norm_num, fun y _ u hu _ ↦ ?_⟩
    rw [(hopt_iff u).mp hu, sub_zero, hP_eq y]; norm_num
  have hconv_f : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i <;> [simpa [f] using convexOn_half_norm_sub_sq e₀;
      simpa [f] using convexOn_half_norm_sub_sq (-e₀)]
  have hsmooth_f : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (L i) (f i) (g i) := fun i ↦ by
    fin_cases i <;> [simpa [f, g, L] using hasLipschitzGrad_half_norm_sub_sq e₀;
      simpa [f, g, L] using hasLipschitzGrad_half_norm_sub_sq (-e₀)]
  have hL_pos : 0 < avgLip L := hL_eq ▸ zero_lt_one
  have hγ_pos : 0 < γ := by change (0 : ℝ) < 1 / 3; norm_num
  have hγ_eq : (γ : ℝ) = 1 / (avgLip L * (2 * ((1 : ℕ) : ℝ) + 1)) := by
    have hγ_val : (γ : ℝ) = 1 / 3 := rfl; rw [hL_eq, hγ_val]; norm_num
  have hR_proper : TauCeti.IsProper R := TauCeti.isProper_half_norm_sq
  have hR_lsc : LowerSemicontinuous R := TauCeti.lowerSemicontinuous_half_norm_sq
  have hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | R p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_half_norm_sq
  refine ⟨hf_ne, hs, hiter, by simpa only [x, piagIter_zero] using he₀_ne, hxStar, hL_eq, hqg,
    fun k hk ↦ ?_, fun k ↦ ?_⟩
  · have hrate := piag_convex_rate hconv_f hsmooth_f hR_proper hR_lsc hR_conv hL_pos hγ_pos
      hγ_eq.le hs hiter (EReal.coe_ne_top _) hxStar hk
    rw [hPStar_eq, Nat.cast_one] at hrate; simpa only [one_mul] using hrate
  · have hne : (compositeOptSet (avgObj f) R).Nonempty := ⟨0, hxStar⟩
    have hclosed := isClosed_compositeOptSet (hasLipschitzGrad_avgObj hsmooth_f).continuous hR_lsc
    have hconv_opt := convex_compositeOptSet (convexOn_avgObj hconv_f) hR_proper hR_conv
    have hproj_zero : ∀ y, Optimization.metricProj (compositeOptSet (avgObj f) R) y = 0 := fun y ↦
      (hopt_iff _).mp (Optimization.metricProj_mem hne hclosed hconv_opt y)
    have hlin := piag_qg_linear_rate hconv_f hsmooth_f hR_proper hR_lsc hR_conv hL_pos zero_lt_one
      le_rfl hγ_eq hs hiter (EReal.coe_ne_top _) hxStar (by rwa [hPStar_eq]) k
    simp only [hL_eq, hPStar_eq, hproj_zero, Nat.cast_one] at hlin; norm_num at hlin ⊢; exact hlin

end NonVacuityWitness

end Papers.arxiv_2109_04522
