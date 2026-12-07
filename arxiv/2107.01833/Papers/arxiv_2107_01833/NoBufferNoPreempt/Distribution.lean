module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.NoBufferNoPreempt.Stationary

/-!
# Stationary AoI Distribution Without Relay Buffer and Without Preemption ($\Delta_{NB}^{NP}$)

This module formalizes the stationary Age of Information distribution $\Delta_{NB}^{NP}$ at the
destination for the single-relay status updating system without a relay buffer and without packet
preemption in Section III-B (Theorem 6, Equations (11)–(13)) of Jixiang Zhang and Yinfei Xu,
"Age of Information in Relay-Assisted Status Updating Systems" (`arXiv:2107.01833v2`), under
standard Lean axioms:

1. The resonance-free marginal Age of Information probability mass function `aoiPMFNBNP`, defined
   by marginalizing the stationary two-dimensional distribution `piNBNP` over the relay age state,
   together with fiber-sum identities (`tsum_ite_fst_piNBNP`, `tsum_snd_piNBNP`) and unconditional
   positivity and normalization across all $(p, P_1, P_2, P_3) \in (0, 1)^4$ (including the
   resonant locus $\delta = (1 - p P_1)(1 - P_3)$).
2. The canonical marginal distribution `aoiDistributionNBNP : PMF ℕ` and its pushforward
   identifications `(stationaryPMFNBNP ...).map (fun s ↦ s.1.1) = aoiDistributionNBNP ...` and
   `Measure.map (fun s ↦ s.1.1) (stationaryPMFNBNP ...).toMeasure =
   (aoiDistributionNBNP ...).toMeasure`.
3. The non-resonant closed form of Theorem 6, Equations (11)–(13) (`aoiPMFNBNP_eq`,
   `aoiPMFNBNP_eq_of_ne`, `aoiPMFNBNP_succ_eq`) when $\delta \ne (1 - p P_1)(1 - P_3)$, together
   with the boundary reduction at $n = 1$ via $\beta_1 + \beta_2 = p P_1$.
4. Exact resonant closed forms (`sum_piNBNP_Ico_resonant`, `aoiPMFNBNP_eq_resonant`) exhibiting the
   quadratic $\binom{n - 1}{2} \delta^{n - 3}$ convolution term when
   $\delta = (1 - p P_1)(1 - P_3)$, plus genuine-carrier discrepancy witnesses on $(0, 1)^4$
   (`not_exists_eq11_degree_one_nbnp_resonant` and
   `sum_piNBNPEq8Literal_Ico_ne_sum_piNBNP_Ico_benchmark`).

## Main declarations

* Unconditional marginal AoI probability mass function:
  `aoiPMFNBNP`, `aoiPMFNBNP_def`, `aoiPMFNBNP_zero`, `aoiPMFNBNP_of_one_le`,
  `aoiPMFNBNP_eq_sum_range`, `aoiPMFNBNP_one`, `tsum_ite_fst_piNBNP`, `tsum_snd_piNBNP`,
  `aoiPMFNBNP_pos`, `aoiPMFNBNP_nonneg`, `hasSum_aoiPMFNBNP`, `tsum_aoiPMFNBNP`,
  `hasSum_aoiPMFNBNP_nat`, `tsum_aoiPMFNBNP_nat`, `aoiPMFNBNP_le_one`, `aoiPMFNBNP_lt_one`.
* Canonical `PMF ℕ` carrier and stationary Markov chain marginal bridges:
  `aoiDistributionNBNP`, `aoiDistributionNBNP_def`, `aoiDistributionNBNP_apply`,
  `toMeasure_aoiDistributionNBNP_real_singleton`, `map_fst_stationaryPMFNBNP`,
  `map_fst_toMeasure_stationaryPMFNBNP`.
* Non-resonant closed-form AoI distribution (Section III-B, Theorem 6, Equations (11)–(13)):
  `aoiPMFNBNP_eq`, `aoiPMFNBNP_eq_of_ne`, `aoiPMFNBNP_succ_eq`.
* Resonant closed forms and genuine-carrier discrepancy witnesses:
  `sum_piNBNP_Ico_resonant`, `aoiPMFNBNP_eq_resonant`,
  `not_exists_eq11_degree_one_nbnp_resonant`,
  `sum_piNBNPEq8Literal_Ico_ne_sum_piNBNP_Ico_benchmark`.

## Source correspondence

* Section III-B, Theorem 6, Equations (11)–(13): `aoiPMFNBNP`, `aoiDistributionNBNP`,
  `map_fst_stationaryPMFNBNP`, `aoiPMFNBNP_one`, `aoiPMFNBNP_eq`, `aoiPMFNBNP_eq_of_ne`,
  `sum_piNBNP_Ico_resonant`, `aoiPMFNBNP_eq_resonant`.

## Formalization Notes

* In `arXiv:2107.01833v2`, Section III-B, Theorem 6, Equation (11) and its derivation in
  Equations (12)–(13) divide by $\delta - (1 - p P_1)(1 - P_3)$ (and inherit $\beta_2$ from
  Equation (10)) without stating the non-resonance hypothesis $\delta \ne (1 - p P_1)(1 - P_3)$.
  While `aoiPMFNBNP` and `aoiDistributionNBNP` are defined unconditionally on $(0, 1)^4$, at the
  resonant interior parameter tuple $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26)$
  ($0 < P_1 < P_3 < P_2 < 1$, where $\delta = (1 - p P_1)(1 - P_3) = 19/28$),
  `aoiPMFNBNP_eq_resonant` shows that $\Pr\{\Delta_{NB}^{NP} = n\}$ acquires a nonzero quadratic
  term $\propto \binom{n - 1}{2} \delta^{n - 3}$, and `not_exists_eq11_degree_one_nbnp_resonant`
  proves that no real triple $(A, B, C)$ represents `aoiPMFNBNP` in the degree-one form of
  Equation (11).
* In the intermediate display of Equation (12), the summand repeats the typographically misplaced
  exponent $\frac{(1 - p P_1)(1 - P_3)^{m - 1}}{\delta}$ from Equation (8), whereas the evaluated
  right-hand side of Equation (12) and Equation (11) correspond to summing the Appendix C,
  Equation (62) geometric ratio $\left(\frac{(1 - p P_1)(1 - P_3)}{\delta}\right)^{m - 1}$;
  `sum_piNBNPEq8Literal_Ico_ne_sum_piNBNP_Ico_benchmark` records the discrepancy on
  $(2/5, 1/4, 1/3, 1/3)$ at $n = 4$.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Unconditional Marginal AoI Probability Mass Function (`aoiPMFNBNP`) -/

/-- Marginal stationary Age of Information probability mass function
$\Pr\{\Delta_{NB}^{NP} = n\} = \pi_{(n, 0)} + \sum_{m=1}^{n-1} \pi_{(n, m)}$ for $n \ge 1$
(and $0$ at $n = 0$) in the single-relay system without relay buffer and without preemption. -/
noncomputable def aoiPMFNBNP (p P₁ P₂ P₃ : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    piNBNP p P₁ P₂ P₃ (n, 0) + ∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m)
  else 0

/-- Definitional unfolding of `aoiPMFNBNP`. -/
lemma aoiPMFNBNP_def (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    aoiPMFNBNP p P₁ P₂ P₃ n =
      if 1 ≤ n then
        piNBNP p P₁ P₂ P₃ (n, 0) + ∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m)
      else 0 := by rfl

/-- At `n = 0`, `aoiPMFNBNP` vanishes. -/
@[simp, grind =]
lemma aoiPMFNBNP_zero (p P₁ P₂ P₃ : ℝ) : aoiPMFNBNP p P₁ P₂ P₃ 0 = 0 := by
  unfold aoiPMFNBNP; simp

/-- Decomposition of `aoiPMFNBNP` into empty-relay and occupied-relay state probabilities for
`1 ≤ n`. -/
lemma aoiPMFNBNP_of_one_le (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNBNP p P₁ P₂ P₃ n =
      piNBNP p P₁ P₂ P₃ (n, 0) + ∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m) := by
  unfold aoiPMFNBNP; simp [hn]

/-- Representation of `aoiPMFNBNP p P₁ P₂ P₃ n` as the finite row sum
$\sum_{m=0}^{n-1} \pi_{(n, m)}$ for every $n \in \mathbb{N}$. -/
lemma aoiPMFNBNP_eq_sum_range (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    aoiPMFNBNP p P₁ P₂ P₃ n = ∑ m ∈ Finset.range n, piNBNP p P₁ P₂ P₃ (n, m) := by
  unfold aoiPMFNBNP
  rcases n with _ | k
  · simp
  · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]

/-- At `n = 1`, `aoiPMFNBNP` equals the direct-link update probability `p * P₁`. -/
@[simp, grind =]
theorem aoiPMFNBNP_one (p P₁ P₂ P₃ : ℝ) : aoiPMFNBNP p P₁ P₂ P₃ 1 = p * P₁ := by
  unfold aoiPMFNBNP; simp

/-- Fiber-sum identity over the canonical two-dimensional state space `State2D`: summing `piNBNP`
over all valid states `(n, m)` with destination age `n` yields `aoiPMFNBNP p P₁ P₂ P₃ n`. -/
theorem tsum_ite_fst_piNBNP (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    (∑' s : State2D, if s.1.1 = n then piNBNP p P₁ P₂ P₃ s.1 else 0) =
      aoiPMFNBNP p P₁ P₂ P₃ n := by
  let emb : Fin n → State2D := fun m ↦ ⟨(n, m.1), (isValidState2D_iff _).mpr m.2⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Fin.ext (by simpa [emb] using congrArg (fun s : State2D ↦ s.1.2) h)
  have hsupp : Function.support
      (fun s : State2D ↦ if s.1.1 = n then piNBNP p P₁ P₂ P₃ s.1 else 0) ⊆ Set.range emb := by
    rintro ⟨⟨a, b⟩, hab⟩ hs
    rw [Function.mem_support] at hs
    have han : a = n := by by_contra hne; exact hs (by simp [hne])
    have hbn : b < n := han ▸ (isValidState2D_iff (a, b)).mp hab
    exact ⟨⟨b, hbn⟩, Subtype.ext (Prod.ext han.symm rfl)⟩
  rw [← hemb.tsum_eq hsupp, tsum_fintype]
  simp only [emb, ↓reduceIte, aoiPMFNBNP_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ piNBNP p P₁ P₂ P₃ (n, m)) n

/-- Countable marginalization over the second coordinate on `ℕ`:
$\sum_{m=0}^{\infty} \pi_{(n, m)} = \mathrm{aoiPMFNBNP}(n)$ for every $n \in \mathbb{N}$. -/
theorem tsum_snd_piNBNP (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    (∑' m : ℕ, piNBNP p P₁ P₂ P₃ (n, m)) = aoiPMFNBNP p P₁ P₂ P₃ n := by
  rw [aoiPMFNBNP_eq_sum_range]
  exact tsum_eq_sum fun m hm ↦
    piNBNP_of_le p P₁ P₂ P₃ (by simpa only [Finset.mem_range, not_lt] using hm)

/-- Unconditional strict positivity of `aoiPMFNBNP p P₁ P₂ P₃ n` for all `1 ≤ n` and all
`(p, P₁, P₂, P₃) ∈ (0, 1)⁴` (including the resonant regime). -/
theorem aoiPMFNBNP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < aoiPMFNBNP p P₁ P₂ P₃ n := by
  rw [aoiPMFNBNP_of_one_le p P₁ P₂ P₃ hn]
  have h0 : 0 < piNBNP p P₁ P₂ P₃ (n, 0) :=
    piNBNP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by rw [isValidState2D_iff]; dsimp; omega)
  have hsum : 0 ≤ ∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m) :=
    Finset.sum_nonneg fun m _ ↦ piNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (n, m)
  exact add_pos_of_pos_of_nonneg h0 hsum

/-- Unconditional nonnegativity of `aoiPMFNBNP p P₁ P₂ P₃ n` for all `n : ℕ` on `(0, 1)⁴`. -/
lemma aoiPMFNBNP_nonneg {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    0 ≤ aoiPMFNBNP p P₁ P₂ P₃ n := by
  rcases n with _ | k
  · simp
  · exact (aoiPMFNBNP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (Nat.succ_pos k)).le

/-- Unconditional normalization $\sum_{m=0}^{\infty} \mathrm{aoiPMFNBNP}(m + 1) = 1$ across all
`(p, P₁, P₂, P₃) ∈ (0, 1)⁴` (with no non-resonance assumption). -/
theorem hasSum_aoiPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ aoiPMFNBNP p P₁ P₂ P₃ (m + 1)) 1 := by
  have hzero := hasSum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hico : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 (m + 1), piNBNP p P₁ P₂ P₃ (m + 1, k))
      ((p * (1 - P₁) * P₂) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, zero_add, Finset.Ico_self, Finset.sum_empty, sub_zero]
      using hasSum_sum_piNBNP_Ico hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hsum := hzero.add hico
  have htot : sumZeroNBNP p P₁ P₂ P₃ +
      (p * (1 - P₁) * P₂) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂) = 1 := by
    rw [← hzero.tsum_eq,
      ← (hasSum_sum_piNBNP_Ico hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq]
    exact total_sum_piNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  rw [htot] at hsum
  exact hsum.congr_fun fun m ↦ (aoiPMFNBNP_of_one_le p P₁ P₂ P₃ (Nat.succ_pos m)).symm

/-- `tsum` version of `hasSum_aoiPMFNBNP`. -/
theorem tsum_aoiPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' m : ℕ, aoiPMFNBNP p P₁ P₂ P₃ (m + 1)) = 1 :=
  (hasSum_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Unshifted normalization `HasSum (aoiPMFNBNP p P₁ P₂ P₃) 1` over `ℕ` on `(0, 1)⁴`. -/
theorem hasSum_aoiPMFNBNP_nat {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (aoiPMFNBNP p P₁ P₂ P₃) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using hasSum_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- Unshifted `tsum` normalization `(∑' n : ℕ, aoiPMFNBNP p P₁ P₂ P₃ n) = 1` on `(0, 1)⁴`. -/
theorem tsum_aoiPMFNBNP_nat {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, aoiPMFNBNP p P₁ P₂ P₃ n) = 1 :=
  (hasSum_aoiPMFNBNP_nat hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Every probability weight `aoiPMFNBNP p P₁ P₂ P₃ n` is bounded above by `1` on `(0, 1)⁴`. -/
lemma aoiPMFNBNP_le_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    aoiPMFNBNP p P₁ P₂ P₃ n ≤ 1 :=
  le_hasSum (hasSum_aoiPMFNBNP_nat hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) n fun m _ ↦
    aoiPMFNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ m

/-- Every probability weight `aoiPMFNBNP p P₁ P₂ P₃ n` is strictly less than `1` on `(0, 1)⁴`. -/
lemma aoiPMFNBNP_lt_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    aoiPMFNBNP p P₁ P₂ P₃ n < 1 := by
  rcases n with _ | _ | k
  · simp
  · rw [aoiPMFNBNP_one]; nlinarith
  · have htail : HasSum (fun m : ℕ ↦ aoiPMFNBNP p P₁ P₂ P₃ (m + 2)) (1 - p * P₁) := by
      simpa only [Finset.sum_range_one, zero_add, aoiPMFNBNP_one]
        using (hasSum_nat_add_iff' 1).mpr
          (hasSum_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    have hle : aoiPMFNBNP p P₁ P₂ P₃ (k + 2) ≤ 1 - p * P₁ :=
      le_hasSum htail k fun m _ ↦
        aoiPMFNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (m + 2)
    nlinarith

/-! ### Canonical `PMF ℕ` Carrier and Marginal Stationary Bridge -/

/-- Canonical stationary Age of Information probability mass function on `ℕ` for the single-relay
system without relay buffer and without preemption, defined unconditionally across `(0, 1)⁴`. -/
noncomputable def aoiDistributionNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : PMF ℕ :=
  aoiPMFOfSeries (aoiPMFNBNP p P₁ P₂ P₃) (aoiPMFNBNP_zero p P₁ P₂ P₃)
    (aoiPMFNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (hasSum_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `aoiDistributionNBNP`. -/
lemma aoiDistributionNBNP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      aoiPMFOfSeries (aoiPMFNBNP p P₁ P₂ P₃) (aoiPMFNBNP_zero p P₁ P₂ P₃)
        (aoiPMFNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
        (hasSum_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- Pointwise evaluation of `aoiDistributionNBNP`. -/
@[simp, grind =]
lemma aoiDistributionNBNP_apply {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ n =
      ENNReal.ofReal (aoiPMFNBNP p P₁ P₂ P₃ n) :=
  aoiPMFOfSeries_apply _ _ _ _ n

/-- Real singleton mass of `(aoiDistributionNBNP ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_aoiDistributionNBNP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    (aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      aoiPMFNBNP p P₁ P₂ P₃ n :=
  toMeasure_aoiPMFOfSeries_real_singleton _ _ _ _ n

/-- `aoiDistributionNBNP` is the canonical first-coordinate pushforward of the unique stationary
two-dimensional Markov distribution `stationaryPMFNBNP` on `State2D`. -/
theorem map_fst_stationaryPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).map (fun s : State2D ↦ s.1.1) =
      aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ := by
  have hstat :
      stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
        pmfOfWeights (fun s : State2D ↦ piNBNP p P₁ P₂ P₃ s.1)
          (fun s ↦ (piNBNP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
          (hasSum_piNBNP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by
    ext s
    simp
  rw [hstat, aoiDistributionNBNP_def]
  exact eq_map_pmfOfWeights_of_tsum_ite (fun s : State2D ↦ s.1.1) _ _ _ _ _
    (tsum_ite_fst_piNBNP p P₁ P₂ P₃)

/-- Measure-level pushforward identification between `(stationaryPMFNBNP ...).toMeasure` under the
destination age projection `fun s : State2D ↦ s.1.1` and `(aoiDistributionNBNP ...).toMeasure`. -/
theorem map_fst_toMeasure_stationaryPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Measure.map (fun s : State2D ↦ s.1.1)
        (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      (aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [PMF.toMeasure_map (fun s : State2D ↦ s.1.1) _ (measurable_of_countable _),
    map_fst_stationaryPMFNBNP]

/-! ### Non-Resonant Closed Form (Section III-B, Theorem 6, Equations (11)–(13)) -/

/-- Non-resonant closed-form expression for the stationary Age of Information probability mass
function `aoiPMFNBNP p P₁ P₂ P₃ n` for `1 ≤ n` when `delta p P₁ P₂ ≠ 0` and
`delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)`. -/
theorem aoiPMFNBNP_eq (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hδ : delta p P₁ P₂ ≠ 0) (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiPMFNBNP p P₁ P₂ P₃ n =
      (beta1NBNP p P₁ P₂ P₃ +
        (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          beta1NBNP p P₁ P₂ P₃) * (delta p P₁ P₂) ^ (n - 1) +
      (beta2NBNP p P₁ P₂ P₃ -
        (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          beta1NBNP p P₁ P₂ P₃) * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * ((n - 1 : ℕ) : ℝ) *
        ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) := by
  rw [aoiPMFNBNP_of_one_le p P₁ P₂ P₃ hn, piNBNP_zero p P₁ P₂ P₃ hn hden,
    sum_piNBNP_Ico p P₁ P₂ P₃ hn hδ hden]
  ring

/-- Strengthened non-resonant closed form for `aoiPMFNBNP p P₁ P₂ P₃ n` (`1 ≤ n`) requiring only
`delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)` (including the boundary case `delta p P₁ P₂ = 0`). -/
theorem aoiPMFNBNP_eq_of_ne (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiPMFNBNP p P₁ P₂ P₃ n =
      (beta1NBNP p P₁ P₂ P₃ +
        (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          beta1NBNP p P₁ P₂ P₃) * (delta p P₁ P₂) ^ (n - 1) +
      (beta2NBNP p P₁ P₂ P₃ -
        (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          beta1NBNP p P₁ P₂ P₃) * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * ((n - 1 : ℕ) : ℝ) *
        ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) := by
  by_cases hδ : delta p P₁ P₂ = 0
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [aoiPMFNBNP_one, ← beta1NBNP_add_beta2NBNP p P₁ P₂ P₃]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      set q : ℝ := (1 - p * P₁) * (1 - P₃) with hq_def
      have hq : 0 - q ≠ 0 := sub_ne_zero.mpr (fun hq0 ↦ hden (hδ.trans hq0))
      rw [aoiPMFNBNP_of_one_le p P₁ P₂ P₃ (by omega), piNBNP_zero p P₁ P₂ P₃ (by omega) hden,
        ← hq_def, Finset.sum_Ico_succ_top (Nat.succ_pos k)]
      have hinner :
          (∑ m ∈ Finset.Ico 1 (k + 1), piNBNP p P₁ P₂ P₃ (k + 2, m)) =
            (k : ℝ) * (p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * q ^ k) := by
        have hcongr :
            (∑ m ∈ Finset.Ico 1 (k + 1), piNBNP p P₁ P₂ P₃ (k + 2, m)) =
              ∑ _m ∈ Finset.Ico 1 (k + 1),
                (p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * q ^ k) :=
          Finset.sum_congr rfl fun m hm ↦ by
            rcases Finset.mem_Ico.mp hm with ⟨hm1, hmk1⟩
            rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ hm1 (by omega),
              piNBNP_zero p P₁ P₂ P₃ (by omega) hden, ← hq_def, hδ,
              zero_pow (by omega : k + 2 - m - 1 ≠ 0)]
            have hexp : q ^ (k + 2 - m - 1) * q ^ (m - 1) = q ^ k := by
              rw [← pow_add]; congr 1; omega
            linear_combination beta2NBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * hexp
        rw [hcongr, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
      have hlast :
          piNBNP p P₁ P₂ P₃ (k + 2, k + 1) = p * P₁ * (p * (1 - P₁) * P₂) * q ^ k := by
        rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ (by omega) (by omega),
          show k + 2 - (k + 1) = 1 by omega, Nat.add_sub_cancel, piNBNP_one_zero, ← hq_def]
      rw [hinner, hlast, show k + 2 - 1 = k + 1 from rfl, show k + 2 - 2 = k from rfl,
        hδ, zero_pow (Nat.succ_ne_zero k), beta1NBNP_def, pow_succ' q k]
      push_cast
      field_simp
      ring
  · exact aoiPMFNBNP_eq p P₁ P₂ P₃ hn hδ hden

/-- Shifted index form of the non-resonant AoI distribution for `m : ℕ` (`n = m + 1`), ready for
direct power-series moment summation. -/
theorem aoiPMFNBNP_succ_eq (p P₁ P₂ P₃ : ℝ) (m : ℕ)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiPMFNBNP p P₁ P₂ P₃ (m + 1) =
      (beta1NBNP p P₁ P₂ P₃ +
        (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          beta1NBNP p P₁ P₂ P₃) * (delta p P₁ P₂) ^ m +
      (beta2NBNP p P₁ P₂ P₃ -
        (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          beta1NBNP p P₁ P₂ P₃) * ((1 - p * P₁) * (1 - P₃)) ^ m +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * (m : ℝ) *
        ((1 - p * P₁) * (1 - P₃)) ^ (m - 1) := by
  rw [aoiPMFNBNP_eq_of_ne p P₁ P₂ P₃ (by omega : 1 ≤ m + 1) hden, Nat.add_sub_cancel,
    show m + 1 - 2 = m - 1 by omega]

/-! ### Resonant Closed Forms and Genuine-Carrier Discrepancy Witnesses -/

/-- Closed-form finite sum of occupied-relay stationary probabilities
$\sum_{m=1}^{n-1} \pi_{(n, m)}$ for $n \ge 1$ in the resonant regime
`delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)`, exhibiting the quadratic
`((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 2` factor. -/
theorem sum_piNBNP_Ico_resonant (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) :
    (∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m)) =
      p * (1 - P₁) * P₂ * (p * P₁) * ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ (n - 2) +
        sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) ^ 2 * ((1 - p * P₁) * P₃) *
          (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 2) * (delta p P₁ P₂) ^ (n - 3) := by
  have hcongr :
      (∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m)) =
        ∑ m ∈ Finset.Ico 1 n,
          (p * (1 - P₁) * P₂ * (p * P₁) * (delta p P₁ P₂) ^ (n - 2) +
            (sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) ^ 2 * ((1 - p * P₁) * P₃) *
              (delta p P₁ P₂) ^ (n - 3)) * ((n - m - 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
      rw [piNBNP_pos_right_resonant p P₁ P₂ P₃ hm1 hmn hres]
      ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← Finset.mul_sum, sum_sub_Ico_one hn]
  ring

/-- Exact closed form of the marginal Age of Information distribution `aoiPMFNBNP p P₁ P₂ P₃ n`
for `1 ≤ n` in the resonant regime `delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)`. -/
theorem aoiPMFNBNP_eq_resonant (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) :
    aoiPMFNBNP p P₁ P₂ P₃ n =
      p * P₁ * (delta p P₁ P₂) ^ (n - 1) +
        (p * (1 - P₁) * P₂) *
          (p * P₁ + sumZeroNBNP p P₁ P₂ P₃ * ((1 - p * P₁) * P₃)) *
          ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ (n - 2) +
        sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) ^ 2 * ((1 - p * P₁) * P₃) *
          (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 2) * (delta p P₁ P₂) ^ (n - 3) := by
  rw [aoiPMFNBNP_of_one_le p P₁ P₂ P₃ hn, piNBNP_zero_resonant p P₁ P₂ P₃ hn hres,
    sum_piNBNP_Ico_resonant p P₁ P₂ P₃ hn hres]
  ring

/-- At the resonant interior parameter tuple `(p, P₁, P₂, P₃) = (4/7, 1/8, 1/2, 7/26)`
(`0 < p < 1` and `0 < P₁ < P₃ < P₂ < 1`, where `delta = (1 - p * P₁) * (1 - P₃) = 19/28`), no real
triple `(A, B, C)` represents `aoiPMFNBNP` for all `1 ≤ n` in the degree-one arithmetico-geometric
form `A * δ ^ (n - 1) + B * q ^ (n - 1) + C * (n - 1) * q ^ (n - 2)`. -/
theorem not_exists_eq11_degree_one_nbnp_resonant :
    ¬ ∃ A B C : ℝ, ∀ n : ℕ, 1 ≤ n →
      aoiPMFNBNP (4 / 7) (1 / 8) (1 / 2) (7 / 26) n =
        A * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 1) +
          B * ((1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26)) ^ (n - 1) +
          C * ((n - 1 : ℕ) : ℝ) *
            ((1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26)) ^ (n - 2) := by
  rintro ⟨A, B, C, h⟩
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  rw [aoiPMFNBNP_eq_resonant _ _ _ _ (by omega) delta_eq_resonant_benchmark] at h2 h3 h4
  rw [sumZeroNBNP_def, delta_def] at h2 h3 h4
  norm_num at h2 h3 h4
  linarith

/-- At `(p, P₁, P₂, P₃) = (2/5, 1/4, 1/3, 1/3)` (`0 < P₁ < P₂ = P₃ < 1`) and destination age
`n = 4`, summing `piNBNPEq8Literal` over `1 ≤ m < 4` differs from the true occupied-relay marginal
sum `∑ m ∈ Finset.Ico 1 4, piNBNP (2/5) (1/4) (1/3) (1/3) (4, m)`. -/
theorem sum_piNBNPEq8Literal_Ico_ne_sum_piNBNP_Ico_benchmark :
    (∑ m ∈ Finset.Ico 1 4, piNBNPEq8Literal (2 / 5) (1 / 4) (1 / 3) (1 / 3) 4 m) ≠
      ∑ m ∈ Finset.Ico 1 4, piNBNP (2 / 5) (1 / 4) (1 / 3) (1 / 3) (4, m) := by
  have hdelta : delta (2 / 5) (1 / 4) (1 / 3) ≠ 0 := by rw [delta_def]; norm_num
  have hden : delta (2 / 5) (1 / 4) (1 / 3) ≠
      (1 - (2 / 5 : ℝ) * (1 / 4)) * (1 - 1 / 3) := by rw [delta_def]; norm_num
  rw [sum_piNBNP_Ico (2 / 5) (1 / 4) (1 / 3) (1 / 3) (by omega) hdelta hden]
  have h14 : Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [h14]
  simp only [piNBNPEq8Literal_def, beta1NBNP_def, beta2NBNP_def, delta_def]
  norm_num

end Papers.arxiv_2107_01833

end
