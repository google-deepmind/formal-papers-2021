module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yudi Pawitan, "A nonBayesian view of
   Hempel's paradox of the ravens", arXiv:2107.02522 (v3), https://arxiv.org/abs/2107.02522.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02522.Defs
import Mathlib.Analysis.Complex.Exponential

/-!
# Hypergeometric and Poisson Likelihood Models for Hempel's Paradox

Formalizes the likelihood analysis of the hypergeometric and independent Poisson sampling models
for observing an unvaccinated young person $(n_1, n_2, n_3, n_4) = (0, 0, 0, 1)$, proving that
neither likelihood provides evidential support for the universal hypothesis $S_1$ ("all old people
are vaccinated").

## Main declarations

- `Papers.arxiv_2107_02522.hypergeomLikelihood_unvaxYoung`: Equation `eq:N4`, showing
  $L(N_1, \dots, N_4) = N_4 / N$ when observing $(0, 0, 0, 1)$.
- `Papers.arxiv_2107_02522.hypergeomLikelihood_minimal_mle`: $(0, 0, 0, 1)$ maximizes the
  hypergeometric likelihood over populations with $N_4 \ge 1$ and violates $S_1$.
- `Papers.arxiv_2107_02522.hypergeomLikelihood_nonunique_mle_counterexample`,
  `Papers.arxiv_2107_02522.hypergeomLikelihood_unvaxYoung_pos_iff`: counterexample and sharp
  positivity characterization correcting the uniqueness/vanishing prose claim for the
  hypergeometric likelihood.
- `Papers.arxiv_2107_02522.hypergeomLikelihood_invariant_old_split`: invariance of the
  hypergeometric likelihood under arbitrary redistribution between old cells $N_1$ and $N_3$.
- `Papers.arxiv_2107_02522.poissonLikelihood_unvaxYoung`,
  `Papers.arxiv_2107_02522.poissonLikelihood_mle`,
  `Papers.arxiv_2107_02522.poissonLikelihood_unvaxYoung_mle`: closed-form Poisson likelihood
  for $(0, 0, 0, 1)$ and proof that $\widehat{\lambda}_i = n_i / c$ is the unique global MLE.
- `Papers.arxiv_2107_02522.poissonLikelihood_factorization`,
  `Papers.arxiv_2107_02522.poissonLikelihood_invariant_old_split`,
  `Papers.arxiv_2107_02522.poissonLikelihood_ratio_identifiability`: factorization of the
  Poisson likelihood across old and young cells and scale-ratio identifiability.

## Source correspondence

- `main.tex` Section 2, subsubsections "Hypergeometric model"
  (Equation `eq:N4`) and "Poisson model" (Table `tab:models`).

## Formalization Notes

- `README.md#formalization-notes` documents the counterexample and sharp repair for the prose
  claim that the hypergeometric likelihood for $(0, 0, 0, 1)$ is zero everywhere away from
  $(0, 0, 0, 1)$.
-/

public section

namespace Papers.arxiv_2107_02522

open scoped NNReal

section HypergeometricModel

/-- Hypergeometric likelihood for a sample of `n` unvaccinated young individuals
$(0, 0, 0, n)$ equals $\binom{N_4}{n} / \binom{N}{n}$. -/
theorem hypergeomLikelihood_unvaxYoung_sample (N : Fin 4 → ℕ) (n : ℕ) :
    hypergeomLikelihood N (unvaxYoungSample n) =
      ((N 3).choose n : ℝ) / ((∑ i : Fin 4, N i).choose n : ℝ) := by
  rw [hypergeomLikelihood_apply]
  simp [Fin.prod_univ_four]

/-- Equation `eq:N4`: on observing a single unvaccinated young person $(0, 0, 0, 1)$, the
hypergeometric likelihood is $L(N_1, \dots, N_4) = N_4 / N$. -/
theorem hypergeomLikelihood_unvaxYoung (N : Fin 4 → ℕ) :
    hypergeomLikelihood N (unvaxYoungSample 1) = (N 3 : ℝ) / (∑ i : Fin 4, N i : ℝ) := by
  rw [hypergeomLikelihood_unvaxYoung_sample]
  simp [Nat.choose_one_right]

/-- The hypergeometric likelihood for $(0, 0, 0, 1)$ is nonnegative. -/
theorem hypergeomLikelihood_unvaxYoung_nonneg (N : Fin 4 → ℕ) :
    0 ≤ hypergeomLikelihood N (unvaxYoungSample 1) := by
  rw [hypergeomLikelihood_unvaxYoung]
  positivity

/-- The hypergeometric likelihood for $(0, 0, 0, 1)$ is at most $1$. -/
theorem hypergeomLikelihood_unvaxYoung_le_one (N : Fin 4 → ℕ) :
    hypergeomLikelihood N (unvaxYoungSample 1) ≤ 1 := by
  rw [hypergeomLikelihood_unvaxYoung]
  by_cases hsum : ∑ i : Fin 4, N i = 0
  · have hsum_cast : (∑ i : Fin 4, (N i : ℝ)) = 0 := by exact_mod_cast hsum
    simp [hsum_cast]
  · have hpos : (0 : ℝ) < (∑ i : Fin 4, N i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsum
    rw [div_le_one hpos]
    exact_mod_cast Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 3)

/-- The hypergeometric likelihood for $(0, 0, 0, 1)$ equals $1$ if and only if
$N_1 = N_2 = N_3 = 0$ and $N_4 \ge 1$. -/
theorem hypergeomLikelihood_unvaxYoung_eq_one_iff (N : Fin 4 → ℕ) :
    hypergeomLikelihood N (unvaxYoungSample 1) = 1 ↔
      N 0 = 0 ∧ N 1 = 0 ∧ N 2 = 0 ∧ 1 ≤ N 3 := by
  rw [hypergeomLikelihood_unvaxYoung]
  constructor
  · intro h
    by_cases hsum : ∑ i : Fin 4, N i = 0
    · have hsum_cast : (∑ i : Fin 4, (N i : ℝ)) = 0 := by exact_mod_cast hsum
      simp [hsum_cast] at h
    · have hne : ((∑ i : Fin 4, N i : ℝ)) ≠ 0 := by exact_mod_cast hsum
      rw [div_eq_one_iff_eq hne] at h
      have hnat : N 3 = ∑ i : Fin 4, N i := by exact_mod_cast h
      rw [Fin.sum_univ_four] at hnat hsum
      omega
  · rintro ⟨h0, h1, h2, h3⟩
    have hsum : ∑ i : Fin 4, N i = N 3 := by
      rw [Fin.sum_univ_four]
      omega
    have hsum_cast : (∑ i : Fin 4, (N i : ℝ)) = (N 3 : ℝ) := by
      exact_mod_cast hsum
    have hne : (N 3 : ℝ) ≠ 0 := by exact_mod_cast (by omega : N 3 ≠ 0)
    rw [hsum_cast, div_self hne]

/-- Sharp positivity characterization: the hypergeometric likelihood for $(0, 0, 0, 1)$ is
strictly positive if and only if $N_4 \ge 1$ (and vanishes iff $N_4 = 0$). -/
theorem hypergeomLikelihood_unvaxYoung_pos_iff (N : Fin 4 → ℕ) :
    0 < hypergeomLikelihood N (unvaxYoungSample 1) ↔ 1 ≤ N 3 := by
  rw [hypergeomLikelihood_unvaxYoung]
  constructor
  · intro h
    by_contra hle
    have h0 : N 3 = 0 := by omega
    simp [h0] at h
  · intro h3
    have hnum : (0 : ℝ) < (N 3 : ℝ) := by exact_mod_cast h3
    have hle_sum : N 3 ≤ ∑ i : Fin 4, N i :=
      Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 3)
    have hden : (0 : ℝ) < (∑ i : Fin 4, N i : ℝ) := by exact_mod_cast lt_of_lt_of_le h3 hle_sum
    exact div_pos hnum hden

/-- At the minimal count vector $(0, 0, 0, 1)$, the hypergeometric likelihood equals $1$. -/
theorem hypergeomLikelihood_unvaxYoung_at_minimal_mle :
    hypergeomLikelihood (cellVec 0 0 0 1) (unvaxYoungSample 1) = 1 := by
  rw [hypergeomLikelihood_unvaxYoung_eq_one_iff]
  simp

/-- The minimal population vector $(0, 0, 0, 1)$ maximizes the hypergeometric likelihood over
all populations containing at least one unvaccinated young person ($N_4 \ge 1$). -/
theorem hypergeomLikelihood_minimal_mle :
    IsMLEOn {N : Fin 4 → ℕ | 1 ≤ N 3}
      (fun N ↦ hypergeomLikelihood N (unvaxYoungSample 1)) (cellVec 0 0 0 1) := by
  rw [isMLEOn_iff]
  refine ⟨by simp, fun N _ ↦ ?_⟩
  rw [hypergeomLikelihood_unvaxYoung_at_minimal_mle]
  exact hypergeomLikelihood_unvaxYoung_le_one N

/-- The minimal MLE $(0, 0, 0, 1)$ does not satisfy $S_1$ ("all old people are vaccinated",
which requires $N_1 > 0$ as well as $N_3 = 0$). -/
theorem not_hasAllOldVaxCounts_minimal_mle :
    ¬ HasAllOldVaxCounts (cellVec 0 0 0 1) := by
  simp [hasAllOldVaxCounts_iff]

/-- Counterexample to the prose claim that the hypergeometric likelihood for $(0, 0, 0, 1)$
has a unique maximizer at $(0, 0, 0, 1)$ and vanishes elsewhere: $(0, 0, 0, 2)$ also achieves
likelihood $1$, and $(1, 0, 0, 1)$ has likelihood $1 / 2 \ne 0$. -/
theorem hypergeomLikelihood_nonunique_mle_counterexample :
    hypergeomLikelihood (cellVec 0 0 0 2) (unvaxYoungSample 1) = 1 ∧
      ¬ IsUniqueMLEOn {N : Fin 4 → ℕ | 1 ≤ N 3}
        (fun N ↦ hypergeomLikelihood N (unvaxYoungSample 1)) (cellVec 0 0 0 1) ∧
      hypergeomLikelihood (cellVec 1 0 0 1) (unvaxYoungSample 1) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hypergeomLikelihood_unvaxYoung_eq_one_iff]
    simp
  · rw [isUniqueMLEOn_iff]
    rintro ⟨_, huniq⟩
    have hne : cellVec (0 : ℕ) 0 0 2 ≠ cellVec 0 0 0 1 := by
      intro heq
      have h3 := congrFun heq 3
      simp at h3
    have hlt := huniq (cellVec 0 0 0 2) (by simp) hne
    have hv2 : hypergeomLikelihood (cellVec 0 0 0 2) (unvaxYoungSample 1) = 1 := by
      rw [hypergeomLikelihood_unvaxYoung_eq_one_iff]
      simp
    rw [hv2, hypergeomLikelihood_unvaxYoung_at_minimal_mle] at hlt
    exact lt_irrefl 1 hlt
  · rw [hypergeomLikelihood_unvaxYoung]
    simp [Fin.sum_univ_four]
    norm_num

/-- The hypergeometric likelihood for $(0, 0, 0, 1)$ is invariant under any split of old
individuals between vaccinated ($N_1$) and unvaccinated ($N_3$) keeping $N_1 + N_3$, $N_2$,
and $N_4$ fixed. -/
theorem hypergeomLikelihood_invariant_old_split {N N' : Fin 4 → ℕ}
    (h02 : N 0 + N 2 = N' 0 + N' 2) (h1 : N 1 = N' 1) (h3 : N 3 = N' 3) :
    hypergeomLikelihood N (unvaxYoungSample 1) =
      hypergeomLikelihood N' (unvaxYoungSample 1) := by
  rw [hypergeomLikelihood_unvaxYoung, hypergeomLikelihood_unvaxYoung]
  have hsum : ∑ i : Fin 4, N i = ∑ i : Fin 4, N' i := by
    simp only [Fin.sum_univ_four]
    omega
  have hsum_cast : (∑ i : Fin 4, (N i : ℝ)) = (∑ i : Fin 4, (N' i : ℝ)) := by
    exact_mod_cast hsum
  rw [h3, hsum_cast]

end HypergeometricModel

section PoissonModel

/-- Independent Poisson likelihood for $(0, 0, 0, 1)$ evaluates to
$c \lambda_4 \exp(-c \sum_{i=1}^4 \lambda_i)$. -/
theorem poissonLikelihood_unvaxYoung (c : ℝ≥0) (lam : Fin 4 → ℝ≥0) :
    poissonLikelihood c lam (unvaxYoungSample 1) =
      (c : ℝ) * (lam 3 : ℝ) * Real.exp (-(c : ℝ) * ∑ i : Fin 4, (lam i : ℝ)) := by
  rw [poissonLikelihood_apply]
  simp only [Fin.prod_univ_four, unvaxYoungSample_zero, unvaxYoungSample_one,
    unvaxYoungSample_two, unvaxYoungSample_three, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  have hprod :
      Real.exp (-((c : ℝ) * (lam 0 : ℝ))) * Real.exp (-((c : ℝ) * (lam 1 : ℝ))) *
          Real.exp (-((c : ℝ) * (lam 2 : ℝ))) *
          (Real.exp (-((c : ℝ) * (lam 3 : ℝ))) * ((c : ℝ) * (lam 3 : ℝ))) =
        ((c : ℝ) * (lam 3 : ℝ)) *
          (Real.exp (-((c : ℝ) * (lam 0 : ℝ))) * Real.exp (-((c : ℝ) * (lam 1 : ℝ))) *
            Real.exp (-((c : ℝ) * (lam 2 : ℝ))) * Real.exp (-((c : ℝ) * (lam 3 : ℝ)))) := by
    ring
  rw [hprod, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have hexp :
      -((c : ℝ) * (lam 0 : ℝ)) + -((c : ℝ) * (lam 1 : ℝ)) + -((c : ℝ) * (lam 2 : ℝ)) +
        -((c : ℝ) * (lam 3 : ℝ)) =
      -(c : ℝ) * ∑ i : Fin 4, (lam i : ℝ) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hexp]

private noncomputable def poissonTerm (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ m / (m.factorial : ℝ)

private lemma poissonTerm_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ poissonTerm m x := by
  unfold poissonTerm
  positivity

private lemma poissonTerm_self_pos (m : ℕ) :
    0 < poissonTerm m (m : ℝ) := by
  unfold poissonTerm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity

private lemma poissonTerm_lt_self (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ (m : ℝ)) :
    poissonTerm m x < poissonTerm m (m : ℝ) := by
  unfold poissonTerm
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [div_lt_div_iff_of_pos_right hfac]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, pow_zero, mul_one, neg_zero, Real.exp_zero] at hne ⊢
    have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    rw [Real.exp_lt_one_iff]
    linarith
  · have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [zero_pow (Nat.ne_of_gt hm), mul_zero]
      positivity
    · set u : ℝ := x / (m : ℝ) - 1
      have hu_ne : u ≠ 0 := by
        intro hu0
        apply hne
        have hdiv : x / (m : ℝ) = 1 := by linarith
        exact (div_eq_one_iff_eq (ne_of_gt hm')).mp hdiv
      have h1u : u + 1 = x / (m : ℝ) := by ring
      have hlt_exp : x / (m : ℝ) < Real.exp u := by
        rw [← h1u]
        exact Real.add_one_lt_exp hu_ne
      have hpow : (x / (m : ℝ)) ^ m < (Real.exp u) ^ m :=
        pow_lt_pow_left₀ hlt_exp (by positivity) (Nat.ne_of_gt hm)
      rw [← Real.exp_nat_mul] at hpow
      have hmul_u : (m : ℝ) * u = x - (m : ℝ) := by
        dsimp [u]
        field_simp [ne_of_gt hm']
      rw [hmul_u] at hpow
      have hexp_split : Real.exp (-(m : ℝ)) = Real.exp (-x) * Real.exp (x - (m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hdiv_pow : (x / (m : ℝ)) ^ m = x ^ m / (m : ℝ) ^ m := div_pow x (m : ℝ) m
      rw [hdiv_pow] at hpow
      have hmpow_pos : (0 : ℝ) < (m : ℝ) ^ m := by positivity
      have hxm : x ^ m < Real.exp (x - (m : ℝ)) * (m : ℝ) ^ m := by
        rwa [div_lt_iff₀ hmpow_pos] at hpow
      calc
        Real.exp (-x) * x ^ m
            < Real.exp (-x) * (Real.exp (x - (m : ℝ)) * (m : ℝ) ^ m) :=
              mul_lt_mul_of_pos_left hxm (Real.exp_pos (-x))
        _ = (Real.exp (-x) * Real.exp (x - (m : ℝ))) * (m : ℝ) ^ m := by ring
        _ = Real.exp (-(m : ℝ)) * (m : ℝ) ^ m := by rw [← hexp_split]

private lemma poissonTerm_le_self (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    poissonTerm m x ≤ poissonTerm m (m : ℝ) := by
  by_cases hxm : x = (m : ℝ)
  · subst hxm; exact le_rfl
  · exact le_of_lt (poissonTerm_lt_self m hx hxm)

private lemma mul_lt_mul_of_nonneg_of_pos {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (hlt : a₁ < b₁ ∨ a₂ < b₂) :
    a₁ * a₂ < b₁ * b₂ := by
  rcases hlt with hlt1 | hlt2
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 ha₁)
      (mul_lt_mul_of_pos_right hlt1 hb₂)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 ha₂)
      (mul_lt_mul_of_pos_left hlt2 hb₁)

private lemma prod_fin4_lt_prod_of_nonneg {f g : Fin 4 → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 < g i) (hle : ∀ i, f i ≤ g i)
    (hlt : ∃ i, f i < g i) :
    ∏ i : Fin 4, f i < ∏ i : Fin 4, g i := by
  simp only [Fin.prod_univ_four]
  rcases hlt with ⟨i, hi⟩
  have h01_le : f 0 * f 1 ≤ g 0 * g 1 :=
    mul_le_mul (hle 0) (hle 1) (hf 1) (le_of_lt (hg 0))
  have h012_le : f 0 * f 1 * f 2 ≤ g 0 * g 1 * g 2 :=
    mul_le_mul h01_le (hle 2) (hf 2) (mul_nonneg (le_of_lt (hg 0)) (le_of_lt (hg 1)))
  have h01_pos : 0 < g 0 * g 1 := mul_pos (hg 0) (hg 1)
  have h012_pos : 0 < g 0 * g 1 * g 2 := mul_pos h01_pos (hg 2)
  fin_cases i
  · have h01_lt : f 0 * f 1 < g 0 * g 1 :=
      mul_lt_mul_of_nonneg_of_pos (hf 0) (hf 1) (hg 0) (hg 1) (hle 0) (hle 1) (Or.inl hi)
    have h012_lt : f 0 * f 1 * f 2 < g 0 * g 1 * g 2 :=
      mul_lt_mul_of_nonneg_of_pos (mul_nonneg (hf 0) (hf 1)) (hf 2) h01_pos (hg 2)
        h01_le (hle 2) (Or.inl h01_lt)
    exact mul_lt_mul_of_nonneg_of_pos (mul_nonneg (mul_nonneg (hf 0) (hf 1)) (hf 2)) (hf 3)
      h012_pos (hg 3) h012_le (hle 3) (Or.inl h012_lt)
  · have h01_lt : f 0 * f 1 < g 0 * g 1 :=
      mul_lt_mul_of_nonneg_of_pos (hf 0) (hf 1) (hg 0) (hg 1) (hle 0) (hle 1) (Or.inr hi)
    have h012_lt : f 0 * f 1 * f 2 < g 0 * g 1 * g 2 :=
      mul_lt_mul_of_nonneg_of_pos (mul_nonneg (hf 0) (hf 1)) (hf 2) h01_pos (hg 2)
        h01_le (hle 2) (Or.inl h01_lt)
    exact mul_lt_mul_of_nonneg_of_pos (mul_nonneg (mul_nonneg (hf 0) (hf 1)) (hf 2)) (hf 3)
      h012_pos (hg 3) h012_le (hle 3) (Or.inl h012_lt)
  · have h012_lt : f 0 * f 1 * f 2 < g 0 * g 1 * g 2 :=
      mul_lt_mul_of_nonneg_of_pos (mul_nonneg (hf 0) (hf 1)) (hf 2) h01_pos (hg 2)
        h01_le (hle 2) (Or.inr hi)
    exact mul_lt_mul_of_nonneg_of_pos (mul_nonneg (mul_nonneg (hf 0) (hf 1)) (hf 2)) (hf 3)
      h012_pos (hg 3) h012_le (hle 3) (Or.inl h012_lt)
  · exact mul_lt_mul_of_nonneg_of_pos (mul_nonneg (mul_nonneg (hf 0) (hf 1)) (hf 2)) (hf 3)
      h012_pos (hg 3) h012_le (hle 3) (Or.inr hi)

/-- For any positive sampling ratio $c > 0$ and any observed table $k$, the unique global
maximum likelihood estimator of the Poisson intensities is $\widehat{\lambda}_i = k_i / c$. -/
theorem poissonLikelihood_mle (c : ℝ≥0) (hc : 0 < c) (k : Fin 4 → ℕ) :
    IsUniqueMLEOn Set.univ (fun lam ↦ poissonLikelihood c lam k)
      (fun i ↦ (k i : ℝ≥0) / c) := by
  rw [isUniqueMLEOn_iff]
  refine ⟨Set.mem_univ _, fun lam _ hne ↦ ?_⟩
  simp only [poissonLikelihood_apply]
  have hc_pos : (0 : ℝ) < (c : ℝ) := hc
  have hhat_mul : ∀ i : Fin 4, (c : ℝ) * (((k i : ℝ≥0) / c : ℝ≥0) : ℝ) = (k i : ℝ) := by
    intro i
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    field_simp [ne_of_gt hc_pos]
  have h_eq : ∀ i : Fin 4,
      Real.exp (-((c : ℝ) * (((k i : ℝ≥0) / c : ℝ≥0) : ℝ))) *
          ((c : ℝ) * (((k i : ℝ≥0) / c : ℝ≥0) : ℝ)) ^ k i /
        (k i).factorial =
      poissonTerm (k i) (k i : ℝ) := by
    intro i
    rw [hhat_mul i]
    rfl
  simp_rw [h_eq]
  refine prod_fin4_lt_prod_of_nonneg
    (fun i ↦ poissonTerm_nonneg (k i) (by positivity))
    (fun i ↦ poissonTerm_self_pos (k i))
    (fun i ↦ poissonTerm_le_self (k i) (by positivity))
    ?_
  have hex : ∃ i : Fin 4, lam i ≠ (k i : ℝ≥0) / c := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, poissonTerm_lt_self (k i) (by positivity) ?_⟩
  intro hmul_eq
  apply hi
  ext
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  rw [eq_div_iff (ne_of_gt hc_pos), mul_comm]
  exact hmul_eq

/-- On observing $(0, 0, 0, 1)$, the unique Poisson MLE is $(0, 0, 0, 1 / c)$. -/
theorem poissonLikelihood_unvaxYoung_mle (c : ℝ≥0) (hc : 0 < c) :
    IsUniqueMLEOn Set.univ (fun lam ↦ poissonLikelihood c lam (unvaxYoungSample 1))
      (cellVec 0 0 0 (1 / c)) := by
  have heq : (fun i : Fin 4 ↦ (unvaxYoungSample 1 i : ℝ≥0) / c) = cellVec 0 0 0 (1 / c) := by
    ext i
    fin_cases i <;> simp
  rw [← heq]
  exact poissonLikelihood_mle c hc (unvaxYoungSample 1)

/-- The Poisson MLE $(0, 0, 0, 1 / c)$ for $(0, 0, 0, 1)$ does not satisfy $S_1$
($\lambda_1 > \lambda_3 = 0$). -/
theorem not_hasAllOldVaxRates_poissonUnvaxYoungMLE (c : ℝ≥0) :
    ¬ HasAllOldVaxRates (cellVec 0 0 0 (1 / c)) := by
  simp [hasAllOldVaxRates_iff]

/-- Factorization of the independent Poisson likelihood into the product over old cells
$\{0, 2\}$ and young cells $\{1, 3\}$. -/
theorem poissonLikelihood_factorization (c : ℝ≥0) (lam : Fin 4 → ℝ≥0) (k : Fin 4 → ℕ) :
    poissonLikelihood c lam k =
      (∏ i ∈ ({0, 2} : Finset (Fin 4)),
        (ProbabilityTheory.poissonMeasure (c * lam i)).real {k i}) *
      (∏ i ∈ ({1, 3} : Finset (Fin 4)),
        (ProbabilityTheory.poissonMeasure (c * lam i)).real {k i}) := by
  rw [poissonLikelihood_def]
  have huniv : (Finset.univ : Finset (Fin 4)) = ({0, 2} : Finset (Fin 4)) ∪ {1, 3} := by decide
  have hdisj : Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} := by decide
  rw [huniv, Finset.prod_union hdisj]

/-- Invariance of the Poisson likelihood for $(0, 0, 0, 1)$ under arbitrary redistribution
between old intensities $\lambda_1$ and $\lambda_3$ keeping $\lambda_1 + \lambda_3$,
$\lambda_2$, and $\lambda_4$ fixed. -/
theorem poissonLikelihood_invariant_old_split (c : ℝ≥0) {lam lam' : Fin 4 → ℝ≥0}
    (h02 : lam 0 + lam 2 = lam' 0 + lam' 2) (h1 : lam 1 = lam' 1) (h3 : lam 3 = lam' 3) :
    poissonLikelihood c lam (unvaxYoungSample 1) =
      poissonLikelihood c lam' (unvaxYoungSample 1) := by
  rw [poissonLikelihood_unvaxYoung, poissonLikelihood_unvaxYoung]
  have h02' : (lam 0 : ℝ) + (lam 2 : ℝ) = (lam' 0 : ℝ) + (lam' 2 : ℝ) := by
    exact_mod_cast h02
  have hsum : ∑ i : Fin 4, (lam i : ℝ) = ∑ i : Fin 4, (lam' i : ℝ) := by
    simp only [Fin.sum_univ_four, h1, h3]
    linarith
  rw [h3, hsum]

/-- Scale-ratio identifiability in the Poisson model: rescaling $(c, \lambda_i)$ to
$(t c, \lambda_i / t)$ for any $t > 0$ leaves the likelihood completely unchanged while
preserving all pairwise intensity ratios $\lambda_i / \lambda_j$. -/
theorem poissonLikelihood_ratio_identifiability (c t : ℝ≥0) (ht : 0 < t)
    (lam : Fin 4 → ℝ≥0) (k : Fin 4 → ℕ) (i j : Fin 4) :
    poissonLikelihood (t * c) (fun r ↦ lam r / t) k = poissonLikelihood c lam k ∧
      ((lam i / t : ℝ≥0) : ℝ) / ((lam j / t : ℝ≥0) : ℝ) = (lam i : ℝ) / (lam j : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := ht
  have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
  refine ⟨?_, ?_⟩
  · simp only [poissonLikelihood_apply]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hmul :
        ((t * c : ℝ≥0) : ℝ) * ((lam r / t : ℝ≥0) : ℝ) = (c : ℝ) * (lam r : ℝ) := by
      rw [NNReal.coe_mul, NNReal.coe_div]
      field_simp [ht_ne]
    rw [hmul]
  · rw [NNReal.coe_div, NNReal.coe_div]
    field_simp [ht_ne]

end PoissonModel

end Papers.arxiv_2107_02522
