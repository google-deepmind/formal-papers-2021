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

/-!
# Multinomial Likelihood Analysis under Sampling Plans A, B, and C

Formalizes the multinomial analysis of Hempel's paradox of the ravens under sampling plans A
(random sampling from the full population), B (random sampling from young individuals), and C
(random sampling from unvaccinated individuals), across unknown, partially known, and fully known
marginal proportions, as well as the large-sample ($n = 10{,}000$) analysis and Polya's plausible-
reasoning asymmetry. All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_02522.multinomLikelihood_unvaxYoung`: closed-form multinomial likelihood
  $L(\theta; (0,0,0,n)) = \theta_4^n$ for observing $n$ unvaccinated young individuals.
- `Papers.arxiv_2107_02522.planA_unknown_margins_mle` and
  `Papers.arxiv_2107_02522.planA_unknown_margins_unidentifiable`: unique unconstrained MLE at
  $(0,0,0,1)$ (violating $S_1$) and unidentifiability of $(\theta_1, \theta_3)$.
- `Papers.arxiv_2107_02522.KnownAgeSimplex`,
  `Papers.arxiv_2107_02522.planA_known_age_mle_iff`, and
  `Papers.arxiv_2107_02522.planA_known_age_half_family`: known old-age marginal $\alpha$ yields
  MLE condition $\theta_4 = 1 - \alpha, \theta_2 = 0$, leaving $(\theta_1, \theta_3)$
  unidentified along $(1/2 - t, 0, t, 1/2)$ for $t \in [0, 1/2]$.
- `Papers.arxiv_2107_02522.KnownBothMarginsSimplex`,
  `Papers.arxiv_2107_02522.planA_known_both_T1_falsifies_S1`, and
  `Papers.arxiv_2107_02522.planA_known_both_mle`: both marginals known; $\beta < \alpha$ (T1)
  falsifies $S_1$, while $0 < \alpha \le \beta < 1$ (T2) yields a unique MLE supporting $S_1$.
- `Papers.arxiv_2107_02522.planB_mle_iff`,
  `Papers.arxiv_2107_02522.planB_unidentifiable_old`, and
  `Papers.arxiv_2107_02522.planB_known_both_T2_supports_S1`: sampling plan B analysis, including
  the sharp behavior under Table `tab:prop2`(T2) marginal constraints.
- `Papers.arxiv_2107_02522.planC_eq_one_iff_S2` and
  `Papers.arxiv_2107_02522.planC_mle_iff`: sampling plan C yields $p_C = 1 \iff S_2$ and
  establishes $S_1$ whenever old individuals exist ($\theta_1 > 0$).
- `Papers.arxiv_2107_02522.sample_10000_summary`,
  `Papers.arxiv_2107_02522.finite_sample_known_margins_10000`, and
  `Papers.arxiv_2107_02522.plausible_reasoning_asymmetry`: $n = 10{,}000$ comparisons and
  asymmetry between $P(\text{Vax} \mid \text{Old})$ and $P(\text{Old} \mid \text{Vax})$.

## Source correspondence

- `main.tex` Section 2 ("Multinomial models under various scenario",
  Tables `tab:prop` and `tab:prop2`, Plans A, B, and C), Section 3 ("What if we sample thousands"),
  and Section 4 ("Conclusions").
-/

public section

namespace Papers.arxiv_2107_02522

open Convexity
open scoped NNReal ENNReal unitInterval

section SimplexHelpers

/-- Construct a `StdSimplex ℝ≥0 (Fin 4)` from four nonnegative real numbers summing to `1`. -/
private noncomputable def mkSimplex4 (w₀ w₁ w₂ w₃ : ℝ)
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) : StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    (cellVec (Real.toNNReal w₀) (Real.toNNReal w₁) (Real.toNNReal w₂) (Real.toNNReal w₃))
  nonneg i := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]
    ext
    simp [cellVec_zero, cellVec_one, cellVec_two, cellVec_three,
      Real.coe_toNNReal w₀ h₀, Real.coe_toNNReal w₁ h₁,
      Real.coe_toNNReal w₂ h₂, Real.coe_toNNReal w₃ h₃]
    linarith

private lemma mkSimplex4_weights_zero (w₀ w₁ w₂ w₃ : ℝ)
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    ((mkSimplex4 w₀ w₁ w₂ w₃ h₀ h₁ h₂ h₃ hsum).weights 0 : ℝ) = w₀ := by
  simp [mkSimplex4, cellVec_zero, Real.coe_toNNReal w₀ h₀]

private lemma mkSimplex4_weights_one (w₀ w₁ w₂ w₃ : ℝ)
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    ((mkSimplex4 w₀ w₁ w₂ w₃ h₀ h₁ h₂ h₃ hsum).weights 1 : ℝ) = w₁ := by
  simp [mkSimplex4, cellVec_one, Real.coe_toNNReal w₁ h₁]

private lemma mkSimplex4_weights_two (w₀ w₁ w₂ w₃ : ℝ)
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    ((mkSimplex4 w₀ w₁ w₂ w₃ h₀ h₁ h₂ h₃ hsum).weights 2 : ℝ) = w₂ := by
  simp [mkSimplex4, cellVec_two, Real.coe_toNNReal w₂ h₂]

private lemma mkSimplex4_weights_three (w₀ w₁ w₂ w₃ : ℝ)
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    ((mkSimplex4 w₀ w₁ w₂ w₃ h₀ h₁ h₂ h₃ hsum).weights 3 : ℝ) = w₃ := by
  simp [mkSimplex4, cellVec_three, Real.coe_toNNReal w₃ h₃]

/-- The four real coordinates of any `StdSimplex ℝ≥0 (Fin 4)` sum to `1`. -/
private lemma simplex_sum_coe (θ : StdSimplex ℝ≥0 (Fin 4)) :
    (θ.weights 0 : ℝ) + (θ.weights 1 : ℝ) + (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ) = 1 := by
  have h := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) θ.total_of_fintype
  rw [Fin.sum_univ_four] at h
  simpa [add_assoc] using h

/-- Every real coordinate of a `StdSimplex ℝ≥0 (Fin 4)` is at most `1`. -/
private lemma simplex_weight_le_one (θ : StdSimplex ℝ≥0 (Fin 4)) (i : Fin 4) :
    (θ.weights i : ℝ) ≤ 1 := by
  have hsum := simplex_sum_coe θ
  have h0 : (0 : ℝ) ≤ θ.weights 0 := (θ.weights 0).coe_nonneg
  have h1 : (0 : ℝ) ≤ θ.weights 1 := (θ.weights 1).coe_nonneg
  have h2 : (0 : ℝ) ≤ θ.weights 2 := (θ.weights 2).coe_nonneg
  have h3 : (0 : ℝ) ≤ θ.weights 3 := (θ.weights 3).coe_nonneg
  fin_cases i <;> dsimp <;> linarith

end SimplexHelpers

section PlanAUnknownMargins

/-- Closed-form multinomial likelihood on observing $n$ unvaccinated young individuals
$(0, 0, 0, n)$: $L(\theta_1, \theta_2, \theta_3, \theta_4) = \theta_4^n$. -/
theorem multinomLikelihood_unvaxYoung (θ : StdSimplex ℝ≥0 (Fin 4)) (n : ℕ) :
    multinomLikelihood θ (unvaxYoungSample n) = (θ.weights 3 : ℝ) ^ n := by
  rw [multinomLikelihood_apply, sum_unvaxYoungSample, Fin.prod_univ_four, Fin.prod_univ_four]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [div_self hfac]

/-- The degenerate probability vector $(0, 0, 0, 1)$ concentrating all mass on unvaccinated
young individuals. -/
noncomputable def e3Simplex : StdSimplex ℝ≥0 (Fin 4) :=
  mkSimplex4 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by norm_num)

@[simp]
lemma e3Simplex_weights_zero : e3Simplex.weights 0 = 0 :=
  Subtype.ext (mkSimplex4_weights_zero 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by norm_num))

@[simp]
lemma e3Simplex_weights_one : e3Simplex.weights 1 = 0 :=
  Subtype.ext (mkSimplex4_weights_one 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by norm_num))

@[simp]
lemma e3Simplex_weights_two : e3Simplex.weights 2 = 0 :=
  Subtype.ext (mkSimplex4_weights_two 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by norm_num))

@[simp]
lemma e3Simplex_weights_three : e3Simplex.weights 3 = 1 :=
  Subtype.ext (mkSimplex4_weights_three 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by norm_num))

/-- Under sampling plan A with completely unknown marginal proportions and $n \ge 1$, the unique
MLE is $\hat{\theta} = (0, 0, 0, 1)$ with maximum likelihood $1$, which violates $S_1$. -/
theorem planA_unknown_margins_mle {n : ℕ} (hn : 1 ≤ n) :
    IsUniqueMLEOn Set.univ (fun θ ↦ multinomLikelihood θ (unvaxYoungSample n)) e3Simplex ∧
      multinomLikelihood e3Simplex (unvaxYoungSample n) = 1 ∧
      ¬ HasAllOldVaxProb e3Simplex := by
  refine ⟨?_, by rw [multinomLikelihood_unvaxYoung]; simp, by simp⟩
  rw [isUniqueMLEOn_iff]
  refine ⟨Set.mem_univ _, fun θ _ hne ↦ ?_⟩
  simp only [multinomLikelihood_unvaxYoung, e3Simplex_weights_three, NNReal.coe_one, one_pow]
  have hle : (θ.weights 3 : ℝ) ≤ 1 := simplex_weight_le_one θ 3
  have hlt : (θ.weights 3 : ℝ) < 1 := by
    refine lt_of_le_of_ne hle fun heq ↦ hne (StdSimplex.ext ?_)
    have hsum := simplex_sum_coe θ
    have h0 : (0 : ℝ) ≤ θ.weights 0 := (θ.weights 0).coe_nonneg
    have h1 : (0 : ℝ) ≤ θ.weights 1 := (θ.weights 1).coe_nonneg
    have h2 : (0 : ℝ) ≤ θ.weights 2 := (θ.weights 2).coe_nonneg
    ext i
    fin_cases i <;> dsimp <;>
      simp only [e3Simplex_weights_zero, e3Simplex_weights_one, e3Simplex_weights_two,
        e3Simplex_weights_three, NNReal.coe_zero, NNReal.coe_one] <;>
      linarith
  simpa using pow_lt_pow_left₀ hlt (θ.weights 3).coe_nonneg (by omega : n ≠ 0)

/-- Under sampling plan A, the multinomial likelihood on $(0, 0, 0, n)$ depends only on
$\theta_4$ and cannot distinguish pairs $(\theta_1, \theta_3)$ with the same old-age marginal
$\theta_1 + \theta_3$ and young-vaccinated proportion $\theta_2$. -/
theorem planA_unknown_margins_unidentifiable
    {θ θ' : StdSimplex ℝ≥0 (Fin 4)}
    (h02 : (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = (θ'.weights 0 : ℝ) + (θ'.weights 2 : ℝ))
    (h1 : θ.weights 1 = θ'.weights 1)
    (n : ℕ) :
    multinomLikelihood θ (unvaxYoungSample n) =
      multinomLikelihood θ' (unvaxYoungSample n) := by
  have h3 : (θ.weights 3 : ℝ) = (θ'.weights 3 : ℝ) := by
    have hs := simplex_sum_coe θ
    have hs' := simplex_sum_coe θ'
    have h1' : (θ.weights 1 : ℝ) = (θ'.weights 1 : ℝ) := congrArg NNReal.toReal h1
    linarith
  rw [multinomLikelihood_unvaxYoung, multinomLikelihood_unvaxYoung, h3]

end PlanAUnknownMargins

section PlanAKnownAge

/-- The parameter subspace where the old-age proportion $\theta_1 + \theta_3$ is known to equal
$\alpha$ (Table `tab:prop` sets $\alpha = 1/2$). -/
def KnownAgeSimplex (α : ℝ) : Set (StdSimplex ℝ≥0 (Fin 4)) :=
  {θ | (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α}

lemma knownAgeSimplex_def (α : ℝ) :
    KnownAgeSimplex α = {θ | (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α} := by
  unfold KnownAgeSimplex; rfl

@[simp]
lemma mem_knownAgeSimplex_iff (α : ℝ) (θ : StdSimplex ℝ≥0 (Fin 4)) :
    θ ∈ KnownAgeSimplex α ↔ (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α := by
  rw [knownAgeSimplex_def, Set.mem_ofPred_eq]

private lemma knownAge_weights_one_three {α : ℝ} {θ : StdSimplex ℝ≥0 (Fin 4)}
    (hθ : θ ∈ KnownAgeSimplex α) :
    (θ.weights 1 : ℝ) + (θ.weights 3 : ℝ) = 1 - α := by
  have h02 : (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α := (mem_knownAgeSimplex_iff α θ).mp hθ
  have hsum := simplex_sum_coe θ
  linarith

/-- Under sampling plan A with known old-age proportion $\alpha \in [0, 1)$ and $n \ge 1$, a
parameter $\theta$ with $\theta_1 + \theta_3 = \alpha$ is an MLE iff $\theta_4 = 1 - \alpha$ and
$\theta_2 = 0$, achieving maximum likelihood $(1 - \alpha)^n$. -/
theorem planA_known_age_mle_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {θ : StdSimplex ℝ≥0 (Fin 4)} (hθ : θ ∈ KnownAgeSimplex α) :
    IsMLEOn (KnownAgeSimplex α) (fun φ ↦ multinomLikelihood φ (unvaxYoungSample n)) θ ↔
      (θ.weights 3 : ℝ) = 1 - α ∧ θ.weights 1 = 0 := by
  have h13 := knownAge_weights_one_three hθ
  have h3_le : (θ.weights 3 : ℝ) ≤ 1 - α := by
    have h1 : (0 : ℝ) ≤ θ.weights 1 := (θ.weights 1).coe_nonneg
    linarith
  let θmax : StdSimplex ℝ≥0 (Fin 4) :=
    mkSimplex4 α 0 0 (1 - α) hα0 le_rfl le_rfl (by linarith) (by ring)
  have hθmax_mem : θmax ∈ KnownAgeSimplex α := by
    rw [mem_knownAgeSimplex_iff]
    simp [θmax, mkSimplex4_weights_zero, mkSimplex4_weights_two]
  have hθmax_val : multinomLikelihood θmax (unvaxYoungSample n) = (1 - α) ^ n := by
    rw [multinomLikelihood_unvaxYoung, mkSimplex4_weights_three]
  rw [isMLEOn_iff]
  constructor
  · rintro ⟨_, hmax⟩
    have hge : (1 - α) ^ n ≤ (θ.weights 3 : ℝ) ^ n := by
      have hm := hmax θmax hθmax_mem
      rw [hθmax_val, multinomLikelihood_unvaxYoung] at hm
      exact hm
    have h3_eq : (θ.weights 3 : ℝ) = 1 - α := by
      refine le_antisymm h3_le ?_
      by_contra hlt
      push Not at hlt
      have hpow : (θ.weights 3 : ℝ) ^ n < (1 - α) ^ n :=
        pow_lt_pow_left₀ hlt (θ.weights 3).coe_nonneg (by omega : n ≠ 0)
      linarith
    refine ⟨h3_eq, NNReal.eq (by simp only [NNReal.coe_zero]; linarith)⟩
  · rintro ⟨h3_eq, _⟩
    refine ⟨hθ, fun φ hφ ↦ ?_⟩
    rw [multinomLikelihood_unvaxYoung, multinomLikelihood_unvaxYoung, h3_eq]
    have hφ13 := knownAge_weights_one_three hφ
    have hφ3_le : (φ.weights 3 : ℝ) ≤ 1 - α := by
      have hφ1 : (0 : ℝ) ≤ φ.weights 1 := (φ.weights 1).coe_nonneg
      linarith
    exact pow_le_pow_left₀ (φ.weights 3).coe_nonneg hφ3_le n

/-- Maximum likelihood value $(1 - \alpha)^n$ achieved by any MLE on `KnownAgeSimplex α`. -/
theorem planA_known_age_mle_val {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {θ : StdSimplex ℝ≥0 (Fin 4)} (hθ : θ ∈ KnownAgeSimplex α)
    (hmle : IsMLEOn (KnownAgeSimplex α) (fun φ ↦ multinomLikelihood φ (unvaxYoungSample n)) θ) :
    multinomLikelihood θ (unvaxYoungSample n) = (1 - α) ^ n := by
  have h3 := ((planA_known_age_mle_iff hα0 hα1 hn hθ).mp hmle).1
  rw [multinomLikelihood_unvaxYoung, h3]

/-- The family $\theta(t) = (1/2 - t, 0, t, 1/2)$ for $t \in [0, 1/2]$ of MLEs under known equal
age proportions $\alpha = 1/2$ (Table `tab:prop`). -/
noncomputable def knownAgeHalfSimplex (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    StdSimplex ℝ≥0 (Fin 4) :=
  mkSimplex4 (1 / 2 - t) 0 t (1 / 2)
    (by linarith [ht.2]) le_rfl ht.1 (by norm_num) (by ring)

@[simp]
lemma knownAgeHalfSimplex_weights_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((knownAgeHalfSimplex t ht).weights 0 : ℝ) = 1 / 2 - t :=
  mkSimplex4_weights_zero _ _ _ _ _ _ _ _ _

@[simp]
lemma knownAgeHalfSimplex_weights_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (knownAgeHalfSimplex t ht).weights 1 = 0 :=
  Subtype.ext (mkSimplex4_weights_one _ _ _ _ _ _ _ _ _)

@[simp]
lemma knownAgeHalfSimplex_weights_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((knownAgeHalfSimplex t ht).weights 2 : ℝ) = t :=
  mkSimplex4_weights_two _ _ _ _ _ _ _ _ _

@[simp]
lemma knownAgeHalfSimplex_weights_three {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((knownAgeHalfSimplex t ht).weights 3 : ℝ) = 1 / 2 :=
  mkSimplex4_weights_three _ _ _ _ _ _ _ _ _

/-- For $\alpha = 1/2$ (Table `tab:prop`), every $\theta(t) = (1/2 - t, 0, t, 1/2)$ with
$t \in [0, 1/2]$ is an MLE with likelihood $(1/2)^n$, while $S_1$ holds iff $t = 0$. -/
theorem planA_known_age_half_family {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    knownAgeHalfSimplex t ht ∈ KnownAgeSimplex (1 / 2) ∧
      IsMLEOn (KnownAgeSimplex (1 / 2))
        (fun φ ↦ multinomLikelihood φ (unvaxYoungSample n))
        (knownAgeHalfSimplex t ht) ∧
      multinomLikelihood (knownAgeHalfSimplex t ht) (unvaxYoungSample n) = (1 / 2 : ℝ) ^ n ∧
      (HasAllOldVaxProb (knownAgeHalfSimplex t ht) ↔ t = 0) := by
  have hmem : knownAgeHalfSimplex t ht ∈ KnownAgeSimplex (1 / 2) := by
    rw [mem_knownAgeSimplex_iff]
    simp
  have hmle : IsMLEOn (KnownAgeSimplex (1 / 2))
      (fun φ ↦ multinomLikelihood φ (unvaxYoungSample n)) (knownAgeHalfSimplex t ht) := by
    rw [planA_known_age_mle_iff (by norm_num) (by norm_num) hn hmem]
    simp only [knownAgeHalfSimplex_weights_three, knownAgeHalfSimplex_weights_one, and_true]
    norm_num
  refine ⟨hmem, hmle, by rw [multinomLikelihood_unvaxYoung]; simp, ?_⟩
  rw [hasAllOldVaxProb_iff]
  constructor
  · rintro ⟨h2, _⟩
    have h2' := congrArg NNReal.toReal h2
    simpa using h2'
  · rintro rfl
    refine ⟨Subtype.ext (knownAgeHalfSimplex_weights_two ht), ?_⟩
    rw [← NNReal.coe_pos, knownAgeHalfSimplex_weights_zero]
    linarith

end PlanAKnownAge

section PlanAKnownBothMargins

/-- The parameter subspace where both the old-age proportion $\theta_1 + \theta_3 = \alpha$ and
the vaccinated proportion $\theta_1 + \theta_2 = \beta$ are known (Table `tab:prop2`). -/
def KnownBothMarginsSimplex (α β : ℝ) : Set (StdSimplex ℝ≥0 (Fin 4)) :=
  {θ | (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α ∧
    (θ.weights 0 : ℝ) + (θ.weights 1 : ℝ) = β}

lemma knownBothMarginsSimplex_def (α β : ℝ) :
    KnownBothMarginsSimplex α β =
      {θ | (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α ∧
        (θ.weights 0 : ℝ) + (θ.weights 1 : ℝ) = β} := by
  unfold KnownBothMarginsSimplex; rfl

@[simp]
lemma mem_knownBothMarginsSimplex_iff (α β : ℝ) (θ : StdSimplex ℝ≥0 (Fin 4)) :
    θ ∈ KnownBothMarginsSimplex α β ↔
      (θ.weights 0 : ℝ) + (θ.weights 2 : ℝ) = α ∧
        (θ.weights 0 : ℝ) + (θ.weights 1 : ℝ) = β := by
  rw [knownBothMarginsSimplex_def, Set.mem_ofPred_eq]

/-- When both marginals $\theta_1 + \theta_3 = \alpha$ and $\theta_1 + \theta_2 = \beta$ are fixed,
there is one free parameter $\theta_4$, which determines $(\theta_1, \theta_2, \theta_3)$
linearly and lies in $[\max(0, 1 - \alpha - \beta), \min(1 - \alpha, 1 - \beta)]$. -/
theorem knownBothMargins_identities {α β : ℝ} {θ : StdSimplex ℝ≥0 (Fin 4)}
    (hθ : θ ∈ KnownBothMarginsSimplex α β) :
    (θ.weights 0 : ℝ) = α + β - 1 + (θ.weights 3 : ℝ) ∧
      (θ.weights 1 : ℝ) = 1 - α - (θ.weights 3 : ℝ) ∧
      (θ.weights 2 : ℝ) = 1 - β - (θ.weights 3 : ℝ) ∧
      max 0 (1 - α - β) ≤ (θ.weights 3 : ℝ) ∧
      (θ.weights 3 : ℝ) ≤ min (1 - α) (1 - β) := by
  rcases (mem_knownBothMarginsSimplex_iff α β θ).mp hθ with ⟨h02, h01⟩
  have hsum := simplex_sum_coe θ
  have h0 : (0 : ℝ) ≤ θ.weights 0 := (θ.weights 0).coe_nonneg
  have h1 : (0 : ℝ) ≤ θ.weights 1 := (θ.weights 1).coe_nonneg
  have h2 : (0 : ℝ) ≤ θ.weights 2 := (θ.weights 2).coe_nonneg
  have h3 : (0 : ℝ) ≤ θ.weights 3 := (θ.weights 3).coe_nonneg
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [max_le_iff]
    exact ⟨h3, by linarith⟩
  · rw [le_min_iff]
    exact ⟨by linarith, by linarith⟩

/-- Subcase T1: when the vaccinated proportion $\beta$ is strictly less than the old-age
proportion $\alpha$, every feasible parameter satisfies $\theta_3 \ge \alpha - \beta > 0$,
falsifying $S_1$. -/
theorem planA_known_both_T1_falsifies_S1 {α β : ℝ} (hβα : β < α)
    {θ : StdSimplex ℝ≥0 (Fin 4)} (hθ : θ ∈ KnownBothMarginsSimplex α β) :
    α - β ≤ (θ.weights 2 : ℝ) ∧ ¬ HasAllOldVaxProb θ := by
  rcases (mem_knownBothMarginsSimplex_iff α β θ).mp hθ with ⟨h02, h01⟩
  have h1 : (0 : ℝ) ≤ θ.weights 1 := (θ.weights 1).coe_nonneg
  have h2_ge : α - β ≤ (θ.weights 2 : ℝ) := by linarith
  refine ⟨h2_ge, ?_⟩
  rw [hasAllOldVaxProb_iff]
  rintro ⟨h2_zero, _⟩
  have h2_coe : (θ.weights 2 : ℝ) = 0 := congrArg NNReal.toReal h2_zero
  linarith

/-- Specialization of Subcase T1 to Table `tab:prop2`(T1) ($\alpha = 1/2$, $\beta = 1/5$):
$\theta_3 \ge 3/10$ and $S_1$ is falsified. -/
theorem planA_known_both_T1_table3 {θ : StdSimplex ℝ≥0 (Fin 4)}
    (hθ : θ ∈ KnownBothMarginsSimplex (1 / 2) (1 / 5)) :
    3 / 10 ≤ (θ.weights 2 : ℝ) ∧ ¬ HasAllOldVaxProb θ := by
  have h := planA_known_both_T1_falsifies_S1 (by norm_num : (1 / 5 : ℝ) < 1 / 2) hθ
  exact ⟨by linarith [h.1], h.2⟩

/-- The boundary simplex $(\alpha, \beta - \alpha, 0, 1 - \beta)$ maximizing $\theta_4$ when
$0 \le \alpha \le \beta \le 1$. -/
noncomputable def mleBothMarginsSimplex (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    StdSimplex ℝ≥0 (Fin 4) :=
  mkSimplex4 α (β - α) 0 (1 - β)
    hα0 (sub_nonneg.mpr hαβ) le_rfl (sub_nonneg.mpr hβ1) (by ring)

@[simp]
lemma mleBothMarginsSimplex_weights_zero (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    ((mleBothMarginsSimplex α β hα0 hαβ hβ1).weights 0 : ℝ) = α :=
  mkSimplex4_weights_zero _ _ _ _ _ _ _ _ _

@[simp]
lemma mleBothMarginsSimplex_weights_one (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    ((mleBothMarginsSimplex α β hα0 hαβ hβ1).weights 1 : ℝ) = β - α :=
  mkSimplex4_weights_one _ _ _ _ _ _ _ _ _

@[simp]
lemma mleBothMarginsSimplex_weights_two (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    (mleBothMarginsSimplex α β hα0 hαβ hβ1).weights 2 = 0 :=
  Subtype.ext (mkSimplex4_weights_two _ _ _ _ _ _ _ _ _)

@[simp]
lemma mleBothMarginsSimplex_weights_three (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    ((mleBothMarginsSimplex α β hα0 hαβ hβ1).weights 3 : ℝ) = 1 - β :=
  mkSimplex4_weights_three _ _ _ _ _ _ _ _ _

lemma mleBothMarginsSimplex_mem (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    mleBothMarginsSimplex α β hα0 hαβ hβ1 ∈ KnownBothMarginsSimplex α β := by
  rw [mem_knownBothMarginsSimplex_iff]
  simp

/-- Subcase T2: when $0 < \alpha \le \beta < 1$ and $n \ge 1$, the unique MLE over
`KnownBothMarginsSimplex α β` is $(\alpha, \beta - \alpha, 0, 1 - \beta)$, which satisfies $S_1$. -/
theorem planA_known_both_mle {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    IsUniqueMLEOn (KnownBothMarginsSimplex α β)
      (fun θ ↦ multinomLikelihood θ (unvaxYoungSample n))
      (mleBothMarginsSimplex α β (le_of_lt hα0) hαβ (le_of_lt hβ1)) ∧
      HasAllOldVaxProb (mleBothMarginsSimplex α β (le_of_lt hα0) hαβ (le_of_lt hβ1)) := by
  set θhat := mleBothMarginsSimplex α β (le_of_lt hα0) hαβ (le_of_lt hβ1)
  refine ⟨?_, ?_⟩
  · rw [isUniqueMLEOn_iff]
    refine ⟨mleBothMarginsSimplex_mem _ _ _ _ _, fun θ hθ hne ↦ ?_⟩
    simp only [multinomLikelihood_unvaxYoung, θhat, mleBothMarginsSimplex_weights_three]
    obtain ⟨h0, h1, h2, _, h3_min⟩ := knownBothMargins_identities hθ
    have h3_le : (θ.weights 3 : ℝ) ≤ 1 - β := (le_min_iff.mp h3_min).2
    have h3_lt : (θ.weights 3 : ℝ) < 1 - β := by
      refine lt_of_le_of_ne h3_le fun h3_eq ↦ hne (StdSimplex.ext ?_)
      ext i
      fin_cases i <;> dsimp <;>
        simp only [θhat, mleBothMarginsSimplex_weights_zero, mleBothMarginsSimplex_weights_one,
          mleBothMarginsSimplex_weights_two, mleBothMarginsSimplex_weights_three,
          NNReal.coe_zero, h0, h1, h2, h3_eq] <;>
        ring
    exact pow_lt_pow_left₀ h3_lt (θ.weights 3).coe_nonneg (by omega : n ≠ 0)
  · rw [hasAllOldVaxProb_iff]
    refine ⟨by simp [θhat], ?_⟩
    rw [← NNReal.coe_pos]
    simpa [θhat] using hα0

/-- Specialization of Subcase T2 to Table `tab:prop2`(T2) ($\alpha = 1/2$, $\beta = 3/5$): the
unique MLE is $(1/2, 1/10, 0, 2/5)$ and satisfies $S_1$. -/
theorem planA_known_both_T2_table3 {n : ℕ} (hn : 1 ≤ n) :
    let θhat := mleBothMarginsSimplex (1 / 2) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
    IsUniqueMLEOn (KnownBothMarginsSimplex (1 / 2) (3 / 5))
      (fun θ ↦ multinomLikelihood θ (unvaxYoungSample n)) θhat ∧
      (θhat.weights 0 : ℝ) = 1 / 2 ∧
      (θhat.weights 1 : ℝ) = 1 / 10 ∧
      θhat.weights 2 = 0 ∧
      (θhat.weights 3 : ℝ) = 2 / 5 ∧
      HasAllOldVaxProb θhat := by
  dsimp only
  obtain ⟨hmle, hS1⟩ := planA_known_both_mle
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) < 1) hn
  refine ⟨hmle, ?_, ?_, by simp, ?_, hS1⟩ <;> simp <;> norm_num

end PlanAKnownBothMargins

section SamplingPlanB

/-- For any $\theta$, the Plan B likelihood $L_B(\theta; n, n)$ is at most $1$. -/
theorem planBLikelihood_le_one (θ : StdSimplex ℝ≥0 (Fin 4)) (n : ℕ) :
    planBLikelihood θ n n ≤ 1 := by
  rw [planBLikelihood_self]
  exact pow_le_one₀ (planBProb_nonneg θ) (planBProb_le_one θ)

private lemma planBProb_eq_one_iff {θ : StdSimplex ℝ≥0 (Fin 4)}
    (hpos : 0 < (θ.weights 1 : ℝ) + (θ.weights 3 : ℝ)) :
    planBProb θ = 1 ↔ θ.weights 1 = 0 := by
  rw [planBProb_def, div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor
  · intro h
    ext
    simp only [NNReal.coe_zero]
    linarith
  · intro h
    simp [h]

/-- Under sampling plan B, for $n \ge 1$ and $\theta_2 + \theta_4 > 0$, $L_B(\theta; n, n) = 1$
iff $\theta_2 = 0$ (all young people are unvaccinated). -/
theorem planB_mle_iff {θ : StdSimplex ℝ≥0 (Fin 4)}
    (hpos : 0 < (θ.weights 1 : ℝ) + (θ.weights 3 : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    planBLikelihood θ n n = 1 ↔ θ.weights 1 = 0 := by
  rw [planBLikelihood_self]
  constructor
  · intro hpow
    by_contra hne
    have hlt : planBProb θ < 1 :=
      lt_of_le_of_ne (planBProb_le_one θ) ((planBProb_eq_one_iff hpos).not.mpr hne)
    have hpow_lt : (planBProb θ) ^ n < 1 := by
      simpa using pow_lt_pow_left₀ hlt (planBProb_nonneg θ) (by omega : n ≠ 0)
    linarith
  · intro h1
    rw [(planBProb_eq_one_iff hpos).mpr h1, one_pow]

/-- Sampling plan B depends only on $(\theta_2, \theta_4)$ and carries no information about
$(\theta_1, \theta_3)$ when margins are unconstrained. -/
theorem planB_unidentifiable_old {θ θ' : StdSimplex ℝ≥0 (Fin 4)}
    (h1 : θ.weights 1 = θ'.weights 1) (h3 : θ.weights 3 = θ'.weights 3) (n m : ℕ) :
    planBLikelihood θ n m = planBLikelihood θ' n m := by
  have hunit : planBUnit θ = planBUnit θ' := by
    ext
    simp [planBProb_def, h1, h3]
  rw [planBLikelihood_def, planBLikelihood_def, hunit]

/-- Sharp analysis of sampling plan B under Table `tab:prop2`(T2) marginal constraints
($\alpha = 1/2, \beta = 3/5$): $p_B(\theta) = 2\theta_4$, so for $n \ge 1$ the unique MLE of
$L_B(\theta; n, n)$ over `KnownBothMarginsSimplex (1 / 2) (3 / 5)` is $(1/2, 1/10, 0, 2/5)$,
which does satisfy $S_1$. -/
theorem planB_known_both_T2_supports_S1 :
    (∀ θ ∈ KnownBothMarginsSimplex (1 / 2) (3 / 5),
      planBProb θ = 2 * (θ.weights 3 : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      let θhat := mleBothMarginsSimplex (1 / 2) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
      IsUniqueMLEOn (KnownBothMarginsSimplex (1 / 2) (3 / 5))
        (fun φ ↦ planBLikelihood φ n n) θhat ∧
        HasAllOldVaxProb θhat) := by
  have hpB : ∀ θ ∈ KnownBothMarginsSimplex (1 / 2) (3 / 5),
      planBProb θ = 2 * (θ.weights 3 : ℝ) := by
    intro θ hθ
    obtain ⟨_, h1, _, _, _⟩ := knownBothMargins_identities hθ
    rw [planBProb_def, h1]
    ring
  refine ⟨hpB, fun {n} hn ↦ ?_⟩
  dsimp only
  set θhat := mleBothMarginsSimplex (1 / 2) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hθhat_mem : θhat ∈ KnownBothMarginsSimplex (1 / 2) (3 / 5) :=
    mleBothMarginsSimplex_mem _ _ _ _ _
  obtain ⟨hA_mle, hS1⟩ := planA_known_both_mle
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) < 1) hn
  rw [isUniqueMLEOn_iff] at hA_mle ⊢
  refine ⟨⟨hθhat_mem, fun θ hθ hne ↦ ?_⟩, hS1⟩
  have hlt := hA_mle.2 θ hθ hne
  simp only [multinomLikelihood_unvaxYoung] at hlt
  simp only [planBLikelihood_self, hpB θ hθ, hpB θhat hθhat_mem]
  rw [mul_pow, mul_pow]
  exact mul_lt_mul_of_pos_left hlt (by positivity)

end SamplingPlanB

section SamplingPlanC

/-- Under sampling plan C, for $\theta_3 + \theta_4 > 0$, the conditional probability
$p_C = \theta_4 / (\theta_3 + \theta_4)$ equals $1$ iff $\theta_3 = 0$, which is equivalent to
$S_2$. -/
theorem planC_eq_one_iff_S2 {θ : StdSimplex ℝ≥0 (Fin 4)}
    (hpos : 0 < (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ)) :
    (planCProb θ = 1 ↔ HasAllUnvaxYoungProb θ) ∧ (planCProb θ = 1 ↔ θ.weights 2 = 0) := by
  have hzero : planCProb θ = 1 ↔ θ.weights 2 = 0 := by
    rw [planCProb_def, div_eq_one_iff_eq (ne_of_gt hpos)]
    constructor
    · intro h
      ext
      simp only [NNReal.coe_zero]
      linarith
    · intro h
      simp [h]
  refine ⟨?_, hzero⟩
  rw [hzero, hasAllUnvaxYoungProb_iff]
  refine ⟨fun h2 ↦ ⟨h2, ?_⟩, fun h ↦ h.1⟩
  have h2' : (θ.weights 2 : ℝ) = 0 := congrArg NNReal.toReal h2
  rw [← NNReal.coe_pos]
  linarith

/-- For any $\theta$, the Plan C likelihood $L_C(\theta; n, n)$ is at most $1$. -/
theorem planCLikelihood_le_one (θ : StdSimplex ℝ≥0 (Fin 4)) (n : ℕ) :
    planCLikelihood θ n n ≤ 1 := by
  rw [planCLikelihood_self]
  exact pow_le_one₀ (planCProb_nonneg θ) (planCProb_le_one θ)

/-- Under sampling plan C, for $n \ge 1$ and $\theta_3 + \theta_4 > 0$, $L_C(\theta; n, n) = 1$
iff $\theta_3 = 0$, which implies $S_1$ whenever old individuals exist ($\theta_1 > 0$); the same
equivalence holds on `KnownBothMarginsSimplex α β` for all $0 < \alpha \le \beta < 1$. -/
theorem planC_mle_iff :
    (∀ {θ : StdSimplex ℝ≥0 (Fin 4)}, 0 < (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ) →
      ∀ {n : ℕ}, 1 ≤ n →
        (planCLikelihood θ n n = 1 ↔ θ.weights 2 = 0) ∧
        (planCLikelihood θ n n = 1 → 0 < θ.weights 0 → HasAllOldVaxProb θ)) ∧
    (∀ {α β : ℝ}, 0 < α → α ≤ β → β < 1 →
      ∀ {θ : StdSimplex ℝ≥0 (Fin 4)}, θ ∈ KnownBothMarginsSimplex α β →
        ∀ {n : ℕ}, 1 ≤ n →
          (planCLikelihood θ n n = 1 ↔ θ.weights 2 = 0) ∧
          (planCLikelihood θ n n = 1 → HasAllOldVaxProb θ)) := by
  have hunconstr : ∀ {θ : StdSimplex ℝ≥0 (Fin 4)},
      0 < (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ) →
      ∀ {n : ℕ}, 1 ≤ n →
        (planCLikelihood θ n n = 1 ↔ θ.weights 2 = 0) ∧
        (planCLikelihood θ n n = 1 → 0 < θ.weights 0 → HasAllOldVaxProb θ) := by
    intro θ hpos n hn
    have hiff : planCLikelihood θ n n = 1 ↔ θ.weights 2 = 0 := by
      rw [planCLikelihood_self]
      constructor
      · intro hpow
        by_contra hne
        have hlt : planCProb θ < 1 :=
          lt_of_le_of_ne (planCProb_le_one θ) (((planC_eq_one_iff_S2 hpos).2).not.mpr hne)
        have hpow_lt : (planCProb θ) ^ n < 1 := by
          simpa using pow_lt_pow_left₀ hlt (planCProb_nonneg θ) (by omega : n ≠ 0)
        linarith
      · intro h2
        rw [((planC_eq_one_iff_S2 hpos).2).mpr h2, one_pow]
    refine ⟨hiff, fun hlik h0 ↦ ?_⟩
    rw [hasAllOldVaxProb_iff]
    exact ⟨hiff.mp hlik, h0⟩
  refine ⟨hunconstr, fun {α β} hα0 _ hβ1 {θ} hθ {n} hn ↦ ?_⟩
  obtain ⟨h0, _, h2, _, _⟩ := knownBothMargins_identities hθ
  have hpos : 0 < (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ) := by linarith
  obtain ⟨hiff, hS1⟩ := hunconstr hpos hn
  refine ⟨hiff, fun hlik ↦ hS1 hlik ?_⟩
  have h2_zero : (θ.weights 2 : ℝ) = 0 := congrArg NNReal.toReal (hiff.mp hlik)
  rw [← NNReal.coe_pos]
  linarith

end SamplingPlanC

section LargeSampleAndConclusions

/-- Large-sample ($n = 10{,}000$) summary: observing $10{,}000$ unvaccinated young individuals
still fails to support $S_1$ under Plan A (unconstrained) or Plan B, whereas it characterizes
$\theta_3 = 0$ (and hence $S_1$ when $\theta_1 > 0$) under Plan C. -/
theorem sample_10000_summary :
    (IsUniqueMLEOn Set.univ
        (fun θ ↦ multinomLikelihood θ (unvaxYoungSample 10000)) e3Simplex ∧
      multinomLikelihood e3Simplex (unvaxYoungSample 10000) = 1 ∧
      ¬ HasAllOldVaxProb e3Simplex) ∧
    (∀ θ : StdSimplex ℝ≥0 (Fin 4), 0 < (θ.weights 1 : ℝ) + (θ.weights 3 : ℝ) →
      (planBLikelihood θ 10000 10000 = 1 ↔ θ.weights 1 = 0)) ∧
    (∀ θ : StdSimplex ℝ≥0 (Fin 4), 0 < (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ) →
      (planCLikelihood θ 10000 10000 = 1 ↔ HasAllUnvaxYoungProb θ) ∧
      (planCLikelihood θ 10000 10000 = 1 → 0 < θ.weights 0 → HasAllOldVaxProb θ)) := by
  refine ⟨planA_unknown_margins_mle (by norm_num), ?_, ?_⟩
  · intro θ hpos
    exact planB_mle_iff hpos (by norm_num)
  · intro θ hpos
    obtain ⟨hiff, hS1⟩ := planC_mle_iff.1 hpos (by norm_num : 1 ≤ 10000)
    have h2S2 : θ.weights 2 = 0 ↔ HasAllUnvaxYoungProb θ :=
      ((planC_eq_one_iff_S2 hpos).2).symm.trans ((planC_eq_one_iff_S2 hpos).1)
    exact ⟨hiff.trans h2S2, hS1⟩

/-- Finite-sample known-margins example: among $10{,}000$ sampled individuals with $5{,}000$ old,
$5{,}000$ young, $6{,}000$ vaccinated, and $4{,}000$ unvaccinated, $n_4 = 4{,}000$ forces
$n_3 = 0$ and $n_1 = 5{,}000$ ($S_1$), whereas $n_4 < 4{,}000$ forces $n_3 > 0$. -/
theorem finite_sample_known_margins_10000 (n : Fin 4 → ℕ)
    (hold : n 0 + n 2 = 5000) (hyoung : n 1 + n 3 = 5000)
    (hvax : n 0 + n 1 = 6000) (hunvax : n 2 + n 3 = 4000) :
    n 2 = 4000 - n 3 ∧
      n 0 = 1000 + n 3 ∧
      n 1 = 5000 - n 3 ∧
      (n 3 = 4000 ↔ n 2 = 0 ∧ n 0 = 5000) ∧
      (n 3 < 4000 → 0 < n 2) := by
  have h2 : n 2 = 4000 - n 3 := Nat.eq_sub_of_add_eq hunvax
  exact ⟨h2, by omega⟩

/-- Plausible-reasoning asymmetry: if $S_1$ holds ($\theta_1 > \theta_3 = 0$), the conditional
probability $P(\text{Vax} \mid \text{Old}) = \theta_1 / (\theta_1 + \theta_3)$ equals $1$,
whereas whenever vaccinated young individuals exist ($\theta_2 > 0$),
$P(\text{Old} \mid \text{Vax}) = \theta_1 / (\theta_1 + \theta_2) < 1$. -/
theorem plausible_reasoning_asymmetry (θ : StdSimplex ℝ≥0 (Fin 4)) :
    (HasAllOldVaxProb θ →
      (θ.weights 0 : ℝ) / ((θ.weights 0 : ℝ) + (θ.weights 2 : ℝ)) = 1) ∧
    (0 < θ.weights 1 →
      (θ.weights 0 : ℝ) / ((θ.weights 0 : ℝ) + (θ.weights 1 : ℝ)) < 1) := by
  refine ⟨fun hS1 ↦ ?_, fun h1 ↦ ?_⟩
  · rcases (hasAllOldVaxProb_iff θ).mp hS1 with ⟨h2, h0⟩
    have h0' : (0 : ℝ) < θ.weights 0 := NNReal.coe_pos.mpr h0
    simp [h2, ne_of_gt h0']
  · have h0' : (0 : ℝ) ≤ θ.weights 0 := (θ.weights 0).coe_nonneg
    have h1' : (0 : ℝ) < θ.weights 1 := NNReal.coe_pos.mpr h1
    rw [div_lt_one (by linarith)]
    linarith

end LargeSampleAndConclusions

end Papers.arxiv_2107_02522
