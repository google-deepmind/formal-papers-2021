module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, "An inexact restoration-nonsmooth algorithm
with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning
and stochastic linear complementarity problems", arXiv:2103.13651 (v6),
https://arxiv.org/abs/2103.13651. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_13651.Defs

import Mathlib.Analysis.Convex.Strong

/-!
# Problem Models and Intended-Domain Non-Vacuity for IR-NS

Formalizes the two mathematical problem families studied in Section 4 (`Numerical experiments`)
of Krejic, Krklec Jerinkic, and Ostojic (`arXiv:2103.13651v6`) and proves joint non-vacuity of
all main theorem hypotheses on a non-degenerate two-dimensional instance:

1. **$L_2$-regularized binary hinge loss (`Papers.arxiv_2103_13651.hingeLossSample`,
   `Papers.arxiv_2103_13651.hingeLossObjective`)**: establishes nonnegativity,
   `λ`-strong convexity, lower boundedness, sublevel compactness (`Assumption A1` and
   `Assumption A4`), and realization as a `StochasticOptProblem` under the uniform empirical
   measure on `Fin Nmax`.
2. **Expected Residual Minimization (ERM) for Stochastic Linear Complementarity Problems
   (`Papers.arxiv_2103_13651.ncpMin`, `Papers.arxiv_2103_13651.slcpErmSample`,
   `Papers.arxiv_2103_13651.slcpErmObjective`)**: establishes exact equivalence between
   vanishing of the `min`-NCP residual and linear complementarity (`x ≥ 0`, `M x + q ≥ 0`,
   `xᵀ (M x + q) = 0`), continuity (`Assumption A1`), nonnegativity, and almost-sure SLCP
   equivalence.
3. **Section 4 variable sample size restoration and trial lower-bound rules
   (`Papers.arxiv_2103_13651.fsRestorationSize`, `Papers.arxiv_2103_13651.ermRestorationSize`,
   `Papers.arxiv_2103_13651.fsTrialSampleSize`,
   `Papers.arxiv_2103_13651.ermTrialSampleSize`)**: verifies the Step S1 restoration
   contraction inequalities and exact equivalence between the Step S3 trial sample size lower
   bounds and the linearized merit-function decrease condition (eq. (2.4)).
4. **Joint intended-domain non-vacuity
   (`Papers.arxiv_2103_13651.exists_joint_nondegenerate_irns_instance`)**:
   constructs a genuine non-degenerate two-dimensional `L_2`-regularized hinge-loss
   `StochasticOptProblem` with non-zero initial point `x₀ ≠ x^*` and a valid `IR-NS` trajectory
   satisfying all assumptions of Lemma 2.1–2.3, Lemma 3.1, Theorems 3.1–3.4, and Corollary 3.1.

## Main declarations

* `Papers.arxiv_2103_13651.hingeLossSample` (`_def`, `_apply`, `_nonneg`, `_strongConvexOn`),
  `Papers.arxiv_2103_13651.hingeLossObjective` (`_def`, `_apply`, `_strongConvexOn`,
  `_bddBelow`, `_isCompact_sublevel`, `_eq_prob_objective`).
* `Papers.arxiv_2103_13651.ncpMin` (`_def`, `_apply`, `_eq_zero_iff`),
  `Papers.arxiv_2103_13651.slcpErmSample` (`_def`, `_apply`, `_nonneg`, `_eq_zero_iff`),
  `Papers.arxiv_2103_13651.continuous_slcpErmSample`,
  `Papers.arxiv_2103_13651.slcpErmObjective` (`_def`, `_apply`, `_nonneg`, `_eq_zero_iff_ae`).
* `Papers.arxiv_2103_13651.fsRestorationSize` (`_def`, `_apply`, `_spec`),
  `Papers.arxiv_2103_13651.ermRestorationSize` (`_def`, `_apply`, `_spec`),
  `Papers.arxiv_2103_13651.fsTrialSampleSize` (`_def`, `_apply`, `_le_iff`),
  `Papers.arxiv_2103_13651.ermTrialSampleSize` (`_def`, `_apply`, `_le_iff`).
* `Papers.arxiv_2103_13651.exists_joint_nondegenerate_irns_instance`.

## Source correspondence

* `oktobar_NKNKJTO_clean.tex` (`arXiv:2103.13651v6`):
  - Section 4 binary hinge loss (lines 485–488):
    `Papers.arxiv_2103_13651.hingeLossSample`,
    `Papers.arxiv_2103_13651.hingeLossObjective`,
    `Papers.arxiv_2103_13651.hingeLossObjective_strongConvexOn`,
    `Papers.arxiv_2103_13651.hingeLossObjective_isCompact_sublevel`,
    `Papers.arxiv_2103_13651.hingeLossObjective_eq_prob_objective`.
  - Section 4 SLCP-ERM formulation (lines 509–528):
    `Papers.arxiv_2103_13651.ncpMin`,
    `Papers.arxiv_2103_13651.ncpMin_eq_zero_iff`,
    `Papers.arxiv_2103_13651.slcpErmSample`,
    `Papers.arxiv_2103_13651.continuous_slcpErmSample`,
    `Papers.arxiv_2103_13651.slcpErmSample_eq_zero_iff`,
    `Papers.arxiv_2103_13651.slcpErmObjective`,
    `Papers.arxiv_2103_13651.slcpErmObjective_eq_zero_iff_ae`.
  - Section 4 restoration sample sizes and trial lower bounds (lines 539–549):
    `Papers.arxiv_2103_13651.fsRestorationSize`,
    `Papers.arxiv_2103_13651.fsRestorationSize_spec`,
    `Papers.arxiv_2103_13651.ermRestorationSize`,
    `Papers.arxiv_2103_13651.ermRestorationSize_spec`,
    `Papers.arxiv_2103_13651.fsTrialSampleSize`,
    `Papers.arxiv_2103_13651.fsTrialSampleSize_le_iff`,
    `Papers.arxiv_2103_13651.ermTrialSampleSize`,
    `Papers.arxiv_2103_13651.ermTrialSampleSize_le_iff`.
-/

public section

open Filter Matrix MeasureTheory Optimization Set Topology
open scoped InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2103_13651

private lemma antitone_finiteSumInfeasibility (Nmax : ℕ) :
    Antitone (finiteSumInfeasibility Nmax) := by
  intro a b hab
  simp only [finiteSumInfeasibility_apply]
  by_cases ha : a ≤ Nmax
  · by_cases hb : b ≤ Nmax
    · simp only [ha, hb, ↓reduceIte]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Nmax)
      exact_mod_cast Nat.sub_le_sub_left hab Nmax
    · simp only [ha, hb, ↓reduceIte]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg Nmax)
  · by_cases hb : b ≤ Nmax
    · exfalso; exact ha (hab.trans hb)
    · simp only [ha, hb, ↓reduceIte, le_rfl]

private lemma tendsto_finiteSumInfeasibility (Nmax : ℕ) :
    Tendsto (finiteSumInfeasibility Nmax) atTop (𝓝 0) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nmax + 1) fun n hn ↦ ?_
  simp [finiteSumInfeasibility_apply, show ¬ n ≤ Nmax by omega]

section HingeLoss

/-- Single-sample `L_2`-regularized binary hinge loss (Section 4, lines 485–488):
`f_i(x) = (λ / 2) * ‖x‖^2 + max 0 (1 - z_i * ⟪x, w_i⟫)`. -/
noncomputable def hingeLossSample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : E) (z : ℝ) (x : E) : ℝ :=
  (lam / 2) * ‖x‖ ^ 2 + max 0 (1 - z * inner ℝ x w)

/-- Definitional expansion of `Papers.arxiv_2103_13651.hingeLossSample`. -/
theorem hingeLossSample_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : E) (z : ℝ) (x : E) :
    hingeLossSample lam w z x = (lam / 2) * ‖x‖ ^ 2 + max 0 (1 - z * inner ℝ x w) := by rfl

@[simp, grind =]
theorem hingeLossSample_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : E) (z : ℝ) (x : E) :
    hingeLossSample lam w z x = (lam / 2) * ‖x‖ ^ 2 + max 0 (1 - z * inner ℝ x w) := by rfl

/-- Nonnegativity of `hingeLossSample` for `0 ≤ lam`. -/
theorem hingeLossSample_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (hlam : 0 ≤ lam) (w : E) (z : ℝ) (x : E) :
    0 ≤ hingeLossSample lam w z x := by
  rw [hingeLossSample_apply]
  exact add_nonneg (by positivity) (le_max_left _ _)

private lemma hingeTerm_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) (z : ℝ) : ConvexOn ℝ Set.univ (fun x : E ↦ max 0 (1 - z * inner ℝ x w)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hlin : 1 - z * (a * inner ℝ x w + b * inner ℝ y w) =
      a * (1 - z * inner ℝ x w) + b * (1 - z * inner ℝ y w) := by
    have : (1 : ℝ) = a + b := hab.symm
    linarith [show (a + b) * 1 = a + b by ring]
  rw [hlin]
  refine max_le (by positivity) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- `lam`-strong convexity of `hingeLossSample` on a real inner product space. -/
theorem hingeLossSample_strongConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : E) (z : ℝ) :
    StrongConvexOn Set.univ lam (hingeLossSample lam w z) := by
  have hhinge := hingeTerm_convexOn w z
  have hquad_sc : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    intro x y a b _ _ hab
    have h1 : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right]
      simp only [mul_pow, sq_abs]
      ring
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [h1, h2]
    have ha2 : a ^ 2 = a - a * b := by
      have : a * (a + b) = a := by rw [hab, mul_one]
      linarith [show a * (a + b) = a ^ 2 + a * b by ring]
    have hb2 : b ^ 2 = b - a * b := by
      have : b * (a + b) = b := by rw [hab, mul_one]
      linarith [show b * (a + b) = a * b + b ^ 2 by ring]
    rw [ha2, hb2]
    ring
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hingeLossSample_apply, smul_eq_mul]
  rw [hquad_sc x y a b ha hb hab]
  have hh := hhinge.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hh
  linarith

/-- Full-sample `L_2`-regularized binary hinge loss objective (Section 4, lines 485–488):
`f(x) = (1 / Nmax) ∑_{i=0}^{Nmax-1} hingeLossSample lam (w i) (z i) x`. -/
noncomputable def hingeLossObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : ℕ → E) (z : ℕ → ℝ) (Nmax : ℕ) (x : E) : ℝ :=
  saaObjective (fun u i ↦ hingeLossSample lam (w i) (z i) u) id Nmax x

/-- Definitional expansion of `Papers.arxiv_2103_13651.hingeLossObjective`. -/
theorem hingeLossObjective_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : ℕ → E) (z : ℕ → ℝ) (Nmax : ℕ) (x : E) :
    hingeLossObjective lam w z Nmax x =
      saaObjective (fun u i ↦ hingeLossSample lam (w i) (z i) u) id Nmax x := by rfl

@[simp, grind =]
theorem hingeLossObjective_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : ℕ → E) (z : ℕ → ℝ) (Nmax : ℕ) (x : E) :
    hingeLossObjective lam w z Nmax x =
      (Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) x := by
  rw [hingeLossObjective_def, saaObjective_apply]; rfl

/-- `lam`-strong convexity of `hingeLossObjective` for `0 < Nmax`. -/
theorem hingeLossObjective_strongConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (w : ℕ → E) (z : ℕ → ℝ) {Nmax : ℕ} (hNmax : 0 < Nmax) :
    StrongConvexOn Set.univ lam (hingeLossObjective lam w z Nmax) := by
  have hNmax_pos : (0 : ℝ) < Nmax := Nat.cast_pos.2 hNmax
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hingeLossObjective_apply, smul_eq_mul]
  have hsum : ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) (a • x + b • y) ≤
      ∑ i ∈ Finset.range Nmax,
        (a * hingeLossSample lam (w i) (z i) x + b * hingeLossSample lam (w i) (z i) y -
          a * b * (lam / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using
        (hingeLossSample_strongConvexOn lam (w i) (z i)).2
          (mem_univ x) (mem_univ y) ha hb hab
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.2 hNmax_pos).le
  calc (Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) (a • x + b • y)
      ≤ (Nmax : ℝ)⁻¹ *
          (a * ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) x +
            b * ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) y -
            (Nmax : ℝ) * (a * b * (lam / 2 * ‖x - y‖ ^ 2))) := hmul
    _ = a * ((Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) x) +
          b * ((Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, hingeLossSample lam (w i) (z i) y) -
          a * b * (lam / 2 * ‖x - y‖ ^ 2) := by
        field_simp [hNmax_pos.ne']

/-- Lower boundedness of `hingeLossObjective` (`Assumption A1`). -/
theorem hingeLossObjective_bddBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (hlam : 0 ≤ lam) (w : ℕ → E) (z : ℕ → ℝ) (Nmax : ℕ) (x : E) :
    0 ≤ hingeLossObjective lam w z Nmax x := by
  rw [hingeLossObjective_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ hingeLossSample_nonneg hlam (w i) (z i) x)

/-- Compactness of every sublevel set of `hingeLossObjective` (`Assumption A4`) on
finite-dimensional `E` when `0 < lam` and `0 < Nmax`. -/
theorem hingeLossObjective_isCompact_sublevel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (w : ℕ → E) (z : ℕ → ℝ) {Nmax : ℕ} (hNmax : 0 < Nmax) (c : ℝ) :
    IsCompact {x : E | hingeLossObjective lam w z Nmax x ≤ c} :=
  isCompact_sublevel_of_strongConvexOn
    (hingeLossObjective_strongConvexOn lam w z hNmax) hlam c

/-- Realization of `hingeLossObjective lam w z Nmax` as the population objective of a
`StochasticOptProblem E (Fin Nmax)` under the uniform probability measure on `Fin Nmax`. -/
theorem hingeLossObjective_eq_prob_objective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} (hlam : 0 ≤ lam) (w : ℕ → E) (z : ℕ → ℝ)
    {Nmax : ℕ} (hNmax : 0 < Nmax) :
    ∃ prob : StochasticOptProblem E (Fin Nmax),
      prob.h = finiteSumInfeasibility Nmax ∧
      prob.lowerBound = 0 ∧
      prob.objective = hingeLossObjective lam w z Nmax := by
  let P : Measure (Fin Nmax) :=
    (Nmax : ENNReal)⁻¹ • ∑ i ∈ Finset.univ, Measure.dirac (i : Fin Nmax)
  have huniv_sum : ∀ s : Finset (Fin Nmax),
      (∑ i ∈ s, Measure.dirac i) Set.univ = (s.card : ENNReal) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, measure_univ, ih,
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, huniv_sum, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hNmax.ne') (ENNReal.natCast_ne_top Nmax)
  let F : E → Fin Nmax → ℝ := fun x i ↦ hingeLossSample lam (w i.val) (z i.val) x
  have hF_conv : ∀ i : Fin Nmax, ConvexOn ℝ Set.univ (fun x ↦ F x i) := fun i ↦
    (hingeLossSample_strongConvexOn lam (w i.val) (z i.val)).convexOn (fun _ ↦ by positivity)
  have hF_bdd : ∀ (x : E) (i : Fin Nmax), (0 : ℝ) ≤ F x i := fun x i ↦
    hingeLossSample_nonneg hlam (w i.val) (z i.val) x
  have hF_int : ∀ x : E, Integrable (fun i : Fin Nmax ↦ F x i) P := fun _ ↦
    Integrable.of_finite
  let prob : StochasticOptProblem E (Fin Nmax) := {
    F := F
    P := P
    prob := hP_prob
    lowerBound := 0
    convex_F := hF_conv
    bddBelow_F := hF_bdd
    integrable_F := hF_int
    h := finiteSumInfeasibility Nmax
    h_nonneg := fun N ↦ by
      simp only [finiteSumInfeasibility_apply]
      split_ifs <;> positivity
    h_anti := antitone_finiteSumInfeasibility Nmax
    h_tendsto := tendsto_finiteSumInfeasibility Nmax
  }
  have hsum_dirac : ∀ (s : Finset (Fin Nmax)) (x : E),
      ∫ a, F x a ∂(∑ i ∈ s, Measure.dirac i) = ∑ i ∈ s, F x i := by
    intro s x
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac, ih, Finset.sum_insert ha]
  refine ⟨prob, rfl, rfl, ?_⟩
  ext x
  rw [StochasticOptProblem.objective_apply, hingeLossObjective_apply]
  dsimp [prob, P]
  rw [integral_smul_measure, hsum_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ hingeLossSample lam (w i) (z i) x) Nmax

end HingeLoss

section SlcpErm

/-- Minimum Nonlinear Complementarity Problem (NCP) function `φ(a, b) = min a b`
(Section 4, line 522). -/
def ncpMin (a b : ℝ) : ℝ := min a b

/-- Definitional expansion of `Papers.arxiv_2103_13651.ncpMin`. -/
theorem ncpMin_def (a b : ℝ) : ncpMin a b = min a b := by rfl

@[simp, grind =]
theorem ncpMin_apply (a b : ℝ) : ncpMin a b = min a b := by rfl

/-- Exact complementarity equivalence: `min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0`. -/
theorem ncpMin_eq_zero_iff (a b : ℝ) : ncpMin a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  rw [ncpMin_apply]
  constructor
  · intro h
    have ha : 0 ≤ a := h ▸ min_le_left a b
    have hb : 0 ≤ b := h ▸ min_le_right a b
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at h
      exact ⟨ha, hb, by simp [h]⟩
    · rw [min_eq_right hba] at h
      exact ⟨ha, hb, by simp [h]⟩
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.1 hab with rfl | rfl
    · exact min_eq_left hb
    · exact min_eq_right ha

/-- Single-realization Expected Residual Minimization (ERM) objective for SLCP
(Section 4, lines 520–528): `f_j(x) = ∑_{l} (min (x_l) ((M x + q)_l))^2`. -/
def slcpErmSample {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) : ℝ :=
  ∑ l : ι, (ncpMin (x l) ((M *ᵥ x + q) l)) ^ 2

/-- Definitional expansion of `Papers.arxiv_2103_13651.slcpErmSample`. -/
theorem slcpErmSample_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    slcpErmSample M q x = ∑ l : ι, (ncpMin (x l) ((M *ᵥ x + q) l)) ^ 2 := by rfl

@[simp, grind =]
theorem slcpErmSample_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    slcpErmSample M q x = ∑ l : ι, (ncpMin (x l) ((M *ᵥ x + q) l)) ^ 2 := by rfl

/-- Continuity of `slcpErmSample M q` on `ι → ℝ` (`Assumption A1`). -/
theorem continuous_slcpErmSample {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    Continuous (slcpErmSample M q) := by
  have hcont_sum : ∀ (s : Finset ι) (g : ι → (ι → ℝ) → ℝ),
      (∀ j ∈ s, Continuous (g j)) → Continuous fun x : ι → ℝ ↦ ∑ j ∈ s, g j x := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  have hcoord : ∀ l : ι, Continuous fun x : ι → ℝ ↦ (M *ᵥ x + q) l := fun l ↦ by
    have hexp : (fun x : ι → ℝ ↦ (M *ᵥ x + q) l) =
        fun x : ι → ℝ ↦ (∑ j : ι, M l j * x j) + q l := by
      ext x
      simp [mulVec, dotProduct]
    rw [hexp]
    exact (hcont_sum Finset.univ (fun j x ↦ M l j * x j) fun j _ ↦
      continuous_const.mul (continuous_apply j)).add continuous_const
  have hterm : ∀ l : ι, Continuous fun x : ι → ℝ ↦ (ncpMin (x l) ((M *ᵥ x + q) l)) ^ 2 :=
    fun l ↦ ((continuous_apply l).min (hcoord l)).pow 2
  have hsum : slcpErmSample M q =
      fun x : ι → ℝ ↦ ∑ l : ι, (ncpMin (x l) ((M *ᵥ x + q) l)) ^ 2 := by rfl
  rw [hsum]
  exact hcont_sum Finset.univ (fun l x ↦ (ncpMin (x l) ((M *ᵥ x + q) l)) ^ 2)
    fun l _ ↦ hterm l

/-- Nonnegativity of `slcpErmSample` (`Assumption A1` lower bound `C = 0`). -/
theorem slcpErmSample_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    0 ≤ slcpErmSample M q x := by
  rw [slcpErmSample_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact LCP solution equivalence for `slcpErmSample`:
`slcpErmSample M q x = 0 ↔ (∀ l, 0 ≤ x l) ∧ (∀ l, 0 ≤ (M *ᵥ x + q) l) ∧ x ⬝ᵥ (M *ᵥ x + q) = 0`. -/
theorem slcpErmSample_eq_zero_iff {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    slcpErmSample M q x = 0 ↔
      (∀ l : ι, 0 ≤ x l) ∧ (∀ l : ι, 0 ≤ (M *ᵥ x + q) l) ∧ x ⬝ᵥ (M *ᵥ x + q) = 0 := by
  rw [slcpErmSample_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, ncpMin_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun l ↦ (h l).1, fun l ↦ (h l).2.1, ?_⟩
    rw [dotProduct]
    exact Finset.sum_eq_zero fun l _ ↦ (h l).2.2
  · rintro ⟨hx, hMx, hdot⟩
    have hterm : ∀ l ∈ (Finset.univ : Finset ι), x l * (M *ᵥ x + q) l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (hx l) (hMx l)).1 hdot
    exact fun l ↦ ⟨hx l, hMx l, hterm l (Finset.mem_univ l)⟩

/-- Population ERM objective `f(x) = E[‖\tilde{F}(x, ξ)‖^2]` for SLCP
(Section 4, line 517). -/
noncomputable def slcpErmObjective {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (M : Ξ → Matrix ι ι ℝ) (q : Ξ → ι → ℝ) (P : Measure Ξ) (x : ι → ℝ) : ℝ :=
  ∫ a, slcpErmSample (M a) (q a) x ∂P

/-- Definitional expansion of `Papers.arxiv_2103_13651.slcpErmObjective`. -/
theorem slcpErmObjective_def {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (M : Ξ → Matrix ι ι ℝ) (q : Ξ → ι → ℝ) (P : Measure Ξ) (x : ι → ℝ) :
    slcpErmObjective M q P x = ∫ a, slcpErmSample (M a) (q a) x ∂P := by rfl

@[simp, grind =]
theorem slcpErmObjective_apply {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (M : Ξ → Matrix ι ι ℝ) (q : Ξ → ι → ℝ) (P : Measure Ξ) (x : ι → ℝ) :
    slcpErmObjective M q P x = ∫ a, slcpErmSample (M a) (q a) x ∂P := by rfl

/-- Nonnegativity of `slcpErmObjective`. -/
theorem slcpErmObjective_nonneg {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (M : Ξ → Matrix ι ι ℝ) (q : Ξ → ι → ℝ) (P : Measure Ξ) (x : ι → ℝ) :
    0 ≤ slcpErmObjective M q P x := by
  rw [slcpErmObjective_apply]
  exact integral_nonneg fun a ↦ slcpErmSample_nonneg (M a) (q a) x

/-- Almost-sure SLCP solution characterization: under integrability, `slcpErmObjective M q P x = 0`
if and only if `x` solves the linear complementarity problem `P`-almost surely. -/
theorem slcpErmObjective_eq_zero_iff_ae {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (M : Ξ → Matrix ι ι ℝ) (q : Ξ → ι → ℝ) (P : Measure Ξ) (x : ι → ℝ)
    (hint : Integrable (fun a ↦ slcpErmSample (M a) (q a) x) P) :
    slcpErmObjective M q P x = 0 ↔
      ∀ᵐ a ∂P, (∀ l : ι, 0 ≤ x l) ∧ (∀ l : ι, 0 ≤ (M a *ᵥ x + q a) l) ∧
        x ⬝ᵥ (M a *ᵥ x + q a) = 0 := by
  rw [slcpErmObjective_apply,
    integral_eq_zero_iff_of_nonneg (fun a ↦ slcpErmSample_nonneg (M a) (q a) x) hint]
  refine Filter.eventually_congr (Eventually.of_forall fun a ↦ ?_)
  exact slcpErmSample_eq_zero_iff (M a) (q a) x

end SlcpErm

section AlgorithmicSampleSizes

/-- Finite-sum Step S1 restoration sample size
`\tilde{N}_{k+1} = \min \{N_{\max}, \lceil N_{\max} - r(N_{\max} - N_k) \rceil\}`
(Section 4, line 539). -/
noncomputable def fsRestorationSize (Nmax : ℕ) (r : ℝ) (Nk : ℕ) : ℕ :=
  min Nmax (Nat.ceil ((Nmax : ℝ) - r * ((Nmax : ℝ) - (Nk : ℝ))))

/-- Definitional expansion of `Papers.arxiv_2103_13651.fsRestorationSize`. -/
theorem fsRestorationSize_def (Nmax : ℕ) (r : ℝ) (Nk : ℕ) :
    fsRestorationSize Nmax r Nk =
      min Nmax (Nat.ceil ((Nmax : ℝ) - r * ((Nmax : ℝ) - (Nk : ℝ)))) := by rfl

@[simp, grind =]
theorem fsRestorationSize_apply (Nmax : ℕ) (r : ℝ) (Nk : ℕ) :
    fsRestorationSize Nmax r Nk =
      min Nmax (Nat.ceil ((Nmax : ℝ) - r * ((Nmax : ℝ) - (Nk : ℝ)))) := by rfl

/-- Step S1 feasibility contraction for `fsRestorationSize` (Section 4, line 539). -/
theorem fsRestorationSize_spec {Nmax Nk : ℕ} (hNmax : 0 < Nmax) (hNk : Nk ≤ Nmax)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Nk ≤ fsRestorationSize Nmax r Nk ∧
      fsRestorationSize Nmax r Nk ≤ Nmax ∧
      finiteSumInfeasibility Nmax (fsRestorationSize Nmax r Nk) ≤
        r * finiteSumInfeasibility Nmax Nk := by
  rw [fsRestorationSize_apply]
  set target : ℝ := (Nmax : ℝ) - r * ((Nmax : ℝ) - (Nk : ℝ))
  have hdiff_nn : 0 ≤ (Nmax : ℝ) - (Nk : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hNk)
  have hNk_le_target : (Nk : ℝ) ≤ target := by
    have hprod : 0 ≤ (1 - r) * ((Nmax : ℝ) - (Nk : ℝ)) :=
      mul_nonneg (sub_nonneg.2 hr.2.le) hdiff_nn
    dsimp [target]
    linarith [show (1 - r) * ((Nmax : ℝ) - (Nk : ℝ)) =
      (Nmax : ℝ) - r * ((Nmax : ℝ) - (Nk : ℝ)) - (Nk : ℝ) by ring]
  have hNk_le_ceil : Nk ≤ Nat.ceil target :=
    Nat.cast_le.1 (hNk_le_target.trans (Nat.le_ceil target))
  have hmin_ge : Nk ≤ min Nmax (Nat.ceil target) := le_min hNk hNk_le_ceil
  have hmin_le : min Nmax (Nat.ceil target) ≤ Nmax := min_le_left _ _
  have htarget_le_min : target ≤ (min Nmax (Nat.ceil target) : ℕ) := by
    rcases le_total Nmax (Nat.ceil target) with hle | hge
    · rw [min_eq_left hle]
      dsimp [target]
      linarith [mul_nonneg hr.1.le hdiff_nn]
    · rw [min_eq_right hge]
      exact Nat.le_ceil target
  refine ⟨hmin_ge, hmin_le, ?_⟩
  simp only [finiteSumInfeasibility_apply, hmin_le, hNk, ↓reduceIte]
  rw [Nat.cast_sub hmin_le, Nat.cast_sub hNk, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.2 hNmax).le
  dsimp [target] at htarget_le_min
  linarith

/-- Unbounded-sample ERM Step S1 restoration sample size `\tilde{N}_{k+1} = \lceil N_k / r \rceil`
(Section 4, line 539). -/
noncomputable def ermRestorationSize (r : ℝ) (Nk : ℕ) : ℕ :=
  Nat.ceil ((Nk : ℝ) / r)

/-- Definitional expansion of `Papers.arxiv_2103_13651.ermRestorationSize`. -/
theorem ermRestorationSize_def (r : ℝ) (Nk : ℕ) :
    ermRestorationSize r Nk = Nat.ceil ((Nk : ℝ) / r) := by rfl

@[simp, grind =]
theorem ermRestorationSize_apply (r : ℝ) (Nk : ℕ) :
    ermRestorationSize r Nk = Nat.ceil ((Nk : ℝ) / r) := by rfl

/-- Step S1 feasibility contraction for `ermRestorationSize` (Section 4, line 539). -/
theorem ermRestorationSize_spec {Nk : ℕ} (hNk : 1 ≤ Nk) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Nk ≤ ermRestorationSize r Nk ∧
      1 ≤ ermRestorationSize r Nk ∧
      (ermRestorationSize r Nk : ℝ)⁻¹ ≤ r * (Nk : ℝ)⁻¹ := by
  rw [ermRestorationSize_apply]
  have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.2 (Nat.succ_le_iff.1 hNk)
  have hNk_le_div : (Nk : ℝ) ≤ (Nk : ℝ) / r :=
    (le_div_iff₀ hr.1).2 (mul_le_of_le_one_right hNk_pos.le hr.2.le)
  have hNk_le_ceil : Nk ≤ Nat.ceil ((Nk : ℝ) / r) :=
    Nat.cast_le.1 (hNk_le_div.trans (Nat.le_ceil _))
  have hinv_le : ((Nat.ceil ((Nk : ℝ) / r) : ℕ) : ℝ)⁻¹ ≤ ((Nk : ℝ) / r)⁻¹ :=
    inv_anti₀ (div_pos hNk_pos hr.1) (Nat.le_ceil _)
  rw [inv_div, div_eq_mul_inv] at hinv_le
  exact ⟨hNk_le_ceil, hNk.trans hNk_le_ceil, hinv_le⟩

/-- Finite-sum Step S3 trial sample size lower bound `N_{k+1}^{trial}`
(Section 4, lines 541–543). -/
noncomputable def fsTrialSampleSize (Nmax Nk Ntilde : ℕ)
    (r θnext γ α pPrevNormSq fNtildeVal fNkVal : ℝ) : ℝ :=
  (Nk : ℝ) + ((1 - r) / 2) * (((Ntilde : ℝ) - (Nk : ℝ)) / (1 - θnext)) -
    ((Nmax : ℝ) * (θnext / (1 - θnext))) * (γ * α * pPrevNormSq - fNtildeVal + fNkVal)

/-- Definitional expansion of `Papers.arxiv_2103_13651.fsTrialSampleSize`. -/
theorem fsTrialSampleSize_def (Nmax Nk Ntilde : ℕ)
    (r θnext γ α pPrevNormSq fNtildeVal fNkVal : ℝ) :
    fsTrialSampleSize Nmax Nk Ntilde r θnext γ α pPrevNormSq fNtildeVal fNkVal =
      (Nk : ℝ) + ((1 - r) / 2) * (((Ntilde : ℝ) - (Nk : ℝ)) / (1 - θnext)) -
        ((Nmax : ℝ) * (θnext / (1 - θnext))) * (γ * α * pPrevNormSq - fNtildeVal + fNkVal) := by rfl

@[simp, grind =]
theorem fsTrialSampleSize_apply (Nmax Nk Ntilde : ℕ)
    (r θnext γ α pPrevNormSq fNtildeVal fNkVal : ℝ) :
    fsTrialSampleSize Nmax Nk Ntilde r θnext γ α pPrevNormSq fNtildeVal fNkVal =
      (Nk : ℝ) + ((1 - r) / 2) * (((Ntilde : ℝ) - (Nk : ℝ)) / (1 - θnext)) -
        ((Nmax : ℝ) * (θnext / (1 - θnext))) * (γ * α * pPrevNormSq - fNtildeVal + fNkVal) := by rfl

/-- Exact equivalence between `fsTrialSampleSize ≤ Nnext` and the linearized Step S3 merit
decrease inequality eq. (2.4) for `h(N) = (Nmax - N) / Nmax`
(Section 4, lines 541–543, 549). -/
theorem fsTrialSampleSize_le_iff {Nmax : ℕ} (hNmax : 0 < Nmax) (Nk Ntilde Nnext : ℕ)
    (r : ℝ) {θnext : ℝ} (hθ : θnext < 1) (γ α pPrevNormSq fNtildeVal fNkVal : ℝ) :
    fsTrialSampleSize Nmax Nk Ntilde r θnext γ α pPrevNormSq fNtildeVal fNkVal ≤ (Nnext : ℝ) ↔
      let h : ℝ → ℝ := fun N ↦ ((Nmax : ℝ) - N) / (Nmax : ℝ)
      (θnext * (fNtildeVal - γ * α * pPrevNormSq) + (1 - θnext) * h (Nnext : ℝ)) -
          (θnext * fNkVal + (1 - θnext) * h (Nk : ℝ)) ≤
        ((1 - r) / 2) * (h (Ntilde : ℝ) - h (Nk : ℝ)) := by
  dsimp only
  rw [fsTrialSampleSize_apply]
  have hNmax_pos : (0 : ℝ) < Nmax := Nat.cast_pos.2 hNmax
  have h1θ_pos : 0 < 1 - θnext := sub_pos.2 hθ
  have hscale_pos : 0 < (1 - θnext) / (Nmax : ℝ) := div_pos h1θ_pos hNmax_pos
  have hid :
      ((1 - r) / 2) * (((Nmax : ℝ) - (Ntilde : ℝ)) / (Nmax : ℝ) -
        ((Nmax : ℝ) - (Nk : ℝ)) / (Nmax : ℝ)) -
      ((θnext * (fNtildeVal - γ * α * pPrevNormSq) +
        (1 - θnext) * (((Nmax : ℝ) - (Nnext : ℝ)) / (Nmax : ℝ))) -
       (θnext * fNkVal + (1 - θnext) * (((Nmax : ℝ) - (Nk : ℝ)) / (Nmax : ℝ)))) =
      ((1 - θnext) / (Nmax : ℝ)) *
        ((Nnext : ℝ) - ((Nk : ℝ) + ((1 - r) / 2) * (((Ntilde : ℝ) - (Nk : ℝ)) / (1 - θnext)) -
          ((Nmax : ℝ) * (θnext / (1 - θnext))) * (γ * α * pPrevNormSq - fNtildeVal + fNkVal))) := by
    field_simp [hNmax_pos.ne', h1θ_pos.ne']
    ring
  constructor
  · intro h
    have hm : 0 ≤ ((1 - θnext) / (Nmax : ℝ)) *
        ((Nnext : ℝ) - ((Nk : ℝ) + ((1 - r) / 2) * (((Ntilde : ℝ) - (Nk : ℝ)) / (1 - θnext)) -
          ((Nmax : ℝ) * (θnext / (1 - θnext))) * (γ * α * pPrevNormSq - fNtildeVal + fNkVal))) :=
      mul_nonneg hscale_pos.le (sub_nonneg.2 h)
    linarith [hid]
  · intro h
    have hm : 0 ≤ ((1 - θnext) / (Nmax : ℝ)) *
        ((Nnext : ℝ) - ((Nk : ℝ) + ((1 - r) / 2) * (((Ntilde : ℝ) - (Nk : ℝ)) / (1 - θnext)) -
          ((Nmax : ℝ) * (θnext / (1 - θnext))) * (γ * α * pPrevNormSq - fNtildeVal + fNkVal))) := by
      linarith [hid]
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hscale_pos).1 hm)

/-- Unbounded-sample ERM Step S3 trial sample size lower bound `N_{k+1}^{trial}`
(Section 4, lines 544–547). -/
noncomputable def ermTrialSampleSize (Nk Ntilde : ℕ)
    (r θnext γ α pPrevNormSq fNtildeVal fNkVal : ℝ) : ℝ :=
  (1 - θnext) /
    (((1 - r) / 2) * (((Nk : ℝ) - (Ntilde : ℝ)) / ((Ntilde : ℝ) * (Nk : ℝ))) +
      (1 - θnext) / (Nk : ℝ) + θnext * (γ * α * pPrevNormSq - fNtildeVal + fNkVal))

/-- Definitional expansion of `Papers.arxiv_2103_13651.ermTrialSampleSize`. -/
theorem ermTrialSampleSize_def (Nk Ntilde : ℕ)
    (r θnext γ α pPrevNormSq fNtildeVal fNkVal : ℝ) :
    ermTrialSampleSize Nk Ntilde r θnext γ α pPrevNormSq fNtildeVal fNkVal =
      (1 - θnext) /
        (((1 - r) / 2) * (((Nk : ℝ) - (Ntilde : ℝ)) / ((Ntilde : ℝ) * (Nk : ℝ))) +
          (1 - θnext) / (Nk : ℝ) + θnext * (γ * α * pPrevNormSq - fNtildeVal + fNkVal)) := by rfl

@[simp, grind =]
theorem ermTrialSampleSize_apply (Nk Ntilde : ℕ)
    (r θnext γ α pPrevNormSq fNtildeVal fNkVal : ℝ) :
    ermTrialSampleSize Nk Ntilde r θnext γ α pPrevNormSq fNtildeVal fNkVal =
      (1 - θnext) /
        (((1 - r) / 2) * (((Nk : ℝ) - (Ntilde : ℝ)) / ((Ntilde : ℝ) * (Nk : ℝ))) +
          (1 - θnext) / (Nk : ℝ) + θnext * (γ * α * pPrevNormSq - fNtildeVal + fNkVal)) := by rfl

/-- Exact equivalence between `ermTrialSampleSize ≤ Nnext` and the linearized Step S3 merit
decrease inequality eq. (2.4) for `h(N) = N⁻¹`
(Section 4, lines 544–547, 549). -/
theorem ermTrialSampleSize_le_iff {Nk Ntilde Nnext : ℕ}
    (hNk : 0 < Nk) (hNtilde : 0 < Ntilde) (hNnext : 0 < Nnext)
    (r : ℝ) {θnext : ℝ} (hθ : θnext < 1) (γ α pPrevNormSq fNtildeVal fNkVal : ℝ)
    (hdenom : 0 < ((1 - r) / 2) * (((Nk : ℝ) - (Ntilde : ℝ)) / ((Ntilde : ℝ) * (Nk : ℝ))) +
      (1 - θnext) / (Nk : ℝ) + θnext * (γ * α * pPrevNormSq - fNtildeVal + fNkVal)) :
    ermTrialSampleSize Nk Ntilde r θnext γ α pPrevNormSq fNtildeVal fNkVal ≤ (Nnext : ℝ) ↔
      let h : ℝ → ℝ := fun N ↦ N⁻¹
      (θnext * (fNtildeVal - γ * α * pPrevNormSq) + (1 - θnext) * h (Nnext : ℝ)) -
          (θnext * fNkVal + (1 - θnext) * h (Nk : ℝ)) ≤
        ((1 - r) / 2) * (h (Ntilde : ℝ) - h (Nk : ℝ)) := by
  dsimp only
  rw [ermTrialSampleSize_apply]
  have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.2 hNk
  have hNtilde_pos : (0 : ℝ) < Ntilde := Nat.cast_pos.2 hNtilde
  have hNnext_pos : (0 : ℝ) < Nnext := Nat.cast_pos.2 hNnext
  have h1θ_pos : 0 < 1 - θnext := sub_pos.2 hθ
  set denom : ℝ :=
    ((1 - r) / 2) * (((Nk : ℝ) - (Ntilde : ℝ)) / ((Ntilde : ℝ) * (Nk : ℝ))) +
      (1 - θnext) / (Nk : ℝ) + θnext * (γ * α * pPrevNormSq - fNtildeVal + fNkVal)
  have hid :
      (θnext * (fNtildeVal - γ * α * pPrevNormSq) + (1 - θnext) * (Nnext : ℝ)⁻¹) -
        (θnext * fNkVal + (1 - θnext) * (Nk : ℝ)⁻¹) -
      ((1 - r) / 2) * ((Ntilde : ℝ)⁻¹ - (Nk : ℝ)⁻¹) =
      (1 - θnext) * (Nnext : ℝ)⁻¹ - denom := by
    dsimp [denom]
    field_simp [hNk_pos.ne', hNtilde_pos.ne', hNnext_pos.ne']
    ring
  rw [div_le_iff₀ hdenom]
  constructor
  · intro h
    have hinv : (1 - θnext) * (Nnext : ℝ)⁻¹ ≤ denom :=
      (mul_inv_le_iff₀ hNnext_pos).2 (by linarith [h1θ_pos])
    linarith [hid]
  · intro h
    have hinv : (1 - θnext) * (Nnext : ℝ)⁻¹ ≤ denom := by linarith [hid]
    have hmul := (mul_inv_le_iff₀ hNnext_pos).1 hinv
    linarith

end AlgorithmicSampleSizes

section NonVacuityWitness

/-- **Joint Intended-Domain Non-Vacuity Witness**:
Constructs a concrete, non-degenerate two-dimensional `L_2`-regularized binary hinge-loss
`StochasticOptProblem` on `E = EuclideanSpace ℝ (Fin 2)` with `Nmax = 2` samples (`w_0 = (1, 0),
z_0 = -1`; `w_1 = (0, 1), z_1 = 1`; `λ = 1`), non-optimal starting point
`x_0 = (1/2, -1/2) ≠ x^*`, and a valid `IR-NS` trajectory `run` starting at `N_0 = 1 < Nmax`
that transitions to the full sample `N_k = 2` and converges linearly
(`x_k = x^* + (1/2)^k • (1, -1)`) to the unique global minimizer `x^* = (-1/2, 1/2)`,
verifying that all hypotheses of Lemma 2.1–2.3, Lemma 3.1, Theorems 3.1–3.4, and Corollary 3.1
are jointly satisfied. -/
theorem exists_joint_nondegenerate_irns_instance :
    let E := EuclideanSpace ℝ (Fin 2)
    let w : ℕ → E := fun i ↦ if i % 2 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
    let z : ℕ → ℝ := fun i ↦ if i % 2 = 0 then -1 else 1
    let f : E → ℝ := hingeLossObjective 1 w z 2
    let xStar : E := WithLp.toLp 2 ![-(1 / 2), 1 / 2]
    let x₀ : E := WithLp.toLp 2 ![1 / 2, -(1 / 2)]
    ∃ (prob : StochasticOptProblem E (Fin 2)) (run : IRNSRun E),
      prob.objective = f ∧
      prob.h = finiteSumInfeasibility 2 ∧
      x₀ ≠ xStar ∧
      IsMinOn f Set.univ xStar ∧
      IsIRNSTrajectory prob.h f run ∧
      run.x 0 = x₀ ∧
      run.N 0 = 1 ∧
      (∀ k : ℕ, (1 / 2 : ℝ) ≤ run.α k) ∧
      ¬ Summable run.α ∧
      Tendsto run.x atTop (𝓝 xStar) := by
  intro E w z f xStar x₀
  let fItem : ℕ → E → ℝ := fun i x ↦ hingeLossSample 1 (w i) (z i) x
  let P : Measure (Fin 2) :=
    (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let F : E → Fin 2 → ℝ := fun x i ↦ fItem i.val x
  have hF_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (fun x ↦ F x i) := fun i ↦
    (hingeLossSample_strongConvexOn 1 (w i.val) (z i.val)).convexOn
      (fun _ ↦ by positivity)
  have hF_bdd : ∀ (x : E) (i : Fin 2), (0 : ℝ) ≤ F x i := fun x i ↦
    hingeLossSample_nonneg zero_le_one (w i.val) (z i.val) x
  have hF_int : ∀ x : E, Integrable (fun i : Fin 2 ↦ F x i) P := fun x ↦
    Integrable.of_finite
  have hh_anti : Antitone (finiteSumInfeasibility 2) := by
    intro a b hab
    simp only [finiteSumInfeasibility_apply]
    by_cases ha : a ≤ 2
    · by_cases hb : b ≤ 2
      · simp only [ha, hb, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact_mod_cast Nat.sub_le_sub_left hab 2
      · simp only [ha, hb, ↓reduceIte]
        exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · by_cases hb : b ≤ 2
      · exfalso; exact ha (hab.trans hb)
      · simp only [ha, hb, ↓reduceIte, le_rfl]
  have hh_tend : Tendsto (finiteSumInfeasibility 2) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 3) fun n hn ↦ ?_
    simp [finiteSumInfeasibility_apply, show ¬ n ≤ 2 by omega]
  let prob : StochasticOptProblem E (Fin 2) := {
    F := F
    P := P
    prob := hP_prob
    lowerBound := 0
    convex_F := hF_conv
    bddBelow_F := hF_bdd
    integrable_F := hF_int
    h := finiteSumInfeasibility 2
    h_nonneg := fun N ↦ by
      simp only [finiteSumInfeasibility_apply]
      split_ifs <;> positivity
    h_anti := hh_anti
    h_tendsto := hh_tend
  }
  have hprob_obj : prob.objective = f := by
    ext x
    rw [StochasticOptProblem.objective_apply]
    dsimp [prob]
    have hfin0 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2)) := by
      constructor; simp
    have hfin1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac (1 : Fin 2)) := by
      constructor; simp
    simp only [P, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul, f, hingeLossObjective_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, F, fItem, Fin.val_zero, Fin.val_one]
    norm_num
    ring
  have hx0_ne : x₀ ≠ xStar := by
    intro heq
    have h0 := congr_arg (fun v : E ↦ v.ofLp 0) heq
    change (1 / 2 : ℝ) = -(1 / 2 : ℝ) at h0
    norm_num at h0
  have hinner_2d : ∀ u v : E, inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 :=
    fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
      ring
  have hf_explicit : ∀ x : E, f x =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * (max 0 (1 + x.ofLp 0) + max 0 (1 - x.ofLp 1)) :=
    fun x ↦ by
      simp only [f, hingeLossObjective_apply, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, hingeLossSample_apply, w, z]
      rw [hinner_2d, hinner_2d]
      norm_num
      ring
  have hmin : IsMinOn f Set.univ xStar := by
    intro x _
    change f xStar ≤ f x
    rw [hf_explicit xStar, hf_explicit x]
    have hxStar_sq : ‖xStar‖ ^ 2 = 1 / 2 := by
      dsimp [xStar]; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    have hxStar0 : xStar.ofLp 0 = -(1 / 2) := rfl
    have hxStar1 : xStar.ofLp 1 = 1 / 2 := rfl
    rw [hxStar_sq, hxStar0, hxStar1]
    have hmax0 : max (0 : ℝ) (1 + -(1 / 2)) = 1 / 2 := by norm_num
    have hmax1 : max (0 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hmax0, hmax1]
    have hx_sq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    rw [hx_sq]
    have h1 : 1 + x.ofLp 0 ≤ max 0 (1 + x.ofLp 0) := le_max_right _ _
    have h2 : 1 - x.ofLp 1 ≤ max 0 (1 - x.ofLp 1) := le_max_right _ _
    nlinarith [sq_nonneg (x.ofLp 0 + 1 / 2), sq_nonneg (x.ofLp 1 - 1 / 2)]
  let dir : E := WithLp.toLp 2 ![1, -1]
  let xSeq : ℕ → E := fun k ↦ xStar + ((1 / 2 : ℝ) ^ k) • dir
  let gSeq : ℕ → E := fun k ↦ ((1 / 2 : ℝ) ^ k) • dir
  let pSeq : ℕ → E := fun k ↦ -gSeq k
  let run : IRNSRun E := {
    x := xSeq
    N := fun k ↦ if k = 0 then 1 else 2
    Ntilde := fun _ ↦ 2
    θ := fun _ ↦ 1 / 2
    α := fun _ ↦ 1 / 2
    p := pSeq
    gBar := gSeq
    fTilde := fun _ ↦ f
    fIter := fun k ↦ if k = 0 then fItem 0 else f
    r := 1 / 2
    β := 4
    γ := 1 / 4
    γBar := 1
    m := 1
    M := 1
    lowerBound := 0
  }
  have hf_conv : ConvexOn ℝ Set.univ f :=
    (hingeLossObjective_strongConvexOn 1 w z two_pos).convexOn
      (fun _ ↦ by positivity)
  have hf0_conv : ConvexOn ℝ Set.univ (fItem 0) :=
    (hingeLossSample_strongConvexOn 1 (w 0) (z 0)).convexOn
      (fun _ ↦ by positivity)
  have hxSeq_coords : ∀ k : ℕ,
      (xSeq k).ofLp 0 = -(1 / 2) + (1 / 2 : ℝ) ^ k ∧
      (xSeq k).ofLp 1 = 1 / 2 - (1 / 2 : ℝ) ^ k := by
    intro k
    constructor
    · change -(1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k * 1 = -(1 / 2) + (1 / 2 : ℝ) ^ k; ring
    · change (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k * (-1) = 1 / 2 - (1 / 2 : ℝ) ^ k; ring
  have hgSeq_coords : ∀ k : ℕ,
      (gSeq k).ofLp 0 = (1 / 2 : ℝ) ^ k ∧ (gSeq k).ofLp 1 = -((1 / 2 : ℝ) ^ k) := by
    intro k
    constructor
    · change (1 / 2 : ℝ) ^ k * 1 = (1 / 2 : ℝ) ^ k; ring
    · change (1 / 2 : ℝ) ^ k * (-1) = -((1 / 2 : ℝ) ^ k); ring
  have hgSeq_norm_sq : ∀ k : ℕ, ‖gSeq k‖ ^ 2 = 2 * ((1 / 2 : ℝ) ^ k) ^ 2 := fun k ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (hgSeq_coords k).1, (hgSeq_coords k).2]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hxSeq_norm_sq : ∀ k : ℕ,
      ‖xSeq k‖ ^ 2 = 1 / 2 - 2 * (1 / 2 : ℝ) ^ k + 2 * ((1 / 2 : ℝ) ^ k) ^ 2 :=
    fun k ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (hxSeq_coords k).1, (hxSeq_coords k).2]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
  have hf_at_xSeq : ∀ k : ℕ, f (xSeq k) = ((1 / 2 : ℝ) ^ k) ^ 2 + 3 / 4 := fun k ↦ by
    rw [hf_explicit (xSeq k), hxSeq_norm_sq k, (hxSeq_coords k).1, (hxSeq_coords k).2]
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hg_mem_f : ∀ k : ℕ,
      gSeq k ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (f u : EReal)) (xSeq k) := by
    intro k
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    rw [hf_explicit y, hf_at_xSeq k]
    have hy_sq : ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    rw [hy_sq]
    simp only [innerₗ_apply_apply]
    rw [hinner_2d]
    rw [PiLp.sub_apply, PiLp.sub_apply, (hxSeq_coords k).1, (hxSeq_coords k).2,
      (hgSeq_coords k).1, (hgSeq_coords k).2]
    have hm1 : 1 + y.ofLp 0 ≤ max 0 (1 + y.ofLp 0) := le_max_right _ _
    have hm2 : 1 - y.ofLp 1 ≤ max 0 (1 - y.ofLp 1) := le_max_right _ _
    nlinarith [sq_nonneg (y.ofLp 0 + 1 / 2 - (1 / 2 : ℝ) ^ k),
      sq_nonneg (y.ofLp 1 - 1 / 2 + (1 / 2 : ℝ) ^ k)]
  have hxSeq0 : xSeq 0 = x₀ := by
    ext i; fin_cases i
    · change -(1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 0 * 1 = 1 / 2; norm_num
    · change (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 0 * (-1) = -(1 / 2); norm_num
  have hstep_xSeq : ∀ k : ℕ, xSeq k + (1 / 2 : ℝ) • pSeq k = xSeq (k + 1) := fun k ↦ by
    ext i; fin_cases i
    · change (-(1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k * 1) + (1 / 2 : ℝ) * -((1 / 2 : ℝ) ^ k * 1) =
        -(1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) * 1
      rw [pow_succ']; ring
    · change ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k * (-1)) + (1 / 2 : ℝ) * -((1 / 2 : ℝ) ^ k * (-1)) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) * (-1)
      rw [pow_succ']; ring
  have hfItem0_x0 : fItem 0 (xSeq 0) = 7 / 4 := by
    rw [hxSeq0]
    simp only [fItem, hingeLossSample_apply, w, z]
    rw [hinner_2d]
    have hx0_sq : ‖x₀‖ ^ 2 = 1 / 2 := by
      dsimp [x₀]; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    rw [hx0_sq]
    change 1 / 2 * (1 / 2) + max 0 (1 - -1 * (1 / 2 * 1 + -(1 / 2) * 0)) = 7 / 4
    norm_num
  have htraj : IsIRNSTrajectory prob.h f run := by
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num,
      by norm_num, le_rfl, prob.h_nonneg, prob.h_anti, prob.h_tendsto,
      hf_conv, fun u ↦ hingeLossObjective_bddBelow zero_le_one w z 2 u,
      fun k ↦ by dsimp [run]; split_ifs <;> assumption,
      fun k u ↦ by
        dsimp [run]; split_ifs
        · exact hingeLossSample_nonneg zero_le_one _ _ u
        · exact hingeLossObjective_bddBelow zero_le_one w z 2 u,
      fun _ ↦ hf_conv,
      fun _ u ↦ hingeLossObjective_bddBelow zero_le_one w z 2 u,
      fun k ↦ by
        have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simpa [run, hk1] using hg_mem_f k,
      fun k ↦ by simp [run, pSeq],
      fun k ↦ by simp [run, pSeq],
      fun k g hg ↦ by
        have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [run, hk1, ↓reduceIte] at hg
        have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg (xSeq k + pSeq k)
        simp only [add_sub_cancel_left, innerₗ_apply_apply] at hsub
        rw [real_inner_comm] at hsub
        have hxp : xSeq k + pSeq k = xStar := by
          dsimp [xSeq, pSeq, gSeq]; abel
        rw [hxp] at hsub
        have hfStar_val : f xStar = 3 / 4 := by
          rw [hf_explicit xStar]
          have hxStar_sq : ‖xStar‖ ^ 2 = 1 / 2 := by
            dsimp [xStar]; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
          rw [hxStar_sq]
          change 1 / 2 * (1 / 2) + 1 / 2 * (max 0 (1 + -(1 / 2)) + max 0 (1 - 1 / 2)) = 3 / 4
          norm_num
        rw [hfStar_val, hf_at_xSeq k] at hsub
        have hsq : ‖gSeq k‖ ^ 2 = 2 * ((1 / 2 : ℝ) ^ k) ^ 2 := hgSeq_norm_sq k
        dsimp [run]
        rw [hsq]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)],
      fun k ↦ by dsimp [run]; split_ifs <;> omega,
      fun k ↦ by
        simp only [run, prob, finiteSumInfeasibility_apply]
        split_ifs <;> norm_num,
      fun k ↦ by
        simp only [run, prob, finiteSumInfeasibility_apply]
        by_cases hk : k = 0
        · subst hk
          have hf0 : f (xSeq 0) = 7 / 4 := by rw [hf_at_xSeq 0]; norm_num
          simp only [↓reduceIte, hf0, hfItem0_x0]
          norm_num
        · simp only [hk, ↓reduceIte, le_rfl, tsub_self, Nat.cast_zero, zero_div]
          norm_num,
      fun k ↦ by
        dsimp [run, prob]
        by_cases hk : k = 0
        · subst hk
          have hf0 : f (xSeq 0) = 7 / 4 := by rw [hf_at_xSeq 0]; norm_num
          simp only [↓reduceIte, hf0, hfItem0_x0]
          norm_num
        · simp only [hk, ↓reduceIte]
          norm_num,
      fun k ↦ by dsimp [run]; omega,
      fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun k ↦ by
        have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [run, hk1, ↓reduceIte, hstep_xSeq k, hf_at_xSeq, pSeq, norm_neg, hgSeq_norm_sq]
        have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' _ _
        rw [hpow_succ]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)],
      fun k ↦ by
        simp only [run, prob, finiteSumInfeasibility_apply]
        split_ifs at * <;> norm_num at *,
      fun k ↦ by
        have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [run, prob, finiteSumInfeasibility_apply, hk1, ↓reduceIte, hstep_xSeq k,
          hf_at_xSeq]
        have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' _ _
        rw [hpow_succ]
        by_cases hk : k = 0
        · subst hk
          simp only [↓reduceIte, le_rfl, tsub_self, Nat.cast_zero, zero_div, hfItem0_x0]
          norm_num
        · simp only [hk, ↓reduceIte, le_rfl, tsub_self, Nat.cast_zero, zero_div]
          rw [hf_at_xSeq k]
          nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)],
      fun k ↦ (hstep_xSeq k).symm⟩
  have halpha_div : ¬ Summable run.α := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    simp only [run] at h0
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    exact hne (tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 2 : ℝ))) h0)
  have hx_tend : Tendsto run.x atTop (𝓝 xStar) := by
    have hpow_tend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsm : Tendsto (fun k : ℕ ↦ xStar + ((1 / 2 : ℝ) ^ k) • dir) atTop
        (𝓝 (xStar + (0 : ℝ) • dir)) :=
      tendsto_const_nhds.add (hpow_tend.smul tendsto_const_nhds)
    simpa [run, xSeq] using hsm
  exact ⟨prob, run, hprob_obj, rfl, hx0_ne, hmin, htraj, hxSeq0, rfl,
    fun _ ↦ le_rfl, halpha_div, hx_tend⟩

end NonVacuityWitness

end Papers.arxiv_2103_13651
