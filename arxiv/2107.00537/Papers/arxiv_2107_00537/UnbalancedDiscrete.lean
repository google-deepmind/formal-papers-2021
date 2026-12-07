module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2107_00537.Unbalanced

/-!
# Working with Unbalanced Datasets: Discrete Estimators and Iso-Uplift Tie Interpolation

This module formalizes, under standard Lean axioms, the discrete logged-bandit uplift curve and
AUUC/AUNUC estimators together with iso-predicted-uplift tie-block interpolation from Christophe
Renaudin and Matthieu Martin, *About evaluation metrics for contextual uplift modeling*
(`arXiv:2107.00537v3`, Sections 6.4–6.5; measure-theoretic two-axis re-balancing from Sections
6.1–6.3 and Appendix B is formalized in `Papers.arxiv_2107_00537.Unbalanced`).

## Main declarations

- **Discrete logged-bandit estimators and empirical RCT scaling identities**:
  `loggedSignedOutcome`, `discreteVN`, `discreteV`, `discreteAUNUC`, `discreteAUUC`,
  `discreteV_eq_mul_discreteVN`, `discreteAUUC_eq_mul_discreteAUNUC`,
  `upliftCurveStandardIPS_eq_half_discreteVN`, `treatedCard`, `controlCard`,
  `treatedCard_add_controlCard`, `discreteV_eq_rct`, `discreteV_toLoggedBandit_eq_rct`,
  `discreteAUUC_eq_rct`, `sum_rct_yaxis_scaling`, `sum_rct_xaxis_scaling`.
- **Iso-predicted-uplift sub-sequences and piecewise-linear tie interpolation**:
  `LoggedBanditSample.perm`, `isoBlockEnds`, `mem_isoBlockEnds_iff_lt`,
  `filter_lt_adj_eq_singleton_of_antitone`, `discreteV_perm_eq_of_mem_isoBlockEnds`,
  `isoLeftAnchor`, `isoRightAnchor`, `interpDiscreteV`, `interpDiscreteVN`,
  `interpDiscreteAUUC`, `interpDiscreteAUNUC`, `interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds`,
  `interpDiscreteV_perm_eq`, `interpDiscreteAUUC_perm_eq_of_const_tie_q`,
  `interpDiscreteAUNUC_perm_eq_of_const_tie_q`, `blockAvgXWeight`, `blockAvgInterpAUUC`,
  `blockAvgInterpAUUC_perm_eq`, `exists_iso_tie_perm_discreteV_ne_and_interpDiscreteV_eq`,
  `exists_unbalanced_rct_tie_perm_interpDiscreteAUUC_ne`.

## Source correspondence

- Section 6.4 (`section_unbalanced_dataset.tex` lines 80–128, `\label{form:vsum}`,
  `\label{form:auucsum}`): discrete logged-bandit estimators, empirical RCT formulas, and $y$-axis /
  $x$-axis scaling-factor sums.
- Section 6.5 (`section_unbalanced_dataset.tex` lines 129–145): iso-predicted-uplift block
  boundaries $L$, tie-permutation invariance at block endpoints and after piecewise-linear
  interpolation, and interpolated $\mathrm{AUUC}$ / $\mathrm{AUNUC}$ estimators.

## Formalization notes

Two minor discrepancies in Section 6.5 (`section_unbalanced_dataset.tex` lines 135–144,
`arXiv:2107.00537v3`) are recorded in `README.md#formalization-notes` alongside compiling
witnesses and repaired theorems:
1. On line 135, the block-end set $L$ on a decreasingly sorted dataset is printed with a reversed
   strict inequality $\widehat{u}(i) < \widehat{u}(i + 1) \lor i = N$, which collapses to $\{N\}$
   for every non-increasing score sequence (`filter_lt_adj_eq_singleton_of_antitone`);
   `isoBlockEnds` and `mem_isoBlockEnds_iff_lt` formalize the intended strict score drop
   $\widehat{u}(i) > \widehat{u}(i + 1)$ (equivalently $\widehat{u}(i) \neq \widehat{u}(i + 1)$).
2. In Step 4 (lines 143–144), substituting the tie-invariant curve `interpDiscreteV` directly into
   Formula `\eqref{form:auucsum}` (`interpDiscreteAUUC` / `interpDiscreteAUNUC`) still depends on
   tie ordering whenever a tie block contains units with distinct propensities $q_i$ — in
   particular, on any unbalanced RCT dataset where a tie block contains both treated and control
   units (`exists_unbalanced_rct_tie_perm_interpDiscreteAUUC_ne`). Tie-permutation invariance holds
   when propensities are constant within each tie block
   (`interpDiscreteAUUC_perm_eq_of_const_tie_q`, `interpDiscreteAUNUC_perm_eq_of_const_tie_q`) and
   holds unconditionally across all unbalanced RCT and observational datasets when $x$-axis step
   weights are averaged within each iso-uplift block (`blockAvgInterpAUUC_perm_eq`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2107_00537

@[expose] public section

/-! ### 1. Discrete Logged-Bandit Estimators and Empirical RCT Scaling Identities -/

section DiscreteLoggedBandit

/-- **Observable signed outcome on a logged-bandit sample**: $+y_i$ when $t_i = \mathrm{true}$ and
$-y_i$ when $t_i = \mathrm{false}$. -/
def loggedSignedOutcome {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (i : Fin N) : ℝ :=
  if D.t i then D.y i else -D.y i

theorem loggedSignedOutcome_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (i : Fin N) :
    loggedSignedOutcome D i = if D.t i then D.y i else -D.y i := rfl

/-- On `F.toLoggedBandit t π`, `loggedSignedOutcome` coincides with
`signedOutcome (F.Y false) (F.Y true) (i, t i)`. -/
@[simp, grind =] theorem loggedSignedOutcome_toLoggedBandit {X : Type*} [MeasurableSpace X] {N : ℕ}
    (F : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) (i : Fin N) :
    loggedSignedOutcome (F.toLoggedBandit t π) i =
      signedOutcome (F.Y false) (F.Y true) (i, t i) := by
  rw [loggedSignedOutcome_def, FullFeedbackSample.toLoggedBandit_t,
    FullFeedbackSample.toLoggedBandit_y]
  cases t i <;> rfl

/-- Linear potential-outcome expansion $y_i^{(1)} t_i - y_i^{(0)} (1 - t_i)$ on
`F.toLoggedBandit t π`. -/
theorem loggedSignedOutcome_toLoggedBandit_linear {X : Type*} [MeasurableSpace X] {N : ℕ}
    (F : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) (i : Fin N) :
    loggedSignedOutcome (F.toLoggedBandit t π) i =
      F.Y true i * (if t i then 1 else 0) - F.Y false i * (1 - if t i then 1 else 0) := by
  rw [loggedSignedOutcome_toLoggedBandit, signedOutcome_eq_indicator_linear]

/-- **Discrete normalized uplift curve estimator** $\mathrm{V_N}(k) = \frac{1}{N} \sum_{i < k}
\frac{\widehat{\tau}_i}{q_i}$. -/
noncomputable def discreteVN {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), loggedSignedOutcome D i / D.q i

theorem discreteVN_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) :
    discreteVN D k = (1 / (N : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), loggedSignedOutcome D i / D.q i := rfl

/-- **Discrete unnormalized uplift curve estimator** $V(k) = \sum_{i < k}
\frac{\widehat{\tau}_i}{q_i}$. -/
noncomputable def discreteV {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), loggedSignedOutcome D i / D.q i

theorem discreteV_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) :
    discreteV D k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), loggedSignedOutcome D i / D.q i := rfl

@[simp, grind =] theorem discreteVN_zero {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    discreteVN D 0 = 0 := by simp [discreteVN_def]
@[simp, grind =] theorem discreteV_zero {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    discreteV D 0 = 0 := by simp [discreteV_def]

/-- **Discrete AUNUC estimator** $\mathrm{AUNUC}(k) = \frac{1}{N} \sum_{i < k}
\frac{\mathrm{V_N}(i + 1)}{2\,q_i}$. -/
noncomputable def discreteAUNUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
      discreteVN D ((i : ℕ) + 1) / (2 * D.q i)

theorem discreteAUNUC_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) :
    discreteAUNUC D k = (1 / (N : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        discreteVN D ((i : ℕ) + 1) / (2 * D.q i) := rfl

/-- **Discrete AUUC estimator** $\mathrm{AUUC}(k) = \frac{1}{N} \sum_{i < k}
\frac{V(i + 1)}{2\,q_i}$. -/
noncomputable def discreteAUUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), discreteV D ((i : ℕ) + 1) / (2 * D.q i)

theorem discreteAUUC_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) :
    discreteAUUC D k = (1 / (N : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        discreteV D ((i : ℕ) + 1) / (2 * D.q i) := rfl

@[simp, grind =] theorem discreteAUNUC_zero {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    discreteAUNUC D 0 = 0 := by simp [discreteAUNUC_def]
@[simp, grind =] theorem discreteAUUC_zero {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    discreteAUUC D 0 = 0 := by simp [discreteAUUC_def]

/-- Exact scaling relation $V(k) = N \cdot \mathrm{V_N}(k)$. -/
theorem discreteV_eq_mul_discreteVN {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (k : ℕ) :
    discreteV D k = (N : ℝ) * discreteVN D k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [discreteV_def, discreteVN_def]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [discreteVN_def, discreteV_def, ← mul_assoc, mul_one_div_cancel hN', one_mul]

/-- Exact scaling relation $\mathrm{AUUC}(k) = N \cdot \mathrm{AUNUC}(k)$. -/
theorem discreteAUUC_eq_mul_discreteAUNUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (k : ℕ) : discreteAUUC D k = (N : ℝ) * discreteAUNUC D k := by
  rw [discreteAUUC_def, discreteAUNUC_def]
  simp_rw [discreteV_eq_mul_discreteVN, mul_div_assoc, ← Finset.mul_sum]; ring

/-- For binary outcomes $y_i \in \{0, 1\}$ on an already sorted dataset ($\phi = \mathrm{id}$),
`upliftCurveStandardIPS` equals $\frac{1}{2}\,\mathrm{discreteVN}$. -/
theorem upliftCurveStandardIPS_eq_half_discreteVN {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (hy : ∀ i : Fin N, D.y i = 0 ∨ D.y i = 1) (k : ℕ) :
    upliftCurveStandardIPS D (Equiv.refl (Fin N)) k = (1 / 2 : ℝ) * discreteVN D k := by
  rw [upliftCurveStandardIPS_def, discreteVN_def, div_eq_inv_mul, ← one_div, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.refl_apply, loggedSignedOutcome_def]
  by_cases ht : D.t i = true
  · rcases hy i with h0 | h1
    · simp [ht, h0]
    · simp [ht, h1]; ring
  · have hf : D.t i = false := Bool.eq_false_iff.mpr ht
    rcases hy i with h0 | h1
    · simp [hf, h0]
    · simp [hf, h1]; ring

/-- Empirical treated group size $|T| = \#\{i \in \mathrm{Fin}\,N : t_i = \mathrm{true}\}$. -/
def treatedCard {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ D.t i = true).card
theorem treatedCard_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    treatedCard D = (Finset.univ.filter fun i : Fin N ↦ D.t i = true).card := rfl

/-- Empirical control group size $|C| = \#\{i \in \mathrm{Fin}\,N : t_i = \mathrm{false}\}$. -/
def controlCard {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ D.t i = false).card
theorem controlCard_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    controlCard D = (Finset.univ.filter fun i : Fin N ↦ D.t i = false).card := rfl

/-- Treated and control group cardinalities partition the total sample size $N$: $|T| + |C| = N$. -/
theorem treatedCard_add_controlCard {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    treatedCard D + controlCard D = N := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ D.t i = true)
      (Finset.univ.filter fun i : Fin N ↦ D.t i = false) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₀ ↦ Bool.noConfusion (h₁.symm.trans h₀)
  have hunion : (Finset.univ.filter fun i : Fin N ↦ D.t i = true) ∪
      (Finset.univ.filter fun i : Fin N ↦ D.t i = false) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases D.t i <;> simp
  rw [treatedCard_def, controlCard_def, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_fin]
theorem treatedCard_add_controlCard_cast {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) :
    (treatedCard D : ℝ) + (controlCard D : ℝ) = (N : ℝ) := by
  exact_mod_cast treatedCard_add_controlCard D

/-- **Empirical RCT formula for `discreteV`**: when $q_i = |T| / N$ on treated units and
$q_i = |C| / N$ on control units with $|T| > 0$ and $|C| > 0$,
$V(k) = \sum_{i < k} \left(\frac{y_i t_i}{|T|} - \frac{y_i (1 - t_i)}{|C|}\right)(|T| + |C|)$. -/
theorem discreteV_eq_rct {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ht : 0 < treatedCard D) (hc : 0 < controlCard D)
    (hq : ∀ i : Fin N, D.q i =
      if D.t i then (treatedCard D : ℝ) / (N : ℝ) else (controlCard D : ℝ) / (N : ℝ))
    (k : ℕ) :
    discreteV D k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        (if D.t i then D.y i / (treatedCard D : ℝ) else -D.y i / (controlCard D : ℝ)) *
          ((treatedCard D : ℝ) + (controlCard D : ℝ)) := by
  have ht_ne : (treatedCard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hc_ne : (controlCard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hN_eq : (N : ℝ) = (treatedCard D : ℝ) + (controlCard D : ℝ) :=
    (treatedCard_add_controlCard_cast D).symm
  have hN_ne : (N : ℝ) ≠ 0 := by rw [hN_eq]; positivity
  rw [discreteV_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [loggedSignedOutcome_def, hq i, ← hN_eq]
  cases D.t i <;> simp only [↓reduceIte, Bool.false_eq_true]
  · field_simp [hc_ne, hN_ne]
  · field_simp [ht_ne, hN_ne]

/-- Full-feedback RCT specialization of `discreteV_eq_rct`. -/
theorem discreteV_toLoggedBandit_eq_rct {X : Type*} [MeasurableSpace X] {N : ℕ}
    (F : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool)
    (ht : 0 < treatedCard (F.toLoggedBandit t π))
    (hc : 0 < controlCard (F.toLoggedBandit t π))
    (hq : ∀ i : Fin N, (F.toLoggedBandit t π).q i =
      if (F.toLoggedBandit t π).t i
      then (treatedCard (F.toLoggedBandit t π) : ℝ) / (N : ℝ)
      else (controlCard (F.toLoggedBandit t π) : ℝ) / (N : ℝ))
    (k : ℕ) :
    discreteV (F.toLoggedBandit t π) k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        (F.Y true i * (if t i then 1 else 0) / (treatedCard (F.toLoggedBandit t π) : ℝ) -
          F.Y false i * (1 - if t i then 1 else 0) / (controlCard (F.toLoggedBandit t π) : ℝ)) *
          ((treatedCard (F.toLoggedBandit t π) : ℝ) +
            (controlCard (F.toLoggedBandit t π) : ℝ)) := by
  rw [discreteV_eq_rct (F.toLoggedBandit t π) ht hc hq k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FullFeedbackSample.toLoggedBandit_t, FullFeedbackSample.toLoggedBandit_y]
  cases t i <;> simp [neg_div]

/-- **Empirical RCT formula for `discreteAUUC`**: when $q_i = |T| / N$ on treated units and
$q_i = |C| / N$ on control units with $|T| > 0$ and $|C| > 0$,
$\mathrm{AUUC}(k) = \frac{1}{2} \sum_{i < k} \left(\frac{t_i}{|T|} + \frac{1 - t_i}{|C|}\right)
V(i + 1)$. -/
theorem discreteAUUC_eq_rct {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ht : 0 < treatedCard D) (hc : 0 < controlCard D)
    (hq : ∀ i : Fin N, D.q i =
      if D.t i then (treatedCard D : ℝ) / (N : ℝ) else (controlCard D : ℝ) / (N : ℝ))
    (k : ℕ) :
    discreteAUUC D k =
      (1 / 2 : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
          (if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) *
            discreteV D ((i : ℕ) + 1) := by
  have ht_ne : (treatedCard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hc_ne : (controlCard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hN_ne : (N : ℝ) ≠ 0 := by rw [← treatedCard_add_controlCard_cast D]; positivity
  rw [discreteAUUC_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hq i]
  cases D.t i <;> simp only [↓reduceIte, Bool.false_eq_true]
  · field_simp [hc_ne, hN_ne]
  · field_simp [ht_ne, hN_ne]

private theorem sum_inv_group_card_eq_two {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ht : 0 < treatedCard D) (hc : 0 < controlCard D) :
    (∑ i : Fin N, if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) = 2 := by
  have ht_ne : (treatedCard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hc_ne : (controlCard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ D.t i = true)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ D.t i = true),
      if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) = 1 := by
    have hc1 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ D.t i = true),
        if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ D.t i = true), 1 / (treatedCard D : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hc1, Finset.sum_const, ← treatedCard_def, nsmul_eq_mul, mul_one_div_cancel ht_ne]
  have h0 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (D.t i = true)),
      if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) = 1 := by
    have hfilter : (Finset.univ.filter fun i : Fin N ↦ ¬ (D.t i = true)) =
        Finset.univ.filter fun i : Fin N ↦ D.t i = false := by ext i; cases D.t i <;> simp
    have hc0 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ D.t i = false),
        if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ D.t i = false), 1 / (controlCard D : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hfilter, hc0, Finset.sum_const, ← controlCard_def, nsmul_eq_mul, mul_one_div_cancel hc_ne]
  linarith

/-- **Exact $y$-axis RCT scaling-factor sum**: summing the $y$-axis scaling weights across all $N$
units yields $2\,(|T| + |C|)$. -/
theorem sum_rct_yaxis_scaling {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ht : 0 < treatedCard D) (hc : 0 < controlCard D) :
    (∑ i : Fin N,
      (if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) *
        ((treatedCard D : ℝ) + (controlCard D : ℝ))) =
      2 * ((treatedCard D : ℝ) + (controlCard D : ℝ)) := by
  rw [← Finset.sum_mul, sum_inv_group_card_eq_two D ht hc]

/-- **Exact $x$-axis RCT scaling-factor sum**: summing the $x$-axis step widths across all $N$
units yields $1$. -/
theorem sum_rct_xaxis_scaling {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ht : 0 < treatedCard D) (hc : 0 < controlCard D) :
    (1 / 2 : ℝ) *
      (∑ i : Fin N, if D.t i then 1 / (treatedCard D : ℝ) else 1 / (controlCard D : ℝ)) = 1 := by
  rw [sum_inv_group_card_eq_two D ht hc]; norm_num

end DiscreteLoggedBandit

/-! ### 2. Iso-Predicted-Uplift Sub-Sequences and Piecewise-Linear Interpolation -/

section IsoUpliftInterpolation

/-- Reorder a `LoggedBanditSample` along an index permutation $\sigma \in \mathfrak{S}_N$. -/
def LoggedBanditSample.perm {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) : LoggedBanditSample X N :=
  { x := D.x ∘ σ, t := D.t ∘ σ, y := D.y ∘ σ, q := D.q ∘ σ }

theorem LoggedBanditSample.perm_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) :
    D.perm σ = { x := D.x ∘ σ, t := D.t ∘ σ, y := D.y ∘ σ, q := D.q ∘ σ } := rfl

@[simp, grind =] theorem LoggedBanditSample.perm_x {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : (D.perm σ).x i = D.x (σ i) := rfl
@[simp, grind =] theorem LoggedBanditSample.perm_t {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : (D.perm σ).t i = D.t (σ i) := rfl
@[simp, grind =] theorem LoggedBanditSample.perm_y {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : (D.perm σ).y i = D.y (σ i) := rfl
@[simp, grind =] theorem LoggedBanditSample.perm_q {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : (D.perm σ).q i = D.q (σ i) := rfl
@[simp, grind =] theorem LoggedBanditSample.perm_refl {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) : D.perm (Equiv.refl (Fin N)) = D := rfl
@[simp, grind =] theorem loggedSignedOutcome_perm {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    loggedSignedOutcome (D.perm σ) i = loggedSignedOutcome D (σ i) := rfl

/-- **Iso-predicted-uplift block end counts** $L \subseteq \{1, \dots, N\}$: prefix sizes
$k \in [1, N]$ such that either $k = N$ or the score changes between $k - 1$ and $k$. -/
noncomputable def isoBlockEnds (N : ℕ) (uScores : Fin N → ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun k ↦ ∀ hk : k < N, uScores ⟨k, hk⟩ ≠ uScores ⟨k - 1, by omega⟩

theorem isoBlockEnds_def (N : ℕ) (uScores : Fin N → ℝ) :
    isoBlockEnds N uScores = by
      classical
      exact (Finset.Icc 1 N).filter fun k ↦
        ∀ hk : k < N, uScores ⟨k, hk⟩ ≠ uScores ⟨k - 1, by omega⟩ := rfl

@[simp, grind =] theorem mem_isoBlockEnds_iff {N : ℕ} {uScores : Fin N → ℝ} {k : ℕ} :
    k ∈ isoBlockEnds N uScores ↔
      1 ≤ k ∧ k ≤ N ∧ ∀ hk : k < N, uScores ⟨k, hk⟩ ≠ uScores ⟨k - 1, by omega⟩ := by
  classical simp [isoBlockEnds_def, and_assoc]

/-- For decreasingly sorted scores, membership in `isoBlockEnds` is equivalent to a strict score
drop `uScores ⟨k, hk⟩ < uScores ⟨k - 1, _⟩` whenever `k < N`. -/
theorem mem_isoBlockEnds_iff_lt {N : ℕ} {uScores : Fin N → ℝ}
    (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i) {k : ℕ} :
    k ∈ isoBlockEnds N uScores ↔
      1 ≤ k ∧ k ≤ N ∧ ∀ hk : k < N, uScores ⟨k, hk⟩ < uScores ⟨k - 1, by omega⟩ := by
  rw [mem_isoBlockEnds_iff]
  refine and_congr_right fun hk1 ↦ and_congr_right fun _ ↦ forall_congr' fun hk ↦ ?_
  have hle : uScores ⟨k, hk⟩ ≤ uScores ⟨k - 1, by omega⟩ := hsort (Fin.mk_le_mk.mpr (by omega))
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩

/-- On any non-empty decreasingly sorted score tuple `uScores`, filtering `k ∈ [1, N]` by the
reversed strict inequality `uScores ⟨k - 1, _⟩ < uScores ⟨k, hk⟩` collapses to the singleton `{N}`,
whereas `isoBlockEnds 2 ![1, 0]` equals `{1, 2}`. -/
theorem filter_lt_adj_eq_singleton_of_antitone :
    (∀ {N : ℕ} (_ : 0 < N) {uScores : Fin N → ℝ},
      (∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i) →
      ((Finset.Icc 1 N).filter fun k ↦
        ∀ hk : k < N, uScores ⟨k - 1, by omega⟩ < uScores ⟨k, hk⟩) = {N}) ∧
    isoBlockEnds 2 ![1, 0] = {1, 2} := by
  refine ⟨fun {N} hN {uScores} hsort ↦ ?_, ?_⟩
  · ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hk1, hkN⟩, hlt⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hkN with rfl | hklt
      · rfl
      · exfalso
        have hle : uScores ⟨k, hklt⟩ ≤ uScores ⟨k - 1, by omega⟩ :=
          hsort (Fin.mk_le_mk.mpr (by omega))
        linarith [hlt hklt]
    · rintro rfl
      exact ⟨⟨hN, le_rfl⟩, fun hk ↦ (lt_irrefl _ hk).elim⟩
  · ext k
    rw [mem_isoBlockEnds_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk1, hk2, _⟩
      omega
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, by norm_num, fun _ ↦ by norm_num⟩
      · exact ⟨by norm_num, by norm_num, fun hk ↦ (lt_irrefl 2 hk).elim⟩

theorem self_mem_isoBlockEnds {N : ℕ} (hN : 0 < N) (uScores : Fin N → ℝ) :
    N ∈ isoBlockEnds N uScores :=
  mem_isoBlockEnds_iff.mpr ⟨hN, le_rfl, fun hk ↦ (lt_irrefl N hk).elim⟩

theorem zero_and_self_mem_insert_isoBlockEnds (N : ℕ) (uScores : Fin N → ℝ) :
    0 ∈ insert 0 (isoBlockEnds N uScores) ∧ N ∈ insert 0 (isoBlockEnds N uScores) := by
  refine ⟨Finset.mem_insert_self 0 _, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Finset.mem_insert_self 0 _
  · exact Finset.mem_insert_of_mem (self_mem_isoBlockEnds hN uScores)

/-- When scores are strictly decreasing (`StrictAnti uScores`), every $k \in [1, N]$ is a block
end. -/
theorem isoBlockEnds_of_strictAnti {N : ℕ} {uScores : Fin N → ℝ} (hstrict : StrictAnti uScores) :
    isoBlockEnds N uScores = Finset.Icc 1 N := by
  ext k; rw [mem_isoBlockEnds_iff, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hk1, hkN⟩ ↦
    ⟨hk1, hkN, fun hk ↦ (hstrict (Fin.mk_lt_mk.mpr (by omega))).ne⟩⟩

private theorem tie_perm_lt_anchor_imp {N : ℕ} {uScores : Fin N → ℝ}
    (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i) {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) {i : Fin N} (hi : (i : ℕ) < k) :
    (σ i : ℕ) < k := by
  rcases Finset.mem_insert.mp hk with rfl | hk_mem
  · exact (Nat.not_lt_zero _ hi).elim
  · obtain ⟨hk1, hkN, hdrop⟩ := (mem_isoBlockEnds_iff_lt hsort).mp hk_mem
    rcases eq_or_lt_of_le hkN with rfl | hltN
    · exact (σ i).isLt
    · by_contra hge; push Not at hge
      have h1 : uScores ⟨k - 1, by omega⟩ ≤ uScores i := hsort (Fin.mk_le_mk.mpr (by omega))
      have h2 : uScores (σ i) ≤ uScores ⟨k, hltN⟩ := hsort (Fin.mk_le_mk.mpr hge)
      linarith [hdrop hltN, hσ i]

/-- **Prefix-set invariance under tie permutations**: for decreasingly sorted `uScores` and any
score-preserving permutation `σ`, `(σ i : ℕ) < k ↔ (i : ℕ) < k` at every anchor
`k ∈ insert 0 (isoBlockEnds N uScores)`. -/
theorem tie_perm_lt_iff_of_mem_isoBlockEnds {N : ℕ} {uScores : Fin N → ℝ}
    (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i) {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) (i : Fin N) :
    (σ i : ℕ) < k ↔ (i : ℕ) < k := by
  have hσ_symm : ∀ j : Fin N, uScores (σ.symm j) = uScores j := fun j ↦ by
    have h := hσ (σ.symm j); rw [Equiv.apply_symm_apply] at h; exact h.symm
  refine ⟨fun h ↦ ?_, tie_perm_lt_anchor_imp hsort hσ hk⟩
  have h' := tie_perm_lt_anchor_imp hsort hσ_symm hk h
  rwa [Equiv.symm_apply_apply] at h'

/-- Score-preserving permutations map `{i : Fin N | (i : ℕ) < k}` bijectively onto itself for
every `k ∈ insert 0 (isoBlockEnds N uScores)`. -/
theorem filter_lt_map_perm_of_mem_isoBlockEnds {N : ℕ} {uScores : Fin N → ℝ}
    (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i) {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k).map σ.toEmbedding =
      Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k := by
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  refine ⟨?_, fun hj ↦ ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩⟩
  · rintro ⟨i, hi, rfl⟩; exact (tie_perm_lt_iff_of_mem_isoBlockEnds hsort hσ hk i).mpr hi
  · rwa [← tie_perm_lt_iff_of_mem_isoBlockEnds hsort hσ hk (σ.symm j), Equiv.apply_symm_apply]

/-- **Tie-permutation invariance of `discreteV` at all iso-uplift block ends**. -/
theorem discreteV_perm_eq_of_mem_isoBlockEnds {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    {uScores : Fin N → ℝ} (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) :
    discreteV (D.perm σ) k = discreteV D k := by
  rw [discreteV_def, discreteV_def]
  conv_rhs => rw [← filter_lt_map_perm_of_mem_isoBlockEnds hsort hσ hk, Finset.sum_map]
  rfl

/-- Tie-permutation invariance of `discreteVN` at every `k ∈ insert 0 (isoBlockEnds N uScores)`. -/
theorem discreteVN_perm_eq_of_mem_isoBlockEnds {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    {uScores : Fin N → ℝ} (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) :
    discreteVN (D.perm σ) k = discreteVN D k := by
  rw [discreteVN_def, ← discreteV_def, discreteV_perm_eq_of_mem_isoBlockEnds D hsort hσ hk,
    discreteVN_def, ← discreteV_def]

/-- Left anchor $a(k) = \max\{m \in \{0\} \cup L : m \le k\}$ for piecewise-linear interpolation. -/
noncomputable def isoLeftAnchor (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) : ℕ :=
  ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ m ≤ k)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, Nat.zero_le k⟩⟩

theorem isoLeftAnchor_def (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) :
    isoLeftAnchor N uScores k =
      ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ m ≤ k)).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, Nat.zero_le k⟩⟩ := rfl

/-- Right anchor $b(k) = \min\{m \in \{0\} \cup L : \min(k, N) \le m\}$ for piecewise-linear
interpolation. -/
noncomputable def isoRightAnchor (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) : ℕ :=
  ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ min k N ≤ m)).min'
    ⟨N, Finset.mem_filter.mpr
      ⟨(zero_and_self_mem_insert_isoBlockEnds N uScores).2, Nat.min_le_right k N⟩⟩

theorem isoRightAnchor_def (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) :
    isoRightAnchor N uScores k =
      ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ min k N ≤ m)).min'
        ⟨N, Finset.mem_filter.mpr
          ⟨(zero_and_self_mem_insert_isoBlockEnds N uScores).2, Nat.min_le_right k N⟩⟩ := rfl

theorem isoLeftAnchor_mem (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) :
    isoLeftAnchor N uScores k ∈ insert 0 (isoBlockEnds N uScores) := by
  rw [isoLeftAnchor_def]; exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

theorem isoRightAnchor_mem (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) :
    isoRightAnchor N uScores k ∈ insert 0 (isoBlockEnds N uScores) := by
  rw [isoRightAnchor_def]; exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem isoLeftAnchor_le (N : ℕ) (uScores : Fin N → ℝ) (k : ℕ) :
    isoLeftAnchor N uScores k ≤ k := by
  let S := (insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ m ≤ k)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, Nat.zero_le k⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2

theorem le_isoRightAnchor {N : ℕ} (uScores : Fin N → ℝ) {k : ℕ} (hk : k ≤ N) :
    k ≤ isoRightAnchor N uScores k := by
  let S := (insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ min k N ≤ m)
  have hne : S.Nonempty := ⟨N, Finset.mem_filter.mpr
    ⟨(zero_and_self_mem_insert_isoBlockEnds N uScores).2, Nat.min_le_right k N⟩⟩
  have hle : min k N ≤ isoRightAnchor N uScores k :=
    (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  rwa [Nat.min_eq_left hk] at hle

theorem isoLeftAnchor_eq_self_of_mem {N : ℕ} {uScores : Fin N → ℝ} {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) :
    isoLeftAnchor N uScores k = k := by
  refine le_antisymm (isoLeftAnchor_le N uScores k) ?_
  rw [isoLeftAnchor_def]
  exact Finset.le_max' ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ m ≤ k)) k
    (Finset.mem_filter.mpr ⟨hk, le_rfl⟩)

theorem isoRightAnchor_eq_self_of_mem {N : ℕ} {uScores : Fin N → ℝ} {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) :
    isoRightAnchor N uScores k = k := by
  have hkN : k ≤ N := by
    rcases Finset.mem_insert.mp hk with rfl | hmem
    · exact Nat.zero_le N
    · exact (mem_isoBlockEnds_iff.mp hmem).2.1
  refine le_antisymm ?_ (le_isoRightAnchor uScores hkN)
  rw [isoRightAnchor_def]
  exact Finset.min'_le ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ min k N ≤ m)) k
    (Finset.mem_filter.mpr ⟨hk, Nat.min_le_left k N⟩)

/-- **Piecewise-linearly interpolated discrete uplift curve** `interpDiscreteV` between consecutive
block-end anchors $a < b$ in `insert 0 (isoBlockEnds N uScores)` (with $V(0) = 0$). -/
noncomputable def interpDiscreteV {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) : ℝ :=
  let a := isoLeftAnchor N uScores k
  let b := isoRightAnchor N uScores k
  if a = b then discreteV D a
  else
    discreteV D a +
      (((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (discreteV D b - discreteV D a)

theorem interpDiscreteV_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) :
    interpDiscreteV D uScores k =
      let a := isoLeftAnchor N uScores k
      let b := isoRightAnchor N uScores k
      if a = b then discreteV D a
      else
        discreteV D a +
          (((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (discreteV D b - discreteV D a) := rfl

/-- `interpDiscreteV` agrees with `discreteV` at every anchor in
`insert 0 (isoBlockEnds N uScores)`. -/
@[simp, grind =] theorem interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (uScores : Fin N → ℝ) {k : ℕ}
    (hk : k ∈ insert 0 (isoBlockEnds N uScores)) :
    interpDiscreteV D uScores k = discreteV D k := by
  rw [interpDiscreteV_def, isoLeftAnchor_eq_self_of_mem hk, isoRightAnchor_eq_self_of_mem hk]; simp

/-- At $k = 0$, `interpDiscreteV` evaluates to $0$. -/
theorem interpDiscreteV_zero {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) : interpDiscreteV D uScores 0 = 0 := by
  rw [interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds D uScores (Finset.mem_insert_self 0 _),
    discreteV_zero]

@[simp, grind =] theorem interpDiscreteV_self {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) : interpDiscreteV D uScores N = discreteV D N :=
  interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds D uScores
    (zero_and_self_mem_insert_isoBlockEnds N uScores).2

/-- Between any two consecutive anchors $a < b$ in `insert 0 (isoBlockEnds N uScores)`,
`interpDiscreteV` equals the affine-linear interpolant across the entire closed discrete interval
$k \in [a, b]$. -/
theorem interpDiscreteV_eq_linear_of_consecutive_anchors {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (uScores : Fin N → ℝ) {a b k : ℕ}
    (ha : a ∈ insert 0 (isoBlockEnds N uScores))
    (hb : b ∈ insert 0 (isoBlockEnds N uScores)) (hab : a < b)
    (hgap : ∀ c ∈ insert 0 (isoBlockEnds N uScores), ¬ (a < c ∧ c < b))
    (hak : a ≤ k) (hkb : k ≤ b) :
    interpDiscreteV D uScores k =
      discreteV D a +
        (((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (discreteV D b - discreteV D a) := by
  have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  rcases eq_or_lt_of_le hak with rfl | hlt_a
  · rw [interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds D uScores ha]; simp
  · rcases eq_or_lt_of_le hkb with rfl | hlt_b
    · rw [interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds D uScores hb, div_self hba_ne]; ring
    · have hbN : b ≤ N := by
        rcases Finset.mem_insert.mp hb with rfl | hmem
        · omega
        · exact (mem_isoBlockEnds_iff.mp hmem).2.1
      have ha_eq : isoLeftAnchor N uScores k = a := by
        refine le_antisymm ?_ ?_
        · by_contra hgt; push Not at hgt
          exact hgap _ (isoLeftAnchor_mem N uScores k)
            ⟨hgt, lt_of_le_of_lt (isoLeftAnchor_le N uScores k) hlt_b⟩
        · rw [isoLeftAnchor_def]
          exact Finset.le_max' ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ m ≤ k)) a
            (Finset.mem_filter.mpr ⟨ha, hak⟩)
      have hb_eq : isoRightAnchor N uScores k = b := by
        have hkN : k ≤ N := le_trans hkb hbN
        refine le_antisymm ?_ ?_
        · rw [isoRightAnchor_def]
          exact Finset.min'_le ((insert 0 (isoBlockEnds N uScores)).filter (fun m ↦ min k N ≤ m)) b
            (Finset.mem_filter.mpr ⟨hb, by rw [Nat.min_eq_left hkN]; exact hkb⟩)
        · by_contra hlt; push Not at hlt
          exact hgap _ (isoRightAnchor_mem N uScores k)
            ⟨lt_of_lt_of_le hlt_a (le_isoRightAnchor uScores hkN), hlt⟩
      rw [interpDiscreteV_def, ha_eq, hb_eq, ite_eq_right_iff.mpr fun h ↦ (hab.ne h).elim]

/-- **Full tie-permutation invariance of `interpDiscreteV`** across all $k \in \mathbb{N}$ (and in
particular all $k \le N$). -/
theorem interpDiscreteV_perm_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    {uScores : Fin N → ℝ} (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) (k : ℕ) :
    interpDiscreteV (D.perm σ) uScores k = interpDiscreteV D uScores k := by
  have ha := discreteV_perm_eq_of_mem_isoBlockEnds D hsort hσ (isoLeftAnchor_mem N uScores k)
  have hb := discreteV_perm_eq_of_mem_isoBlockEnds D hsort hσ (isoRightAnchor_mem N uScores k)
  simp only [interpDiscreteV_def, ha, hb]

/-- **Piecewise-linearly interpolated normalized discrete uplift curve**
$\mathrm{V_{N,interp}}(k) = \frac{1}{N}\,V_{\mathrm{interp}}(k)$. -/
noncomputable def interpDiscreteVN {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) : ℝ := (1 / (N : ℝ)) * interpDiscreteV D uScores k
theorem interpDiscreteVN_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) :
    interpDiscreteVN D uScores k = (1 / (N : ℝ)) * interpDiscreteV D uScores k := rfl

/-- **Interpolated discrete AUUC estimator** computed from `interpDiscreteV`. -/
noncomputable def interpDiscreteAUUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    interpDiscreteV D uScores ((i : ℕ) + 1) / (2 * D.q i)
theorem interpDiscreteAUUC_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) :
    interpDiscreteAUUC D uScores k = (1 / (N : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        interpDiscreteV D uScores ((i : ℕ) + 1) / (2 * D.q i) := rfl

/-- **Interpolated discrete AUNUC estimator** computed from `interpDiscreteVN`. -/
noncomputable def interpDiscreteAUNUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    interpDiscreteVN D uScores ((i : ℕ) + 1) / (2 * D.q i)
theorem interpDiscreteAUNUC_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) :
    interpDiscreteAUNUC D uScores k = (1 / (N : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        interpDiscreteVN D uScores ((i : ℕ) + 1) / (2 * D.q i) := rfl

/-- Exact scaling relation $\mathrm{interpDiscreteAUUC} = N \cdot \mathrm{interpDiscreteAUNUC}$. -/
theorem interpDiscreteAUUC_eq_mul_interpDiscreteAUNUC {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (uScores : Fin N → ℝ) (k : ℕ) :
    interpDiscreteAUUC D uScores k = (N : ℝ) * interpDiscreteAUNUC D uScores k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [interpDiscreteAUUC_def, interpDiscreteAUNUC_def]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [interpDiscreteAUUC_def, interpDiscreteAUNUC_def]
    have hv : ∀ i : Fin N, interpDiscreteV D uScores ((i : ℕ) + 1) =
        (N : ℝ) * interpDiscreteVN D uScores ((i : ℕ) + 1) := fun i ↦ by
      rw [interpDiscreteVN_def, ← mul_assoc, mul_one_div_cancel hN', one_mul]
    simp_rw [hv, mul_div_assoc, ← Finset.mul_sum]; ring

/-- When scores are strictly decreasing (`StrictAnti uScores`), `interpDiscreteAUUC` coincides with
`discreteAUUC`. -/
theorem interpDiscreteAUUC_eq_discreteAUUC_of_strictAnti {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) {uScores : Fin N → ℝ} (hstrict : StrictAnti uScores) (k : ℕ) :
    interpDiscreteAUUC D uScores k = discreteAUUC D k := by
  rw [interpDiscreteAUUC_def, discreteAUUC_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : (i : ℕ) + 1 ∈ insert 0 (isoBlockEnds N uScores) := by
    refine Finset.mem_insert_of_mem ?_
    rw [isoBlockEnds_of_strictAnti hstrict, Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩
  rw [interpDiscreteV_eq_discreteV_of_mem_isoBlockEnds D uScores hmem]

/-- **Tie-permutation invariance of `interpDiscreteAUUC` under tie-constant propensities**: if
`∀ i j, uScores i = uScores j → D.q i = D.q j`, then `interpDiscreteAUUC` is invariant under every
score-preserving permutation `σ`. -/
theorem interpDiscreteAUUC_perm_eq_of_const_tie_q {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    {uScores : Fin N → ℝ} (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i)
    (hq_tie : ∀ i j : Fin N, uScores i = uScores j → D.q i = D.q j)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) (k : ℕ) :
    interpDiscreteAUUC (D.perm σ) uScores k = interpDiscreteAUUC D uScores k := by
  rw [interpDiscreteAUUC_def, interpDiscreteAUUC_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [interpDiscreteV_perm_eq D hsort hσ ((i : ℕ) + 1), LoggedBanditSample.perm_q,
    hq_tie (σ i) i (hσ i)]

/-- Tie-permutation invariance of `interpDiscreteAUNUC` under tie-constant propensities. -/
theorem interpDiscreteAUNUC_perm_eq_of_const_tie_q {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) {uScores : Fin N → ℝ}
    (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i)
    (hq_tie : ∀ i j : Fin N, uScores i = uScores j → D.q i = D.q j)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) (k : ℕ) :
    interpDiscreteAUNUC (D.perm σ) uScores k = interpDiscreteAUNUC D uScores k := by
  rw [interpDiscreteAUNUC_def, interpDiscreteAUNUC_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [interpDiscreteVN_def, interpDiscreteVN_def, interpDiscreteV_perm_eq D hsort hσ ((i : ℕ) + 1),
    LoggedBanditSample.perm_q, hq_tie (σ i) i (hσ i)]

/-- **Iso-block averaged $x$-axis step weight**: averages $1 / (2\,q_j)$ across all units $j$
sharing the same predicted uplift score as unit $i$. -/
noncomputable def blockAvgXWeight {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (i : Fin N) : ℝ := by
  classical
  let B := Finset.univ.filter fun j : Fin N ↦ uScores j = uScores i
  exact (∑ j ∈ B, 1 / (2 * D.q j)) / (B.card : ℝ)

theorem blockAvgXWeight_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (i : Fin N) :
    blockAvgXWeight D uScores i = by
      classical
      let B := Finset.univ.filter fun j : Fin N ↦ uScores j = uScores i
      exact (∑ j ∈ B, 1 / (2 * D.q j)) / (B.card : ℝ) := rfl

/-- **Block-averaged interpolated discrete AUUC estimator** using `blockAvgXWeight`. -/
noncomputable def blockAvgInterpAUUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
      interpDiscreteV D uScores ((i : ℕ) + 1) * blockAvgXWeight D uScores i

theorem blockAvgInterpAUUC_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (k : ℕ) :
    blockAvgInterpAUUC D uScores k =
      (1 / (N : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
          interpDiscreteV D uScores ((i : ℕ) + 1) * blockAvgXWeight D uScores i := rfl

/-- When $q_i$ is constant within each tie block, `blockAvgInterpAUUC` coincides with
`interpDiscreteAUUC`. -/
theorem blockAvgInterpAUUC_eq_interpDiscreteAUUC {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (uScores : Fin N → ℝ) (hq_tie : ∀ i j : Fin N, uScores i = uScores j → D.q i = D.q j)
    (k : ℕ) :
    blockAvgInterpAUUC D uScores k = interpDiscreteAUUC D uScores k := by
  classical
  rw [blockAvgInterpAUUC_def, interpDiscreteAUUC_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let B := Finset.univ.filter fun j : Fin N ↦ uScores j = uScores i
  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hcard_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hiB⟩).ne'
  have hsum : (∑ j ∈ B, 1 / (2 * D.q j)) = (B.card : ℝ) * (1 / (2 * D.q i)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hq_tie j i (Finset.mem_filter.mp hj).2],
      Finset.sum_const, nsmul_eq_mul]
  change interpDiscreteV D uScores ((i : ℕ) + 1) * ((∑ j ∈ B, 1 / (2 * D.q j)) / (B.card : ℝ)) = _
  rw [hsum, mul_div_cancel_left₀ _ hcard_ne]; ring

/-- **Unconditional tie-permutation invariance of `blockAvgInterpAUUC`** for arbitrary $D$
(including unbalanced RCTs where $t_i$ varies inside tie blocks) and every score-preserving
permutation $\sigma$. -/
theorem blockAvgInterpAUUC_perm_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    {uScores : Fin N → ℝ} (hsort : ∀ ⦃i j : Fin N⦄, i ≤ j → uScores j ≤ uScores i)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i : Fin N, uScores (σ i) = uScores i) (k : ℕ) :
    blockAvgInterpAUUC (D.perm σ) uScores k = blockAvgInterpAUUC D uScores k := by
  classical
  rw [blockAvgInterpAUUC_def, blockAvgInterpAUUC_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [interpDiscreteV_perm_eq D hsort hσ ((i : ℕ) + 1)]; congr 1
  let B := Finset.univ.filter fun j : Fin N ↦ uScores j = uScores i
  have hmap : B.map σ.toEmbedding = B := by
    ext m
    simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    refine ⟨?_, fun hm ↦ ⟨σ.symm m, ?_, Equiv.apply_symm_apply σ m⟩⟩
    · rintro ⟨j, hj, rfl⟩; rw [hσ j, hj]
    · have h := hσ (σ.symm m); rw [Equiv.apply_symm_apply] at h; rw [← h, hm]
  have hsum_eq : (∑ j ∈ B, 1 / (2 * (D.perm σ).q j)) = ∑ j ∈ B, 1 / (2 * D.q j) := by
    conv_rhs => rw [← hmap, Finset.sum_map]
    rfl
  change (∑ j ∈ B, 1 / (2 * (D.perm σ).q j)) / (B.card : ℝ) =
    (∑ j ∈ B, 1 / (2 * D.q j)) / (B.card : ℝ)
  rw [hsum_eq]

/-- **Concrete witness for iso-uplift tie indeterminacy vs. interpolation invariance**: on a 3-unit
dataset sorted with scores `![1, 1, 0]`, swapping indices `0` and `1` changes `discreteV` at $k = 1$
while preserving `discreteV` at $k \in \{0, 2, 3\}$ and `interpDiscreteV` at all $k \le 3$. -/
theorem exists_iso_tie_perm_discreteV_ne_and_interpDiscreteV_eq :
    ∃ (D : LoggedBanditSample Unit 3) (uScores : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      (∀ ⦃i j : Fin 3⦄, i ≤ j → uScores j ≤ uScores i) ∧
      (∀ i : Fin 3, uScores (σ i) = uScores i) ∧
      isoBlockEnds 3 uScores = {2, 3} ∧
      discreteV (D.perm σ) 1 ≠ discreteV D 1 ∧
      (∀ k ≤ 3, interpDiscreteV (D.perm σ) uScores k = interpDiscreteV D uScores k) := by
  let D : LoggedBanditSample Unit 3 :=
    { x := fun _ ↦ (), t := ![true, false, true], y := ![1, 0, 1], q := ![1 / 2, 1 / 2, 1 / 2] }
  let uScores : Fin 3 → ℝ := ![1, 1, 0]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hsort : ∀ ⦃i j : Fin 3⦄, i ≤ j → uScores j ≤ uScores i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [uScores] at hij ⊢
  have hσ : ∀ i : Fin 3, uScores (σ i) = uScores i := by
    intro i
    fin_cases i
    · simp [uScores, σ]
    · simp [uScores, σ]
    · change uScores (σ 2) = uScores 2
      have h2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      rw [h2]
  have hEnds : isoBlockEnds 3 uScores = {2, 3} := by
    ext k; rw [mem_isoBlockEnds_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk1, hk3, hne⟩
      interval_cases k
      · exfalso; exact hne (by norm_num) (by simp [uScores])
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, by norm_num, fun _ ↦ by simp [uScores]⟩
      · exact ⟨by norm_num, by norm_num, fun hk ↦ (lt_irrefl 3 hk).elim⟩
  have hne : discreteV (D.perm σ) 1 ≠ discreteV D 1 := by
    rw [discreteV_def, discreteV_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [D, σ, loggedSignedOutcome_def]
  exact ⟨D, uScores, σ, hsort, hσ, hEnds, hne, fun k _ ↦ interpDiscreteV_perm_eq D hsort hσ k⟩

/-- On a 3-unit unbalanced RCT dataset (`2` treated units with propensity `2 / 3` and `1` control
unit with propensity `1 / 3`, projected via `FullFeedbackSample.toLoggedBandit` from a constant
strict-RCT Markov kernel `π`) sorted under a tied uplift model `uHat`, swapping a tied treated and
control unit preserves `IsDecreasingScorePerm` and `interpDiscreteV` at every prefix yet changes
both `interpDiscreteAUUC` (`7 / 4 ≠ 9 / 4`) and `interpDiscreteAUNUC`, whereas
`blockAvgInterpAUUC` remains invariant across all prefixes. -/
theorem exists_unbalanced_rct_tie_perm_interpDiscreteAUUC_ne :
    ∃ (F : FullFeedbackSample Unit 3) (t : Fin 3 → Bool) (π : Kernel Unit Bool)
      (uHat : Unit → ℝ) (σ : Equiv.Perm (Fin 3)),
      let D := F.toLoggedBandit t π
      let uScores := uHat ∘ D.x
      IsStrictRCTPolicy π ∧
      0 < treatedCard D ∧ 0 < controlCard D ∧ treatedCard D ≠ controlCard D ∧
      (∀ i : Fin 3, D.q i =
        if D.t i then (treatedCard D : ℝ) / 3 else (controlCard D : ℝ) / 3) ∧
      IsDecreasingScorePerm uHat D.x (Equiv.refl (Fin 3)) ∧
      IsDecreasingScorePerm uHat D.x σ ∧
      (∀ i : Fin 3, uScores (σ i) = uScores i) ∧
      (∀ k, interpDiscreteV (D.perm σ) uScores k = interpDiscreteV D uScores k) ∧
      interpDiscreteAUUC D uScores 3 = 9 / 4 ∧
      interpDiscreteAUUC (D.perm σ) uScores 3 = 7 / 4 ∧
      interpDiscreteAUUC (D.perm σ) uScores 3 ≠ interpDiscreteAUUC D uScores 3 ∧
      interpDiscreteAUNUC (D.perm σ) uScores 3 ≠ interpDiscreteAUNUC D uScores 3 ∧
      (∀ k, blockAvgInterpAUUC (D.perm σ) uScores k = blockAvgInterpAUUC D uScores k) := by
  let F : FullFeedbackSample Unit 3 :=
    { x := fun _ ↦ (), Y := fun b _ ↦ if b then 1 else 0 }
  let t : Fin 3 → Bool := ![true, true, false]
  let π₀ : Measure Bool :=
    ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac false
  have h23 : ENNReal.ofReal (2 / 3 : ℝ) + ENNReal.ofReal (1 / 3 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hπ₀_prob : IsProbabilityMeasure π₀ := ⟨by
    simp only [π₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact h23⟩
  let π : Kernel Unit Bool := Kernel.const Unit π₀
  have hπ_true : ∀ u : Unit, (π u).real {true} = 2 / 3 := fun _ ↦ by
    have h1 : π₀ {true} = ENNReal.ofReal (2 / 3 : ℝ) := by
      simp [π₀, Measure.dirac_apply' _ (measurableSet_singleton true)]
    change π₀.real {true} = 2 / 3
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (by norm_num)]
  have hπ_false : ∀ u : Unit, (π u).real {false} = 1 / 3 := fun _ ↦ by
    have h1 : π₀ {false} = ENNReal.ofReal (1 / 3 : ℝ) := by
      simp [π₀, Measure.dirac_apply' _ (measurableSet_singleton false)]
    change π₀.real {false} = 1 / 3
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (by norm_num)]
  have hπ_rct : IsStrictRCTPolicy π :=
    ⟨inferInstance, 2 / 3, ⟨by norm_num, by norm_num⟩, hπ_true⟩
  let D : LoggedBanditSample Unit 3 := F.toLoggedBandit t π
  let uHat : Unit → ℝ := fun _ ↦ 1
  let uScores : Fin 3 → ℝ := uHat ∘ D.x
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have ht_card : treatedCard D = 2 := by
    rw [treatedCard_def]
    decide
  have hc_card : controlCard D = 1 := by
    rw [controlCard_def]
    decide
  have hq0 : D.q 0 = 2 / 3 := hπ_true ()
  have hq1 : D.q 1 = 2 / 3 := hπ_true ()
  have hq2 : D.q 2 = 1 / 3 := hπ_false ()
  have hq_rct : ∀ i : Fin 3,
      D.q i = if D.t i then (treatedCard D : ℝ) / 3 else (controlCard D : ℝ) / 3 := by
    intro i
    rw [ht_card, hc_card]
    fin_cases i
    · simpa [D, t] using hq0
    · simpa [D, t] using hq1
    · simpa [D, t] using hq2
  have hsort : ∀ ⦃i j : Fin 3⦄, i ≤ j → uScores j ≤ uScores i := fun _ _ _ ↦ le_rfl
  have hσ : ∀ i : Fin 3, uScores (σ i) = uScores i := fun _ ↦ rfl
  have hEnds : insert 0 (isoBlockEnds 3 uScores) = {0, 3} := by
    ext k
    simp only [Finset.mem_insert, mem_isoBlockEnds_iff, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hk1, hk3, hne⟩)
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hk3 with rfl | hlt
        · exact Or.inr rfl
        · exact (hne hlt rfl).elim
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨by norm_num, le_rfl, fun hk ↦ (lt_irrefl 3 hk).elim⟩
  have hV3 : discreteV D 3 = 3 := by
    rw [discreteV_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.ofNat_pos, ↓reduceIte,
      show (1 : ℕ) < 3 by norm_num, show (2 : ℕ) < 3 by norm_num]
    have hs0 : loggedSignedOutcome D 0 = 1 := by simp [D, F, t, loggedSignedOutcome_def]
    have hs1 : loggedSignedOutcome D 1 = 1 := by simp [D, F, t, loggedSignedOutcome_def]
    have hs2 : loggedSignedOutcome D 2 = 0 := by simp [D, F, t, loggedSignedOutcome_def]
    rw [hs0, hs1, hs2, hq0, hq1, hq2]
    norm_num
  have hgap : ∀ c ∈ insert 0 (isoBlockEnds 3 uScores), ¬ (0 < c ∧ c < 3) := by
    intro c hc
    rw [hEnds, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> omega
  have ha0 : 0 ∈ insert 0 (isoBlockEnds 3 uScores) := Finset.mem_insert_self 0 _
  have hb3 : 3 ∈ insert 0 (isoBlockEnds 3 uScores) :=
    (zero_and_self_mem_insert_isoBlockEnds 3 uScores).2
  have hIV1 : interpDiscreteV D uScores 1 = 1 := by
    rw [interpDiscreteV_eq_linear_of_consecutive_anchors D uScores ha0 hb3 (by norm_num) hgap
      (by norm_num) (by norm_num), discreteV_zero, hV3]
    norm_num
  have hIV2 : interpDiscreteV D uScores 2 = 2 := by
    rw [interpDiscreteV_eq_linear_of_consecutive_anchors D uScores ha0 hb3 (by norm_num) hgap
      (by norm_num) (by norm_num), discreteV_zero, hV3]
    norm_num
  have hIV3 : interpDiscreteV D uScores 3 = 3 := by
    rw [interpDiscreteV_self, hV3]
  have hauuc_id : interpDiscreteAUUC D uScores 3 = 9 / 4 := by
    rw [interpDiscreteAUUC_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add,
      Nat.ofNat_pos, ↓reduceIte, show (1 : ℕ) < 3 by norm_num, show (2 : ℕ) < 3 by norm_num]
    rw [hIV1, hIV2, hIV3, hq0, hq1, hq2]
    norm_num
  have hauuc_perm : interpDiscreteAUUC (D.perm σ) uScores 3 = 7 / 4 := by
    rw [interpDiscreteAUUC_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add,
      Nat.ofNat_pos, ↓reduceIte, show (1 : ℕ) < 3 by norm_num, show (2 : ℕ) < 3 by norm_num,
      interpDiscreteV_perm_eq D hsort hσ, LoggedBanditSample.perm_q]
    have hσ0 : σ 0 = 2 := Equiv.swap_apply_left 0 2
    have hσ1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hσ2 : σ 2 = 0 := Equiv.swap_apply_right 0 2
    rw [hIV1, hIV2, hIV3, hσ0, hσ1, hσ2, hq0, hq1, hq2]
    norm_num
  have hauuc_ne : interpDiscreteAUUC (D.perm σ) uScores 3 ≠ interpDiscreteAUUC D uScores 3 := by
    rw [hauuc_perm, hauuc_id]; norm_num
  have haunuc_ne :
      interpDiscreteAUNUC (D.perm σ) uScores 3 ≠ interpDiscreteAUNUC D uScores 3 := by
    intro heq
    apply hauuc_ne
    rw [interpDiscreteAUUC_eq_mul_interpDiscreteAUNUC,
      interpDiscreteAUUC_eq_mul_interpDiscreteAUNUC, heq]
  have ht_pos : 0 < treatedCard D := by rw [ht_card]; norm_num
  have hc_pos : 0 < controlCard D := by rw [hc_card]; norm_num
  have htc_ne : treatedCard D ≠ controlCard D := by rw [ht_card, hc_card]; norm_num
  exact ⟨F, t, π, uHat, σ, hπ_rct, ht_pos, hc_pos, htc_ne, hq_rct,
    fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, hσ,
    fun k ↦ interpDiscreteV_perm_eq D hsort hσ k,
    hauuc_id, hauuc_perm, hauuc_ne, haunuc_ne,
    fun k ↦ blockAvgInterpAUUC_perm_eq D hsort hσ k⟩

end IsoUpliftInterpolation

end

end Papers.arxiv_2107_00537
