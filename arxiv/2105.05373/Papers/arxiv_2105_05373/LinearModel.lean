module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_05373.Core

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Linear-Constraint Capture–Recapture Model: Identifiability and Efficient Influence Function

This module formalizes the linear-constraint capture–recapture model ${\cal M}^F_f$ defined by a
single expectation constraint $\sum_{b} f(b) P^*(b) = 0$ with $f(0) \neq 0$ (Sections 2.2, 2.3,
2.4, 2.5, and 3 of `main.tex`):

- The linear constraint `linearConstraint f P* := ∑ b, f(b) P*(b)`, the full-data model
  `InLinearModel f P*`, the observed-data expectation functional `linearObservedMean f P`, and the
  closed-form target parameter `psiLinear f P := f(0) / (f(0) - Pf)`.
- Exact identifiability `psiLinear_observedDist_eq_fullTarget`: for every $P^* \in {\cal M}^F_f$,
  the denominator $f(0) - P_{P^*} f$ is nonzero and $\Psi_f(P_{P^*}) = \Psi^F(P^*)$, together with
  the inverse reconstruction theorem characterizing the induced observed model ${\cal M}_f$.
- Exact directional derivative (`lineDeriv ℝ`) and efficient influence function
  `eifLinear f P B = f(0) / (f(0) - Pf)^2 · (f(B) - Pf)`, verified via `eifFromGateaux`, together
  with its zero-mean property under $P$.
- The specialization to the no-$K$-way-interaction linear constraint `f_I(b) = (-1)^(K + ∑ b_k)`
  and a non-degenerate $K = 3$ witness verifying joint satisfiability of the linear model and its
  identifiability and EIF formulas.

## Main declarations

- `Papers.arxiv_2105_05373.linearConstraint`, `Papers.arxiv_2105_05373.InLinearModel`:
  linear full-data constraint and model ${\cal M}^F_f$.
- `Papers.arxiv_2105_05373.linearObservedMean`, `Papers.arxiv_2105_05373.psiLinear`:
  observed expectation $\Psi_{1f}(P) = Pf$ and target parameter $\Psi_f(P) = f(0)/(f(0) - Pf)$.
- `Papers.arxiv_2105_05373.psiLinear_denom_eq`,
  `Papers.arxiv_2105_05373.psiLinear_observedDist_eq_fullTarget`,
  `Papers.arxiv_2105_05373.psiLinear_observedDist_mem_Ioo`,
  `Papers.arxiv_2105_05373.inLinearModel_reconstructFullDist`:
  full identifiability and inverse characterization.
- `Papers.arxiv_2105_05373.eifLinear`, `Papers.arxiv_2105_05373.lineDeriv_psiLinear`,
  `Papers.arxiv_2105_05373.eifFromGateaux_psiLinear`,
  `Papers.arxiv_2105_05373.observedExpectation_eifLinear`:
  Gateaux derivative via `lineDeriv ℝ`, efficient influence function
  (eq. ``), and zero-mean property.
- `Papers.arxiv_2105_05373.linearConstraint_interactionSign_saturatedExpansion`: equivalence with
  vanishing $K$-way interaction coefficient in the saturated linear model.
- `Papers.arxiv_2105_05373.exists_linearModel_witness_three`: concrete $K = 3$ witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.2 (lines 98–122, eq. ``, ``):
  `linearConstraint`, `InLinearModel`, `linearConstraint_interactionSign_saturatedExpansion`.
- Section 2.3 & 2.4 (lines 173–191, 274–282, eq. ``):
  `linearObservedMean`, `psiLinear`, `psiLinear_denom_eq`,
  `psiLinear_observedDist_eq_fullTarget`, `inLinearModel_reconstructFullDist`.
- Section 2.5 (lines 293–302, eq. ``): `eifLinear`,
  `lineDeriv_psiLinear`, `eifFromGateaux_psiLinear`, `observedExpectation_eifLinear`.

## Formalization Notes

In Section 2.3 (line 185), the backward-substitution remark states $P^*(b) = P(b)/\psi^F$ instead
of $P^*(b) = \psi^F P(b)$ (as correctly written on line 175); the resulting denominator formula
$f(0) - Pf = f(0) / \psi^F = f(0) + f(0)(1 - \psi^F)/\psi^F$ is correct and is proved in
`psiLinear_denom_eq`. In Section 2.4 (line 281), the paper states that ${\cal M}_f$ consists of
all probability distributions on $\{b : b \neq 0\}$; in fact $P \in {\cal M}_f$ holds if and only
if $f(0) / (f(0) - Pf) \in (0, 1)$, i.e. $f(0) \cdot Pf < 0$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators
open Finset

section LinearModel

/-- The linear constraint functional $P^* f = \sum_{b \in \{0,1\}^K} f(b) P^*(b)$. -/
def linearConstraint {K : ℕ} (f : CaptureHistory K → ℝ) (Pstar : CaptureHistory K → ℝ) : ℝ :=
  fullExpectation Pstar f

/-- Definitional unfolding of `linearConstraint`. -/
lemma linearConstraint_def {K : ℕ} (f : CaptureHistory K → ℝ) (Pstar : CaptureHistory K → ℝ) :
    linearConstraint f Pstar = ∑ b : CaptureHistory K, f b * Pstar b := by rfl

/-- Membership in the full-data linear-constraint model
${\cal M}^F_f = \{P^* : \mathrm{IsFullDist}(P^*),\; \sum_b f(b) P^*(b) = 0\}$. -/
def InLinearModel {K : ℕ} (f : CaptureHistory K → ℝ) (Pstar : CaptureHistory K → ℝ) : Prop :=
  IsFullDist Pstar ∧ linearConstraint f Pstar = 0

/-- Definitional unfolding of `InLinearModel`. -/
lemma inLinearModel_def {K : ℕ} (f : CaptureHistory K → ℝ) (Pstar : CaptureHistory K → ℝ) :
    InLinearModel f Pstar = (IsFullDist Pstar ∧ linearConstraint f Pstar = 0) := by rfl

/-- Characterization of `InLinearModel`. -/
@[simp, grind =]
theorem inLinearModel_iff {K : ℕ} {f : CaptureHistory K → ℝ} {Pstar : CaptureHistory K → ℝ} :
    InLinearModel f Pstar ↔ IsFullDist Pstar ∧ linearConstraint f Pstar = 0 := by exact Iff.rfl

/-- The observed-data linear mean functional $\Psi_{1f}(P) = Pf = \sum_{b \neq 0} f(b) P(b)$. -/
def linearObservedMean {K : ℕ} (f : CaptureHistory K → ℝ) (P : ObservedHistory K → ℝ) : ℝ :=
  observedExpectation P (fun b ↦ f b.1)

/-- Definitional unfolding of `linearObservedMean`. -/
lemma linearObservedMean_def {K : ℕ} (f : CaptureHistory K → ℝ) (P : ObservedHistory K → ℝ) :
    linearObservedMean f P = ∑ b : ObservedHistory K, f b.1 * P b := by rfl

/-- The linear-constraint statistical target parameter
$\Psi_f(P) = \frac{f(0)}{f(0) - \sum_{b \neq 0} f(b) P(b)}$. -/
noncomputable def psiLinear {K : ℕ} (f : CaptureHistory K → ℝ) (P : ObservedHistory K → ℝ) : ℝ :=
  f (zeroHistory K) / (f (zeroHistory K) - linearObservedMean f P)

/-- Definitional unfolding of `psiLinear`. -/
lemma psiLinear_def {K : ℕ} (f : CaptureHistory K → ℝ) (P : ObservedHistory K → ℝ) :
    psiLinear f P = f (zeroHistory K) / (f (zeroHistory K) - linearObservedMean f P) := by rfl

/-- Exact denominator identity under the linear model: for $P^* \in {\cal M}^F_f$,
$f(0) - P_{P^*} f = f(0) / \Psi^F(P^*) = f(0) + f(0)(1 - \Psi^F(P^*)) / \Psi^F(P^*)$. -/
theorem psiLinear_denom_eq {K : ℕ} {f : CaptureHistory K → ℝ} {Pstar : CaptureHistory K → ℝ}
    (hM : InLinearModel f Pstar) :
    f (zeroHistory K) - linearObservedMean f (observedDist Pstar) =
      f (zeroHistory K) / fullTarget Pstar := by
  have hpos : fullTarget Pstar ≠ 0 := (fullTarget_pos hM.1).ne'
  have hsplit := fullExpectation_eq_zero_add_fullTarget_mul_observed hM.1 f
  have hcon : fullExpectation Pstar f = 0 := hM.2
  rw [hcon] at hsplit
  have hmean :
      linearObservedMean f (observedDist Pstar) =
        -(f (zeroHistory K) * (1 - fullTarget Pstar)) / fullTarget Pstar := by
    rw [linearObservedMean_def]
    field_simp [hpos]
    rw [observedExpectation_def] at hsplit
    linarith [hsplit]
  rw [hmean]
  field_simp [hpos]
  ring

/-- Nonvanishing of the denominator $f(0) - P_{P^*} f$ for $P^* \in {\cal M}^F_f$ when
$f(0) \neq 0$. -/
theorem psiLinear_denom_ne_zero {K : ℕ} {f : CaptureHistory K → ℝ} {Pstar : CaptureHistory K → ℝ}
    (hf0 : f (zeroHistory K) ≠ 0) (hM : InLinearModel f Pstar) :
    f (zeroHistory K) - linearObservedMean f (observedDist Pstar) ≠ 0 := by
  rw [psiLinear_denom_eq hM]
  exact div_ne_zero hf0 (fullTarget_pos hM.1).ne'

/-- **Identifiability under a linear constraint**: for every $P^* \in {\cal M}^F_f$ with
$f(0) \neq 0$, the statistical target parameter recovers the full-data target:
$\Psi_f(P_{P^*}) = \Psi^F(P^*)$. -/
theorem psiLinear_observedDist_eq_fullTarget {K : ℕ} {f : CaptureHistory K → ℝ}
    {Pstar : CaptureHistory K → ℝ} (hf0 : f (zeroHistory K) ≠ 0) (hM : InLinearModel f Pstar) :
    psiLinear f (observedDist Pstar) = fullTarget Pstar := by
  have hpos : fullTarget Pstar ≠ 0 := (fullTarget_pos hM.1).ne'
  rw [psiLinear_def, psiLinear_denom_eq hM]
  field_simp [hf0, hpos]

/-- Under `InLinearModel f Pstar` with $f(0) \neq 0$, the identified value $\Psi_f(P_{P^*})$ lies
strictly in $(0, 1)$. -/
theorem psiLinear_observedDist_mem_Ioo {K : ℕ} {f : CaptureHistory K → ℝ}
    {Pstar : CaptureHistory K → ℝ} (hf0 : f (zeroHistory K) ≠ 0) (hM : InLinearModel f Pstar) :
    psiLinear f (observedDist Pstar) ∈ Set.Ioo 0 1 := by
  rw [psiLinear_observedDist_eq_fullTarget hf0 hM]
  exact fullTarget_mem_Ioo hM.1

/-- Sign characterization of the observed linear model: an observed distribution $P$ satisfies
$\Psi_f(P) \in (0, 1)$ if and only if $f(0) \cdot Pf < 0$. -/
theorem psiLinear_mem_Ioo_iff {K : ℕ} {f : CaptureHistory K → ℝ} {P : ObservedHistory K → ℝ}
    (hf0 : f (zeroHistory K) ≠ 0) :
    psiLinear f P ∈ Set.Ioo 0 1 ↔ f (zeroHistory K) * linearObservedMean f P < 0 := by
  rw [Set.mem_Ioo, psiLinear_def]
  set c := f (zeroHistory K)
  set m := linearObservedMean f P
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_or_gt_of_ne hf0 with hc | hc
    · have hden : c - m < 0 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hpos
        · rw [← heq, div_zero] at h0; exact lt_irrefl 0 h0
        · exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hc.le hpos.le) h0
      have hlt : c - m < c := (div_lt_one_of_neg hden).mp h1
      have hm : 0 < m := by linarith
      exact mul_neg_of_neg_of_pos hc hm
    · have hden : 0 < c - m := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hneg
        · rw [heq, div_zero] at h0; exact lt_irrefl 0 h0
        · exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hc.le hneg.le) h0
      have hlt : c < c - m := (div_lt_one hden).mp h1
      have hm : m < 0 := by linarith
      exact mul_neg_of_pos_of_neg hc hm
  · intro hmul
    rcases lt_or_gt_of_ne hf0 with hc | hc
    · have hm : 0 < m := by nlinarith
      have hden : c - m < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg hc hden, ?_⟩
      rw [div_lt_one_of_neg hden]
      linarith
    · have hm : m < 0 := by nlinarith
      have hden : 0 < c - m := by linarith
      refine ⟨div_pos hc hden, ?_⟩
      rw [div_lt_one hden]
      linarith

/-- Exact characterization of the induced observed model ${\cal M}_f$: an observed distribution $P$
is induced by some $P^* \in {\cal M}^F_f$ if and only if $f(0) \cdot Pf < 0$, in which case
`reconstructFullDist P (psiLinear f P)` is the unique full-data preimage. -/
theorem inLinearModel_reconstructFullDist {K : ℕ} {f : CaptureHistory K → ℝ}
    {P : ObservedHistory K → ℝ} (hf0 : f (zeroHistory K) ≠ 0) (hP : IsObservedDist P)
    (hsign : f (zeroHistory K) * linearObservedMean f P < 0) :
    InLinearModel f (reconstructFullDist P (psiLinear f P)) := by
  have hmem := (psiLinear_mem_Ioo_iff hf0).mpr hsign
  have hfull := isFullDist_reconstructFullDist hP hmem.1 hmem.2
  refine ⟨hfull, ?_⟩
  rw [linearConstraint_def, sum_captureHistory_eq_zero_add_observed, reconstructFullDist_zero]
  simp_rw [reconstructFullDist_observed]
  have hsum :
      ∑ b : ObservedHistory K, f b.1 * (psiLinear f P * P b) =
        psiLinear f P * linearObservedMean f P := by
    rw [linearObservedMean_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum, psiLinear_def]
  have hden : f (zeroHistory K) - linearObservedMean f P ≠ 0 := by
    rcases lt_or_gt_of_ne hf0 with hc | hc <;> nlinarith
  field_simp [hden]
  ring

/-- Counterexample showing that the observed model ${\cal M}_f$ is strictly smaller than the set of
all observed probability distributions on $\{b \neq 0\}$ whenever $f$ does not change sign against
$f(0)$ everywhere (in particular for $f_I(b) = (-1)^{K + \sum b_k}$ when $K \ge 2$). -/
theorem exists_observedDist_not_in_linear_image {K : ℕ} (hK : 2 ≤ K) :
    ∃ P : ObservedHistory K → ℝ,
      IsObservedDist P ∧ ¬ ∃ Pstar : CaptureHistory K → ℝ,
        InLinearModel (interactionSign K) Pstar ∧ observedDist Pstar = P := by
  let b₂ : CaptureHistory K := fun k ↦ k.1 = 0 ∨ k.1 = 1
  have hb₂_ne : b₂ ≠ zeroHistory K := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [b₂] at h0
  let B₂ : ObservedHistory K := ⟨b₂, hb₂_ne⟩
  refine ⟨diracObserved B₂, isObservedDist_diracObserved B₂, ?_⟩
  rintro ⟨Pstar, hM, hobs⟩
  have hpos := psiLinear_observedDist_mem_Ioo (interactionSign_ne_zero K (zeroHistory K)) hM
  rw [hobs, psiLinear_mem_Ioo_iff (interactionSign_ne_zero K (zeroHistory K))] at hpos
  have hcnt : captureCount b₂ = 2 := by
    rw [captureCount_def]
    have hfilt :
        (Finset.univ.filter fun k : Fin K ↦ b₂ k = true) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, b₂, decide_eq_true_eq, Fin.ext_iff]
    rw [hfilt, Finset.card_pair]
    intro heq
    have := congrArg Fin.val heq
    norm_num at this
  have hmean : linearObservedMean (interactionSign K) (diracObserved B₂) =
      interactionSign K b₂ := by
    rw [linearObservedMean_def]
    simp only [diracObserved_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  rw [hmean, interactionSign_zero, interactionSign_def, hcnt] at hpos
  have hsq : (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K + 2) = 1 := by
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  linarith

/-- For a full-data distribution expressed in the saturated linear model
$P^*(b) = \sum_{b'} \alpha_{b'} \prod_{j : b'_j = 1} b_j$, the linear constraint
$E_{P^*}[f_I(B^*)] = 0$ is equivalent to the vanishing of the $K$-way interaction term
$\alpha_{(1,\dots,1)} = 0$. -/
theorem linearConstraint_interactionSign_saturatedExpansion {K : ℕ} (α : CaptureHistory K → ℝ) :
    linearConstraint (interactionSign K) (saturatedExpansion α) = α (allOnesHistory K) := by
  rw [linearConstraint_def]
  exact sum_interactionSign_mul_saturatedExpansion α

end LinearModel

section LinearEIF

/-- The efficient influence function of the linear-constraint target parameter $\Psi_f$ at $P$:
$D^*_f(P)(B) = \frac{f(0)}{(f(0) - Pf)^2} (f(B) - Pf)$. -/
noncomputable def eifLinear {K : ℕ} (f : CaptureHistory K → ℝ) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) : ℝ :=
  f (zeroHistory K) / (f (zeroHistory K) - linearObservedMean f P) ^ 2 *
    (f B.1 - linearObservedMean f P)

/-- Definitional unfolding of `eifLinear`. -/
lemma eifLinear_def {K : ℕ} (f : CaptureHistory K → ℝ) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) :
    eifLinear f P B =
      f (zeroHistory K) / (f (zeroHistory K) - linearObservedMean f P) ^ 2 *
        (f B.1 - linearObservedMean f P) := by rfl

/-- Exact directional derivative of `linearObservedMean f` at $P$ in direction $h$. -/
theorem lineDeriv_linearObservedMean {K : ℕ} (f : CaptureHistory K → ℝ)
    (P h : ObservedHistory K → ℝ) :
    lineDeriv ℝ (linearObservedMean f) P h = ∑ b : ObservedHistory K, f b.1 * h b := by
  rw [lineDeriv]
  have hfun : (fun ε : ℝ ↦ linearObservedMean f (P + ε • h)) =
      fun ε ↦ linearObservedMean f P + ε * ∑ b : ObservedHistory K, f b.1 * h b := by
    ext ε
    rw [linearObservedMean_def, linearObservedMean_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change f b.1 * (P b + ε * h b) = _
    ring
  rw [hfun]
  have hd : HasDerivAt
      (fun ε : ℝ ↦ linearObservedMean f P + ε * ∑ b : ObservedHistory K, f b.1 * h b)
      (∑ b : ObservedHistory K, f b.1 * h b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∑ b : ObservedHistory K, f b.1 * h b)).const_add (linearObservedMean f P)
  exact hd.deriv

/-- Exact directional derivative of $\Psi_f$ at $P$ in direction $h$ when $f(0) - Pf \neq 0$:
`lineDeriv ℝ (psiLinear f) P h = f(0) / (f(0) - Pf)^2 * ∑ b, f(b) * h(b)`. -/
theorem lineDeriv_psiLinear {K : ℕ} (f : CaptureHistory K → ℝ)
    (P h : ObservedHistory K → ℝ)
    (hden : f (zeroHistory K) - linearObservedMean f P ≠ 0) :
    lineDeriv ℝ (psiLinear f) P h =
      f (zeroHistory K) / (f (zeroHistory K) - linearObservedMean f P) ^ 2 *
        ∑ b : ObservedHistory K, f b.1 * h b := by
  rw [lineDeriv]
  set c := f (zeroHistory K)
  set m := linearObservedMean f P
  set s := ∑ b : ObservedHistory K, f b.1 * h b
  have hfun : (fun ε : ℝ ↦ psiLinear f (P + ε • h)) =
      fun ε ↦ c / (c - (m + ε * s)) := by
    ext ε
    rw [psiLinear_def]
    congr 2
    rw [linearObservedMean_def, show m = ∑ b : ObservedHistory K, f b.1 * P b from rfl,
      show s = ∑ b : ObservedHistory K, f b.1 * h b from rfl, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change f b.1 * (P b + ε * h b) = _
    ring
  rw [hfun]
  have hd_denom : HasDerivAt (fun ε : ℝ ↦ c - (m + ε * s)) (-s) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ m + ε * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add m
    exact h1.const_sub c
  have hden0 : c - (m + 0 * s) ≠ 0 := by simpa using hden
  have hdiv := (hasDerivAt_const (0 : ℝ) c).div hd_denom hden0
  have hdiv_deriv : deriv (fun ε : ℝ ↦ c / (c - (m + ε * s))) 0 = _ := hdiv.deriv
  rw [hdiv_deriv]
  simp only [zero_mul, add_zero]
  ring

/-- The nonparametric efficient influence function `eifFromGateaux (psiLinear f) P B` coincides with
the closed-form formula `eifLinear f P B` (eq. ``). -/
theorem eifFromGateaux_psiLinear {K : ℕ} (f : CaptureHistory K → ℝ)
    (P : ObservedHistory K → ℝ) (B : ObservedHistory K)
    (hden : f (zeroHistory K) - linearObservedMean f P ≠ 0) :
    eifFromGateaux (psiLinear f) P B = eifLinear f P B := by
  rw [eifFromGateaux_def, lineDeriv_psiLinear f P _ hden, eifLinear_def]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, diracObserved_apply, mul_ite, mul_one, mul_zero]
  simp [linearObservedMean_def]

/-- Under any observed distribution $P$, the efficient influence function `eifLinear f P` has zero
expectation: $\sum_{b \neq 0} D^*_f(P)(b) P(b) = 0$. -/
theorem observedExpectation_eifLinear {K : ℕ} (f : CaptureHistory K → ℝ)
    {P : ObservedHistory K → ℝ} (hP : IsObservedDist P) :
    observedExpectation P (eifLinear f P) = 0 := by
  rw [observedExpectation_def]
  simp_rw [eifLinear_def, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hP.2, mul_one]
  rw [← linearObservedMean_def, sub_self, mul_zero]

/-- Concrete $K = 3$ intended-domain witness satisfying the no-3-way-interaction linear model
(matching the simulation parameters in Section 5.1 of the paper: $\alpha_0 = 0.0725$,
$\alpha_1 = 0.03$, $\alpha_2 = 0.01$, $\alpha_3 = 0.04$, $\alpha_4 = 0.01$, $\alpha_5 = 0.02$,
$\alpha_6 = 0.02$, $\alpha_7 = 0$): `Pstar ∈ M^F_{f_I}` with `fullTarget Pstar = 0.9275`,
`psiLinear (interactionSign 3) (observedDist Pstar) = 0.9275`, and zero-mean EIF. -/
theorem exists_linearModel_witness_three :
    ∃ Pstar : CaptureHistory 3 → ℝ,
      InLinearModel (interactionSign 3) Pstar ∧
      fullTarget Pstar = 371 / 400 ∧
      psiLinear (interactionSign 3) (observedDist Pstar) = 371 / 400 ∧
      observedExpectation (observedDist Pstar)
        (eifLinear (interactionSign 3) (observedDist Pstar)) = 0 := by
  let α : CaptureHistory 3 → ℝ := fun b ↦
    match b 0, b 1, b 2 with
    | false, false, false => 29 / 400
    | true, false, false => 3 / 100
    | false, true, false => 1 / 100
    | false, false, true => 4 / 100
    | true, true, false => 1 / 100
    | true, false, true => 2 / 100
    | false, true, true => 2 / 100
    | true, true, true => 0
  let Pstar := saturatedExpansion α
  have hPstar_eval : ∀ b : CaptureHistory 3,
      Pstar b =
        (match b 0, b 1, b 2 with
        | false, false, false => 29 / 400
        | false, false, true => 45 / 400
        | false, true, false => 33 / 400
        | false, true, true => 57 / 400
        | true, false, false => 41 / 400
        | true, false, true => 65 / 400
        | true, true, false => 49 / 400
        | true, true, true => 81 / 400) := by
    intro b
    have hb_cases : ∀ x : Bool, x = false ∨ x = true := fun x ↦ by cases x <;> simp
    rcases hb_cases (b 0) with h0 | h0 <;>
    rcases hb_cases (b 1) with h1 | h1 <;>
    rcases hb_cases (b 2) with h2 | h2 <;>
    · simp only [Pstar, saturatedExpansion_def, sum_captureHistory_three, Fin.prod_univ_three,
        h0, h1, h2, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hprob : ProbabilityTheory.IsProbDist Pstar := by
    refine ⟨fun b ↦ ?_, ?_⟩
    · rw [hPstar_eval b]
      cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num
    · simp_rw [hPstar_eval]
      rw [sum_captureHistory_three]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have h0_val : Pstar (zeroHistory 3) = 29 / 400 := by
    rw [hPstar_eval]
    simp
  have hfull : IsFullDist Pstar := ⟨hprob, by rw [h0_val]; norm_num, by rw [h0_val]; norm_num⟩
  have hlin : linearConstraint (interactionSign 3) Pstar = 0 := by
    rw [linearConstraint_interactionSign_saturatedExpansion]
    simp [α, allOnesHistory_apply]
  have hM : InLinearModel (interactionSign 3) Pstar := ⟨hfull, hlin⟩
  have htarget : fullTarget Pstar = 371 / 400 := by
    rw [fullTarget_def, h0_val]; norm_num
  refine ⟨Pstar, hM, htarget, ?_, ?_⟩
  · rw [psiLinear_observedDist_eq_fullTarget (interactionSign_ne_zero 3 _) hM, htarget]
  · exact observedExpectation_eifLinear (interactionSign 3) (isObservedDist_observedDist hfull)

end LinearEIF

end Papers.arxiv_2105_05373
