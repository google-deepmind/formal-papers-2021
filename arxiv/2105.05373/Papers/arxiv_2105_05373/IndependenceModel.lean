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
# Pairwise Independence Capture–Recapture Model: Identifiability, EIF, and Source Discrepancies

This module formalizes the pairwise independence capture–recapture model ${\cal M}^F_{\Phi_{II}}$
assuming independence of two distinct samples $B^*(j_1)$ and $B^*(j_2)$ (Sections 2.2, 2.3, 2.5,
5.4, and Appendix A.1–A.2 of `main.tex`):

- The pairwise independence constraint $\Phi_{II, j_1, j_2}(P^*) = P^*(B^*(j_1) = 0, B^*(j_2) = 0)
  - P^*(B^*(j_1) = 0) P^*(B^*(j_2) = 0)$ and full-data model `InIndepModel j₁ j₂ P*`.
- Marginal observed probabilities `obsZeroProb` and `obsZeroPairProb`, the quadratic equation
  coefficients `indepQuadA` and `indepQuadB`, and the target parameter
  `psiIndep j₁ j₂ P = (1 - p₁ - p₂ + p₁₂) / (1 - p₁ - p₂ + p₁ p₂)` (eq. ``,
  Appendix Lemma ``).
- Exact identifiability for arbitrary $K \ge 2$ and distinct $j_1 \neq j_2$, plus characterization
  of $\Psi_{II}(P) \in (0, 1) \iff p_{12} < p_1 p_2$ and the automatic $K = 2$ Lincoln–Petersen
  specialization ($p_{12} = 0$).
- Exact directional derivative (`lineDeriv ℝ`) and efficient influence function `eifIndep` obtained
  by differentiating $\Psi_{II}(P)$ (Appendix Section ``, Lemma ``),
  together with explicit counterexamples documenting the sign and index typos in the displayed EIF
  formulas of Section 2.5 (eq. ``, lines 362–364) and Appendix A.2 (lines 1376,
  1380).

## Main declarations

- `Papers.arxiv_2105_05373.indepConstraint`, `Papers.arxiv_2105_05373.InIndepModel`:
  pairwise independence constraint $\Phi_{II}$ and model ${\cal M}^F_{\Phi_{II}}$.
- `Papers.arxiv_2105_05373.obsZeroProb`, `Papers.arxiv_2105_05373.obsZeroPairProb`,
  `Papers.arxiv_2105_05373.psiIndep`,
  `Papers.arxiv_2105_05373.psiIndep_observedDist_eq_fullTarget`:
  observed marginals, target parameter $\Psi_{II}(P)$, and exact identifiability for any $K \ge 2$.
- `Papers.arxiv_2105_05373.psiIndep_mem_Ioo_iff`,
  `Papers.arxiv_2105_05373.obsZeroPairProb_two_eq_zero`:
  exact interior-range condition $p_{12} < p_1 p_2$ and $K = 2$ specialization.
- `Papers.arxiv_2105_05373.eifIndep`, `Papers.arxiv_2105_05373.lineDeriv_psiIndep`,
  `Papers.arxiv_2105_05373.eifFromGateaux_psiIndep`,
  `Papers.arxiv_2105_05373.observedExpectation_eifIndep`:
  repaired exact efficient influence function and zero-mean property.
- `Papers.arxiv_2105_05373.paperSection2_eifIndep_counterexample`,
  `Papers.arxiv_2105_05373.paperAppendix_dpsi_counterexample`: counterexamples to the typos in
  eq. `` and Appendix A.2 on the paper's own Section 5.4 distribution.
- `Papers.arxiv_2105_05373.exists_indepModel_witness_three`: concrete $K = 3$ witness matching
  the simulation distribution of Section 5.4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.2 (lines 142–148, eq. ``): `indepConstraint`, `InIndepModel`.
- Section 2.3 (lines 227–249, eq. ``) and Appendix A.1 (lines 1319–1356, Lemma
  ``): `indepQuadA`, `indepQuadB`, `indepConstraint_reconstructFullDist`,
  `psiIndep`, `psiIndep_observedDist_eq_fullTarget`, `psiIndep_mem_Ioo_iff`.
- Section 2.5 (lines 353–366, eq. ``) and Appendix A.2 (lines 1358–1395,
  Lemma ``): `eifIndep`, `lineDeriv_psiIndep`, `eifFromGateaux_psiIndep`,
  `observedExpectation_eifIndep`.

## Formalization Notes

1. In Section 2.5 (lines 362–364) and Discussion Summary Table 2 (lines 1260–1262), the displayed
   coefficients $C_2(P), C_3(P), C_4(P)$ have several sign and algebraic errors compared to the
   true partial derivatives of $\Psi_{II}(P)$ (e.g. $-P(B(1)=0)P(B(2)=0)$ in the denominator
   instead of $+P(B(1)=0)P(B(2)=0)$, and $-1/(\dots)$ instead of $+1/(\dots)$ for $C_4$).
2. In Appendix A.2 (line 1376), $\partial\psi/\partial P(B(1)=0)$ writes $P(B(1)=0)$ instead of
   $P(B(2)=0)$ in the second factor (which is then corrected in line 1388 when plugged in).
3. In Appendix A.1 (line 1341), the intermediate quadratic drops the cross term $+a^* b^*$,
   though line 1347 restores $+ab \psi^2$ correctly.
Counterexamples on the paper's Section 5.4 distribution are proved in
`paperSection2_eifIndep_counterexample` and `paperAppendix_dpsi_counterexample`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators
open Finset

section PairwiseIndependenceModel

/-- Full-data marginal probability $P^*(B^*(j) = 0)$. -/
def fullZeroProb {K : ℕ} (j : Fin K) (Pstar : CaptureHistory K → ℝ) : ℝ :=
  ∑ b : CaptureHistory K, if b j = false then Pstar b else 0

/-- Definitional unfolding of `fullZeroProb`. -/
lemma fullZeroProb_def {K : ℕ} (j : Fin K) (Pstar : CaptureHistory K → ℝ) :
    fullZeroProb j Pstar = ∑ b : CaptureHistory K, if b j = false then Pstar b else 0 := by rfl

/-- Full-data joint zero probability $P^*(B^*(j_1) = 0, B^*(j_2) = 0)$. -/
def fullZeroPairProb {K : ℕ} (j₁ j₂ : Fin K) (Pstar : CaptureHistory K → ℝ) : ℝ :=
  ∑ b : CaptureHistory K, if b j₁ = false ∧ b j₂ = false then Pstar b else 0

/-- Definitional unfolding of `fullZeroPairProb`. -/
lemma fullZeroPairProb_def {K : ℕ} (j₁ j₂ : Fin K) (Pstar : CaptureHistory K → ℝ) :
    fullZeroPairProb j₁ j₂ Pstar =
      ∑ b : CaptureHistory K, if b j₁ = false ∧ b j₂ = false then Pstar b else 0 := by rfl

/-- Pairwise independence constraint $\Phi_{II, j_1, j_2}(P^*) =
P^*(B^*(j_1) = 0, B^*(j_2) = 0) - P^*(B^*(j_1) = 0) P^*(B^*(j_2) = 0)$ (eq. ``). -/
def indepConstraint {K : ℕ} (j₁ j₂ : Fin K) (Pstar : CaptureHistory K → ℝ) : ℝ :=
  fullZeroPairProb j₁ j₂ Pstar - fullZeroProb j₁ Pstar * fullZeroProb j₂ Pstar

/-- Definitional unfolding of `indepConstraint`. -/
lemma indepConstraint_def {K : ℕ} (j₁ j₂ : Fin K) (Pstar : CaptureHistory K → ℝ) :
    indepConstraint j₁ j₂ Pstar =
      fullZeroPairProb j₁ j₂ Pstar - fullZeroProb j₁ Pstar * fullZeroProb j₂ Pstar := by rfl

/-- Membership in the full-data pairwise independence model ${\cal M}^F_{\Phi_{II}}$ for samples
$j_1, j_2$. -/
def InIndepModel {K : ℕ} (j₁ j₂ : Fin K) (Pstar : CaptureHistory K → ℝ) : Prop :=
  IsFullDist Pstar ∧ indepConstraint j₁ j₂ Pstar = 0

/-- Definitional unfolding of `InIndepModel`. -/
lemma inIndepModel_def {K : ℕ} (j₁ j₂ : Fin K) (Pstar : CaptureHistory K → ℝ) :
    InIndepModel j₁ j₂ Pstar = (IsFullDist Pstar ∧ indepConstraint j₁ j₂ Pstar = 0) := by rfl

/-- Characterization of `InIndepModel`. -/
@[simp, grind =]
theorem inIndepModel_iff {K : ℕ} {j₁ j₂ : Fin K} {Pstar : CaptureHistory K → ℝ} :
    InIndepModel j₁ j₂ Pstar ↔ IsFullDist Pstar ∧ indepConstraint j₁ j₂ Pstar = 0 :=
  by exact Iff.rfl

/-- Observed-data marginal probability $P(B(j) = 0)$. -/
def obsZeroProb {K : ℕ} (j : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  ∑ b : ObservedHistory K, if b.1 j = false then P b else 0

/-- Definitional unfolding of `obsZeroProb`. -/
lemma obsZeroProb_def {K : ℕ} (j : Fin K) (P : ObservedHistory K → ℝ) :
    obsZeroProb j P = ∑ b : ObservedHistory K, if b.1 j = false then P b else 0 := by rfl

/-- Observed-data joint zero probability $P(B(j_1) = 0, B(j_2) = 0)$. -/
def obsZeroPairProb {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  ∑ b : ObservedHistory K, if b.1 j₁ = false ∧ b.1 j₂ = false then P b else 0

/-- Definitional unfolding of `obsZeroPairProb`. -/
lemma obsZeroPairProb_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    obsZeroPairProb j₁ j₂ P =
      ∑ b : ObservedHistory K, if b.1 j₁ = false ∧ b.1 j₂ = false then P b else 0 := by rfl

/-- Under `reconstructFullDist P ψ`, $P^*(B^*(j) = 0) = (1 - \psi) + \psi P(B(j) = 0)$. -/
theorem fullZeroProb_reconstructFullDist {K : ℕ} (j : Fin K) (P : ObservedHistory K → ℝ)
    (ψ : ℝ) :
    fullZeroProb j (reconstructFullDist P ψ) = 1 - ψ + ψ * obsZeroProb j P := by
  rw [fullZeroProb_def, sum_captureHistory_eq_zero_add_observed, obsZeroProb_def, Finset.mul_sum]
  simp only [zeroHistory_apply, ite_true, reconstructFullDist_zero]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : b.1 j = false <;> simp [h]

/-- Under `reconstructFullDist P ψ`, $P^*(B^*(j_1) = 0, B^*(j_2) = 0) =
(1 - \psi) + \psi P(B(j_1) = 0, B(j_2) = 0)$. -/
theorem fullZeroPairProb_reconstructFullDist {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ)
    (ψ : ℝ) :
    fullZeroPairProb j₁ j₂ (reconstructFullDist P ψ) = 1 - ψ + ψ * obsZeroPairProb j₁ j₂ P := by
  rw [fullZeroPairProb_def, sum_captureHistory_eq_zero_add_observed, obsZeroPairProb_def,
    Finset.mul_sum]
  simp only [zeroHistory_apply, and_self, ite_true, reconstructFullDist_zero]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : b.1 j₁ = false ∧ b.1 j₂ = false <;> simp [h]

/-- Leading quadratic coefficient $a_{II}(P) = - (1 - P(B(j_1)=0))(1 - P(B(j_2)=0))$
(matching Section 2.3 lines 233–235 up to sign: note
$a_{II}(P) = -p_1 p_2 + p_1 + p_2 - 1 = -(1 - p_1)(1 - p_2)$). -/
def indepQuadA {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  -(1 - obsZeroProb j₁ P) * (1 - obsZeroProb j₂ P)

/-- Definitional unfolding of `indepQuadA`. -/
lemma indepQuadA_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    indepQuadA j₁ j₂ P = -(1 - obsZeroProb j₁ P) * (1 - obsZeroProb j₂ P) := by rfl

/-- Linear quadratic coefficient $b_{II}(P) = 1 - P(B(j_1)=0) - P(B(j_2)=0) + P(B(j_1)=B(j_2)=0)$
(matching Section 2.3 lines 236–237). -/
def indepQuadB {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroPairProb j₁ j₂ P

/-- Definitional unfolding of `indepQuadB`. -/
lemma indepQuadB_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    indepQuadB j₁ j₂ P =
      1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroPairProb j₁ j₂ P := by rfl

/-- Exact quadratic identity for the pairwise independence constraint:
$\Phi_{II}(P^*_{P,\psi}) = a_{II}(P) \psi^2 + b_{II}(P) \psi$ (Section 2.3, line 230;
Appendix Lemma ``, eq. ``). -/
theorem indepConstraint_reconstructFullDist {K : ℕ} (j₁ j₂ : Fin K)
    (P : ObservedHistory K → ℝ) (ψ : ℝ) :
    indepConstraint j₁ j₂ (reconstructFullDist P ψ) =
      indepQuadA j₁ j₂ P * ψ ^ 2 + indepQuadB j₁ j₂ P * ψ := by
  rw [indepConstraint_def, fullZeroPairProb_reconstructFullDist, fullZeroProb_reconstructFullDist,
    fullZeroProb_reconstructFullDist, indepQuadA_def, indepQuadB_def]
  ring

/-- The denominator of $\Psi_{II}(P)$:
$1 - P(B(j_1) = 0) - P(B(j_2) = 0) + P(B(j_1) = 0) P(B(j_2) = 0) =
(1 - P(B(j_1) = 0))(1 - P(B(j_2) = 0))$. -/
def indepDenom {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroProb j₁ P * obsZeroProb j₂ P

/-- Definitional unfolding of `indepDenom`. -/
lemma indepDenom_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    indepDenom j₁ j₂ P =
      1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroProb j₁ P * obsZeroProb j₂ P := by rfl

/-- Factorization of `indepDenom`: it equals $(1 - P(B(j_1)=0))(1 - P(B(j_2)=0)) = -a_{II}(P)$. -/
theorem indepDenom_eq_mul {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    indepDenom j₁ j₂ P = (1 - obsZeroProb j₁ P) * (1 - obsZeroProb j₂ P) := by
  rw [indepDenom_def]; ring

/-- Relation `indepQuadA = -indepDenom`. -/
theorem indepQuadA_eq_neg_indepDenom {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    indepQuadA j₁ j₂ P = -indepDenom j₁ j₂ P := by
  rw [indepQuadA_def, indepDenom_eq_mul]; ring

/-- The pairwise independence target parameter (eq. ``, Appendix Lemma
``):
$\Psi_{II}(P) = \frac{1 - P(B(j_1) = 0) - P(B(j_2) = 0) + P(B(j_1) = 0, B(j_2) = 0)}
{1 - P(B(j_1) = 0) - P(B(j_2) = 0) + P(B(j_1) = 0) P(B(j_2) = 0)}$. -/
noncomputable def psiIndep {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  indepQuadB j₁ j₂ P / indepDenom j₁ j₂ P

/-- Definitional unfolding of `psiIndep`. -/
lemma psiIndep_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    psiIndep j₁ j₂ P =
      (1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroPairProb j₁ j₂ P) /
        (1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroProb j₁ P * obsZeroProb j₂ P) := by rfl

/-- **Identifiability under pairwise independence** (Section 2.3 eq. ``,
Appendix Lemma ``): for any $P^* \in {\cal M}^F_{\Phi_{II}}$ with
$P_{P^*}(B(j_1) = 0) < 1$ and $P_{P^*}(B(j_2) = 0) < 1$ (equivalently each sample $j_1, j_2$ has
positive capture probability), $\Psi_{II}(P_{P^*}) = \Psi^F(P^*)$. -/
theorem psiIndep_observedDist_eq_fullTarget {K : ℕ} {j₁ j₂ : Fin K}
    {Pstar : CaptureHistory K → ℝ} (hM : InIndepModel j₁ j₂ Pstar)
    (h1 : obsZeroProb j₁ (observedDist Pstar) < 1)
    (h2 : obsZeroProb j₂ (observedDist Pstar) < 1) :
    psiIndep j₁ j₂ (observedDist Pstar) = fullTarget Pstar := by
  have hrec := reconstructFullDist_observedDist hM.1
  have hquad := indepConstraint_reconstructFullDist j₁ j₂ (observedDist Pstar) (fullTarget Pstar)
  rw [hrec, hM.2] at hquad
  have hpsi_ne : fullTarget Pstar ≠ 0 := (fullTarget_pos hM.1).ne'
  have hlin : indepQuadA j₁ j₂ (observedDist Pstar) * fullTarget Pstar +
      indepQuadB j₁ j₂ (observedDist Pstar) = 0 := by
    have hfac : fullTarget Pstar *
        (indepQuadA j₁ j₂ (observedDist Pstar) * fullTarget Pstar +
          indepQuadB j₁ j₂ (observedDist Pstar)) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hpsi_ne
  have hden_pos : 0 < indepDenom j₁ j₂ (observedDist Pstar) := by
    rw [indepDenom_eq_mul]
    exact mul_pos (by linarith) (by linarith)
  rw [indepQuadA_eq_neg_indepDenom] at hlin
  rw [psiIndep, div_eq_iff hden_pos.ne']
  linarith

/-- Under any observed distribution $P$ with $P(B(j_1)=0) < 1$ and $P(B(j_2)=0) < 1$:
- $\Psi_{II}(P) < 1$ holds if and only if $P(B(j_1) = B(j_2) = 0) < P(B(j_1) = 0) P(B(j_2) = 0)$;
- $\Psi_{II}(P) > 0$ holds if and only if $P(B(j_1) = 1, B(j_2) = 1) > 0$ (equivalently
  $1 - p_1 - p_2 + p_{12} > 0$). -/
theorem psiIndep_mem_Ioo_iff {K : ℕ} {j₁ j₂ : Fin K} {P : ObservedHistory K → ℝ}
    (h1 : obsZeroProb j₁ P < 1) (h2 : obsZeroProb j₂ P < 1) :
    psiIndep j₁ j₂ P ∈ Set.Ioo 0 1 ↔
      0 < 1 - obsZeroProb j₁ P - obsZeroProb j₂ P + obsZeroPairProb j₁ j₂ P ∧
      obsZeroPairProb j₁ j₂ P < obsZeroProb j₁ P * obsZeroProb j₂ P := by
  have hden_pos : 0 < indepDenom j₁ j₂ P := by
    rw [indepDenom_eq_mul]
    exact mul_pos (by linarith) (by linarith)
  rw [Set.mem_Ioo, psiIndep, div_pos_iff_of_pos_right hden_pos, div_lt_one hden_pos,
    indepQuadB_def, indepDenom_def]
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨ha, by linarith⟩
  · rintro ⟨ha, hb⟩; exact ⟨ha, by linarith⟩

/-- Inclusion-exclusion identity on `ObservedHistory K`:
$1 - P(B(j_1) = 0) - P(B(j_2) = 0) + P(B(j_1) = 0, B(j_2) = 0) = P(B(j_1) = 1, B(j_2) = 1)$
for any observed distribution $P$. -/
theorem indepQuadB_eq_obsOnePairProb {K : ℕ} (j₁ j₂ : Fin K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) :
    indepQuadB j₁ j₂ P =
      ∑ b : ObservedHistory K, if b.1 j₁ = true ∧ b.1 j₂ = true then P b else 0 := by
  rw [indepQuadB_def, obsZeroProb_def, obsZeroProb_def, obsZeroPairProb_def, ← hP.2]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases h1 : b.1 j₁ <;> cases h2 : b.1 j₂ <;> simp

/-- For $K = 2$ samples (Lincoln–Petersen setting), the joint zero observed probability
$P(B(0) = 0, B(1) = 0)$ is identically $0$ because $(0, 0)$ is not in `ObservedHistory 2`. -/
theorem obsZeroPairProb_two_eq_zero (P : ObservedHistory 2 → ℝ) :
    obsZeroPairProb (0 : Fin 2) (1 : Fin 2) P = 0 := by
  rw [obsZeroPairProb_def]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨h0, h1⟩
  exfalso
  apply b.2
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- Exact inverse reconstruction for pairwise independence: if $P$ is an observed distribution with
$p_1 < 1$, $p_2 < 1$, $1 - p_1 - p_2 + p_{12} > 0$, and $p_{12} < p_1 p_2$, then
`reconstructFullDist P (psiIndep j₁ j₂ P)` belongs to `InIndepModel j₁ j₂`. -/
theorem inIndepModel_reconstructFullDist {K : ℕ} {j₁ j₂ : Fin K} {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (h1 : obsZeroProb j₁ P < 1) (h2 : obsZeroProb j₂ P < 1)
    (hpos : 0 < indepQuadB j₁ j₂ P)
    (hpair : obsZeroPairProb j₁ j₂ P < obsZeroProb j₁ P * obsZeroProb j₂ P) :
    InIndepModel j₁ j₂ (reconstructFullDist P (psiIndep j₁ j₂ P)) := by
  have hmem := (psiIndep_mem_Ioo_iff h1 h2).mpr ⟨hpos, hpair⟩
  have hfull := isFullDist_reconstructFullDist hP hmem.1 hmem.2
  have hden_pos : 0 < indepDenom j₁ j₂ P := by
    rw [indepDenom_eq_mul]; exact mul_pos (by linarith) (by linarith)
  refine ⟨hfull, ?_⟩
  rw [indepConstraint_reconstructFullDist, indepQuadA_eq_neg_indepDenom, psiIndep]
  field_simp [hden_pos.ne']
  ring

end PairwiseIndependenceModel

section PairwiseIndependenceEIF

/-- Exact partial derivative $\frac{\partial \Psi_{II}}{\partial p_1}(P)$ with respect to
$p_1 = P(B(j_1) = 0)$, equal to $\frac{(1 - p_2)(p_{12} - p_2)}{((1 - p_1)(1 - p_2))^2}$. -/
noncomputable def dPsiIndepDp1 {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  (1 - obsZeroProb j₂ P) * (obsZeroPairProb j₁ j₂ P - obsZeroProb j₂ P) /
    indepDenom j₁ j₂ P ^ 2

/-- Definitional unfolding of `dPsiIndepDp1`. -/
lemma dPsiIndepDp1_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    dPsiIndepDp1 j₁ j₂ P =
      (1 - obsZeroProb j₂ P) * (obsZeroPairProb j₁ j₂ P - obsZeroProb j₂ P) /
        indepDenom j₁ j₂ P ^ 2 := by rfl

/-- Exact partial derivative $\frac{\partial \Psi_{II}}{\partial p_2}(P)$ with respect to
$p_2 = P(B(j_2) = 0)$, equal to $\frac{(1 - p_1)(p_{12} - p_1)}{((1 - p_1)(1 - p_2))^2}$. -/
noncomputable def dPsiIndepDp2 {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  (1 - obsZeroProb j₁ P) * (obsZeroPairProb j₁ j₂ P - obsZeroProb j₁ P) /
    indepDenom j₁ j₂ P ^ 2

/-- Definitional unfolding of `dPsiIndepDp2`. -/
lemma dPsiIndepDp2_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    dPsiIndepDp2 j₁ j₂ P =
      (1 - obsZeroProb j₁ P) * (obsZeroPairProb j₁ j₂ P - obsZeroProb j₁ P) /
        indepDenom j₁ j₂ P ^ 2 := by rfl

/-- Exact partial derivative $\frac{\partial \Psi_{II}}{\partial p_{12}}(P)$ with respect to
$p_{12} = P(B(j_1) = 0, B(j_2) = 0)$, equal to $\frac{1}{(1 - p_1)(1 - p_2)}$. -/
noncomputable def dPsiIndepDp12 {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  1 / indepDenom j₁ j₂ P

/-- Definitional unfolding of `dPsiIndepDp12`. -/
lemma dPsiIndepDp12_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) :
    dPsiIndepDp12 j₁ j₂ P = 1 / indepDenom j₁ j₂ P := by rfl

/-- The exact efficient influence function $D^*_{\Phi_{II}}(P)(B)$ of $\Psi_{II}$ (Appendix A.2
lines 1387–1394, repairing the typos in Section 2.5 eq. `` and line 1376). -/
noncomputable def eifIndep {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) : ℝ :=
  dPsiIndepDp1 j₁ j₂ P * ((if B.1 j₁ = false then 1 else 0) - obsZeroProb j₁ P) +
  dPsiIndepDp2 j₁ j₂ P * ((if B.1 j₂ = false then 1 else 0) - obsZeroProb j₂ P) +
  dPsiIndepDp12 j₁ j₂ P *
    ((if B.1 j₁ = false ∧ B.1 j₂ = false then 1 else 0) - obsZeroPairProb j₁ j₂ P)

/-- Definitional unfolding of `eifIndep`. -/
lemma eifIndep_def {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ) (B : ObservedHistory K) :
    eifIndep j₁ j₂ P B =
      dPsiIndepDp1 j₁ j₂ P * ((if B.1 j₁ = false then 1 else 0) - obsZeroProb j₁ P) +
      dPsiIndepDp2 j₁ j₂ P * ((if B.1 j₂ = false then 1 else 0) - obsZeroProb j₂ P) +
      dPsiIndepDp12 j₁ j₂ P *
        ((if B.1 j₁ = false ∧ B.1 j₂ = false then 1 else 0) - obsZeroPairProb j₁ j₂ P) := by rfl

/-- Exact directional derivative of $\Psi_{II}$ at $P$ in direction $h$ whenever
`indepDenom ≠ 0`. -/
theorem lineDeriv_psiIndep {K : ℕ} (j₁ j₂ : Fin K) (P h : ObservedHistory K → ℝ)
    (hden : indepDenom j₁ j₂ P ≠ 0) :
    lineDeriv ℝ (psiIndep j₁ j₂) P h =
      dPsiIndepDp1 j₁ j₂ P * obsZeroProb j₁ h +
      dPsiIndepDp2 j₁ j₂ P * obsZeroProb j₂ h +
      dPsiIndepDp12 j₁ j₂ P * obsZeroPairProb j₁ j₂ h := by
  rw [lineDeriv]
  set p1 := obsZeroProb j₁ P
  set p2 := obsZeroProb j₂ P
  set p12 := obsZeroPairProb j₁ j₂ P
  set h1 := obsZeroProb j₁ h
  set h2 := obsZeroProb j₂ h
  set h12 := obsZeroPairProb j₁ j₂ h
  have hp1 : ∀ ε : ℝ, obsZeroProb j₁ (P + ε • h) = p1 + ε * h1 := fun ε ↦ by
    simp only [p1, h1, obsZeroProb_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (if b.1 j₁ = false then P b + ε * h b else 0) = _
    by_cases hb : b.1 j₁ = false <;> simp [hb]
  have hp2 : ∀ ε : ℝ, obsZeroProb j₂ (P + ε • h) = p2 + ε * h2 := fun ε ↦ by
    simp only [p2, h2, obsZeroProb_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (if b.1 j₂ = false then P b + ε * h b else 0) = _
    by_cases hb : b.1 j₂ = false <;> simp [hb]
  have hp12 : ∀ ε : ℝ, obsZeroPairProb j₁ j₂ (P + ε • h) = p12 + ε * h12 := fun ε ↦ by
    simp only [p12, h12, obsZeroPairProb_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (if b.1 j₁ = false ∧ b.1 j₂ = false then P b + ε * h b else 0) = _
    by_cases hb : b.1 j₁ = false ∧ b.1 j₂ = false <;> simp [hb]
  have hfun : (fun ε : ℝ ↦ psiIndep j₁ j₂ (P + ε • h)) =
      fun ε ↦ (1 - (p1 + ε * h1) - (p2 + ε * h2) + (p12 + ε * h12)) /
        (1 - (p1 + ε * h1) - (p2 + ε * h2) + (p1 + ε * h1) * (p2 + ε * h2)) := by
    ext ε
    rw [psiIndep_def, hp1, hp2, hp12]
  rw [hfun]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ p1 + ε * h1) h1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h1).const_add p1
  have hd2 : HasDerivAt (fun ε : ℝ ↦ p2 + ε * h2) h2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h2).const_add p2
  have hd12 : HasDerivAt (fun ε : ℝ ↦ p12 + ε * h12) h12 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h12).const_add p12
  have hd_num : HasDerivAt
      (fun ε : ℝ ↦ 1 - (p1 + ε * h1) - (p2 + ε * h2) + (p12 + ε * h12))
      (0 - h1 - h2 + h12) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd1).sub hd2).add hd12
  have hd_prod : HasDerivAt (fun ε : ℝ ↦ (p1 + ε * h1) * (p2 + ε * h2))
      (h1 * (p2 + 0 * h2) + (p1 + 0 * h1) * h2) 0 := hd1.mul hd2
  have hd_den : HasDerivAt
      (fun ε : ℝ ↦ 1 - (p1 + ε * h1) - (p2 + ε * h2) + (p1 + ε * h1) * (p2 + ε * h2))
      (0 - h1 - h2 + (h1 * (p2 + 0 * h2) + (p1 + 0 * h1) * h2)) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd1).sub hd2).add hd_prod
  have hden0 : 1 - (p1 + 0 * h1) - (p2 + 0 * h2) + (p1 + 0 * h1) * (p2 + 0 * h2) ≠ 0 := by
    simpa [indepDenom_def, p1, p2] using hden
  have hdiv := hd_num.div hd_den hden0
  have hdiv_deriv :
      deriv (fun ε : ℝ ↦ (1 - (p1 + ε * h1) - (p2 + ε * h2) + (p12 + ε * h12)) /
        (1 - (p1 + ε * h1) - (p2 + ε * h2) + (p1 + ε * h1) * (p2 + ε * h2))) 0 = _ :=
    hdiv.deriv
  rw [hdiv_deriv, dPsiIndepDp1_def, dPsiIndepDp2_def, dPsiIndepDp12_def, indepDenom_def]
  change ((0 - h1 - h2 + h12) *
        (1 - (p1 + 0 * h1) - (p2 + 0 * h2) + (p1 + 0 * h1) * (p2 + 0 * h2)) -
      (1 - (p1 + 0 * h1) - (p2 + 0 * h2) + (p12 + 0 * h12)) *
        (0 - h1 - h2 + (h1 * (p2 + 0 * h2) + (p1 + 0 * h1) * h2))) /
      (1 - (p1 + 0 * h1) - (p2 + 0 * h2) + (p1 + 0 * h1) * (p2 + 0 * h2)) ^ 2 =
    (1 - p2) * (p12 - p2) / (1 - p1 - p2 + p1 * p2) ^ 2 * h1 +
    (1 - p1) * (p12 - p1) / (1 - p1 - p2 + p1 * p2) ^ 2 * h2 +
    1 / (1 - p1 - p2 + p1 * p2) * h12
  simp only [zero_mul, add_zero]
  have hden' : 1 - p1 - p2 + p1 * p2 ≠ 0 := by simpa [indepDenom_def, p1, p2] using hden
  field_simp [hden']
  ring

/-- The nonparametric efficient influence function `eifFromGateaux (psiIndep j₁ j₂) P B` equals
`eifIndep j₁ j₂ P B` (Appendix A.2 Lemma ``). -/
theorem eifFromGateaux_psiIndep {K : ℕ} (j₁ j₂ : Fin K) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) (hden : indepDenom j₁ j₂ P ≠ 0) :
    eifFromGateaux (psiIndep j₁ j₂) P B = eifIndep j₁ j₂ P B := by
  rw [eifFromGateaux_def, lineDeriv_psiIndep j₁ j₂ P _ hden, eifIndep_def]
  have h1 : obsZeroProb j₁ (fun b ↦ diracObserved B b - P b) =
      (if B.1 j₁ = false then 1 else 0) - obsZeroProb j₁ P := by
    rw [obsZeroProb_def, obsZeroProb_def]
    have hsplit :
        (∑ b : ObservedHistory K, if b.1 j₁ = false then diracObserved B b - P b else 0) =
        (∑ b : ObservedHistory K, if b = B then (if B.1 j₁ = false then (1 : ℝ) else 0) else 0) -
        ∑ b : ObservedHistory K, if b.1 j₁ = false then P b else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hB : b = B
      · subst hB; by_cases h0 : b.1 j₁ = false <;> simp [diracObserved_apply, h0]
      · by_cases h0 : b.1 j₁ = false <;> simp [diracObserved_apply, hB, h0]
    rw [hsplit]
    simp
  have h2 : obsZeroProb j₂ (fun b ↦ diracObserved B b - P b) =
      (if B.1 j₂ = false then 1 else 0) - obsZeroProb j₂ P := by
    rw [obsZeroProb_def, obsZeroProb_def]
    have hsplit :
        (∑ b : ObservedHistory K, if b.1 j₂ = false then diracObserved B b - P b else 0) =
        (∑ b : ObservedHistory K, if b = B then (if B.1 j₂ = false then (1 : ℝ) else 0) else 0) -
        ∑ b : ObservedHistory K, if b.1 j₂ = false then P b else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hB : b = B
      · subst hB; by_cases h0 : b.1 j₂ = false <;> simp [diracObserved_apply, h0]
      · by_cases h0 : b.1 j₂ = false <;> simp [diracObserved_apply, hB, h0]
    rw [hsplit]
    simp
  have h12 : obsZeroPairProb j₁ j₂ (fun b ↦ diracObserved B b - P b) =
      (if B.1 j₁ = false ∧ B.1 j₂ = false then 1 else 0) - obsZeroPairProb j₁ j₂ P := by
    rw [obsZeroPairProb_def, obsZeroPairProb_def]
    have hsplit :
        (∑ b : ObservedHistory K,
          if b.1 j₁ = false ∧ b.1 j₂ = false then diracObserved B b - P b else 0) =
        (∑ b : ObservedHistory K,
          if b = B then (if B.1 j₁ = false ∧ B.1 j₂ = false then (1 : ℝ) else 0) else 0) -
        ∑ b : ObservedHistory K, if b.1 j₁ = false ∧ b.1 j₂ = false then P b else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hB : b = B
      · subst hB
        by_cases h0 : b.1 j₁ = false ∧ b.1 j₂ = false <;> simp [diracObserved_apply, h0]
      · by_cases h0 : b.1 j₁ = false ∧ b.1 j₂ = false <;> simp [diracObserved_apply, hB, h0]
    rw [hsplit]
    simp
  rw [h1, h2, h12]

/-- Under any observed distribution $P$, `eifIndep j₁ j₂ P` has expectation zero. -/
theorem observedExpectation_eifIndep {K : ℕ} (j₁ j₂ : Fin K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) :
    observedExpectation P (eifIndep j₁ j₂ P) = 0 := by
  rw [observedExpectation_def]
  simp_rw [eifIndep_def, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2, mul_one]
  have s1 : (∑ b : ObservedHistory K, (if b.1 j₁ = false then (1 : ℝ) else 0) * P b) =
      obsZeroProb j₁ P := by
    rw [obsZeroProb_def]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  have s2 : (∑ b : ObservedHistory K, (if b.1 j₂ = false then (1 : ℝ) else 0) * P b) =
      obsZeroProb j₂ P := by
    rw [obsZeroProb_def]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  have s12 :
      (∑ b : ObservedHistory K, (if b.1 j₁ = false ∧ b.1 j₂ = false then (1 : ℝ) else 0) * P b) =
      obsZeroPairProb j₁ j₂ P := by
    rw [obsZeroPairProb_def]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [s1, s2, s12]
  ring

end PairwiseIndependenceEIF

section WitnessesAndErrata

/-- The paper's exact Section 5.4 simulation distribution for $K = 3$ samples ($P^*(B_1=1)=0.1$,
$P^*(B_2=1 \mid B_1)=0.2$, $P^*(B_3=1 \mid B_1=1)=0.25$, $P^*(B_3=1 \mid B_1=0)=0.3$, with $B_2$
and $B_3$ conditionally independent given $B_1$). -/
noncomputable def indepSimFullDist : CaptureHistory 3 → ℝ := fun b ↦
  let p1 : ℝ := if b 0 = true then 1 / 10 else 9 / 10
  let p2 : ℝ := if b 1 = true then 2 / 10 else 8 / 10
  let p3 : ℝ :=
    if b 0 = true then (if b 2 = true then 1 / 4 else 3 / 4)
    else (if b 2 = true then 3 / 10 else 7 / 10)
  p1 * p2 * p3

private lemma indepSimFullDist_fullZeroProb_zero :
    fullZeroProb (0 : Fin 3) indepSimFullDist = 9 / 10 := by
  rw [fullZeroProb_def, sum_captureHistory_three]
  simp [indepSimFullDist]
  norm_num

private lemma indepSimFullDist_fullZeroProb_one :
    fullZeroProb (1 : Fin 3) indepSimFullDist = 4 / 5 := by
  rw [fullZeroProb_def, sum_captureHistory_three]
  simp [indepSimFullDist]
  norm_num

private lemma indepSimFullDist_fullZeroPairProb :
    fullZeroPairProb (0 : Fin 3) (1 : Fin 3) indepSimFullDist = 18 / 25 := by
  rw [fullZeroPairProb_def, sum_captureHistory_three]
  simp [indepSimFullDist]
  norm_num

/-- Non-degenerate intended-domain witness matching Section 5.4 of the paper:
`indepSimFullDist` lies in `InIndepModel 0 1`, satisfies `fullTarget = 62/125 = 0.496`,
`psiIndep 0 1 (observedDist indepSimFullDist) = 62/125`, and has strictly interior marginals. -/
theorem exists_indepModel_witness_three :
    InIndepModel (0 : Fin 3) (1 : Fin 3) indepSimFullDist ∧
    fullTarget indepSimFullDist = 62 / 125 ∧
    psiIndep (0 : Fin 3) (1 : Fin 3) (observedDist indepSimFullDist) = 62 / 125 ∧
    observedExpectation (observedDist indepSimFullDist)
      (eifIndep (0 : Fin 3) (1 : Fin 3) (observedDist indepSimFullDist)) = 0 := by
  have hprob : ProbabilityTheory.IsProbDist indepSimFullDist := by
    refine ⟨fun b ↦ ?_, ?_⟩
    · dsimp only [indepSimFullDist]
      cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num
    · rw [sum_captureHistory_three]
      simp [indepSimFullDist]
      norm_num
  have h0_val : indepSimFullDist (zeroHistory 3) = 63 / 125 := by
    simp [indepSimFullDist]; norm_num
  have hfull : IsFullDist indepSimFullDist :=
    ⟨hprob, by rw [h0_val]; norm_num, by rw [h0_val]; norm_num⟩
  have hind : indepConstraint (0 : Fin 3) (1 : Fin 3) indepSimFullDist = 0 := by
    rw [indepConstraint_def, indepSimFullDist_fullZeroPairProb,
      indepSimFullDist_fullZeroProb_zero, indepSimFullDist_fullZeroProb_one]
    norm_num
  have hM : InIndepModel (0 : Fin 3) (1 : Fin 3) indepSimFullDist := ⟨hfull, hind⟩
  have htarget : fullTarget indepSimFullDist = 62 / 125 := by
    rw [fullTarget_def, h0_val]; norm_num
  have h1 : obsZeroProb (0 : Fin 3) (observedDist indepSimFullDist) < 1 := by
    have hrec := fullZeroProb_reconstructFullDist (0 : Fin 3)
      (observedDist indepSimFullDist) (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroProb_zero] at hrec
    linarith
  have h2 : obsZeroProb (1 : Fin 3) (observedDist indepSimFullDist) < 1 := by
    have hrec := fullZeroProb_reconstructFullDist (1 : Fin 3)
      (observedDist indepSimFullDist) (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroProb_one] at hrec
    linarith
  refine ⟨hM, htarget, ?_, ?_⟩
  · rw [psiIndep_observedDist_eq_fullTarget hM h1 h2, htarget]
  · exact observedExpectation_eifIndep 0 1 (isObservedDist_observedDist hfull)

/-- Counterexample on the paper's own Section 5.4 distribution showing that the Section 2.5
displayed coefficient $C_4^{\mathrm{paper}}(P) = -1 / (1 - p_1 - p_2 - p_1 p_2)$ (lines 364, 1262)
does not equal the true partial derivative $\frac{\partial \Psi_{II}}{\partial p_{12}}(P) =
1 / (1 - p_1 - p_2 + p_1 p_2)$. -/
theorem paperSection2_eifIndep_counterexample :
    -(1 / (1 - obsZeroProb (0 : Fin 3) (observedDist indepSimFullDist) -
        obsZeroProb (1 : Fin 3) (observedDist indepSimFullDist) -
        obsZeroProb (0 : Fin 3) (observedDist indepSimFullDist) *
          obsZeroProb (1 : Fin 3) (observedDist indepSimFullDist))) ≠
      dPsiIndepDp12 (0 : Fin 3) (1 : Fin 3) (observedDist indepSimFullDist) := by
  set P := observedDist indepSimFullDist
  have hfull := exists_indepModel_witness_three.1.1
  have htarget := exists_indepModel_witness_three.2.1
  have hp1 : obsZeroProb (0 : Fin 3) P = 99 / 124 := by
    have hrec := fullZeroProb_reconstructFullDist (0 : Fin 3) P (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroProb_zero] at hrec
    linarith
  have hp2 : obsZeroProb (1 : Fin 3) P = 74 / 124 := by
    have hrec := fullZeroProb_reconstructFullDist (1 : Fin 3) P (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroProb_one] at hrec
    linarith
  rw [dPsiIndepDp12_def, indepDenom_def]
  rw [hp1, hp2]
  norm_num

/-- Counterexample on the paper's Section 5.4 distribution showing that the Appendix A.2 displayed
derivative formula (line 1376) $\frac{(1 - p_2)(p_{12} - p_1)}{(1 - p_1 - p_2 + p_1 p_2)^2}$
disagrees with the true partial derivative $\frac{\partial \Psi_{II}}{\partial p_1}(P) =
\frac{(1 - p_2)(p_{12} - p_2)}{(1 - p_1 - p_2 + p_1 p_2)^2}$ because $p_1 \neq p_2$. -/
theorem paperAppendix_dpsi_counterexample :
    (1 - obsZeroProb (1 : Fin 3) (observedDist indepSimFullDist)) *
        (obsZeroPairProb (0 : Fin 3) (1 : Fin 3) (observedDist indepSimFullDist) -
          obsZeroProb (0 : Fin 3) (observedDist indepSimFullDist)) /
        indepDenom (0 : Fin 3) (1 : Fin 3) (observedDist indepSimFullDist) ^ 2 ≠
      dPsiIndepDp1 (0 : Fin 3) (1 : Fin 3) (observedDist indepSimFullDist) := by
  set P := observedDist indepSimFullDist
  have hfull := exists_indepModel_witness_three.1.1
  have htarget := exists_indepModel_witness_three.2.1
  have hp1 : obsZeroProb (0 : Fin 3) P = 99 / 124 := by
    have hrec := fullZeroProb_reconstructFullDist (0 : Fin 3) P (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroProb_zero] at hrec
    linarith
  have hp2 : obsZeroProb (1 : Fin 3) P = 74 / 124 := by
    have hrec := fullZeroProb_reconstructFullDist (1 : Fin 3) P (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroProb_one] at hrec
    linarith
  have hp12 : obsZeroPairProb (0 : Fin 3) (1 : Fin 3) P = 27 / 62 := by
    have hrec := fullZeroPairProb_reconstructFullDist (0 : Fin 3) (1 : Fin 3) P
      (fullTarget indepSimFullDist)
    rw [reconstructFullDist_observedDist hfull, htarget,
      indepSimFullDist_fullZeroPairProb] at hrec
    linarith
  rw [dPsiIndepDp1_def, indepDenom_def, hp1, hp2, hp12]
  norm_num

end WitnessesAndErrata

end Papers.arxiv_2105_05373
