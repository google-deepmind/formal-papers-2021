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
# Conditional Independence Capture–Recapture Model: Identifiability, EIF, and Source Discrepancies

This module formalizes the conditional independence capture–recapture model ${\cal M}^F_{\Phi_{CI}}$
assuming that two distinct samples $B^*(j)$ and $B^*(m)$ are independent given that all remaining
$K - 2$ samples equal zero (Sections 2.2, 2.3, 2.5, 5.5, and Appendix A.4–A.5 of
`main.tex`):

- The canonical cell indicators `singleCell j`, `singleCell m`, and `pairCell j m` (capture
  histories having exact coordinates `(1, 0)`, `(0, 1)`, `(1, 1)` on `(j, m)` and `0` on all other
  indices), and the conditional independence constraint
  $\Phi_{CI,(j,m)}(P^*) = P^*(B_j = 1 \mid B_m = 0, B_{-j,m} = 0) -
  P^*(B_j = 1 \mid B_m = 1, B_{-j,m} = 0)$ (eq. ``).
- Exact cross-product equivalence $P^*(0) P^*(1_{j,m}) = P^*(1_j) P^*(1_m)$ and exact
  identifiability of the target parameter
  $\Psi_{CI}(P) = \frac{P(1_{j,m})}{P(1_{j,m}) + P(1_j) P(1_m)}$ (eq. ``,
  Appendix Lemma ``).
- Exact directional derivative (`lineDeriv ℝ`) and efficient influence function `eifCondIndep`
  (matching Section 5.5 lines 847–852):
  $D^*_{\Phi_{CI}}(P)(B) = \frac{1}{(p_{11} + p_{01} p_{10})^2} \bigl(
  p_{01} p_{10} (I_{11}(B) - p_{11}) - p_{10} p_{11} (I_{01}(B) - p_{01}) -
  p_{01} p_{11} (I_{10}(B) - p_{10})\bigr)$.
- Explicit counterexamples on the paper's own Section 5.5 distribution documenting the copy-paste
  errors in Section 2.5 (lines 375–376), Discussion Table 3 (lines 1279–1280), and Appendix A.5
  (Lemma ``, lines 1463–1464 and line 1490), where $C_5(P)$ was copied from
  $a_{II}(P)$, $C_6(P)$ wrote $P(B_m = 0, B_j = 0, 0,\dots,0)$ instead of
  $P(B_m = 1, B_j = 0, 0,\dots,0)$, and $\partial\psi/\partial p_{10}$ wrote $p_{11}^2$ instead of
  $p_{01} p_{11}$.

## Main declarations

- `Papers.arxiv_2105_05373.singleCell`, `Papers.arxiv_2105_05373.pairCell`: observable
  histories for $(B_j = 1, B_m = 0, 0,\dots,0)$, $(B_j = 0, B_m = 1, 0,\dots,0)$, and
  $(B_j = 1, B_m = 1, 0,\dots,0)$.
- `Papers.arxiv_2105_05373.condIndepConstraint`, `Papers.arxiv_2105_05373.InCondIndepModel`:
  conditional independence constraint $\Phi_{CI,(j,m)}$ and full-data model.
- `Papers.arxiv_2105_05373.condIndep_cross_product`, `Papers.arxiv_2105_05373.psiCondIndep`,
  `Papers.arxiv_2105_05373.psiCondIndep_observedDist_eq_fullTarget`: exact identifiability
  (Appendix Section ``).
- `Papers.arxiv_2105_05373.eifCondIndep`, `Papers.arxiv_2105_05373.lineDeriv_psiCondIndep`,
  `Papers.arxiv_2105_05373.eifFromGateaux_psiCondIndep`,
  `Papers.arxiv_2105_05373.observedExpectation_eifCondIndep`:
  repaired exact efficient influence function (Section 5.5 lines 847–852, repairing Section 2.5
  eq. `` and Appendix Lemma ``).
- `Papers.arxiv_2105_05373.exists_condIndepModel_witness_three`: concrete $K = 3$ witness
  matching Section 5.5 of the paper (`Ψ_CI = 0.388`).
- `Papers.arxiv_2105_05373.paperLemmaCId_C5_counterexample`,
  `Papers.arxiv_2105_05373.paperLemmaCId_dpsi_counterexample`: counterexamples to the typos in
  Appendix Lemma `` / Section 2.5 eq. ``.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.2 (lines 149–162, eq. ``): `condIndepConstraint`,
  `InCondIndepModel`.
- Section 2.3 (lines 250–261, eq. ``, ``) and Appendix A.4
  (lines 1413–1453): `condIndepDenom`, `psiCondIndep`, `psiCondIndep_observedDist_eq_fullTarget`.
- Section 2.5 (lines 368–383, eq. ``), Section 5.5 (lines 844–878), and
  Appendix A.5 (lines 1455–1498, Lemma ``): `eifCondIndep`,
  `lineDeriv_psiCondIndep`, `eifFromGateaux_psiCondIndep`, `observedExpectation_eifCondIndep`.

## Formalization Notes

In Section 2.5 (lines 375–376), Discussion Summary Table 3 (lines 1279–1280), and Appendix A.5
(Lemma ``, lines 1463–1464 and 1490):
1. $C_5(P)$ is written as $-\sum_{b_1 \neq 0, b_2 \neq 0} I(b_1(1)=b_2(2)=0) P(b_1) P(b_2)$
   (copied from $a_{II}(P)$) instead of $C_0(P)^2 = (p_{11} + p_{01} p_{10})^2$ (which appears
   correctly in Section 5.5 lines 848–851 and Appendix A.5 line 1494 as $C_4$).
2. $C_6(P)$ writes $P(B_m = 0, B_j = 0, 0,\dots,0)$ (which is $0$ on observed data) instead of
   $P(B_m = 1, B_j = 0, 0,\dots,0)$ (correct in Section 5.5 line 848 and Appendix line 1486).
3. Appendix A.5 line 1490 writes $P(B_m = 1, B_j = 1, 0,\dots,0)^2$ in
   $\partial\psi/\partial P(B_m=1, B_j=0, 0,\dots,0)$ instead of
   $P(B_m = 0, B_j = 1, 0,\dots,0) P(B_m = 1, B_j = 1, 0,\dots,0)$ (Section 5.5 line 851).
Counterexamples on the paper's own Section 5.5 distribution are proved below; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators
open Finset

section ConditionalIndependenceModel

/-- The observable capture history with sample $j$ equal to `true` and all other samples `false`. -/
def singleCell {K : ℕ} (j : Fin K) : ObservedHistory K :=
  ⟨fun k ↦ decide (k = j), fun h ↦ by
    have hj := congrFun h j
    simp at hj⟩

/-- Definitional unfolding of `singleCell`. -/
lemma singleCell_val {K : ℕ} (j : Fin K) (k : Fin K) :
    (singleCell j).1 k = decide (k = j) := by rfl

/-- The observable capture history with samples $j$ and $m$ equal to `true` and all other samples
`false`. -/
def pairCell {K : ℕ} (j m : Fin K) : ObservedHistory K :=
  ⟨fun k ↦ decide (k = j ∨ k = m), fun h ↦ by
    have hj := congrFun h j
    simp at hj⟩

/-- Definitional unfolding of `pairCell`. -/
lemma pairCell_val {K : ℕ} (j m : Fin K) (k : Fin K) :
    (pairCell j m).1 k = decide (k = j ∨ k = m) := by rfl

/-- `pairCell` is symmetric in `j` and `m`. -/
theorem pairCell_comm {K : ℕ} (j m : Fin K) : pairCell j m = pairCell m j := by
  ext k
  simp only [pairCell_val, or_comm]

/-- Distinct samples give distinct single-capture cells. -/
theorem singleCell_ne_singleCell {K : ℕ} {j m : Fin K} (hjm : j ≠ m) :
    singleCell j ≠ singleCell m := by
  intro h
  have hj := congrFun (congrArg Subtype.val h) j
  simp [singleCell_val, hjm] at hj

/-- For distinct samples $j \neq m$, `singleCell j ≠ pairCell j m`. -/
theorem singleCell_ne_pairCell {K : ℕ} {j m : Fin K} (hjm : j ≠ m) :
    singleCell j ≠ pairCell j m := by
  intro h
  have hm := congrFun (congrArg Subtype.val h) m
  simp [singleCell_val, pairCell_val, hjm.symm] at hm

/-- Conditional independence constraint $\Phi_{CI,(j,m)}(P^*) =
P^*(B_j = 1 \mid B_m = 0, B_{-j,m} = 0) - P^*(B_j = 1 \mid B_m = 1, B_{-j,m} = 0)$
(eq. ``). -/
noncomputable def condIndepConstraint {K : ℕ} (j m : Fin K) (Pstar : CaptureHistory K → ℝ) : ℝ :=
  Pstar (singleCell j).1 / (Pstar (zeroHistory K) + Pstar (singleCell j).1) -
  Pstar (pairCell j m).1 / (Pstar (singleCell m).1 + Pstar (pairCell j m).1)

/-- Definitional unfolding of `condIndepConstraint`. -/
lemma condIndepConstraint_def {K : ℕ} (j m : Fin K) (Pstar : CaptureHistory K → ℝ) :
    condIndepConstraint j m Pstar =
      Pstar (singleCell j).1 / (Pstar (zeroHistory K) + Pstar (singleCell j).1) -
      Pstar (pairCell j m).1 / (Pstar (singleCell m).1 + Pstar (pairCell j m).1) := by rfl

/-- Membership in the full-data conditional independence model ${\cal M}^F_{\Phi_{CI}}$ with
positive probabilities on the three identifying cells $(1_j, 0)$, $(0, 1_m)$, $(1_j, 1_m)$ so that
the conditioning events and ratio are well-defined. -/
def InCondIndepModel {K : ℕ} (j m : Fin K) (Pstar : CaptureHistory K → ℝ) : Prop :=
  IsFullDist Pstar ∧
  0 < Pstar (pairCell j m).1 ∧
  0 < Pstar (singleCell j).1 + Pstar (zeroHistory K) ∧
  0 < Pstar (singleCell m).1 + Pstar (pairCell j m).1 ∧
  condIndepConstraint j m Pstar = 0

/-- Definitional unfolding of `InCondIndepModel`. -/
lemma inCondIndepModel_def {K : ℕ} (j m : Fin K) (Pstar : CaptureHistory K → ℝ) :
    InCondIndepModel j m Pstar =
      (IsFullDist Pstar ∧
        0 < Pstar (pairCell j m).1 ∧
        0 < Pstar (singleCell j).1 + Pstar (zeroHistory K) ∧
        0 < Pstar (singleCell m).1 + Pstar (pairCell j m).1 ∧
        condIndepConstraint j m Pstar = 0) := by rfl

/-- Exact cross-product equivalence of $\Phi_{CI,(j,m)}(P^*) = 0$:
$P^*(0) P^*(1_{j,m}) = P^*(1_j) P^*(1_m)$ (Appendix A.4 eq. ``). -/
theorem condIndep_cross_product {K : ℕ} {j m : Fin K} {Pstar : CaptureHistory K → ℝ}
    (h1 : Pstar (zeroHistory K) + Pstar (singleCell j).1 ≠ 0)
    (h2 : Pstar (singleCell m).1 + Pstar (pairCell j m).1 ≠ 0)
    (hCI : condIndepConstraint j m Pstar = 0) :
    Pstar (zeroHistory K) * Pstar (pairCell j m).1 =
      Pstar (singleCell j).1 * Pstar (singleCell m).1 := by
  rw [condIndepConstraint_def, sub_eq_zero, div_eq_div_iff h1 h2] at hCI
  linarith

/-- Denominator $C_0(P) = P(1_{j,m}) + P(1_j) P(1_m)$ of $\Psi_{CI}(P)$ (eq. ``). -/
def condIndepDenom {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  P (pairCell j m) + P (singleCell j) * P (singleCell m)

/-- Definitional unfolding of `condIndepDenom`. -/
lemma condIndepDenom_def {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ) :
    condIndepDenom j m P = P (pairCell j m) + P (singleCell j) * P (singleCell m) := by rfl

/-- The conditional independence target parameter (eq. ``, Appendix A.4):
$\Psi_{CI}(P) = \frac{P(1_{j,m})}{P(1_{j,m}) + P(1_j) P(1_m)}$. -/
noncomputable def psiCondIndep {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ) : ℝ :=
  P (pairCell j m) / condIndepDenom j m P

/-- Definitional unfolding of `psiCondIndep`. -/
lemma psiCondIndep_def {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ) :
    psiCondIndep j m P =
      P (pairCell j m) / (P (pairCell j m) + P (singleCell j) * P (singleCell m)) := by rfl

/-- **Identifiability under conditional independence** (Section 2.3 eq. ``,
Appendix A.4): for every $P^* \in {\cal M}^F_{\Phi_{CI}}$,
$\Psi_{CI}(P_{P^*}) = \Psi^F(P^*)$. -/
theorem psiCondIndep_observedDist_eq_fullTarget {K : ℕ} {j m : Fin K}
    {Pstar : CaptureHistory K → ℝ} (hM : InCondIndepModel j m Pstar) :
    psiCondIndep j m (observedDist Pstar) = fullTarget Pstar := by
  have hpsi_pos : 0 < fullTarget Pstar := fullTarget_pos hM.1
  have h1 : Pstar (zeroHistory K) + Pstar (singleCell j).1 ≠ 0 := by linarith [hM.2.2.1]
  have h2 : Pstar (singleCell m).1 + Pstar (pairCell j m).1 ≠ 0 := by linarith [hM.2.2.2.1]
  have hcross := condIndep_cross_product h1 h2 hM.2.2.2.2
  have hp0 : Pstar (zeroHistory K) = 1 - fullTarget Pstar := by rw [fullTarget_def]; ring
  rw [psiCondIndep_def, observedDist_apply, observedDist_apply, observedDist_apply]
  have hp11_pos : 0 < Pstar (pairCell j m).1 := hM.2.1
  have hp10_nonneg : 0 ≤ Pstar (singleCell j).1 := hM.1.1.nonneg _
  have hp01_nonneg : 0 ≤ Pstar (singleCell m).1 := hM.1.1.nonneg _
  have hden_pos :
      0 < Pstar (pairCell j m).1 / fullTarget Pstar +
        Pstar (singleCell j).1 / fullTarget Pstar *
          (Pstar (singleCell m).1 / fullTarget Pstar) := by
    positivity
  rw [div_eq_iff hden_pos.ne']
  field_simp [hpsi_pos.ne']
  nlinarith [hcross, hp0]

/-- Exact inverse reconstruction under conditional independence: if $P$ is an observed distribution
with $P(1_{j,m}) > 0$, $P(1_j) > 0$, and $P(1_m) > 0$, then
`reconstructFullDist P (psiCondIndep j m P)` lies in `InCondIndepModel j m`. -/
theorem inCondIndepModel_reconstructFullDist {K : ℕ} {j m : Fin K} {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P)
    (hp11 : 0 < P (pairCell j m)) (hp10 : 0 < P (singleCell j)) (hp01 : 0 < P (singleCell m)) :
    InCondIndepModel j m (reconstructFullDist P (psiCondIndep j m P)) := by
  have hden_pos : 0 < condIndepDenom j m P := by
    rw [condIndepDenom_def]; positivity
  have hpsi_pos : 0 < psiCondIndep j m P := div_pos hp11 hden_pos
  have hpsi_lt : psiCondIndep j m P < 1 := by
    rw [psiCondIndep, div_lt_one hden_pos, condIndepDenom_def]
    nlinarith [mul_pos hp10 hp01]
  have hfull := isFullDist_reconstructFullDist hP hpsi_pos hpsi_lt
  refine ⟨hfull, ?_, ?_, ?_, ?_⟩
  · rw [reconstructFullDist_observed]; exact mul_pos hpsi_pos hp11
  · rw [reconstructFullDist_observed, reconstructFullDist_zero]
    linarith [mul_pos hpsi_pos hp10]
  · rw [reconstructFullDist_observed, reconstructFullDist_observed]
    linarith [mul_pos hpsi_pos hp01, mul_pos hpsi_pos hp11]
  · rw [condIndepConstraint_def, reconstructFullDist_zero, reconstructFullDist_observed,
      reconstructFullDist_observed, reconstructFullDist_observed, sub_eq_zero]
    have hd1 : 1 - psiCondIndep j m P + psiCondIndep j m P * P (singleCell j) ≠ 0 := by
      linarith [mul_pos hpsi_pos hp10]
    have hd2 :
        psiCondIndep j m P * P (singleCell m) + psiCondIndep j m P * P (pairCell j m) ≠ 0 := by
      linarith [mul_pos hpsi_pos hp01, mul_pos hpsi_pos hp11]
    rw [div_eq_div_iff hd1 hd2, psiCondIndep_def]
    field_simp [hden_pos.ne']
    ring

end ConditionalIndependenceModel

section ConditionalIndependenceEIF

/-- Exact efficient influence function $D^*_{\Phi_{CI}}(P)(B)$ of $\Psi_{CI}$ (matching
Section 5.5 lines 847–852 and repairing the typos in Section 2.5 eq. `` and
Appendix Lemma ``). -/
noncomputable def eifCondIndep {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) : ℝ :=
  (P (singleCell j) * P (singleCell m) *
      ((if B = pairCell j m then 1 else 0) - P (pairCell j m)) -
    P (singleCell m) * P (pairCell j m) *
      ((if B = singleCell j then 1 else 0) - P (singleCell j)) -
    P (singleCell j) * P (pairCell j m) *
      ((if B = singleCell m then 1 else 0) - P (singleCell m))) /
    condIndepDenom j m P ^ 2

/-- Definitional unfolding of `eifCondIndep`. -/
lemma eifCondIndep_def {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) :
    eifCondIndep j m P B =
      (P (singleCell j) * P (singleCell m) *
          ((if B = pairCell j m then 1 else 0) - P (pairCell j m)) -
        P (singleCell m) * P (pairCell j m) *
          ((if B = singleCell j then 1 else 0) - P (singleCell j)) -
        P (singleCell j) * P (pairCell j m) *
          ((if B = singleCell m then 1 else 0) - P (singleCell m))) /
        condIndepDenom j m P ^ 2 := by rfl

/-- Exact directional derivative of $\Psi_{CI}$ at $P$ in direction $h$ when
`condIndepDenom ≠ 0`. -/
theorem lineDeriv_psiCondIndep {K : ℕ} (j m : Fin K) (P h : ObservedHistory K → ℝ)
    (hden : condIndepDenom j m P ≠ 0) :
    lineDeriv ℝ (psiCondIndep j m) P h =
      (P (singleCell j) * P (singleCell m) * h (pairCell j m) -
        P (singleCell m) * P (pairCell j m) * h (singleCell j) -
        P (singleCell j) * P (pairCell j m) * h (singleCell m)) /
        condIndepDenom j m P ^ 2 := by
  rw [lineDeriv]
  set p11 := P (pairCell j m)
  set p10 := P (singleCell j)
  set p01 := P (singleCell m)
  set h11 := h (pairCell j m)
  set h10 := h (singleCell j)
  set h01 := h (singleCell m)
  have hfun : (fun ε : ℝ ↦ psiCondIndep j m (P + ε • h)) =
      fun ε ↦ (p11 + ε * h11) / ((p11 + ε * h11) + (p10 + ε * h10) * (p01 + ε * h01)) := by
    ext ε
    rw [psiCondIndep_def]
    rfl
  rw [hfun]
  have hd11 : HasDerivAt (fun ε : ℝ ↦ p11 + ε * h11) h11 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h11).const_add p11
  have hd10 : HasDerivAt (fun ε : ℝ ↦ p10 + ε * h10) h10 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h10).const_add p10
  have hd01 : HasDerivAt (fun ε : ℝ ↦ p01 + ε * h01) h01 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h01).const_add p01
  have hd_den : HasDerivAt
      (fun ε : ℝ ↦ (p11 + ε * h11) + (p10 + ε * h10) * (p01 + ε * h01))
      (h11 + (h10 * (p01 + 0 * h01) + (p10 + 0 * h10) * h01)) 0 :=
    hd11.add (hd10.mul hd01)
  have hden0 : (p11 + 0 * h11) + (p10 + 0 * h10) * (p01 + 0 * h01) ≠ 0 := by
    simpa [condIndepDenom_def, p11, p10, p01] using hden
  have hdiv := hd11.div hd_den hden0
  have hdiv_deriv :
      deriv (fun ε : ℝ ↦ (p11 + ε * h11) /
        ((p11 + ε * h11) + (p10 + ε * h10) * (p01 + ε * h01))) 0 = _ :=
    hdiv.deriv
  rw [hdiv_deriv, condIndepDenom_def]
  simp only [zero_mul, add_zero]
  ring

/-- The nonparametric efficient influence function `eifFromGateaux (psiCondIndep j m) P B` equals
`eifCondIndep j m P B`. -/
theorem eifFromGateaux_psiCondIndep {K : ℕ} (j m : Fin K) (P : ObservedHistory K → ℝ)
    (B : ObservedHistory K) (hden : condIndepDenom j m P ≠ 0) :
    eifFromGateaux (psiCondIndep j m) P B = eifCondIndep j m P B := by
  rw [eifFromGateaux_def, lineDeriv_psiCondIndep j m P _ hden, eifCondIndep_def]
  simp only [diracObserved_apply, eq_comm]

/-- Under any observed distribution $P$, `eifCondIndep j m P` has expectation zero. -/
theorem observedExpectation_eifCondIndep {K : ℕ} (j m : Fin K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) :
    observedExpectation P (eifCondIndep j m P) = 0 := by
  have hcent : ∀ c : ObservedHistory K,
      ∑ b : ObservedHistory K, ((if b = c then (1 : ℝ) else 0) - P c) * P b = 0 := fun c ↦ by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2, mul_one, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  rw [observedExpectation_def]
  simp_rw [eifCondIndep_def, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      ∑ b : ObservedHistory K, P (singleCell j) * P (singleCell m) *
        ((if b = pairCell j m then (1 : ℝ) else 0) - P (pairCell j m)) * P b = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hcent (pairCell j m), mul_zero, mul_zero]
  have h2 :
      ∑ b : ObservedHistory K, P (singleCell m) * P (pairCell j m) *
        ((if b = singleCell j then (1 : ℝ) else 0) - P (singleCell j)) * P b = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hcent (singleCell j), mul_zero, mul_zero]
  have h3 :
      ∑ b : ObservedHistory K, P (singleCell j) * P (pairCell j m) *
        ((if b = singleCell m then (1 : ℝ) else 0) - P (singleCell m)) * P b = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hcent (singleCell m), mul_zero, mul_zero]
  rw [h1, h2, h3]
  simp

end ConditionalIndependenceEIF

section WitnessesAndErrata

/-- The paper's exact Section 5.5 simulation distribution for $K = 3$ samples:
$P^*(B_1=1)=0.1$, $P^*(B_2=1 \mid B_1=1)=0.2$, $P^*(B_2=1 \mid B_1=0)=0.15$,
$P^*(B_3=1 \mid B_1=1, B_2)=0.25$, $P^*(B_3=1 \mid B_1=0, B_2)=0.2$. -/
noncomputable def condIndepSimFullDist : CaptureHistory 3 → ℝ := fun b ↦
  let p1 : ℝ := if b 0 = true then 1 / 10 else 9 / 10
  let p2 : ℝ :=
    if b 0 = true then (if b 1 = true then 2 / 10 else 8 / 10)
    else (if b 1 = true then 15 / 100 else 85 / 100)
  let p3 : ℝ :=
    if b 0 = true then (if b 2 = true then 1 / 4 else 3 / 4)
    else (if b 2 = true then 2 / 10 else 8 / 10)
  p1 * p2 * p3

/-- Non-degenerate intended-domain witness matching Section 5.5 of the paper:
`condIndepSimFullDist` lies in `InCondIndepModel 1 2` ($B_2 \perp B_3 \mid B_1 = 0$), satisfies
`fullTarget = 97/250 = 0.388`, `psiCondIndep 1 2 (observedDist condIndepSimFullDist) = 97/250`,
and has zero-mean EIF. -/
theorem exists_condIndepModel_witness_three :
    InCondIndepModel (1 : Fin 3) (2 : Fin 3) condIndepSimFullDist ∧
    fullTarget condIndepSimFullDist = 97 / 250 ∧
    psiCondIndep (1 : Fin 3) (2 : Fin 3) (observedDist condIndepSimFullDist) = 97 / 250 ∧
    observedExpectation (observedDist condIndepSimFullDist)
      (eifCondIndep (1 : Fin 3) (2 : Fin 3) (observedDist condIndepSimFullDist)) = 0 := by
  have hprob : ProbabilityTheory.IsProbDist condIndepSimFullDist := by
    refine ⟨fun b ↦ ?_, ?_⟩
    · dsimp only [condIndepSimFullDist]
      cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num
    · rw [sum_captureHistory_three]
      simp [condIndepSimFullDist]
      norm_num
  have h0_val : condIndepSimFullDist (zeroHistory 3) = 153 / 250 := by
    simp [condIndepSimFullDist]; norm_num
  have hfull : IsFullDist condIndepSimFullDist :=
    ⟨hprob, by rw [h0_val]; norm_num, by rw [h0_val]; norm_num⟩
  have h10 : condIndepSimFullDist (singleCell (1 : Fin 3)).1 = 27 / 250 := by
    simp [condIndepSimFullDist, singleCell_val]; norm_num
  have h01 : condIndepSimFullDist (singleCell (2 : Fin 3)).1 = 153 / 1000 := by
    simp [condIndepSimFullDist, singleCell_val]; norm_num
  have h11 : condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)).1 = 27 / 1000 := by
    simp [condIndepSimFullDist, pairCell_val]; norm_num
  have hCI : condIndepConstraint (1 : Fin 3) (2 : Fin 3) condIndepSimFullDist = 0 := by
    rw [condIndepConstraint_def, h0_val, h10, h01, h11]
    norm_num
  have hM : InCondIndepModel (1 : Fin 3) (2 : Fin 3) condIndepSimFullDist :=
    ⟨hfull, by rw [h11]; norm_num, by rw [h10, h0_val]; norm_num,
      by rw [h01, h11]; norm_num, hCI⟩
  have htarget : fullTarget condIndepSimFullDist = 97 / 250 := by
    rw [fullTarget_def, h0_val]; norm_num
  refine ⟨hM, htarget, ?_, ?_⟩
  · rw [psiCondIndep_observedDist_eq_fullTarget hM, htarget]
  · exact observedExpectation_eifCondIndep 1 2 (isObservedDist_observedDist hfull)

/-- Counterexample on the paper's own Section 5.5 distribution showing that the Section 2.5 /
Appendix Lemma `` denominator $C_5^{\mathrm{paper}}(P) =
-\sum_{b_1 \neq 0, b_2 \neq 0} I(b_1(1)=0, b_2(2)=0) P(b_1) P(b_2)$ (lines 375, 1279, 1463) is
negative and disagrees with the true denominator $C_0(P)^2 = (p_{11} + p_{01} p_{10})^2 > 0$. -/
theorem paperLemmaCId_C5_counterexample :
    -(∑ b₁ : ObservedHistory 3, ∑ b₂ : ObservedHistory 3,
      if b₁.1 (0 : Fin 3) = false ∧ b₂.1 (1 : Fin 3) = false
      then observedDist condIndepSimFullDist b₁ * observedDist condIndepSimFullDist b₂
      else 0) ≠
      condIndepDenom (1 : Fin 3) (2 : Fin 3) (observedDist condIndepSimFullDist) ^ 2 := by
  set P := observedDist condIndepSimFullDist
  have hfull := exists_condIndepModel_witness_three.1.1
  have htarget := exists_condIndepModel_witness_three.2.1
  have hden_pos : 0 < condIndepDenom (1 : Fin 3) (2 : Fin 3) P ^ 2 := by
    have hp11 : 0 < P (pairCell (1 : Fin 3) (2 : Fin 3)) := by
      change 0 < observedDist condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3))
      rw [observedDist_apply, htarget]
      have h11 : condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)).1 = 27 / 1000 := by
        simp [condIndepSimFullDist, pairCell_val]; norm_num
      rw [h11]; norm_num
    have hp10 : 0 ≤ P (singleCell (1 : Fin 3)) := (isObservedDist_observedDist hfull).1 _
    have hp01 : 0 ≤ P (singleCell (2 : Fin 3)) := (isObservedDist_observedDist hfull).1 _
    rw [condIndepDenom_def]
    positivity
  have hsum_nonneg :
      0 ≤ ∑ b₁ : ObservedHistory 3, ∑ b₂ : ObservedHistory 3,
        if b₁.1 (0 : Fin 3) = false ∧ b₂.1 (1 : Fin 3) = false then P b₁ * P b₂ else 0 := by
    refine Finset.sum_nonneg fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦ ?_
    split_ifs
    · exact mul_nonneg ((isObservedDist_observedDist hfull).1 b₁)
        ((isObservedDist_observedDist hfull).1 b₂)
    · exact le_refl 0
  linarith

/-- Counterexample on the paper's Section 5.5 distribution showing that the Appendix A.5 displayed
partial derivative (line 1490) $-p_{11}^2 / C_0(P)^2$ disagrees with the true partial derivative
$-p_{01} p_{11} / C_0(P)^2$ (correctly used in Section 5.5 line 851). -/
theorem paperLemmaCId_dpsi_counterexample :
    -(observedDist condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)) *
        observedDist condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)) /
        condIndepDenom (1 : Fin 3) (2 : Fin 3) (observedDist condIndepSimFullDist) ^ 2) ≠
      -(observedDist condIndepSimFullDist (singleCell (1 : Fin 3)) *
        observedDist condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)) /
        condIndepDenom (1 : Fin 3) (2 : Fin 3) (observedDist condIndepSimFullDist) ^ 2) := by
  set P := observedDist condIndepSimFullDist
  have htarget := exists_condIndepModel_witness_three.2.1
  have hp11 : P (pairCell (1 : Fin 3) (2 : Fin 3)) = 27 / 388 := by
    change observedDist condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)) = 27 / 388
    rw [observedDist_apply, htarget]
    have h11 : condIndepSimFullDist (pairCell (1 : Fin 3) (2 : Fin 3)).1 = 27 / 1000 := by
      simp [condIndepSimFullDist, pairCell_val]; norm_num
    rw [h11]; norm_num
  have hp10 : P (singleCell (1 : Fin 3)) = 27 / 97 := by
    change observedDist condIndepSimFullDist (singleCell (1 : Fin 3)) = 27 / 97
    rw [observedDist_apply, htarget]
    have h10 : condIndepSimFullDist (singleCell (1 : Fin 3)).1 = 27 / 250 := by
      simp [condIndepSimFullDist, singleCell_val]; norm_num
    rw [h10]; norm_num
  have hp01 : P (singleCell (2 : Fin 3)) = 153 / 388 := by
    change observedDist condIndepSimFullDist (singleCell (2 : Fin 3)) = 153 / 388
    rw [observedDist_apply, htarget]
    have h01 : condIndepSimFullDist (singleCell (2 : Fin 3)).1 = 153 / 1000 := by
      simp [condIndepSimFullDist, singleCell_val]; norm_num
    rw [h01]; norm_num
  have hC4 : condIndepDenom (1 : Fin 3) (2 : Fin 3) P ^ 2 =
      (27 / 388 + 27 / 97 * (153 / 388)) ^ 2 := by
    rw [condIndepDenom_def, hp11, hp10, hp01]
  rw [hp11, hp10, hC4]
  norm_num

end WitnessesAndErrata

end Papers.arxiv_2105_05373
