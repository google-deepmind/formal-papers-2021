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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Linear Capture–Recapture Model: Identifiability, EIF, and TMLE Fluctuation Submodel

This module formalizes the no-$K$-way-interaction log-linear capture–recapture model
${\cal M}^F_{\Phi_I}$ and its TMLE least-favorable submodel (Sections 2.2, 2.3, 2.5, 4, and
Appendix A.6 of `main.tex`):

- The log-linear constraint `logLinearConstraint K P* := ∑ b, (-1)^(K + ∑ b_k) log P*(b)` (which
  equals $(-1)^{K-1} \Phi_I(P^*)$ of eq. ``, having the identical zero set)
  and full-data model `InLogLinearModel P*` requiring strict positivity $P^*(b) > 0$ for all $b$.
- The closed-form target parameter (eq. ``):
  $\Psi_I(P) = \frac{1}{1 + \exp((-1)^{K+1} \sum_{b \neq 0} f_I(b) \log P(b))}$, its strict
  interior range $\Psi_I(P) \in (0, 1)$, exact identifiability
  $\Psi_I(P_{P^*}) = \Psi^F(P^*)$ for all $K \ge 1$ and $P^* \in {\cal M}^F_{\Phi_I}$, and exact
  inverse reconstruction `inLogLinearModel_reconstructFullDist`.
- Exact directional derivative (`lineDeriv ℝ`) (Section 2.5 line 343)
  $d\Psi_I(P)(h) = (-1)^K \Psi_I(P)(1 - \Psi_I(P)) \sum_{b \neq 0} \frac{f_I(b)}{P(b)} h(b)$,
  exact efficient influence function (eq. ``)
  $D^*_{\Phi_I}(P)(B) = (-1)^K \Psi_I(P)(1 - \Psi_I(P)) (\frac{f_I(B)}{P(B)} + f_I(0))$,
  its zero-mean property $E_P[D^*_{\Phi_I}(P)] = 0$, the exact expectation identity
  $P_0 D^*_{\Phi_I}(P) = d\Psi_I(P)(P_0 - P)$ (Appendix A.6 line 1531), and continuity
  `continuousAt_eifLogLinear` at strictly positive $P_0$.
- The TMLE least-favorable parametric submodel (Section 4, Algorithm 2 eq. ``)
  $P_\varepsilon(b) = C(P, \varepsilon) (1 + \varepsilon D^*_{\Phi_I}(P)(b)) P(b)$, proof that the
  normalizing constant $C(P, \varepsilon) = 1$ identically whenever $P$ is a valid observed
  distribution, proof that $P_\varepsilon$ is a valid strictly positive observed distribution for
  $\varepsilon$ in the Algorithm 2 fluctuation bounds `(tmleCellLower P b, tmleCellUpper P b)`,
  and exact score-spanning identity
  $\left.\frac{d}{d\varepsilon} \log P_\varepsilon(B)\right|_{\varepsilon = 0} =
  D^*_{\Phi_I}(P)(B)$ (Section 4 line 466).

## Main declarations

- `Papers.arxiv_2105_05373.logLinearConstraint`,
  `Papers.arxiv_2105_05373.InLogLinearModel`: no-$K$-way log-linear constraint and full-data
  model.
- `Papers.arxiv_2105_05373.psiLogLinear`, `Papers.arxiv_2105_05373.psiLogLinear_mem_Ioo`,
  `Papers.arxiv_2105_05373.psiLogLinear_observedDist_eq_fullTarget`,
  `Papers.arxiv_2105_05373.inLogLinearModel_reconstructFullDist`: target parameter $\Psi_I(P)$
  and exact bijective identifiability for all $K \ge 1$.
- `Papers.arxiv_2105_05373.eifLogLinear`, `Papers.arxiv_2105_05373.lineDeriv_psiLogLinear`,
  `Papers.arxiv_2105_05373.eifFromGateaux_psiLogLinear`,
  `Papers.arxiv_2105_05373.observedExpectation_eifLogLinear`,
  `Papers.arxiv_2105_05373.observedExpectation_eifLogLinear_eq_lineDeriv`,
  `Papers.arxiv_2105_05373.continuousAt_eifLogLinear`:
  exact directional derivative, efficient influence function (eq. ``), zero mean,
  and continuity.
- `Papers.arxiv_2105_05373.tmleNormConst`, `Papers.arxiv_2105_05373.tmleSubmodel`,
  `Papers.arxiv_2105_05373.tmleNormConst_eq_one`,
  `Papers.arxiv_2105_05373.tmleCellLower`, `Papers.arxiv_2105_05373.tmleCellUpper`,
  `Papers.arxiv_2105_05373.tmleSubmodel_mem_Icc_iff`,
  `Papers.arxiv_2105_05373.isObservedDist_tmleSubmodel`,
  `Papers.arxiv_2105_05373.hasDerivAt_log_tmleSubmodel`:
  TMLE fluctuation submodel (eq. ``), Algorithm 2 fluctuation bounds, and exact
  score identity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.2 (lines 123–138, eq. ``): `logLinearConstraint`,
  `InLogLinearModel`.
- Section 2.3 (lines 202–220, eq. ``): `psiLogLinear`,
  `psiLogLinear_observedDist_eq_fullTarget`, `inLogLinearModel_reconstructFullDist`.
- Section 2.5 (lines 341–352, eq. ``): `eifLogLinear`,
  `lineDeriv_psiLogLinear`, `eifFromGateaux_psiLogLinear`, `observedExpectation_eifLogLinear`.
- Section 4 (lines 462–497, eq. ``, Algorithm 2): `tmleNormConst`, `tmleSubmodel`,
  `tmleNormConst_eq_one`, `tmleCellLower`, `tmleCellUpper`, `tmleSubmodel_mem_Icc_iff`,
  `isObservedDist_tmleSubmodel`, `hasDerivAt_log_tmleSubmodel`.
- Appendix A.6 (line 1531): `observedExpectation_eifLogLinear_eq_lineDeriv`.

## Formalization Notes

1. In Section 2.3 (line 210), the intermediate equation for even $K$ omits the alternating sign
   $f_I(b)$ inside $\sum_{b \neq 0} \log P(b)$, though the resulting formula on lines 212 and 215
   (eq. ``) is correct.
2. In Algorithm 1 (Section 4, line 453), the exponent writes $(-1)^K$ instead of $(-1)^{K+1}$
   (cf. eq. `` line 215), and line 454 omits the leading $(-1)^K$ factor in
   $D^*_{\Phi_I}$ (cf. eq. `` line 348).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators Topology
open Filter Finset Real

section LogLinearModel

/-- The no-$K$-way-interaction log-linear constraint
$a_1(P^*) = \sum_{b \in \{0,1\}^K} f_I(b) \log P^*(b)$ (equivalent up to overall sign $(-1)^{K-1}$
to $\Phi_I(P^*)$ in eq. ``). -/
noncomputable def logLinearConstraint {K : ℕ} (Pstar : CaptureHistory K → ℝ) : ℝ :=
  ∑ b : CaptureHistory K, interactionSign K b * Real.log (Pstar b)

/-- Definitional unfolding of `logLinearConstraint`. -/
lemma logLinearConstraint_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    logLinearConstraint Pstar =
      ∑ b : CaptureHistory K, interactionSign K b * Real.log (Pstar b) := by rfl

/-- Membership in the full-data log-linear model ${\cal M}^F_{\Phi_I}$: `Pstar` is a full-data
distribution with strictly positive probability in every cell ($P^*(b) > 0$ for all $b$) and
vanishing $K$-way log-linear interaction `logLinearConstraint Pstar = 0`. -/
@[expose] def InLogLinearModel {K : ℕ} (Pstar : CaptureHistory K → ℝ) : Prop :=
  IsFullDist Pstar ∧ (∀ b : CaptureHistory K, 0 < Pstar b) ∧ logLinearConstraint Pstar = 0

/-- Definitional unfolding of `InLogLinearModel`. -/
lemma inLogLinearModel_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    InLogLinearModel Pstar =
      (IsFullDist Pstar ∧ (∀ b : CaptureHistory K, 0 < Pstar b) ∧
        logLinearConstraint Pstar = 0) := by rfl

/-- The log-linear exponent $S_I(P) = (-1)^{K+1} \sum_{b \neq 0} f_I(b) \log P(b)$ appearing in
$\Psi_I(P) = (1 + \exp(S_I(P)))^{-1}$. -/
noncomputable def logLinearExponent {K : ℕ} (P : ObservedHistory K → ℝ) : ℝ :=
  (-1 : ℝ) ^ (K + 1) * ∑ b : ObservedHistory K, interactionSign K b.1 * Real.log (P b)

/-- Definitional unfolding of `logLinearExponent`. -/
lemma logLinearExponent_def {K : ℕ} (P : ObservedHistory K → ℝ) :
    logLinearExponent P =
      (-1 : ℝ) ^ (K + 1) * ∑ b : ObservedHistory K, interactionSign K b.1 * Real.log (P b) := by rfl

/-- The log-linear capture–recapture target parameter (eq. ``):
$\Psi_I(P) = \frac{1}{1 + \exp((-1)^{K+1} \sum_{b \neq 0} f_I(b) \log P(b))}$. -/
noncomputable def psiLogLinear {K : ℕ} (P : ObservedHistory K → ℝ) : ℝ :=
  1 / (1 + Real.exp (logLinearExponent P))

/-- Definitional unfolding of `psiLogLinear`. -/
lemma psiLogLinear_def {K : ℕ} (P : ObservedHistory K → ℝ) :
    psiLogLinear P = 1 / (1 + Real.exp (logLinearExponent P)) := by rfl

/-- For every observed distribution $P$, $\Psi_I(P)$ lies strictly in $(0, 1)$. -/
theorem psiLogLinear_mem_Ioo {K : ℕ} (P : ObservedHistory K → ℝ) :
    psiLogLinear P ∈ Set.Ioo 0 1 := by
  have hexp : 0 < Real.exp (logLinearExponent P) := Real.exp_pos _
  rw [Set.mem_Ioo, psiLogLinear_def]
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Strict positivity of `psiLogLinear P`. -/
theorem psiLogLinear_pos {K : ℕ} (P : ObservedHistory K → ℝ) : 0 < psiLogLinear P :=
  (psiLogLinear_mem_Ioo P).1

/-- Strict upper bound `psiLogLinear P < 1`. -/
theorem psiLogLinear_lt_one {K : ℕ} (P : ObservedHistory K → ℝ) : psiLogLinear P < 1 :=
  (psiLogLinear_mem_Ioo P).2

/-- Exact logit identity: $\log\frac{1 - \Psi_I(P)}{\Psi_I(P)} = S_I(P)$. -/
theorem log_odds_psiLogLinear {K : ℕ} (P : ObservedHistory K → ℝ) :
    Real.log ((1 - psiLogLinear P) / psiLogLinear P) = logLinearExponent P := by
  have hexp : 0 < Real.exp (logLinearExponent P) := Real.exp_pos _
  have hden : 1 + Real.exp (logLinearExponent P) ≠ 0 := by linarith
  have hratio : (1 - psiLogLinear P) / psiLogLinear P = Real.exp (logLinearExponent P) := by
    rw [psiLogLinear_def]
    field_simp [hden]
    ring
  rw [hratio, Real.log_exp]

/-- Exact evaluation of `logLinearConstraint` on `reconstructFullDist P ψ` for $K \ge 1$,
$\psi \in (0, 1)$, and strictly positive $P$:
$a_1(P^*_{P,\psi}) = (-1)^K \bigl(\log((1 - \psi)/\psi) - S_I(P)\bigr)$. -/
theorem logLinearConstraint_reconstructFullDist {K : ℕ} (hK : 0 < K)
    {P : ObservedHistory K → ℝ} {ψ : ℝ}
    (hPpos : ∀ b : ObservedHistory K, 0 < P b) (hψ0 : 0 < ψ) (hψ1 : ψ < 1) :
    logLinearConstraint (reconstructFullDist P ψ) =
      (-1 : ℝ) ^ K * (Real.log ((1 - ψ) / ψ) - logLinearExponent P) := by
  rw [logLinearConstraint_def, sum_captureHistory_eq_zero_add_observed, reconstructFullDist_zero,
    interactionSign_zero]
  have hobs :
      (∑ b : ObservedHistory K, interactionSign K b.1 * Real.log (reconstructFullDist P ψ b.1)) =
        (∑ b : ObservedHistory K, interactionSign K b.1) * Real.log ψ +
        ∑ b : ObservedHistory K, interactionSign K b.1 * Real.log (P b) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [reconstructFullDist_observed, Real.log_mul hψ0.ne' (hPpos b).ne']
    ring
  rw [hobs, sum_interactionSign_observed_eq_neg_zero hK, interactionSign_zero,
    Real.log_div (by linarith) hψ0.ne', logLinearExponent_def]
  have hpow : (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K + 1) = -1 := by
    rw [← pow_add, show K + (K + 1) = 2 * K + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hmul : (-1 : ℝ) ^ K * ((-1 : ℝ) ^ (K + 1) *
      ∑ b : ObservedHistory K, interactionSign K b.1 * Real.log (P b)) =
      -(∑ b : ObservedHistory K, interactionSign K b.1 * Real.log (P b)) := by
    rw [← mul_assoc, hpow]; ring
  linarith

/-- **Identifiability under the no-$K$-way log-linear constraint** (Section 2.3 eq. ``):
for any $K \ge 1$ and $P^* \in {\cal M}^F_{\Phi_I}$, $\Psi_I(P_{P^*}) = \Psi^F(P^*)$. -/
theorem psiLogLinear_observedDist_eq_fullTarget {K : ℕ} (hK : 0 < K)
    {Pstar : CaptureHistory K → ℝ} (hM : InLogLinearModel Pstar) :
    psiLogLinear (observedDist Pstar) = fullTarget Pstar := by
  have hψ0 : 0 < fullTarget Pstar := fullTarget_pos hM.1
  have hψ1 : fullTarget Pstar < 1 := fullTarget_lt_one hM.1
  have hPpos : ∀ b : ObservedHistory K, 0 < observedDist Pstar b := fun b ↦
    div_pos (hM.2.1 b.1) hψ0
  have hrec := logLinearConstraint_reconstructFullDist hK hPpos hψ0 hψ1
  rw [reconstructFullDist_observedDist hM.1, hM.2.2] at hrec
  have hsign_ne : (-1 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
  have hlog : Real.log ((1 - fullTarget Pstar) / fullTarget Pstar) =
      logLinearExponent (observedDist Pstar) := by
    have hzero : Real.log ((1 - fullTarget Pstar) / fullTarget Pstar) -
        logLinearExponent (observedDist Pstar) = 0 :=
      (mul_eq_zero.mp hrec.symm).resolve_left hsign_ne
    linarith
  have hexp : (1 - fullTarget Pstar) / fullTarget Pstar =
      Real.exp (logLinearExponent (observedDist Pstar)) := by
    rw [← hlog, Real.exp_log (div_pos (by linarith) hψ0)]
  rw [psiLogLinear_def, ← hexp]
  field_simp [hψ0.ne']
  ring

/-- Exact inverse reconstruction for the log-linear model: for $K \ge 1$, every strictly positive
observed distribution $P$ lies in the observed model ${\cal M}_{\Phi_I}$ via
`reconstructFullDist P (psiLogLinear P)`. -/
theorem inLogLinearModel_reconstructFullDist {K : ℕ} (hK : 0 < K)
    {P : ObservedHistory K → ℝ} (hP : IsObservedDist P)
    (hPpos : ∀ b : ObservedHistory K, 0 < P b) :
    InLogLinearModel (reconstructFullDist P (psiLogLinear P)) := by
  have hψ0 := psiLogLinear_pos P
  have hψ1 := psiLogLinear_lt_one P
  have hfull := isFullDist_reconstructFullDist hP hψ0 hψ1
  refine ⟨hfull, ?_, ?_⟩
  · intro b
    by_cases hb : b = zeroHistory K
    · subst hb; rw [reconstructFullDist_zero]; linarith
    · change 0 < reconstructFullDist P (psiLogLinear P) (⟨b, hb⟩ : ObservedHistory K).1
      rw [reconstructFullDist_observed]
      exact mul_pos hψ0 (hPpos ⟨b, hb⟩)
  · rw [logLinearConstraint_reconstructFullDist hK hPpos hψ0 hψ1, log_odds_psiLogLinear, sub_self,
      mul_zero]

/-- For a full-data distribution expressed in the saturated log-linear model
$\log P^*(b) = \sum_{b'} a_{b'} \prod_{j : b'_j = 1} b_j$, the constraint
`logLinearConstraint P* = 0` is equivalent to $a_{(1,\dots,1)} = 0$. -/
theorem logLinearConstraint_of_saturatedExpansion {K : ℕ} (a : CaptureHistory K → ℝ)
    {Pstar : CaptureHistory K → ℝ} (hlog : ∀ b, Real.log (Pstar b) = saturatedExpansion a b) :
    logLinearConstraint Pstar = a (allOnesHistory K) := by
  rw [logLinearConstraint_def]
  simp_rw [hlog]
  exact sum_interactionSign_mul_saturatedExpansion a

end LogLinearModel

section LogLinearEIF

/-- The efficient influence function of $\Psi_I$ (Section 2.5 eq. ``):
$D^*_{\Phi_I}(P)(B) = (-1)^K \Psi_I(P)(1 - \Psi_I(P)) \left(\frac{f_I(B)}{P(B)} + f_I(0)\right)$. -/
noncomputable def eifLogLinear {K : ℕ} (P : ObservedHistory K → ℝ) (B : ObservedHistory K) : ℝ :=
  (-1 : ℝ) ^ K * psiLogLinear P * (1 - psiLogLinear P) *
    (interactionSign K B.1 / P B + interactionSign K (zeroHistory K))

/-- Definitional unfolding of `eifLogLinear`. -/
lemma eifLogLinear_def {K : ℕ} (P : ObservedHistory K → ℝ) (B : ObservedHistory K) :
    eifLogLinear P B =
      (-1 : ℝ) ^ K * psiLogLinear P * (1 - psiLogLinear P) *
        (interactionSign K B.1 / P B + interactionSign K (zeroHistory K)) := by rfl

/-- Continuity of $Q \mapsto D^*_{\Phi_I}(Q)(B)$ at any strictly positive distribution $P_0$. -/
theorem continuousAt_eifLogLinear {K : ℕ} {P₀ : ObservedHistory K → ℝ}
    (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b) (b : ObservedHistory K) :
    ContinuousAt (fun Q : ObservedHistory K → ℝ ↦ eifLogLinear Q b) P₀ := by
  simp_rw [eifLogLinear_def, psiLogLinear_def, logLinearExponent_def]
  have hlog_cont : ContinuousAt
      (fun Q : ObservedHistory K → ℝ ↦
        ∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (Q c)) P₀ := by
    change Tendsto
      (fun Q : ObservedHistory K → ℝ ↦
        ∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (Q c))
      (𝓝 P₀) (𝓝 (∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (P₀ c)))
    refine tendsto_finsetSum Finset.univ fun c _ ↦ ?_
    have hc_eval : ContinuousAt (fun Q : ObservedHistory K → ℝ ↦ Q c) P₀ :=
      (continuous_apply c).continuousAt
    have hc_log : ContinuousAt (fun Q : ObservedHistory K → ℝ ↦ Real.log (Q c)) P₀ :=
      ContinuousAt.comp (g := Real.log) (f := fun Q : ObservedHistory K → ℝ ↦ Q c)
        (Real.continuousAt_log (hP₀_pos c).ne') hc_eval
    exact continuousAt_const.mul hc_log
  have hexp_cont : ContinuousAt
      (fun Q : ObservedHistory K → ℝ ↦
        1 + Real.exp ((-1 : ℝ) ^ (K + 1) *
          ∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (Q c))) P₀ :=
    continuousAt_const.add (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul hlog_cont))
  have hden_ne :
      1 + Real.exp ((-1 : ℝ) ^ (K + 1) *
        ∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (P₀ c)) ≠ 0 := by
    linarith [Real.exp_pos ((-1 : ℝ) ^ (K + 1) *
      ∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (P₀ c))]
  have hpsi_cont : ContinuousAt
      (fun Q : ObservedHistory K → ℝ ↦
        1 / (1 + Real.exp ((-1 : ℝ) ^ (K + 1) *
          ∑ c : ObservedHistory K, interactionSign K c.1 * Real.log (Q c)))) P₀ :=
    continuousAt_const.div hexp_cont hden_ne
  have hrat_cont : ContinuousAt
      (fun Q : ObservedHistory K → ℝ ↦
        interactionSign K b.1 / Q b + interactionSign K (zeroHistory K)) P₀ :=
    (continuousAt_const.div (continuous_apply b).continuousAt (hP₀_pos b).ne').add
      continuousAt_const
  exact ((continuousAt_const.mul hpsi_cont).mul (continuousAt_const.sub hpsi_cont)).mul hrat_cont

/-- Exact directional derivative of $\Psi_I$ at a strictly positive observed distribution $P$ in
direction $h$ (Section 2.5 line 343):
$d\Psi_I(P)(h) = (-1)^K \Psi_I(P)(1 - \Psi_I(P)) \sum_{b \neq 0} \frac{f_I(b)}{P(b)} h(b)$. -/
theorem lineDeriv_psiLogLinear {K : ℕ} {P : ObservedHistory K → ℝ}
    (hPpos : ∀ b : ObservedHistory K, 0 < P b) (h : ObservedHistory K → ℝ) :
    lineDeriv ℝ psiLogLinear P h =
      (-1 : ℝ) ^ K * psiLogLinear P * (1 - psiLogLinear P) *
        ∑ b : ObservedHistory K, interactionSign K b.1 / P b * h b := by
  rw [lineDeriv]
  have hd_term : ∀ b : ObservedHistory K,
      HasDerivAt (fun ε : ℝ ↦ interactionSign K b.1 * Real.log ((P + ε • h) b))
        (interactionSign K b.1 * (h b / P b)) 0 := by
    intro b
    have hlin : HasDerivAt (fun ε : ℝ ↦ P b + ε * h b) (h b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h b)).const_add (P b)
    have hlog := hlin.log (by simpa using (hPpos b).ne')
    simpa [zero_mul, add_zero] using hlog.const_mul (interactionSign K b.1)
  have hd_sum :
      HasDerivAt
        (fun ε : ℝ ↦ ∑ b : ObservedHistory K, interactionSign K b.1 * Real.log ((P + ε • h) b))
        (∑ b : ObservedHistory K, interactionSign K b.1 * (h b / P b)) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun b _ ↦ hd_term b)
  have hd_exp_arg :
      HasDerivAt (fun ε : ℝ ↦ logLinearExponent (P + ε • h))
        ((-1 : ℝ) ^ (K + 1) * ∑ b : ObservedHistory K, interactionSign K b.1 * (h b / P b)) 0 := by
    simpa only [logLinearExponent_def] using hd_sum.const_mul ((-1 : ℝ) ^ (K + 1))
  have hd_exp := hd_exp_arg.exp
  have hd_den := hd_exp.const_add (1 : ℝ)
  have hden0 : 1 + Real.exp (logLinearExponent (P + (0 : ℝ) • h)) ≠ 0 := by
    linarith [Real.exp_pos (logLinearExponent (P + (0 : ℝ) • h))]
  have hd_psi := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hd_den hden0
  have hfun : (fun ε : ℝ ↦ psiLogLinear (P + ε • h)) =
      (fun _ : ℝ ↦ (1 : ℝ)) / fun ε ↦ 1 + Real.exp (logLinearExponent (P + ε • h)) := by
    ext ε; simp [psiLogLinear_def]
  rw [hfun, hd_psi.deriv]
  have hP0 : P + (0 : ℝ) • h = P := by simp
  rw [hP0]
  have hsum_eq :
      (∑ b : ObservedHistory K, interactionSign K b.1 * (h b / P b)) =
        ∑ b : ObservedHistory K, interactionSign K b.1 / P b * h b :=
    Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum_eq, psiLogLinear_def]
  have hden_ne : 1 + Real.exp (logLinearExponent P) ≠ 0 := by
    linarith [Real.exp_pos (logLinearExponent P)]
  have hpow : (-1 : ℝ) ^ (K + 1) = -((-1 : ℝ) ^ K) := by rw [pow_succ]; ring
  rw [hpow]
  field_simp [hden_ne]
  ring

/-- The nonparametric efficient influence function `eifFromGateaux psiLogLinear P B` equals
`eifLogLinear P B` (eq. ``) for every $K \ge 1$ and strictly positive $P$. -/
theorem eifFromGateaux_psiLogLinear {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hPpos : ∀ b : ObservedHistory K, 0 < P b) (B : ObservedHistory K) :
    eifFromGateaux psiLogLinear P B = eifLogLinear P B := by
  rw [eifFromGateaux_def, lineDeriv_psiLogLinear hPpos, eifLogLinear_def]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, diracObserved_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcancel :
      ∑ b : ObservedHistory K, interactionSign K b.1 / P b * P b =
        ∑ b : ObservedHistory K, interactionSign K b.1 :=
    Finset.sum_congr rfl fun b _ ↦ div_mul_cancel₀ _ (hPpos b).ne'
  rw [hcancel, sum_interactionSign_observed_eq_neg_zero hK]
  ring

/-- Under any strictly positive observed distribution $P$ with $K \ge 1$, `eifLogLinear P` has
expectation zero: $E_P[D^*_{\Phi_I}(P)] = 0$. -/
theorem observedExpectation_eifLogLinear {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b : ObservedHistory K, 0 < P b) :
    observedExpectation P (eifLogLinear P) = 0 := by
  rw [observedExpectation_def]
  simp_rw [eifLogLinear_def, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ b : ObservedHistory K, interactionSign K b.1 / P b * P b =
        -interactionSign K (zeroHistory K) := by
    rw [← sum_interactionSign_observed_eq_neg_zero hK]
    exact Finset.sum_congr rfl fun b _ ↦ div_mul_cancel₀ _ (hPpos b).ne'
  have h2 :
      ∑ b : ObservedHistory K, interactionSign K (zeroHistory K) * P b =
        interactionSign K (zeroHistory K) := by
    rw [← Finset.mul_sum, hP.2, mul_one]
  rw [h1, h2, neg_add_cancel]
  ring

/-- Exact expectation identity (Appendix A.6 line 1531): for any two observed distributions
$P_0, P$ with $P$ strictly positive and $K \ge 1$,
$P_0 D^*_{\Phi_I}(P) = d\Psi_I(P)(P_0 - P)$. -/
theorem observedExpectation_eifLogLinear_eq_lineDeriv {K : ℕ} (hK : 0 < K)
    {P₀ P : ObservedHistory K → ℝ} (hP₀ : IsObservedDist P₀)
    (hPpos : ∀ b : ObservedHistory K, 0 < P b) :
    observedExpectation P₀ (eifLogLinear P) =
      lineDeriv ℝ psiLogLinear P (fun b ↦ P₀ b - P b) := by
  rw [observedExpectation_def, lineDeriv_psiLogLinear hPpos]
  simp_rw [eifLogLinear_def, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hP₀.2, mul_one,
    mul_sub, Finset.sum_sub_distrib]
  have h1 :
      ∑ b : ObservedHistory K, interactionSign K b.1 / P b * P b =
        -interactionSign K (zeroHistory K) := by
    rw [← sum_interactionSign_observed_eq_neg_zero hK]
    exact Finset.sum_congr rfl fun b _ ↦ div_mul_cancel₀ _ (hPpos b).ne'
  rw [h1]
  ring

end LogLinearEIF

section TMLESubmodel

/-- Normalizing constant $C(P, \varepsilon) = \left(\sum_{b \neq 0}
(1 + \varepsilon D^*_{\Phi_I}(P)(b)) P(b)\right)^{-1}$ of the TMLE fluctuation submodel
(Section 4, Algorithm 2 eq. ``). -/
noncomputable def tmleNormConst {K : ℕ} (P : ObservedHistory K → ℝ) (ε : ℝ) : ℝ :=
  (∑ b : ObservedHistory K, (1 + ε * eifLogLinear P b) * P b)⁻¹

/-- Definitional unfolding of `tmleNormConst`. -/
lemma tmleNormConst_def {K : ℕ} (P : ObservedHistory K → ℝ) (ε : ℝ) :
    tmleNormConst P ε = (∑ b : ObservedHistory K, (1 + ε * eifLogLinear P b) * P b)⁻¹ := by rfl

/-- Because $E_P[D^*_{\Phi_I}(P)] = 0$, the TMLE normalizing constant $C(P, \varepsilon)$ equals
$1$ identically for every $\varepsilon \in \mathbb{R}$ when $P$ is a strictly positive observed
distribution and $K \ge 1$. -/
theorem tmleNormConst_eq_one {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b : ObservedHistory K, 0 < P b) (ε : ℝ) :
    tmleNormConst P ε = 1 := by
  rw [tmleNormConst_def]
  have hsum :
      ∑ b : ObservedHistory K, (1 + ε * eifLogLinear P b) * P b = 1 := by
    simp_rw [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hP.2, ← observedExpectation_def, observedExpectation_eifLogLinear hK hP hPpos, mul_zero,
      add_zero]
  rw [hsum, inv_one]

/-- The least-favorable parametric TMLE fluctuation submodel (Section 4 eq. ``):
$P_\varepsilon(b) = C(P, \varepsilon) (1 + \varepsilon D^*_{\Phi_I}(P)(b)) P(b)$. -/
noncomputable def tmleSubmodel {K : ℕ} (P : ObservedHistory K → ℝ) (ε : ℝ) :
    ObservedHistory K → ℝ :=
  fun b ↦ tmleNormConst P ε * (1 + ε * eifLogLinear P b) * P b

/-- Definitional unfolding of `tmleSubmodel`. -/
lemma tmleSubmodel_def {K : ℕ} (P : ObservedHistory K → ℝ) (ε : ℝ) (b : ObservedHistory K) :
    tmleSubmodel P ε b = tmleNormConst P ε * (1 + ε * eifLogLinear P b) * P b := by rfl

/-- At $\varepsilon = 0$, `tmleSubmodel P 0` passes through `P`. -/
theorem tmleSubmodel_zero {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b : ObservedHistory K, 0 < P b) :
    tmleSubmodel P 0 = P := by
  ext b
  rw [tmleSubmodel_def, tmleNormConst_eq_one hK hP hPpos 0]
  ring

/-- Cellwise lower bound on the TMLE fluctuation parameter $\varepsilon$ for cell $b$
(Algorithm 2, step 2.1, line 483):
$\min\bigl(-1/D^*_{\Phi_I}(P)(b),\, (1 - P(b)) / (P(b) D^*_{\Phi_I}(P)(b))\bigr)$. -/
noncomputable def tmleCellLower {K : ℕ} (P : ObservedHistory K → ℝ)
    (b : ObservedHistory K) : ℝ :=
  min (-(eifLogLinear P b)⁻¹) ((1 - P b) / (P b * eifLogLinear P b))

/-- Definitional unfolding of `tmleCellLower`. -/
lemma tmleCellLower_def {K : ℕ} (P : ObservedHistory K → ℝ) (b : ObservedHistory K) :
    tmleCellLower P b =
      min (-(eifLogLinear P b)⁻¹) ((1 - P b) / (P b * eifLogLinear P b)) := by rfl

/-- Cellwise upper bound on the TMLE fluctuation parameter $\varepsilon$ for cell $b$
(Algorithm 2, step 2.1, line 484):
$\max\bigl(-1/D^*_{\Phi_I}(P)(b),\, (1 - P(b)) / (P(b) D^*_{\Phi_I}(P)(b))\bigr)$. -/
noncomputable def tmleCellUpper {K : ℕ} (P : ObservedHistory K → ℝ)
    (b : ObservedHistory K) : ℝ :=
  max (-(eifLogLinear P b)⁻¹) ((1 - P b) / (P b * eifLogLinear P b))

/-- Definitional unfolding of `tmleCellUpper`. -/
lemma tmleCellUpper_def {K : ℕ} (P : ObservedHistory K → ℝ) (b : ObservedHistory K) :
    tmleCellUpper P b =
      max (-(eifLogLinear P b)⁻¹) ((1 - P b) / (P b * eifLogLinear P b)) := by rfl

/-- Exact Algorithm 2 interval characterization (lines 482–484): when $K \ge 1$, `P` is a
strictly positive observed distribution, and $D^*_{\Phi_I}(P)(b) \neq 0$, the updated probability
$P_\varepsilon(b)$ lies in $[0, 1]$ if and only if
`tmleCellLower P b ≤ ε ∧ ε ≤ tmleCellUpper P b`. -/
theorem tmleSubmodel_mem_Icc_iff {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b' : ObservedHistory K, 0 < P b')
    {b : ObservedHistory K} (hD : eifLogLinear P b ≠ 0) (ε : ℝ) :
    tmleSubmodel P ε b ∈ Set.Icc 0 1 ↔
      tmleCellLower P b ≤ ε ∧ ε ≤ tmleCellUpper P b := by
  have hC := tmleNormConst_eq_one hK hP hPpos ε
  have hp : 0 < P b := hPpos b
  rw [Set.mem_Icc, tmleSubmodel_def, hC, one_mul, tmleCellLower_def, tmleCellUpper_def]
  set D := eifLogLinear P b
  have h1D : (1 + ε * D) * P b ≤ 1 ↔ ε * D ≤ (1 - P b) / P b := by
    rw [← div_le_div_iff_of_pos_right hp]
    constructor <;> intro h
    · linarith [show (1 + ε * D) * P b / P b = 1 + ε * D from mul_div_cancel_right₀ _ hp.ne',
        show (1 - P b) / P b = 1 / P b - 1 by field_simp [hp.ne']]
    · have h' : 1 + ε * D ≤ 1 / P b := by
        linarith [show (1 - P b) / P b = 1 / P b - 1 by field_simp [hp.ne']]
      simpa [mul_div_cancel_right₀ _ hp.ne'] using h'
  have h0D : 0 ≤ (1 + ε * D) * P b ↔ 0 ≤ 1 + ε * D :=
    ⟨fun h ↦ nonneg_of_mul_nonneg_left h hp, fun h ↦ mul_nonneg h hp.le⟩
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hlower : (1 - P b) / (P b * D) ≤ ε ↔ ε * D ≤ (1 - P b) / P b := by
      have hdiv : (1 - P b) / (P b * D) = ((1 - P b) / P b) / D := by field_simp [hp.ne', hneg.ne]
      rw [hdiv, div_le_iff_of_neg hneg]
    have hupper : ε ≤ -(D⁻¹) ↔ 0 ≤ 1 + ε * D := by
      rw [show -(D⁻¹) = (-1) / D by ring, le_div_iff_of_neg hneg]
      constructor <;> intro h <;> linarith
    have hle : (1 - P b) / (P b * D) ≤ -(D⁻¹) := by
      have hle1 : (-1 : ℝ) ≤ (1 - P b) / P b := by
        rw [le_div_iff₀ hp]; linarith [hp]
      rw [show -(D⁻¹) = (-1) / D by ring,
        show (1 - P b) / (P b * D) = ((1 - P b) / P b) / D by field_simp [hp.ne', hneg.ne]]
      exact div_le_div_of_nonpos_of_le hneg.le hle1
    rw [min_eq_right hle, max_eq_left hle, h0D, h1D, hlower, hupper, and_comm]
  · have hlower : -(D⁻¹) ≤ ε ↔ 0 ≤ 1 + ε * D := by
      rw [show -(D⁻¹) = (-1) / D by ring, div_le_iff₀ hpos]
      constructor <;> intro h <;> linarith
    have hupper : ε ≤ (1 - P b) / (P b * D) ↔ ε * D ≤ (1 - P b) / P b := by
      have hdiv : (1 - P b) / (P b * D) = ((1 - P b) / P b) / D := by field_simp [hp.ne', hpos.ne']
      rw [hdiv, le_div_iff₀ hpos]
    have hle : -(D⁻¹) ≤ (1 - P b) / (P b * D) := by
      have hle1 : (-1 : ℝ) ≤ (1 - P b) / P b := by
        rw [le_div_iff₀ hp]; linarith [hp]
      rw [show -(D⁻¹) = (-1) / D by ring,
        show (1 - P b) / (P b * D) = ((1 - P b) / P b) / D by field_simp [hp.ne', hpos.ne']]
      exact div_le_div_of_nonneg_right hle1 hpos.le
    rw [min_eq_left hle, max_eq_right hle, h0D, h1D, hlower, hupper]

/-- For any $\varepsilon$ satisfying $1 + \varepsilon D^*_{\Phi_I}(P)(b) > 0$ for all $b \neq 0$,
`tmleSubmodel P ε` is a valid strictly positive observed distribution in ${\cal M}_{\Phi_I}$. -/
theorem isObservedDist_tmleSubmodel {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b : ObservedHistory K, 0 < P b) {ε : ℝ}
    (hε : ∀ b : ObservedHistory K, 0 < 1 + ε * eifLogLinear P b) :
    IsObservedDist (tmleSubmodel P ε) ∧ ∀ b : ObservedHistory K, 0 < tmleSubmodel P ε b := by
  have hC := tmleNormConst_eq_one hK hP hPpos ε
  have hpos : ∀ b : ObservedHistory K, 0 < tmleSubmodel P ε b := fun b ↦ by
    rw [tmleSubmodel_def, hC, one_mul]
    exact mul_pos (hε b) (hPpos b)
  refine ⟨⟨fun b ↦ (hpos b).le, ?_⟩, hpos⟩
  simp_rw [tmleSubmodel_def, hC, one_mul, add_mul, one_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hP.2, ← observedExpectation_def, observedExpectation_eifLogLinear hK hP hPpos, mul_zero,
    add_zero]

/-- Whenever $\varepsilon$ lies strictly inside `(tmleCellLower P b, tmleCellUpper P b)` on every
cell $b$ with $D^*_{\Phi_I}(P)(b) \neq 0$, `tmleSubmodel P ε` is a valid strictly positive
observed distribution. -/
theorem isObservedDist_tmleSubmodel_of_mem_Ioo {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b : ObservedHistory K, 0 < P b) {ε : ℝ}
    (hε : ∀ b : ObservedHistory K, eifLogLinear P b ≠ 0 →
      tmleCellLower P b < ε ∧ ε < tmleCellUpper P b) :
    IsObservedDist (tmleSubmodel P ε) ∧ ∀ b : ObservedHistory K, 0 < tmleSubmodel P ε b := by
  refine isObservedDist_tmleSubmodel hK hP hPpos fun b ↦ ?_
  by_cases hD : eifLogLinear P b = 0
  · simp [hD]
  · obtain ⟨hl, hu⟩ := hε b hD
    have hp : 0 < P b := hPpos b
    set D := eifLogLinear P b
    have hle1 : (-1 : ℝ) ≤ (1 - P b) / P b := by rw [le_div_iff₀ hp]; linarith [hp]
    rw [tmleCellLower_def] at hl
    rw [tmleCellUpper_def] at hu
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · have hle : (1 - P b) / (P b * D) ≤ -(D⁻¹) := by
        rw [show -(D⁻¹) = (-1) / D by ring,
          show (1 - P b) / (P b * D) = ((1 - P b) / P b) / D by field_simp [hp.ne', hneg.ne]]
        exact div_le_div_of_nonpos_of_le hneg.le hle1
      rw [max_eq_left hle] at hu
      have hmul : ε * D > -1 := by
        have := mul_lt_mul_of_neg_right hu hneg
        rwa [neg_mul, inv_mul_cancel₀ hD] at this
      linarith
    · have hle : -(D⁻¹) ≤ (1 - P b) / (P b * D) := by
        rw [show -(D⁻¹) = (-1) / D by ring,
          show (1 - P b) / (P b * D) = ((1 - P b) / P b) / D by field_simp [hp.ne', hpos.ne']]
        exact div_le_div_of_nonneg_right hle1 hpos.le
      rw [min_eq_left hle] at hl
      have hmul : -1 < ε * D := by
        have := mul_lt_mul_of_pos_right hl hpos
        rwa [neg_mul, inv_mul_cancel₀ hD] at this
      linarith

/-- **Score-spanning property of the TMLE submodel** (Section 4 line 466):
$\left.\frac{d}{d\varepsilon} \log P_\varepsilon(B)\right|_{\varepsilon = 0} =
D^*_{\Phi_I}(P)(B)$ for every observable capture history $B$. -/
theorem hasDerivAt_log_tmleSubmodel {K : ℕ} (hK : 0 < K) {P : ObservedHistory K → ℝ}
    (hP : IsObservedDist P) (hPpos : ∀ b : ObservedHistory K, 0 < P b) (B : ObservedHistory K) :
    HasDerivAt (fun ε : ℝ ↦ Real.log (tmleSubmodel P ε B)) (eifLogLinear P B) 0 := by
  have hfun : (fun ε : ℝ ↦ Real.log (tmleSubmodel P ε B)) =
      fun ε ↦ Real.log ((1 + ε * eifLogLinear P B) * P B) := by
    ext ε
    rw [tmleSubmodel_def, tmleNormConst_eq_one hK hP hPpos ε, one_mul]
  rw [hfun]
  have hlin : HasDerivAt (fun ε : ℝ ↦ (1 + ε * eifLogLinear P B) * P B)
      (eifLogLinear P B * P B) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * eifLogLinear P B) (eifLogLinear P B) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (eifLogLinear P B)).const_add (1 : ℝ)
    exact h1.mul_const (P B)
  have hne : (1 + 0 * eifLogLinear P B) * P B ≠ 0 := by
    simpa using (hPpos B).ne'
  have hlog := hlin.log hne
  convert hlog using 1
  field_simp [(hPpos B).ne']
  ring

end TMLESubmodel

end Papers.arxiv_2105_05373
