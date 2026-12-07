module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haewon Jeong, Hao Wang, Flavio P. Calmon,
   "Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing
   Values", arXiv:2109.10431 (v2), https://arxiv.org/abs/2109.10431. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10431.Framework

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Impossibility of Task-Agnostic Conformal Imputation (Theorem 3)

This module formalizes Section 3.3 (`\eqref{eq::sub_fair_opt_gen}`, `Definition 2` /
``, `Theorem 3` / ``) and Appendix A.4 of
Jeong, Wang, and Calmon (`arXiv:2109.10431v2`), proving that no valid imputation method can be
universally $(\varepsilon, \delta)$-conformal across downstream hypothesis classes:

- **Counterexample distribution and threshold hypothesis classes** (`taskAgnosticMeasure`,
  `taskAgnosticS`, `taskAgnosticXObs`, `taskAgnosticXMs`, `taskAgnosticM`, `taskAgnosticXTilde`,
  `taskAgnosticY`, `thresholdPred1`, `thresholdPred2`, `thresholdClass1`, `thresholdClass2`):
  formalizes the balanced two-atom data distribution on $\Omega = \mathrm{Fin}\,2$ with
  $\Pr(S = 0) = \Pr(S = 1) = 1/2$, $\Pr(M = 1) = 1$,
  $P_{\tilde{X}, Y \mid M=1, S=0} = \delta_{(0, *), 1}$, $P_{\tilde{X}, Y \mid M=1, S=1} =
  \delta_{(1, *), 0}$, $\mathcal{H}_1 = \{\mathbf{1}[x_1 \ge a] \mid a \in [0, 1]\}$, and
  $\mathcal{H}_2 = \{\mathbf{1}[x_2 \ge a] \mid a \in [0, 1]\}$.
- **Uniform impossibility for $\mathcal{H}_1$** (`thresholdClass1_risk_at_zero`,
  `thresholdClass1_risk_of_pos`, `fair_thresholdClass1_popRisk_eq_one`,
  `isLeast_fair_popRisk_thresholdClass1`, `not_isConformalImputation_thresholdClass1`): for every
  valid imputation $f_{\mathrm{imp}}$, the threshold $a = 0$ yields $\mathsf{Disc} = 1$ and
  $L = 1/2$, while every $a \in (0, 1]$ yields $\mathsf{Disc} = 0$ and $L = 1$. Hence for
  $0 \le \varepsilon < 1/2$, the fair-constrained minimum in `\eqref{eq::sub_fair_opt_gen}` under
  $\mathcal{H}_1$ equals $1$, and for $\varepsilon < 1/2$, $\delta < 1/2$ no valid imputation is
  $(\varepsilon, \delta)$-conformal for $\mathcal{H}_1$.
- **Conformal witness for $\mathcal{H}_2$** (`witnessImp`, `isValidImputation_witnessImp`,
  `isConformalImputation_witnessImp_thresholdClass2`): proves that
  $f_{\mathrm{imp}}(x_{\mathrm{obs}}, *) = (x_{\mathrm{obs}}, \mathbf{1}[x_{\mathrm{obs}} \le 0])$
  is a valid $(\varepsilon, \delta)$-conformal imputation for $\mathcal{H}_2$ whenever
  $\varepsilon, \delta \ge 0$, achieving $\mathsf{Disc} = 0$ and $L = 0$ via
  $h(x_1, x_2) = \mathbf{1}[x_2 \ge 1/2]$.
- **Theorem 3** (`disjoint_conformal_thresholdClasses`,
  `thm3_no_universal_conformal_imputation`): for all $\varepsilon < 1/2$ and $\delta < 1/2$, there
  exist a data distribution $(S, \tilde{X}, Y)$ and two hypothesis classes $\mathcal{H}_1,
  \mathcal{H}_2$ whose sets of valid $(\varepsilon, \delta)$-conformal imputation methods are
  disjoint (with $\mathcal{H}_2$ admitting a valid conformal imputation whenever
  $\varepsilon, \delta \ge 0$, and $\mathcal{H}_1$ admitting a valid conformal imputation on an
  aligned label distribution so neither class is intrinsically vacuous).

## Main declarations

- `Papers.arxiv_2109_10431.thresholdClass1`, `Papers.arxiv_2109_10431.thresholdClass2`:
  coordinate threshold hypothesis classes $\mathcal{H}_1$ and $\mathcal{H}_2$ (Appendix A.4).
- `Papers.arxiv_2109_10431.not_isConformalImputation_thresholdClass1`: emptiness of valid
  $(\varepsilon, \delta)$-conformal imputations under $\mathcal{H}_1$ for $\varepsilon, \delta <
  1/2$.
- `Papers.arxiv_2109_10431.witnessImp`,
  `Papers.arxiv_2109_10431.isConformalImputation_witnessImp_thresholdClass2`: constructive valid
  $(\varepsilon, \delta)$-conformal imputation for $\mathcal{H}_2$.
- `Papers.arxiv_2109_10431.thm3_no_universal_conformal_imputation`: Theorem 3
  (``).

## Source correspondence

Corresponds to `main.tex` (Section 3.3, lines 520–554) and
`Proofs.tex` (Appendix A.4, lines 131–148), proved under standard
Lean axioms.

## Formalization Notes

Documents and verifies (`literal_eq_indicator_refutes_appendix_a4`) that if the inline typographical
formula $\tilde{\ell}(\hat{y}, y) = \mathbf{1}[\hat{y} = y]$ at `main.tex:381` were used literally
in place of standard misclassification loss $\mathbf{1}[\hat{y} \neq y]$, then `thresholdPred1 1`
in $\mathcal{H}_1$ would achieve zero discrimination risk and zero population risk under every
valid imputation, refuting the Appendix A.4 lower bound of $1.0$.
-/

public section

namespace Papers.arxiv_2109_10431

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section CounterexampleSetup

/-- Balanced two-atom probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on
$\Omega = \mathrm{Fin}\,2$. -/
noncomputable def taskAgnosticMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Group indicator $S(\omega) = \omega$ on $\mathrm{Fin}\,2$ ($\Pr(S = 0) = \Pr(S = 1) = 1/2$). -/
def taskAgnosticS : Fin 2 → Fin 2 :=
  id

/-- Observed coordinate $X_{\mathrm{obs}}(\omega) = \omega \in \{0, 1\} \subseteq [0, 1]$. -/
def taskAgnosticXObs (ω : Fin 2) : ℝ :=
  (ω.1 : ℝ)

/-- Underlying complete second coordinate $X_{\mathrm{ms}}(\omega) = 0 \in [0, 1]$. -/
def taskAgnosticXMs : Fin 2 → ℝ :=
  fun _ ↦ 0

/-- Always-missing indicator $M(\omega) = 1$ ($\Pr(M = 1) = 1$). -/
def taskAgnosticM : Fin 2 → Fin 2 :=
  fun _ ↦ 1

/-- Incomplete feature vector $\tilde{X}(\omega) = (\omega, \mathrm{none})$, sending $0 \mapsto
(0, *)$ and $1 \mapsto (1, *)$. -/
def taskAgnosticXTilde (ω : Fin 2) : ℝ × Option ℝ :=
  ((ω.1 : ℝ), none)

/-- Binary target label $Y(\omega) = 1 - \omega$, sending $0 \mapsto 1$ and $1 \mapsto 0$. -/
def taskAgnosticY (ω : Fin 2) : Fin 2 :=
  1 - ω

/-- `taskAgnosticXTilde` arises directly from `observeFeature` applied to `(taskAgnosticXObs,
taskAgnosticXMs, taskAgnosticM)`. -/
lemma taskAgnosticXTilde_eq_observeFeature :
    taskAgnosticXTilde = observeFeature taskAgnosticXObs taskAgnosticXMs taskAgnosticM := by
  ext ω <;> simp [taskAgnosticXTilde, observeFeature_def, taskAgnosticXObs, taskAgnosticM]

/-- First-coordinate threshold classifier $x \mapsto \mathbf{1}[x_1 \ge a]$. -/
noncomputable def thresholdPred1 (a : ℝ) (x : ℝ × ℝ) : Fin 2 := by
  classical
  exact if a ≤ x.1 then 1 else 0

/-- Evaluation of `thresholdPred1` when $a \le x_1$. -/
@[simp]
lemma thresholdPred1_of_le {a : ℝ} {x : ℝ × ℝ} (h : a ≤ x.1) :
    thresholdPred1 a x = 1 := by
  classical
  simp [thresholdPred1, h]

/-- Evaluation of `thresholdPred1` when $x_1 < a$. -/
@[simp]
lemma thresholdPred1_of_lt {a : ℝ} {x : ℝ × ℝ} (h : x.1 < a) :
    thresholdPred1 a x = 0 := by
  classical
  simp [thresholdPred1, not_le.mpr h]

/-- Second-coordinate threshold classifier $x \mapsto \mathbf{1}[x_2 \ge a]$. -/
noncomputable def thresholdPred2 (a : ℝ) (x : ℝ × ℝ) : Fin 2 := by
  classical
  exact if a ≤ x.2 then 1 else 0

/-- Evaluation of `thresholdPred2` when $a \le x_2$. -/
@[simp]
lemma thresholdPred2_of_le {a : ℝ} {x : ℝ × ℝ} (h : a ≤ x.2) :
    thresholdPred2 a x = 1 := by
  classical
  simp [thresholdPred2, h]

/-- Evaluation of `thresholdPred2` when $x_2 < a$. -/
@[simp]
lemma thresholdPred2_of_lt {a : ℝ} {x : ℝ × ℝ} (h : x.2 < a) :
    thresholdPred2 a x = 0 := by
  classical
  simp [thresholdPred2, not_le.mpr h]

/-- First-coordinate threshold hypothesis class
$\mathcal{H}_1 = \{\mathbf{1}[x_1 \ge a] \mid a \in [0, 1]\}$. -/
noncomputable def thresholdClass1 : Set ((ℝ × ℝ) → Fin 2) := by
  classical
  exact {h | ∃ a ∈ Set.Icc (0 : ℝ) 1, h = fun x ↦ if a ≤ x.1 then 1 else 0}

/-- Membership characterization for `thresholdClass1` in terms of `thresholdPred1`. -/
@[simp]
lemma mem_thresholdClass1_iff (h : (ℝ × ℝ) → Fin 2) :
    h ∈ thresholdClass1 ↔ ∃ a ∈ Set.Icc (0 : ℝ) 1, h = thresholdPred1 a := by
  classical
  rfl

/-- Second-coordinate threshold hypothesis class
$\mathcal{H}_2 = \{\mathbf{1}[x_2 \ge a] \mid a \in [0, 1]\}$. -/
noncomputable def thresholdClass2 : Set ((ℝ × ℝ) → Fin 2) := by
  classical
  exact {h | ∃ a ∈ Set.Icc (0 : ℝ) 1, h = fun x ↦ if a ≤ x.2 then 1 else 0}

/-- Membership characterization for `thresholdClass2` in terms of `thresholdPred2`. -/
@[simp]
lemma mem_thresholdClass2_iff (h : (ℝ × ℝ) → Fin 2) :
    h ∈ thresholdClass2 ↔ ∃ a ∈ Set.Icc (0 : ℝ) 1, h = thresholdPred2 a := by
  classical
  rfl

/-- Valid imputation method $f_{\mathrm{imp}}(x_{\mathrm{obs}}, *) =
(x_{\mathrm{obs}}, \mathbf{1}[x_{\mathrm{obs}} \le 0])$. -/
noncomputable def witnessImp (x : ℝ × Option ℝ) : ℝ × ℝ := by
  classical
  exact (x.1, match x.2 with | some v => v | none => if x.1 ≤ 0 then 1 else 0)

/-- Evaluation of `witnessImp` on missing entries when $x_{\mathrm{obs}} \le 0$. -/
@[simp]
lemma witnessImp_none_of_le {x_obs : ℝ} (h : x_obs ≤ 0) :
    witnessImp (x_obs, none) = (x_obs, 1) := by
  classical
  simp [witnessImp, h]

/-- Evaluation of `witnessImp` on missing entries when $0 < x_{\mathrm{obs}}$. -/
@[simp]
lemma witnessImp_none_of_gt {x_obs : ℝ} (h : 0 < x_obs) :
    witnessImp (x_obs, none) = (x_obs, 0) := by
  classical
  simp [witnessImp, not_le.mpr h]

/-- Evaluation of `witnessImp` on observed entries. -/
@[simp]
lemma witnessImp_some (x_obs x_ms : ℝ) :
    witnessImp (x_obs, some x_ms) = (x_obs, x_ms) := by
  classical
  simp [witnessImp]

/-- `witnessImp` is a valid imputation method (`IsValidImputation witnessImp`). -/
theorem isValidImputation_witnessImp : IsValidImputation witnessImp := by
  classical
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `taskAgnosticMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTaskAgnosticMeasure :
    IsProbabilityMeasure taskAgnosticMeasure := by
  constructor
  simp only [taskAgnosticMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]

/-- Both groups $S = 0$ and $S = 1$ have positive probability $1/2$ under `taskAgnosticMeasure`. -/
lemma taskAgnosticMeasure_group_ne_zero (s : Fin 2) :
    taskAgnosticMeasure (taskAgnosticS ⁻¹' {s}) ≠ 0 := by
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
    simp [taskAgnosticMeasure, taskAgnosticS]

/-- Conditioning `taskAgnosticMeasure` on $S = 0$ yields $\delta_0$. -/
private lemma cond_taskAgnosticMeasure_zero :
    taskAgnosticMeasure[|taskAgnosticS ⁻¹' {0}] = Measure.dirac 0 := by
  have hm : MeasurableSet (taskAgnosticS ⁻¹' {(0 : Fin 2)}) :=
    (measurable_of_countable _) (measurableSet_singleton 0)
  ext E hE
  rw [cond_apply hm]
  simp only [taskAgnosticMeasure, taskAgnosticS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases h0 : (0 : Fin 2) ∈ E
  · have hmem0 : (0 : Fin 2) ∈ (id : Fin 2 → Fin 2) ⁻¹' {0} ∩ E := ⟨rfl, h0⟩
    have hmem1 : (1 : Fin 2) ∉ (id : Fin 2 → Fin 2) ⁻¹' {0} ∩ E := by simp
    have hs0 : (0 : Fin 2) ∈ (id : Fin 2 → Fin 2) ⁻¹' {0} := rfl
    have hs1 : (1 : Fin 2) ∉ (id : Fin 2 → Fin 2) ⁻¹' {0} := by simp
    simp only [Set.indicator_of_mem hs0, Set.indicator_of_notMem hs1,
      Set.indicator_of_mem hmem0, Set.indicator_of_notMem hmem1,
      Set.indicator_of_mem h0, Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · simp [h0]

/-- Conditioning `taskAgnosticMeasure` on $S = 1$ yields $\delta_1$. -/
private lemma cond_taskAgnosticMeasure_one :
    taskAgnosticMeasure[|taskAgnosticS ⁻¹' {1}] = Measure.dirac 1 := by
  have hm : MeasurableSet (taskAgnosticS ⁻¹' {(1 : Fin 2)}) :=
    (measurable_of_countable _) (measurableSet_singleton 1)
  ext E hE
  rw [cond_apply hm]
  simp only [taskAgnosticMeasure, taskAgnosticS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases h1 : (1 : Fin 2) ∈ E
  · have hmem0 : (0 : Fin 2) ∉ (id : Fin 2 → Fin 2) ⁻¹' {1} ∩ E := by simp
    have hmem1 : (1 : Fin 2) ∈ (id : Fin 2 → Fin 2) ⁻¹' {1} ∩ E := ⟨rfl, h1⟩
    have hs0 : (0 : Fin 2) ∉ (id : Fin 2 → Fin 2) ⁻¹' {1} := by simp
    have hs1 : (1 : Fin 2) ∈ (id : Fin 2 → Fin 2) ⁻¹' {1} := rfl
    simp only [Set.indicator_of_notMem hs0, Set.indicator_of_mem hs1,
      Set.indicator_of_notMem hmem0, Set.indicator_of_mem hmem1,
      Set.indicator_of_mem h1, Pi.one_apply, mul_one, mul_zero, zero_add]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · simp [h1]

/-- Group-$0$ risk under `taskAgnosticMeasure` evaluates loss at $\omega = 0$. -/
lemma groupRisk_taskAgnostic_zero {𝒳 𝒴 : Type*} (X : Fin 2 → 𝒳) (Y : Fin 2 → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    groupRisk taskAgnosticMeasure X Y taskAgnosticS ℓ h 0 = ℓ (h (X 0)) (Y 0) := by
  rw [groupRisk_def, cond_taskAgnosticMeasure_zero, integral_dirac]

/-- Group-$1$ risk under `taskAgnosticMeasure` evaluates loss at $\omega = 1$. -/
lemma groupRisk_taskAgnostic_one {𝒳 𝒴 : Type*} (X : Fin 2 → 𝒳) (Y : Fin 2 → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    groupRisk taskAgnosticMeasure X Y taskAgnosticS ℓ h 1 = ℓ (h (X 1)) (Y 1) := by
  rw [groupRisk_def, cond_taskAgnosticMeasure_one, integral_dirac]

/-- Population risk under `taskAgnosticMeasure` is the equal-weight average of the losses at
$\omega = 0$ and $\omega = 1$. -/
lemma popRisk_taskAgnostic {𝒳 𝒴 : Type*} (X : Fin 2 → 𝒳) (Y : Fin 2 → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    popRisk taskAgnosticMeasure X Y ℓ h =
      (1 / 2 : ℝ) * ℓ (h (X 0)) (Y 0) + (1 / 2 : ℝ) * ℓ (h (X 1)) (Y 1) := by
  have hf0 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) := ⟨by simp⟩
  have hf1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := ⟨by simp⟩
  rw [popRisk_def, taskAgnosticMeasure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

end CounterexampleSetup

section ThresholdClassAnalysis

/-- Under any valid imputation $f_{\mathrm{imp}}$, the threshold predictor
$h_0 = \mathtt{thresholdPred1}\,0 \in \mathcal{H}_1$ ($a = 0$) has
$\mathsf{Disc}(h_0 \circ f_{\mathrm{imp}}) = 1$ and $L(h_0 \circ f_{\mathrm{imp}}) = 1/2$. -/
theorem thresholdClass1_risk_at_zero {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) :
    discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        taskAgnosticS zeroOneLoss (thresholdPred1 0) = 1 ∧
      popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        zeroOneLoss (thresholdPred1 0) = 1 / 2 := by
  have hx0 : (f_imp (taskAgnosticXTilde 0)).1 = 0 := by
    simpa [taskAgnosticXTilde] using hf.2 0
  have hx1 : (f_imp (taskAgnosticXTilde 1)).1 = 1 := by
    simpa [taskAgnosticXTilde] using hf.2 1
  have hp0 : thresholdPred1 0 (f_imp (taskAgnosticXTilde 0)) = 1 :=
    thresholdPred1_of_le (by linarith)
  have hp1 : thresholdPred1 0 (f_imp (taskAgnosticXTilde 1)) = 1 :=
    thresholdPred1_of_le (by linarith)
  have hl0 : zeroOneLoss (1 : Fin 2) (taskAgnosticY 0) = 0 := by
    change zeroOneLoss (1 : Fin 2) 1 = 0
    exact zeroOneLoss_self 1
  have hl1 : zeroOneLoss (1 : Fin 2) (taskAgnosticY 1) = 1 := by
    change zeroOneLoss (1 : Fin 2) 0 = 1
    exact zeroOneLoss_of_ne (by decide)
  constructor
  · rw [discRisk_def, groupRisk_taskAgnostic_zero, groupRisk_taskAgnostic_one]
    simp only [Function.comp_apply, hp0, hp1, hl0, hl1]
    norm_num
  · rw [popRisk_taskAgnostic]
    simp only [Function.comp_apply, hp0, hp1, hl0, hl1]
    norm_num

/-- Under any valid imputation $f_{\mathrm{imp}}$ and any positive threshold $a \in (0, 1]$, the
predictor $h_a = \mathtt{thresholdPred1}\,a \in \mathcal{H}_1$ has
$\mathsf{Disc}(h_a \circ f_{\mathrm{imp}}) = 0$ and $L(h_a \circ f_{\mathrm{imp}}) = 1$. -/
theorem thresholdClass1_risk_of_pos {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1) :
    discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        taskAgnosticS zeroOneLoss (thresholdPred1 a) = 0 ∧
      popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        zeroOneLoss (thresholdPred1 a) = 1 := by
  have hx0 : (f_imp (taskAgnosticXTilde 0)).1 = 0 := by
    simpa [taskAgnosticXTilde] using hf.2 0
  have hx1 : (f_imp (taskAgnosticXTilde 1)).1 = 1 := by
    simpa [taskAgnosticXTilde] using hf.2 1
  have hp0 : thresholdPred1 a (f_imp (taskAgnosticXTilde 0)) = 0 :=
    thresholdPred1_of_lt (by linarith)
  have hp1 : thresholdPred1 a (f_imp (taskAgnosticXTilde 1)) = 1 :=
    thresholdPred1_of_le (by linarith)
  have hl0 : zeroOneLoss (0 : Fin 2) (taskAgnosticY 0) = 1 := by
    change zeroOneLoss (0 : Fin 2) 1 = 1
    exact zeroOneLoss_of_ne (by decide)
  have hl1 : zeroOneLoss (1 : Fin 2) (taskAgnosticY 1) = 1 := by
    change zeroOneLoss (1 : Fin 2) 0 = 1
    exact zeroOneLoss_of_ne (by decide)
  constructor
  · rw [discRisk_def, groupRisk_taskAgnostic_zero, groupRisk_taskAgnostic_one]
    simp only [Function.comp_apply, hp0, hp1, hl0, hl1]
    norm_num
  · rw [popRisk_taskAgnostic]
    simp only [Function.comp_apply, hp0, hp1, hl0, hl1]
    norm_num

/-- Dichotomy for every $h \in \mathcal{H}_1$ under any valid imputation $f_{\mathrm{imp}}$: either
$\mathsf{Disc} = 1$ and $L = 1/2$ (when $a = 0$), or $\mathsf{Disc} = 0$ and $L = 1$ (when
$0 < a \le 1$). -/
theorem thresholdClass1_risk_dichotomy {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) {h : (ℝ × ℝ) → Fin 2} (hh : h ∈ thresholdClass1) :
    (discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        taskAgnosticS zeroOneLoss h = 1 ∧
      popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        zeroOneLoss h = 1 / 2) ∨
    (discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        taskAgnosticS zeroOneLoss h = 0 ∧
      popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        zeroOneLoss h = 1) := by
  rw [mem_thresholdClass1_iff] at hh
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hh
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · exact Or.inl (thresholdClass1_risk_at_zero hf)
  · exact Or.inr (thresholdClass1_risk_of_pos hf ha_pos ha1)

/-- For $\varepsilon < 1/2$ and any valid imputation $f_{\mathrm{imp}}$, every $\varepsilon$-fair
predictor $h \in \mathcal{H}_1$ ($\mathsf{Disc}(h \circ f_{\mathrm{imp}}) \le \varepsilon$) has
population risk $L(h \circ f_{\mathrm{imp}}) = 1$. -/
theorem fair_thresholdClass1_popRisk_eq_one {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) {ε : ℝ} (hε : ε < 1 / 2)
    {h : (ℝ × ℝ) → Fin 2} (hh : h ∈ thresholdClass1)
    (hfair : discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
      taskAgnosticS zeroOneLoss h ≤ ε) :
    popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY zeroOneLoss h = 1 := by
  rcases thresholdClass1_risk_dichotomy hf hh with ⟨hdisc1, _⟩ | ⟨_, hpop1⟩
  · linarith
  · exact hpop1

/-- For $0 \le \varepsilon < 1/2$ and any valid imputation $f_{\mathrm{imp}}$, the minimum
fairness-constrained population risk over $\mathcal{H}_1$ is exactly $1$. -/
theorem isLeast_fair_popRisk_thresholdClass1 {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_lt : ε < 1 / 2) :
    IsLeast
      {r : ℝ | ∃ h ∈ thresholdClass1,
        discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
          taskAgnosticS zeroOneLoss h ≤ ε ∧
        r = popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
          zeroOneLoss h}
      1 := by
  constructor
  · refine ⟨thresholdPred1 1,
      (mem_thresholdClass1_iff _).mpr ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, ?_⟩
    · rw [(thresholdClass1_risk_of_pos hf zero_lt_one le_rfl).1]
      exact hε_nonneg
    · exact (thresholdClass1_risk_of_pos hf zero_lt_one le_rfl).2.symm
  · rintro r ⟨h, hh, hfair, rfl⟩
    exact (fair_thresholdClass1_popRisk_eq_one hf hε_lt hh hfair).ge

/-- For $\varepsilon < 1/2$ and $\delta < 1/2$, no valid imputation method is
$(\varepsilon, \delta)$-conformal with respect to $\mathcal{H}_1$. -/
theorem not_isConformalImputation_thresholdClass1 {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ < 1 / 2) :
    ¬ IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticY
        taskAgnosticS zeroOneLoss thresholdClass1 ε δ f_imp := by
  rintro ⟨h, hh, hfair, hpop⟩
  have hpop1 := fair_thresholdClass1_popRisk_eq_one hf hε hh hfair
  linarith

/-- On the imputed distribution produced by `witnessImp`, the predictor
$h(x_1, x_2) = \mathbf{1}[x_2 \ge 1/2] \in \mathcal{H}_2$ achieves zero discrimination risk and
zero population risk. -/
theorem witnessImp_perfect_on_thresholdClass2 :
    thresholdPred2 (1 / 2) ∈ thresholdClass2 ∧
      discRisk taskAgnosticMeasure (witnessImp ∘ taskAgnosticXTilde) taskAgnosticY
        taskAgnosticS zeroOneLoss (thresholdPred2 (1 / 2)) = 0 ∧
      popRisk taskAgnosticMeasure (witnessImp ∘ taskAgnosticXTilde) taskAgnosticY
        zeroOneLoss (thresholdPred2 (1 / 2)) = 0 := by
  have hw0 : witnessImp (taskAgnosticXTilde 0) = (0, 1) := by
    simp [taskAgnosticXTilde]
  have hw1 : witnessImp (taskAgnosticXTilde 1) = (1, 0) := by
    simp [taskAgnosticXTilde]
  have hp0 : thresholdPred2 (1 / 2) (0, 1) = 1 := thresholdPred2_of_le (by norm_num)
  have hp1 : thresholdPred2 (1 / 2) (1, 0) = 0 := thresholdPred2_of_lt (by norm_num)
  have hl0 : zeroOneLoss (1 : Fin 2) (taskAgnosticY 0) = 0 := by
    change zeroOneLoss (1 : Fin 2) 1 = 0
    exact zeroOneLoss_self 1
  have hl1 : zeroOneLoss (0 : Fin 2) (taskAgnosticY 1) = 0 := by
    change zeroOneLoss (0 : Fin 2) 0 = 0
    exact zeroOneLoss_self 0
  refine ⟨(mem_thresholdClass2_iff _).mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, ?_⟩
  · rw [discRisk_def, groupRisk_taskAgnostic_zero, groupRisk_taskAgnostic_one]
    simp only [Function.comp_apply, hw0, hw1, hp0, hp1, hl0, hl1]
    norm_num
  · rw [popRisk_taskAgnostic]
    simp only [Function.comp_apply, hw0, hw1, hp0, hp1, hl0, hl1]
    norm_num

/-- Under `witnessImp` and any $\varepsilon \ge 0$, the minimum fairness-constrained population risk
over $\mathcal{H}_2$ is `0`. -/
theorem isLeast_fair_popRisk_thresholdClass2 {ε : ℝ} (hε : 0 ≤ ε) :
    IsLeast
      {r : ℝ | ∃ h ∈ thresholdClass2,
        discRisk taskAgnosticMeasure (witnessImp ∘ taskAgnosticXTilde) taskAgnosticY
          taskAgnosticS zeroOneLoss h ≤ ε ∧
        r = popRisk taskAgnosticMeasure (witnessImp ∘ taskAgnosticXTilde) taskAgnosticY
          zeroOneLoss h}
      0 := by
  obtain ⟨hh₂, hdisc0, hpop0⟩ := witnessImp_perfect_on_thresholdClass2
  refine ⟨⟨_, hh₂, hdisc0.le.trans hε, hpop0.symm⟩, ?_⟩
  rintro r ⟨h, -, -, rfl⟩
  rw [popRisk_taskAgnostic]
  exact add_nonneg (mul_nonneg (by norm_num) (zeroOneLoss_nonneg _ _))
    (mul_nonneg (by norm_num) (zeroOneLoss_nonneg _ _))

/-- Whenever $\varepsilon \ge 0$ and $\delta \ge 0$, `witnessImp` is a valid
$(\varepsilon, \delta)$-conformal imputation method for $\mathcal{H}_2$. -/
theorem isConformalImputation_witnessImp_thresholdClass2 {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticY
      taskAgnosticS zeroOneLoss thresholdClass2 ε δ witnessImp := by
  obtain ⟨hh₂, hdisc0, hpop0⟩ := witnessImp_perfect_on_thresholdClass2
  exact ⟨_, hh₂, hdisc0.le.trans hε, hpop0.le.trans hδ⟩

/-- Non-degeneracy of $\mathcal{H}_1$: on the aligned label distribution $Y = S$, every valid
imputation is $(\varepsilon, \delta)$-conformal for $\mathcal{H}_1$ whenever
$\varepsilon, \delta \ge 0$, confirming that $\mathcal{H}_1$ is a genuine non-vacuous hypothesis
class rather than an intrinsically infeasible class. -/
theorem isConformalImputation_thresholdClass1_on_aligned {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticS
      taskAgnosticS zeroOneLoss thresholdClass1 ε δ f_imp := by
  have hx0 : (f_imp (taskAgnosticXTilde 0)).1 = 0 := by
    simpa [taskAgnosticXTilde] using hf.2 0
  have hx1 : (f_imp (taskAgnosticXTilde 1)).1 = 1 := by
    simpa [taskAgnosticXTilde] using hf.2 1
  have hp0 : thresholdPred1 (1 / 2) (f_imp (taskAgnosticXTilde 0)) = 0 :=
    thresholdPred1_of_lt (by linarith)
  have hp1 : thresholdPred1 (1 / 2) (f_imp (taskAgnosticXTilde 1)) = 1 :=
    thresholdPred1_of_le (by linarith)
  refine ⟨thresholdPred1 (1 / 2),
    (mem_thresholdClass1_iff _).mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, ?_⟩
  · rw [discRisk_def, groupRisk_taskAgnostic_zero, groupRisk_taskAgnostic_one]
    simp only [Function.comp_apply, hp0, hp1, taskAgnosticS, id_eq, zeroOneLoss_self]
    norm_num
    exact hε
  · rw [popRisk_taskAgnostic]
    simp only [Function.comp_apply, hp0, hp1, taskAgnosticS, id_eq, zeroOneLoss_self]
    norm_num
    exact hδ

/-- Counterexample refuting the literal equality-indicator typo $\tilde{\ell}(\hat{y}, y) =
\mathbf{1}[\hat{y} = y]$: under that literal formula, `thresholdPred1 1 ∈ thresholdClass1` achieves
both zero discrimination risk and zero population risk on `taskAgnosticMeasure` for every valid
imputation `f_imp`, contradicting the positive risk lower bound of `1` on $\mathcal{H}_1$. -/
theorem literal_eq_indicator_refutes_appendix_a4 {f_imp : ℝ × Option ℝ → ℝ × ℝ}
    (hf : IsValidImputation f_imp) :
    let eqInd : Fin 2 → Fin 2 → ℝ := fun yHat y ↦ if yHat = y then 1 else 0
    thresholdPred1 1 ∈ thresholdClass1 ∧
      discRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        taskAgnosticS eqInd (thresholdPred1 1) = 0 ∧
      popRisk taskAgnosticMeasure (f_imp ∘ taskAgnosticXTilde) taskAgnosticY
        eqInd (thresholdPred1 1) = 0 := by
  dsimp only
  have hx0 : (f_imp (taskAgnosticXTilde 0)).1 = 0 := by
    simpa [taskAgnosticXTilde] using hf.2 0
  have hx1 : (f_imp (taskAgnosticXTilde 1)).1 = 1 := by
    simpa [taskAgnosticXTilde] using hf.2 1
  have hp0 : thresholdPred1 1 (f_imp (taskAgnosticXTilde 0)) = 0 :=
    thresholdPred1_of_lt (by linarith)
  have hp1 : thresholdPred1 1 (f_imp (taskAgnosticXTilde 1)) = 1 :=
    thresholdPred1_of_le (by linarith)
  refine ⟨(mem_thresholdClass1_iff _).mpr ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, ?_⟩
  · rw [discRisk_def, groupRisk_taskAgnostic_zero, groupRisk_taskAgnostic_one]
    simp only [Function.comp_apply, hp0, hp1, taskAgnosticY]
    norm_num
  · rw [popRisk_taskAgnostic]
    simp only [Function.comp_apply, hp0, hp1, taskAgnosticY]
    norm_num

end ThresholdClassAnalysis

section Theorem3

/-- For all $\varepsilon < 1/2$ and $\delta < 1/2$, the sets of valid
$(\varepsilon, \delta)$-conformal imputations for `thresholdClass1` and `thresholdClass2` under
`taskAgnosticMeasure` are disjoint, and for $0 \le \varepsilon, \delta < 1/2$, `thresholdClass2`
admits a valid conformal imputation (`witnessImp`) while `thresholdClass1` admits none. -/
theorem disjoint_conformal_thresholdClasses {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ < 1 / 2) :
    Disjoint
      {f_imp : ℝ × Option ℝ → ℝ × ℝ |
        IsValidImputation f_imp ∧
          IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticY
            taskAgnosticS zeroOneLoss thresholdClass1 ε δ f_imp}
      {f_imp : ℝ × Option ℝ → ℝ × ℝ |
        IsValidImputation f_imp ∧
          IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticY
            taskAgnosticS zeroOneLoss thresholdClass2 ε δ f_imp} ∧
    (0 ≤ ε ∧ 0 ≤ δ →
      (∃ f_imp, IsValidImputation f_imp ∧
        IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticY
          taskAgnosticS zeroOneLoss thresholdClass2 ε δ f_imp) ∧
      ¬ ∃ f_imp, IsValidImputation f_imp ∧
        IsConformalImputation taskAgnosticMeasure taskAgnosticXTilde taskAgnosticY
          taskAgnosticS zeroOneLoss thresholdClass1 ε δ f_imp) := by
  constructor
  · rw [Set.disjoint_left]
    rintro f_imp ⟨hf_valid, hf_conf1⟩ _
    exact not_isConformalImputation_thresholdClass1 hf_valid hε hδ hf_conf1
  · rintro ⟨hε0, hδ0⟩
    refine ⟨⟨witnessImp, isValidImputation_witnessImp,
      isConformalImputation_witnessImp_thresholdClass2 hε0 hδ0⟩, ?_⟩
    rintro ⟨f_imp, hf_valid, hf_conf1⟩
    exact not_isConformalImputation_thresholdClass1 hf_valid hε hδ hf_conf1

/-- There is no universally conformal valid imputation method: for every $\varepsilon < 1/2$ and
$\delta < 1/2$, there exist a probability space $(\Omega, \mu)$, group/incomplete-feature/label
random variables $(S, \tilde{X}, Y)$ arising from `[0, 1]^2`-supported features via
`observeFeature` with both groups having positive probability, and two hypothesis classes
$\mathcal{H}_1, \mathcal{H}_2$ (each admitting valid conformal imputations on realizable tasks)
whose sets of valid $(\varepsilon, \delta)$-conformal imputation methods are disjoint — with
$\mathcal{H}_2$ admitting a valid $(\varepsilon, \delta)$-conformal imputation and $\mathcal{H}_1$
admitting none whenever $0 \le \varepsilon$ and $0 \le \delta$. -/
theorem thm3_no_universal_conformal_imputation {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ < 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (S : Ω → Fin 2) (X_obs X_ms : Ω → ℝ) (M : Ω → Fin 2) (Y : Ω → Fin 2)
      (ℋ₁ ℋ₂ : Set ((ℝ × ℝ) → Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0) ∧
      (∀ ω : Ω, (X_obs ω, X_ms ω) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Disjoint
        {f_imp : ℝ × Option ℝ → ℝ × ℝ |
          IsValidImputation f_imp ∧
            IsConformalImputation μ (observeFeature X_obs X_ms M) Y S zeroOneLoss ℋ₁ ε δ f_imp}
        {f_imp : ℝ × Option ℝ → ℝ × ℝ |
          IsValidImputation f_imp ∧
            IsConformalImputation μ (observeFeature X_obs X_ms M) Y S zeroOneLoss ℋ₂ ε δ f_imp} ∧
      (0 ≤ ε ∧ 0 ≤ δ →
        (∃ f_imp, IsValidImputation f_imp ∧
          IsConformalImputation μ (observeFeature X_obs X_ms M) Y S zeroOneLoss ℋ₂ ε δ f_imp) ∧
        (∃ Y' : Ω → Fin 2, ∃ f_imp, IsValidImputation f_imp ∧
          IsConformalImputation μ (observeFeature X_obs X_ms M) Y' S zeroOneLoss ℋ₁ ε δ f_imp) ∧
        ¬ ∃ f_imp, IsValidImputation f_imp ∧
          IsConformalImputation μ (observeFeature X_obs X_ms M) Y S zeroOneLoss ℋ₁ ε δ f_imp) := by
  obtain ⟨hdisj, hsep⟩ := disjoint_conformal_thresholdClasses hε hδ
  refine ⟨Fin 2, inferInstance, taskAgnosticMeasure,
    taskAgnosticS, taskAgnosticXObs, taskAgnosticXMs, taskAgnosticM, taskAgnosticY,
    thresholdClass1, thresholdClass2, inferInstance,
    taskAgnosticMeasure_group_ne_zero, ?_, ?_, ?_⟩
  · intro ω
    fin_cases ω <;> norm_num [taskAgnosticXObs, taskAgnosticXMs]
  · simpa only [← taskAgnosticXTilde_eq_observeFeature] using hdisj
  · intro hnonneg
    obtain ⟨hwit2, hnone1⟩ := hsep hnonneg
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← taskAgnosticXTilde_eq_observeFeature] using hwit2
    · refine ⟨taskAgnosticS, witnessImp, isValidImputation_witnessImp, ?_⟩
      simpa only [← taskAgnosticXTilde_eq_observeFeature] using
        isConformalImputation_thresholdClass1_on_aligned isValidImputation_witnessImp
          hnonneg.1 hnonneg.2
    · simpa only [← taskAgnosticXTilde_eq_observeFeature] using hnone1

end Theorem3

end Papers.arxiv_2109_10431
